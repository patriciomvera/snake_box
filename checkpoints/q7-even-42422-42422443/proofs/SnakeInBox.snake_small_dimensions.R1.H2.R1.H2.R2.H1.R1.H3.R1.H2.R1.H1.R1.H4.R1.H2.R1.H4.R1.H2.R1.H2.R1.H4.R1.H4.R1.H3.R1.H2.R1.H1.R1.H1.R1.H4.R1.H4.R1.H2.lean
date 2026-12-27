import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s15514 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117012562677792858) (lf 90117) (lf 90117)) (node (lf 135802102669491) (lf 846770196219133994) (lf 135802102669491) (lf 135802102669491)) (lf 140753663541456) (lf 94562832187432)) (node (node (lf 1499287) (lf 1004417079669555274) (lf 1499287) (lf 1499287)) (node (lf 103916332482716) (lf 936852083834486844) (lf 103916332482716) (lf 103916332482716)) (lf 8658067569) (lf 117656066375720)) (node (node (lf 303139) (lf 747678904554389524) (lf 303139) (lf 303139)) (lf 8191291231262545068174) (lf 3547567) (lf 8855401020266358947884)) (node (node (lf 103365704237196) (lf 936846584397053988) (lf 103365704237196) (lf 103365704237196)) (lf 15101304989) (lf 3539327) (lf 1008911876090232884))) (node (node (node (lf 13624254603) (lf 1004396185324437524) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023605) (lf 990902974870536240) (lf 66524816023605) (lf 66524816023605)) (lf 66528306077785) (lf 1080959575597105192)) (node (node (lf 10537361547) (lf 120959097602136) (lf 10537361547) (lf 10537361547)) (node (lf 141300197728441) (lf 114356457766992) (lf 141300197728441) (lf 141300197728441)) (lf 3162371) (lf 7600842279266732589100)) (node (node (lf 1491111) (lf 801722103438393364) (lf 1491111) (lf 1491111)) (lf 16174948559) (lf 3490139) (lf 927837185984856110)) (node (node (lf 62125695688749) (lf 103361341259812) (lf 62125695688749) (lf 62125695688749)) (lf 106390194929471084095537184) (lf 963856087935942684) (lf 1117012562409111604))) (node (node (node (lf 1433743) (lf 122608834625572) (lf 1433743) (lf 1433743)) (node (lf 103916399583387) (lf 828760195756130354) (lf 103916399583387) (lf 103916399583387)) (lf 8389615707) (lf 927841584031383592)) (node (node (lf 103914386186389) (lf 891789696731217932) (lf 103914386186389) (lf 103914386186389)) (lf 57729796874311) (lf 3195173) (lf 94566321913900)) (node (node (lf 102816082665643) (lf 990873289130475540) (lf 102816082665643) (lf 102816082665643)) (lf 999917328870719638) (lf 3285391) (lf 7600923345159537033262)) (node (node (lf 102816619585683) (lf 120953259130916) (lf 102816619585683) (lf 102816619585683)) (lf 13282160193960348811304) (lf 783712101901647900) (lf 1080969471201968192))) (node (node (node (lf 14161207443) (lf 105014769680426) (lf 14161207443) (lf 14161207443)) (node (lf 35738221977629) (lf 846777892263657528) (lf 35738221977629) (lf 35738221977629)) (lf 2105595) (lf 1080969471201902632)) (node (node (lf 778267) (lf 76972793659404) (lf 778267) (lf 778267)) (lf 7315628107) (lf 3359031) (lf 8265006130714777223212)) (node (node (lf 59926403964965) (lf 936842186350477348) (lf 59926403964965) (lf 59926403964965)) (lf 9224371956933029609626) (lf 3424633) (lf 9150548926545760272430)) (node (node (lf 64325524332597) (lf 909818391173873702) (lf 64325524332597) (lf 64325524332597)) (lf 131957436039342) (lf 1008892084880998428) (lf 1117015860944044104)))) (node (node (node (node (lf 1204363) (lf 1117024657305698416) (lf 1204363) (lf 1204363)) (node (lf 7010591510958326464662) (lf 93465736839210) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 111830139851395719213236274) (lf 1008900880973791272)) (node (node (lf 14429905047) (lf 111063493050442) (lf 14429905047) (lf 14429905047)) (node (lf 516151) (lf 103361073053756) (lf 516151) (lf 516151)) (lf 8658034785) (lf 119855089664040)) (node (node (lf 29140078370853) (lf 891794094777729044) (lf 29140078370853) (lf 29140078370853)) (lf 1712209) (lf 3391821) (lf 9150566939844758159404)) (node (node (lf 91277957943850287122169870) (lf 97864319909924) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 778331) (lf 1008900880973791267) (lf 113254932742196))) (node (node (node (lf 13624369291) (lf 1004413777510744084) (lf 13624369291) (lf 13624369291)) (node (lf 136902151184567) (lf 114356457701424) (lf 136902151184567) (lf 136902151184567)) (lf 113643749955258445950943320) (lf 102258474123304)) (node (node (lf 14698111123) (lf 14966161496) (lf 14698111123) (lf 14698111123)) (node (lf 140750441922744) (lf 120953259130968) (lf 140750441922744) (lf 140750441922744)) (lf 3457287) (lf 9150368781461153497132)) (node (node (lf 57727112241189) (lf 7674692292762348781588) (lf 57727112241189) (lf 57727112241189)) (lf 14698602707) (lf 3440993) (lf 95665833541678)) (node (node (lf 35737416605737) (lf 108858899480612) (lf 35737416605737) (lf 35737416605737)) (lf 140752589668572) (lf 85770228793372) (lf 1117024657037197364))) (node (node (node (lf 13892968591) (lf 105014500917286) (lf 13892968591) (lf 13892968591)) (node (lf 9224227824150619963546) (lf 846774594265645106) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16846110906) (lf 100063880069160)) (node (node (lf 121508719730837) (lf 76973061996556) (lf 121508719730837) (lf 121508719730837)) (lf 12101532535098593321030) (lf 3326245) (lf 8855256905078282829868)) (node (node (lf 837765199746654346) (lf 801731996492808228) (lf 837765199746654346) (lf 837765199746654346)) (lf 66526963769431) (lf 3457393) (lf 864786794288775214)) (node (node (lf 12483715218) (lf 7785512996) (lf 12483715218) (lf 12483715218)) (lf 8389533805) (lf 837755296490618908) (lf 8855446067257749012544))) (node (node (node (lf 7748434236364146507923) (lf 12818677808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661785629) (lf 909828285704781880) (lf 33538661785629) (lf 33538661785629)) (lf 2105535) (lf 117653516124200)) (node (node (lf 1269903) (lf 828739304498331660) (lf 1269903) (lf 1269903)) (lf 7315529741) (lf 3522871) (lf 927836086473392172)) (node (node (lf 26941055082509) (lf 93466273333284) (lf 26941055082509) (lf 26941055082509)) (lf 68725987057755) (lf 3219847) (lf 9150593962542034059310)) (node (node (lf 33538661720085) (lf 91266713714726) (lf 33538661720085) (lf 33538661720085)) (lf 62129722695729) (lf 8265123215508996046876) (lf 136347764326472)))) (node (node (node (node (lf 4765048839) (lf 1004413776973873164) (lf 4765048839) (lf 4765048839)) (node (lf 1515577) (lf 101160975794224) (lf 1515577) (lf 1515577)) (lf 8121147507) (lf 95661001654312)) (node (node (lf 12349259924) (lf 122609505861712) (lf 12349259924) (lf 12349259924)) (node (lf 1564855) (lf 990895279363031100) (lf 1564855) (lf 1564855)) (lf 8657838145) (lf 1117024657037197352)) (node (node (lf 10773132748219717271556) (lf 81371645378580) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 53331750412361) (lf 3440975) (lf 1008900882853265452)) (node (node (lf 131403384971431) (lf 101162049536036) (lf 131403384971431) (lf 131403384971431)) (lf 1827035) (lf 1008911876090257472) (lf 136347495497780))) (node (node (node (lf 3020136461) (lf 122605479329812) (lf 3020136461) (lf 3020136461)) (node (lf 1531963) (lf 7248478256) (lf 1531963) (lf 1531963)) (lf 113643749955257345633878072) (lf 117653515960360)) (node (node (lf 8043618171440365453450) (lf 122610311331932) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834058006599) (lf 7785480280) (lf 47834058006599) (lf 47834058006599)) (lf 3277077) (lf 864785690750517292)) (node (node (lf 31339370061861) (lf 846758101591228436) (lf 31339370061861) (lf 31339370061861)) (lf 1810643) (lf 3539297) (lf 9150404811357684154414)) (node (node (lf 11215908654132681343016) (lf 990906273405468708) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 7047274567) (lf 774704902646890524) (lf 1080963973643829302))) (node (node (node (lf 13959807116) (lf 1004413778718703654) (lf 13959807116) (lf 13959807116)) (node (lf 35738222026797) (lf 97863514914866) (lf 35738222026797) (lf 35738222026797)) (lf 114852675792889672658419772) (lf 1080966172666970152)) (node (node (lf 990895282651873428) (lf 765688905688498188) (lf 990895282651873428) (lf 990895282651873428)) (lf 14631420107) (lf 3359023) (lf 837764093523214380)) (node (node (lf 102266259726474) (lf 936839987327189028) (lf 102266259726474) (lf 102266259726474)) (lf 1794139) (lf 3539315) (lf 1008901980485648430)) (node (node (lf 64325255864371) (lf 91265371078694) (lf 64325255864371) (lf 64325255864371)) (lf 13429788193594314407980) (lf 1116978477548339228) (lf 1117005965339246664))) (node (node (node (lf 10182836931262867980292) (lf 1004406083345154104) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115557187757) (lf 101162049798200) (lf 106115557187757) (lf 106115557187757)) (lf 2023663) (lf 8322089000)) (node (node (lf 1564823) (lf 891789699013197836) (lf 1564823) (lf 1564823)) (lf 43435743043599) (lf 3522875) (lf 1080958476085690412)) (node (node (lf 59926672416781) (lf 114354578391076) (lf 59926672416781) (lf 59926672416781)) (lf 68725718605853) (lf 3441021) (lf 1116988373421981742)) (node (node (lf 93091568025198314593337380) (lf 93465468076074) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 111225344864161882050265136) (lf 1008892086760243228) (lf 9150666037728258162766)))) (node (node (node (node (lf 5033517067) (lf 105012756545548) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558569) (lf 990895278289027120) (lf 35737953558569) (lf 35737953558569)) (lf 16712130775) (lf 95662343831592)) (node (node (lf 3959644179) (lf 122609506025552) (lf 3959644179) (lf 3959644179)) (node (lf 96718788228421268288241712) (lf 103361878523964) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 17248952545) (lf 6715398563727063498796)) (node (node (lf 30239724199943) (lf 81371645476884) (lf 30239724199943) (lf 30239724199943)) (lf 7583965257) (lf 3359063) (lf 819750793317351470)) (node (node (lf 1071961176664260750) (lf 936852081955274788) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 70925010313305) (lf 819740897712603164) (lf 1008923970718318644))) (node (node (node (lf 11611119757) (lf 12818186276) (lf 11611119757) (lf 11611119757)) (node (lf 94905178124558541550600218) (lf 7248609328) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16712122552) (lf 136347495333928)) (node (node (lf 85837127663781805736280084) (lf 765688905285795852) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1687751) (lf 3440925) (lf 981879282806980652)) (node (node (lf 1400875) (lf 990873288056700948) (lf 1400875) (lf 1400875)) (lf 48934106587207) (lf 3211625) (lf 8855274920576303972398)) (node (node (lf 1466419) (lf 120952453791780) (lf 1466419) (lf 1466419)) (lf 66528037642281) (lf 9150359765465805717532) (lf 8855446063959214129210))) (node (node (node (lf 10134659219) (lf 122606687420454) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860085) (lf 97864320352306) (lf 68723570860085) (lf 68723570860085)) (lf 1056879) (lf 927847081589604392)) (node (node (lf 270351) (lf 909804095509233676) (lf 270351) (lf 270351)) (lf 119860593516682) (lf 3162419) (lf 864785691287486508)) (node (node (lf 26941055131661) (lf 91267250044964) (lf 26941055131661) (lf 26941055131661)) (lf 121510733439179) (lf 3342709) (lf 8265069182209072152622)) (node (node (lf 29140480991253) (lf 828753596807315494) (lf 29140480991253) (lf 29140480991253)) (lf 7449731119) (lf 837755300919853084) (lf 117656066375752))) (node (node (node (lf 1237015) (lf 122607895478328) (lf 1237015) (lf 1237015)) (node (lf 864795044787617948) (lf 891816087292264508) (lf 864795044787617948) (lf 864795044787617948)) (lf 1958079) (lf 113258019799080)) (node (node (lf 999903581216882830) (lf 936825695555420172) (lf 999903581216882830) (lf 999903581216882830)) (lf 114912858300615) (lf 3440961) (lf 8855364991469339918380)) (node (node (lf 59927477723149) (lf 7785021476) (lf 59927477723149) (lf 59927477723149)) (lf 8389369885) (lf 3383707) (lf 864793387331960884)) (node (node (lf 93696104730989123407855638) (lf 6936804527508742930474) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 140753663541456) (lf 94561490010152) (lf 1008923972597448790))))) (node (node (node (node (node (lf 286725) (lf 9150666047623862812768) (lf 286725) (lf 286725)) (node (lf 101717107859607) (lf 8117504234619358806058) (lf 101717107859607) (lf 101717107859607)) (lf 17181843664) (lf 927836086473162792)) (node (node (lf 1761431) (lf 111063492919370) (lf 1761431) (lf 1761431)) (node (lf 105565801250972) (lf 936852084371357756) (lf 105565801250972) (lf 105565801250972)) (lf 8658067553) (lf 1008926169741606952)) (node (node (lf 319523) (lf 81367081975828) (lf 319523) (lf 319523)) (lf 8781650092566125297806) (lf 3375433) (lf 9150548925446248644652)) (node (node (lf 12617883788) (lf 97862440861732) (lf 12617883788) (lf 12617883788)) (lf 123160135155868) (lf 1008892084880957468) (lf 1080969471201902644))) (node (node (node (lf 11476787339) (lf 1004400583371014164) (lf 11476787339) (lf 11476787339)) (node (lf 66524279119913) (lf 111057922768944) (lf 66524279119913) (lf 66524279119913)) (lf 66528306077753) (lf 1116988373152940072)) (node (node (lf 12550643867) (lf 12818645080) (lf 12550643867) (lf 12550643867)) (node (lf 106115624304824) (lf 114356994637904) (lf 106115624304824) (lf 106115624304824)) (lf 3187075) (lf 8043564137036567134252)) (node (node (lf 12215238823) (lf 801722104512135188) (lf 12215238823) (lf 12215238823)) (lf 16175079633) (lf 3318163) (lf 1008901980485484590)) (node (node (lf 35737416622121) (lf 103361878130724) (lf 35737416622121) (lf 35737416622121)) (lf 106390194929471084095471648) (lf 1008892084880736284) (lf 1080987063388209204))) (node (node (node (lf 1695887) (lf 12818513956) (lf 1695887) (lf 1695887)) (node (lf 102816351084699) (lf 7674692309255023198258) (lf 102816351084699) (lf 102816351084699)) (lf 8389615675) (lf 1008906378532012072)) (node (node (lf 103914386186381) (lf 936825693676011532) (lf 103914386186381) (lf 103914386186381)) (lf 57730333745223) (lf 3227941) (lf 7084369473998944649260)) (node (node (lf 96218878664843) (lf 990873289667346452) (lf 96218878664843) (lf 96218878664843)) (lf 1108007568553951382) (lf 3375473) (lf 8265006131814288850990)) (node (node (lf 102266796662930) (lf 120954064437284) (lf 102266796662930) (lf 102266796662930)) (lf 7315742795) (lf 8855220867485170778140) (lf 1116998268757803072))) (node (node (node (lf 12013756563) (lf 105015977410608) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311925) (lf 846777892800528440) (lf 68723839311925) (lf 68723839311925)) (lf 2105591) (lf 1116998268757737512)) (node (node (lf 778263) (lf 76973062094860) (lf 778263) (lf 778263)) (lf 6241738765) (lf 3408183) (lf 8855301941074556616748)) (node (node (lf 59927477723179) (lf 93464394285092) (lf 59927477723179) (lf 59927477723179)) (lf 9224371956382669815962) (lf 3449251) (lf 8265123225404600696878)) (node (node (lf 31339638464533) (lf 936839988938145830) (lf 31339638464533) (lf 31339638464533)) (lf 1974385) (lf 1080949679992668188) (lf 123153624596552)))) (node (node (node (node (lf 1196170) (lf 122606687084582) (lf 1196170) (lf 1196170)) (node (lf 9076653869361651925142) (lf 93465736970282) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 68727597867061) (lf 1080958476085461032)) (node (node (lf 1237141) (lf 122609103339594) (lf 1237141) (lf 1237141)) (node (lf 516143) (lf 103361341489212) (lf 516143) (lf 516143)) (lf 8658034753) (lf 1080987063388209192)) (node (node (lf 88253503491431971867082756) (lf 936830091722522644) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 5436465225) (lf 3490125) (lf 981879285088993324)) (node (node (lf 91277957943850287122137102) (lf 846777889042399268) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 778327) (lf 1008900880973979692) (lf 117653516124212))) (node (node (node (lf 13624500363) (lf 1004417076045676564) (lf 13624500363) (lf 13624500363)) (node (lf 16711622839) (lf 115455700910128) (lf 16711622839) (lf 16711622839)) (lf 113643749955258445950943288) (lf 105557411659816)) (node (node (lf 12550627467) (lf 12818743384) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 120953527566424) (lf 614467) (lf 614467)) (lf 3244301) (lf 783720901484331052)) (node (node (lf 31339370061863) (lf 846758099712180244) (lf 31339370061863) (lf 31339370061863)) (lf 14430134419) (lf 3473761) (lf 819750794525327406)) (node (node (lf 62125695672361) (lf 108859436351524) (lf 62125695672361) (lf 62125695672361)) (lf 140752589668560) (lf 6420241642551826022428) (lf 131949717749812))) (node (node (node (lf 1171597) (lf 860285396503117862) (lf 1171597) (lf 1171597)) (node (lf 9224227823600260169882) (lf 891810590539431986) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 68727329366109) (lf 864793387331960872)) (node (node (lf 121508719730829) (lf 76973598867468) (lf 121508719730829) (lf 121508719730829)) (lf 1663051) (lf 3227943) (lf 9150404810258172526636)) (node (node (lf 102266259734699) (lf 828753594659684388) (lf 102266259734699) (lf 102266259734699)) (lf 66526426882121) (lf 3482023) (lf 927837185985019950)) (node (node (lf 102266796662930) (lf 765703203366191142) (lf 102266796662930) (lf 102266796662930)) (lf 68727060930605) (lf 864776894657495068) (lf 9150666030031676768320))) (node (node (node (lf 1220629) (lf 1004411580500721714) (lf 1220629) (lf 1220629)) (node (lf 68723570810925) (lf 8117504242315940200504) (lf 68723570810925) (lf 68723570810925)) (lf 2056439) (lf 123151745351720)) (node (node (lf 1564827) (lf 846753701665669132) (lf 1564827) (lf 1564827)) (lf 7315628045) (lf 3359035) (lf 963864884029227052)) (node (node (lf 59926672416805) (lf 97859890708516) (lf 59926672416805) (lf 59926672416805)) (lf 53332555816989) (lf 3375485) (lf 1008901982364893230)) (node (node (lf 64325524299813) (lf 936842186350526506) (lf 64325524299813) (lf 64325524299813)) (lf 62129722499121) (lf 8855419025868775440412) (lf 8265105228598277226574)))) (node (node (node (node (lf 9666409167489918418951) (lf 105012756414476) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 35737953558581) (lf 101162049536048) (lf 35737953558581) (lf 35737953558581)) (lf 8121147479) (lf 819750793317302312)) (node (node (lf 1269787) (lf 1004423677142073424) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 990895279899902012) (lf 1564847) (lf 1564847)) (lf 17249018097) (lf 131949717749800)) (node (node (lf 10773132750418740527108) (lf 801722100888240148) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 62127843434569) (lf 3457359) (lf 9150666019036560490540)) (node (node (lf 131403384971407) (lf 101162317971492) (lf 131403384971407) (lf 131403384971407)) (lf 1827031) (lf 774704900767809564) (lf 1008919572671742004))) (node (node (node (lf 9887652997285959254020) (lf 122605479493652) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33539064487979) (lf 120953259130928) (lf 33539064487979) (lf 33539064487979)) (lf 17181909238) (lf 119852807651368)) (node (node (lf 1286173) (lf 14966161512) (lf 1286173) (lf 1286173)) (lf 56630151028807) (lf 3293461) (lf 94562832252972)) (node (node (lf 57727649128485) (lf 891794097865015316) (lf 57727649128485) (lf 57727649128485)) (lf 1728661) (lf 3162467) (lf 819750798014988334)) (node (node (lf 11216124826914795126824) (lf 114356189265956) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 7047274535) (lf 8043555121041219354652) (lf 8855446061760190873654))) (node (node (node (lf 1204243) (lf 1004418176765280294) (lf 1204243) (lf 1204243)) (node (lf 35738222026781) (lf 97864320221234) (lf 35738222026781) (lf 35738222026781)) (lf 114852675792889672658288700) (lf 1116994970222805032)) (node (node (lf 990895282651873420) (lf 765688909715030028) (lf 990895282651873420) (lf 990895282651873420)) (lf 119860593516682) (lf 3178801) (lf 8855274919476792344620)) (node (node (lf 1417261) (lf 91265370996772) (lf 1417261) (lf 1417261)) (lf 67626206978123) (lf 3178869) (lf 1080959575597318190)) (node (node (lf 33538661834789) (lf 91266444820518) (lf 33538661834789) (lf 33538661834789)) (lf 1957999) (lf 85770228891676) (lf 981902372551442504))) (node (node (node (lf 10537312403) (lf 1004411580903374904) (lf 10537312403) (lf 10537312403)) (node (lf 106115557187741) (lf 101162318233656) (lf 106115557187741) (lf 106115557187741)) (lf 2023647) (lf 1008919572671741992)) (node (node (lf 1826967) (lf 891789699281633292) (lf 1826967) (lf 1826967)) (lf 100949364644900102929465414) (lf 3350935) (lf 1116987273641525292)) (node (node (lf 33538124849165) (lf 5905973284) (lf 33538124849165) (lf 33538124849165)) (lf 8389402717) (lf 3473789) (lf 864791188308672564)) (node (node (lf 93091568025198314593337364) (lf 93465736511530) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 111225898279995991998988336) (lf 9150666010240467468316) (lf 8265123247394833252438)))) (node (node (node (node (lf 9597722763) (lf 122604942622732) (lf 9597722763) (lf 9597722763)) (node (lf 66524816023607) (lf 103361072824368) (lf 66524816023607) (lf 66524816023607)) (lf 16712130743) (lf 927837185984806952)) (node (node (lf 3959644171) (lf 122609506091088) (lf 3959644171) (lf 3959644171)) (node (lf 96718788228421268288241696) (lf 909835983628353606) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 17248952513) (lf 6862972516317008347180)) (node (node (lf 88859811084653856798556166) (lf 6936777493816350752788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7584096337) (lf 3424599) (lf 837765192095268910)) (node (node (lf 1071961176664227982) (lf 103359999082532) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 53332555800609) (lf 837755296490520604) (lf 1117010363385823284))) (node (node (node (lf 94568470126730) (lf 14965669924) (lf 94568470126730) (lf 94568470126730)) (node (lf 103916399648939) (lf 7785480240) (lf 103916399648939) (lf 103916399648939)) (lf 140754200477880) (lf 8321925160)) (node (node (lf 85837127663781805736280076) (lf 76969035464716) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1753287) (lf 3490077) (lf 1008900880973856812)) (node (node (lf 32438747504683) (lf 81370840498196) (lf 32438747504683) (lf 32438747504683)) (lf 65426915254343) (lf 3342697) (lf 9150422825756193669166)) (node (node (lf 32439284441139) (lf 6980042788) (lf 32439284441139) (lf 32439284441139)) (lf 62129453998121) (lf 774704906136551452) (lf 9150666026733141884986))) (node (node (node (lf 10403094675) (lf 105014501474342) (lf 10403094675) (lf 10403094675)) (node (lf 33539064438813) (lf 846777890921480248) (lf 33539064438813) (lf 33539064438813)) (lf 1007735) (lf 963875879145439272)) (node (node (lf 516129) (lf 936825693676109836) (lf 516129) (lf 516129)) (lf 6241787979) (lf 3375413) (lf 7600923344060025405484)) (node (node (lf 59926672416811) (lf 93461709930532) (lf 59926672416811) (lf 59926672416811)) (lf 121510733373595) (lf 3252619) (lf 8855364992568851546158)) (node (node (lf 64324987412517) (lf 8117396146029278461990) (lf 64324987412517) (lf 64324987412517)) (lf 16175194319) (lf 864776898684125212) (lf 1008926169741606984))) (node (node (node (lf 3691175955) (lf 105015977639996) (lf 3691175955) (lf 3691175955)) (node (lf 105565801365676) (lf 909830485801779260) (lf 105565801365676) (lf 105565801365676)) (lf 9445859000902036996286) (lf 1008923970718318632)) (node (node (lf 4362346525) (lf 76973062422540) (lf 4362346525) (lf 4362346525)) (lf 131405666967755) (lf 3473729) (lf 9150512896649229615148)) (node (node (lf 103915460059277) (lf 828760191729549348) (lf 103915460059277) (lf 103915460059277)) (lf 15101305051) (lf 3408255) (lf 1116994970222805044)) (node (node (lf 93696104730989123407757334) (lf 828755795830571050) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 17181843694) (lf 819749693805658152) (lf 9150666042126304673878))))) (node (node (node (node (node (lf 155659) (lf 1080987064193646688) (lf 155659) (lf 155659)) (node (lf 135802102669479) (lf 936842187961401386) (lf 135802102669479) (lf 135802102669479)) (lf 7852679251) (lf 963864884028997672)) (node (node (lf 12282159251) (lf 122609103208522) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 945859281747066940) (lf 532543) (lf 532543)) (lf 8658067521) (lf 1080983764853276712)) (node (node (lf 352291) (lf 801722100888141844) (lf 352291) (lf 352291)) (lf 8781650092566125265038) (lf 3424585) (lf 8265123224305089069100)) (node (node (lf 1433647) (lf 97863514603556) (lf 1433647) (lf 1433647)) (lf 1826911) (lf 864785690750451747) (lf 1116998268757737524))) (node (node (node (lf 13624270987) (lf 1004403881905946644) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023593) (lf 990906273405468720) (lf 66524816023593) (lf 66524816023593)) (lf 66528305946681) (lf 95665833492520)) (node (node (lf 14698127515) (lf 14966128728) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231151800) (lf 990906274479308880) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 3219847) (lf 8264925065921484406828)) (node (node (lf 26940786663461) (lf 801722105317441556) (lf 26940786663461) (lf 26940786663461)) (lf 131956429430990) (lf 3375457) (lf 1080959575597154350)) (node (node (lf 62125695688745) (lf 108857557303332) (lf 62125695688745) (lf 62125695688745)) (lf 106390194929471083827036192) (lf 1080949679992406044) (lf 1117015860944044084))) (node (node (node (lf 11745222795) (lf 14965997604) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150620029098) (lf 846774592386596914) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8255135803) (lf 1080963973643681832)) (node (node (lf 121508719730843) (lf 76971719819276) (lf 121508719730843) (lf 121508719730843)) (lf 57730333810761) (lf 3260709) (lf 819749695013699628)) (node (node (lf 102815948431499) (lf 81371645935636) (lf 102815948431499) (lf 102815948431499)) (lf 1108007568553853078) (lf 3408241) (lf 8855301942174068244526)) (node (node (lf 12483739827) (lf 7248609316) (lf 12483739827) (lf 12483739827)) (lf 7315742763) (lf 9150368772665060474908) (lf 8265069192104676802624))) (node (node (node (lf 14161240211) (lf 122608834625584) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311917) (lf 891813887195267128) (lf 68723839311917) (lf 68723839311917)) (lf 2105583) (lf 105561438289960)) (node (node (lf 86441664369572614215221262) (lf 801717706734059532) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 7315480589) (lf 3424567) (lf 9150449846254446313516)) (node (node (lf 59926403964941) (lf 93465468026916) (lf 59926403964941) (lf 59926403964941)) (lf 1810525) (lf 3506553) (lf 9150566940944269787182)) (node (node (lf 64325255864357) (lf 91266445148198) (lf 64325255864357) (lf 64325255864357)) (lf 62129856946281) (lf 85770229055516) (lf 1117024657037197384)))) (node (node (node (node (lf 2483134469) (lf 1004384090159480844) (lf 2483134469) (lf 2483134469)) (node (lf 9076653869361651826838) (lf 990889780730806320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1675405039932162100) (lf 1116987273641295912)) (node (node (lf 1515671) (lf 122609103372362) (lf 1515671) (lf 1515671)) (node (lf 1581247) (lf 103361878360124) (lf 1581247) (lf 1581247)) (lf 8657969249) (lf 1117015860944044072)) (node (node (lf 10773132750418941878306) (lf 81369766330388) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 6510223439) (lf 3359055) (lf 8855446056262632734764)) (node (node (lf 91277957943849737030778894) (lf 101160975794212) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 778319) (lf 8322048052) (lf 123151745351732))) (node (node (node (lf 7453250302387237781643) (lf 1004418175557320724) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16711688377) (lf 120952453791792) (lf 16711688377) (lf 16711688377)) (lf 113643749955258445950812216) (lf 4832264232)) (node (node (lf 14698111115) (lf 14966227032) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 120954064437336) (lf 680003) (lf 680003)) (lf 3178773) (lf 819749693805723692)) (node (node (lf 57727649128487) (lf 8117414150532183326740) (lf 57727649128487) (lf 57727649128487)) (lf 14698569875) (lf 3490145) (lf 7600878309163263246382)) (node (node (lf 62126769446957) (lf 111057654333476) (lf 62126769446957) (lf 62126769446957)) (lf 13060808272824844697634) (lf 774704901304713244) (lf 136347764326452))) (node (node (node (lf 1712271) (lf 860288695038050342) (lf 1712271) (lf 1712271)) (node (lf 1548349) (lf 936846586813218866) (lf 1548349) (lf 1548349)) (lf 68727329366077) (lf 102259413696552)) (node (node (lf 846763051944411276) (lf 747674510937079820) (lf 846763051944411276) (lf 846763051944411276)) (lf 6107553867) (lf 3162411) (lf 819749698503360556)) (node (node (lf 95669055742090) (lf 846767993437601828) (lf 95669055742090) (lf 95669055742090)) (lf 66526963769417) (lf 3506545) (lf 963865983540854830)) (node (node (lf 33538930286643) (lf 828753594659766310) (lf 33538930286643) (lf 33538930286643)) (lf 7584194605) (lf 981870486713958428) (lf 1080969472007602240))) (node (node (node (lf 1243008891726479364) (lf 105015306551346) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 68723570810909) (lf 945857082723811384) (lf 68723570810909) (lf 68723570810909)) (lf 2056431) (lf 131948912115752)) (node (node (lf 1826971) (lf 846753702739410956) (lf 1826971) (lf 1826971)) (lf 1495254456089575436) (lf 3391803) (lf 981879282807144492)) (node (node (lf 33538393350157) (lf 101158828245028) (lf 33538393350157) (lf 33538393350157)) (lf 8389369947) (lf 3391869) (lf 9150666020136072118318)) (node (node (lf 64325524299797) (lf 93464394334250) (lf 64325524299797) (lf 64325524299797)) (lf 62129454063665) (lf 981870488995971100) (lf 8855401038958056620110)))) (node (node (node (node (lf 1138699) (lf 122604942458892) (lf 1138699) (lf 1138699)) (node (lf 31339772813353) (lf 101162317971504) (lf 31339772813353) (lf 31339772813353)) (lf 8121147447) (lf 837765192095219752)) (node (node (lf 3959660571) (lf 114362027933776) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 103361341620284) (lf 1581121) (lf 1581121)) (lf 17249018081) (lf 136347764326440)) (node (node (lf 1368103) (lf 990873288056373268) (lf 1368103) (lf 1368103)) (lf 62128917192783) (lf 3490127) (lf 1080958476891324460)) (node (node (lf 131403384938639) (lf 101162854842404) (lf 131403384938639) (lf 131403384938639)) (lf 1827023) (lf 783712100156768284) (lf 1080977167783411764))) (node (node (node (lf 10537246859) (lf 122605479559188) (lf 10537246859) (lf 10537246859)) (node (lf 94905178124558541550665770) (lf 120953527566384) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 140754200477880) (lf 123151745187880)) (node (node (lf 33537050976269) (lf 14966227052) (lf 33537050976269) (lf 33537050976269)) (lf 14362984647) (lf 3326229) (lf 927836086473228332)) (node (node (lf 57728185999397) (lf 936830092259754004) (lf 57728185999397) (lf 57728185999397)) (lf 1810581) (lf 3195235) (lf 837765193034842158)) (node (node (lf 11216124835161333678120) (lf 114356457701412) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 6912794663) (lf 8264916049926136627228) (lf 864793391358541882))) (node (node (node (lf 3422724115) (lf 122606687289382) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311931) (lf 990889781536456754) (lf 68723839311931) (lf 68723839311931)) (lf 114852675792889672121417788) (lf 102262903357480)) (node (node (lf 270363) (lf 828739301008605196) (lf 270363) (lf 270363)) (lf 13826089098) (lf 3211569) (lf 9150422824656682041388)) (node (node (lf 26941055131685) (lf 91266444738596) (lf 26941055131685) (lf 26941055131685)) (lf 51133398212635) (lf 3277173) (lf 1116988373153153070)) (node (node (lf 33538661834773) (lf 801732000116785190) (lf 33538661834773) (lf 33538661834773)) (lf 7584211023) (lf 8855256896282189807644) (lf 1080981565829988424))) (node (node (node (lf 1220755) (lf 105015709204536) (lf 1220755) (lf 1220755)) (node (lf 103916399599773) (lf 101162855104568) (lf 103916399599773) (lf 103916399599773)) (lf 2023615) (lf 1080977167783411752)) (node (node (lf 1564815) (lf 909804097791148044) (lf 1564815) (lf 1564815)) (lf 100949364644900102929465358) (lf 3375425) (lf 94566322077740)) (node (node (lf 59927477723173) (lf 6979715108) (lf 59927477723173) (lf 59927477723173)) (lf 6510321693) (lf 3506557) (lf 1116992771199516724)) (node (node (lf 1499191) (lf 801734198066298922) (lf 1499191) (lf 1499191)) (lf 111225898279995991730552880) (lf 1080949680798302236) (lf 9150566962934502342742)))) (node (node (node (node (lf 10403029131) (lf 122605478903828) (lf 10403029131) (lf 10403029131)) (node (lf 66524279136297) (lf 103361341259824) (lf 66524279136297) (lf 66524279136297)) (lf 16577650871) (lf 963865983540641832)) (node (node (lf 6107389979) (lf 115461539430482) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288176160) (lf 945870276863344720) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 17248821441) (lf 7084333445201925619756)) (node (node (lf 12215238823) (lf 7305712375291212873748) (lf 12215238823) (lf 12215238823)) (lf 62128917192777) (lf 3211609) (lf 864786790262145070)) (node (node (lf 26941189365801) (lf 990895278289027108) (lf 26941189365801) (lf 26941189365801)) (lf 106390194929471084095537232) (lf 864776894657396764) (lf 117656066375732))) (node (node (node (lf 5301985295) (lf 122607492284452) (lf 5301985295) (lf 5301985295)) (node (lf 103916399648923) (lf 6936804531906789441586) (lf 103916399648923) (lf 103916399648923)) (lf 17181909176) (lf 864791188308672552)) (node (node (lf 85837127663780156267462668) (lf 828739301008506892) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 14362984647) (lf 3490079) (lf 1080958476085526572)) (node (node (lf 90068884478223274941366282) (lf 81371645804564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 48934106488855) (lf 3178861) (lf 837765196524503086)) (node (node (lf 92487031301390908245950482) (lf 7248478244) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 66527500509225) (lf 783712100559470620) (lf 927847081589669952))) (node (node (node (lf 12013707411) (lf 122606687518758) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860061) (lf 8117414170323392626744) (lf 68723570860061) (lf 68723570860061)) (lf 1007727) (lf 981890277923356712)) (node (node (lf 221207) (lf 76971719917580) (lf 221207) (lf 221207)) (lf 7315529803) (lf 3391797) (lf 7896071249239915102252)) (node (node (lf 33538124898341) (lf 828755793682972708) (lf 33538124898341) (lf 33538124898341)) (lf 8191345281055680184474) (lf 3375481) (lf 9150512897748741242926)) (node (node (lf 64324987412501) (lf 828753597881057318) (lf 64324987412501) (lf 64324987412501)) (lf 16175194287) (lf 963856087936204828) (lf 1117012562409111624))) (node (node (node (lf 5838921751) (lf 122608834904134) (lf 5838921751) (lf 5838921751)) (node (lf 105565801365660) (lf 936852082492309564) (lf 105565801365660) (lf 105565801365660)) (lf 2105473) (lf 1080981565829988392)) (node (node (lf 6509830173) (lf 990868890815528972) (lf 6509830173) (lf 6509830173)) (lf 114912858300559) (lf 3506497) (lf 927836089560449068)) (node (node (lf 12617883818) (lf 846774590507466788) (lf 12617883818) (lf 12617883818)) (lf 123709890977949) (lf 3441023) (lf 102262903357492)) (node (node (lf 101717107957927) (lf 828755797172748330) (lf 101717107957927) (lf 101717107957927)) (lf 16175186128) (lf 837764092583575592) (lf 1117010363654537302))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117015861212676192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617327796375) (lf 936842188229836842) (lf 100617327796375) (lf 100617327796375)) (lf 7852679219) (lf 981879282806915112)) (node (node (lf 14429642899) (lf 1004423676739420234) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 990895278289256508) (lf 516155) (lf 516155)) (lf 8658034801) (lf 1117012562409111592)) (node (node (lf 417827) (lf 846758097832935444) (lf 417827) (lf 417827)) (lf 8781650092016033906830) (lf 3457353) (lf 8855419034664868462636)) (node (node (lf 26941189349415) (lf 97863783039012) (lf 26941189349415) (lf 26941189349415)) (lf 794719) (lf 864785690951942188) (lf 105561438289972))) (node (node (node (lf 11476885643) (lf 1004411578487455764) (lf 11476885643) (lf 11476885643)) (node (lf 12953526455) (lf 114356189265968) (lf 12953526455) (lf 12953526455)) (lf 66527500640313) (lf 100059182432296)) (node (node (lf 12550627475) (lf 12818677848) (lf 12550627475) (lf 12550627475)) (node (lf 140750441922748) (lf 115455700959314) (lf 140750441922748) (lf 140750441922748)) (lf 3285391) (lf 8855220876281263800364)) (node (node (lf 31338833174565) (lf 828743701202665492) (lf 31338833174565) (lf 31338833174565)) (lf 12470512453668770955282) (lf 3408225) (lf 1116988373152989230)) (node (node (lf 62126769446959) (lf 108858631045156) (lf 62126769446959) (lf 62126769446959)) (lf 123709958095056) (lf 1116978477548240924) (lf 123153624596532))) (node (node (node (lf 13892706443) (lf 14966226980) (lf 13892706443) (lf 13892706443)) (node (lf 9224227824150620029082) (lf 8117414167024857743410) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16846119099) (lf 1116992771199516712)) (node (node (lf 103914386137229) (lf 76972793561100) (lf 103914386137229) (lf 103914386137229)) (lf 1477229061658452038) (lf 3309861) (lf 8264961094718503436332)) (node (node (lf 102816082649227) (lf 91262686642212) (lf 102816082649227) (lf 102816082649227)) (lf 53332287348809) (lf 3441009) (lf 9150449847353957941294)) (node (node (lf 12215279762) (lf 7785480228) (lf 12215279762) (lf 12215279762)) (lf 7181262891) (lf 783712105391308828) (lf 8855365002464456196160))) (node (node (node (lf 14161436819) (lf 12818513968) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311901) (lf 891813888537444408) (lf 68723839311901) (lf 68723839311901)) (lf 2105567) (lf 113254932742184)) (node (node (lf 1269911) (lf 828739303156154380) (lf 1269911) (lf 1269911)) (lf 7315628113) (lf 3473719) (lf 864785694777147436)) (node (node (lf 33538393350181) (lf 93465736462372) (lf 33538393350181) (lf 33538393350181)) (lf 6510321755) (lf 3187075) (lf 8855446057362144362542)) (node (node (lf 64325255864341) (lf 990883184466690086) (lf 64325255864341) (lf 64325255864341)) (lf 62129722695761) (lf 8265105201110486532124) (lf 131949717749832)))) (node (node (node (node (lf 2483200005) (lf 1004393985764278284) (lf 2483200005) (lf 2483200005)) (node (lf 9076653868811560468630) (lf 97864319909936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1675407238955417652) (lf 94566321848360)) (node (node (lf 1515669) (lf 122609103437898) (lf 1515669) (lf 1515669)) (node (lf 1564859) (lf 990895279094595644) (lf 1564859) (lf 1564859)) (lf 8657969217) (lf 123153624596520)) (node (node (lf 10773096719422698307588) (lf 81370840072212) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 7583965263) (lf 3408207) (lf 9150593961442522431532)) (node (node (lf 96218744414351) (lf 990893079265738788) (lf 96218744414351) (lf 96218744414351)) (lf 1843423) (lf 105557948653632) (lf 131948912115764))) (node (node (node (lf 1155085) (lf 105013293285396) (lf 1155085) (lf 1155085)) (node (lf 136352328261814) (lf 6980042800) (lf 136352328261814) (lf 136352328261814)) (lf 113643749955258445145505848) (lf 113254932578344)) (node (node (lf 14698373275) (lf 122610311299164) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 7248609368) (lf 1630279) (lf 1630279)) (lf 3195157) (lf 837764092583641132)) (node (node (lf 57728185999399) (lf 846758101054357524) (lf 57728185999399) (lf 57728185999399)) (lf 119861130453138) (lf 3514795) (lf 8264961095818015064110)) (node (node (lf 62126769446953) (lf 114355115524132) (lf 62126769446953) (lf 62126769446953)) (lf 7449944167) (lf 7084324429206577840156) (lf 9150449851752004452406))) (node (node (node (lf 1712269) (lf 1004411579695415334) (lf 1712269) (lf 1712269)) (node (lf 35738222026805) (lf 990889780731117618) (lf 35738222026805) (lf 35738222026805)) (lf 68727329235005) (lf 1008908577555300392)) (node (node (lf 990878240020267148) (lf 747674511205515276) (lf 990878240020267148) (lf 990878240020267148)) (lf 7181295691) (lf 3326251) (lf 7084387488397454164012)) (node (node (lf 102266125508746) (lf 909818389160312868) (lf 102266125508746) (lf 102266125508746)) (lf 1549291054346977352) (lf 3539313) (lf 981880382318772270)) (node (node (lf 31339638579237) (lf 936839987327270950) (lf 31339638579237) (lf 31339638579237)) (lf 8389500973) (lf 1008892084880834588) (lf 963883575726948424))) (node (node (node (lf 1243022085866012676) (lf 122607492825138) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 68723570745373) (lf 990893079266000952) (lf 68723570745373) (lf 68723570745373)) (lf 2056383) (lf 136347495497768)) (node (node (lf 1237135) (lf 846753703007846412) (lf 1237135) (lf 1237135)) (lf 61028197556295) (lf 3440955) (lf 1008900880974020652)) (node (node (lf 59927477755949) (lf 103358119936036) (lf 59927477755949) (lf 59927477755949)) (lf 6241869853) (lf 3416479) (lf 1080959576402952238)) (node (node (lf 64324987297813) (lf 990885382684278826) (lf 64324987297813) (lf 64324987297813)) (lf 111225898279995991999184976) (lf 9150593952646429409308) (lf 9150593980134220103758)))) (node (node (node (node (lf 2885787659) (lf 1004423672578670604) (lf 2885787659) (lf 2885787659)) (node (lf 66524279136309) (lf 936852081955274800) (lf 66524279136309) (lf 66524279136309)) (lf 7986667575) (lf 864786790262095912)) (node (node (lf 6107144219) (lf 122609505992784) (lf 6107144219) (lf 6107144219)) (node (lf 35738222010417) (lf 103361878491196) (lf 35738222010417) (lf 35738222010417)) (lf 17249018049) (lf 783720896652492844)) (node (node (lf 30239724216359) (lf 81370840170516) (lf 30239724216359) (lf 30239724216359)) (lf 6510223433) (lf 3277139) (lf 1116987273910353964)) (node (node (lf 855780147877691534) (lf 891816085010481188) (lf 855780147877691534) (lf 855780147877691534)) (lf 1843297) (lf 85765396955164) (lf 1117005965339246644))) (node (node (node (lf 11610988683) (lf 105014500835364) (lf 11610988683) (lf 11610988683)) (node (lf 94905178124558541550665754) (lf 120954064437296) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 140754200477880) (lf 131948911951912)) (node (node (lf 51129237020685) (lf 747674506507878412) (lf 51129237020685) (lf 51129237020685)) (lf 14362984647) (lf 3391773) (lf 963864884029063212)) (node (node (lf 57728186064937) (lf 936830094138802196) (lf 57728186064937) (lf 57728186064937)) (lf 14765670548) (lf 3342691) (lf 8264979110216524578862)) (node (node (lf 11216124835161333661736) (lf 114356994572324) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 66528037642313) (lf 8855211860285916020764) (lf 1080966172667084858))) (node (node (node (lf 5570207763) (lf 1004423674323501094) (lf 5570207763) (lf 5570207763)) (node (lf 33539064504349) (lf 990889782341763122) (lf 33539064504349) (lf 33539064504349)) (lf 114852675792886373586534460) (lf 105557948629032)) (node (node (lf 270359) (lf 846753699786522636) (lf 270359) (lf 270359)) (lf 14631395466) (lf 3244337) (lf 837764097012875308)) (node (node (lf 33538393350187) (lf 91266713174052) (lf 33538393350187) (lf 33538393350187)) (lf 104576584825608357357895706) (lf 3309941) (lf 95665833705518)) (node (node (lf 64325524299827) (lf 6936804525309719674918) (lf 64325524299827) (lf 64325524299827)) (lf 7584210991) (lf 7084387479601361141788) (lf 1117010363385823304))) (node (node (node (lf 1286293) (lf 122607895248952) (lf 1286293) (lf 1286293)) (node (lf 106115557073053) (lf 990893080876646456) (lf 106115557073053) (lf 106115557073053)) (lf 1958111) (lf 1117005965339246632)) (node (node (lf 1826959) (lf 936825694213242892) (lf 1826959) (lf 1826959)) (lf 100949364644900102929432590) (lf 3408193) (lf 8265069181109560524844)) (node (node (lf 59926403915789) (lf 7248150564) (lf 59926403915789) (lf 59926403915789)) (lf 68725987057693) (lf 3359103) (lf 100063880069172)) (node (node (lf 93696104730989123407855654) (lf 801734199408476202) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 111225898279994892218925104) (lf 783720896249823272) (lf 8855446079352376918102)))) (node (node (node (node (lf 11476770955) (lf 860278798225293332) (lf 11476770955) (lf 11476770955)) (node (lf 35737953542185) (lf 936859778536783920) (lf 35737953542185) (lf 35737953542185)) (lf 2039929) (lf 1008901980485435432)) (node (node (lf 10537361555) (lf 122609640210514) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268019740704) (lf 114356189331536) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1157561459784024256) (lf 783720897994670124)) (node (node (lf 1425575) (lf 7674647256766074994708) (lf 1425575) (lf 1425575)) (lf 15101206735) (lf 3391835) (lf 95662343880750)) (node (node (lf 35737416622125) (lf 103361072824356) (lf 35737416622125) (lf 35737416622125)) (lf 106389051217826615441096736) (lf 85766739132444) (lf 1008926169741606964))) (node (node (node (lf 1171595) (lf 122607894986788) (lf 1171595) (lf 1171595)) (node (lf 138001394393267) (lf 828760193877082162) (lf 138001394393267) (lf 138001394393267)) (lf 8389615731) (lf 100060390408232)) (node (node (lf 85837127663781805736230924) (lf 846753699786424332) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 48933703852103) (lf 3178789) (lf 1116987273641361452)) (node (node (lf 90068884532266470469812234) (lf 990873288862040084) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 103367511432038939215052822) (lf 3342701) (lf 864786790799114286)) (node (node (lf 92487031319405306755432466) (lf 7785349156) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 13282196226605860044872) (lf 6715398554930970476572) (lf 1008911876090298432))) (node (node (node (lf 12013723795) (lf 105014769352746) (lf 12013723795) (lf 12013723795)) (node (lf 35738221977645) (lf 846777891995222072) (lf 35738221977645) (lf 35738221977645)) (lf 115457138689183988937637950) (lf 1008911876090232872)) (node (node (lf 221199) (lf 990868890009862156) (lf 221199) (lf 221199)) (lf 5436432397) (lf 3522869) (lf 8043645201829859950636)) (node (node (lf 24741897609229) (lf 846770192460890148) (lf 24741897609229) (lf 24741897609229)) (lf 9224371956933029675162) (lf 3408249) (lf 927837189072076846)) (node (node (lf 33538930286629) (lf 828753598149492774) (lf 33538930286629) (lf 33538930286629)) (lf 16040714415) (lf 981870486714122268) (lf 1080987063388209224))) (node (node (node (lf 1237139) (lf 122608835002438) (lf 1237139) (lf 1237139)) (node (lf 864795044787617948) (lf 936852083566051388) (lf 864795044787617948) (lf 864795044787617948)) (lf 8658067577) (lf 1117010363385823272)) (node (node (lf 6510092321) (lf 76973062553612) (lf 6510092321) (lf 6510092321)) (lf 131405666967751) (lf 3522881) (lf 8265105209906579554348)) (node (node (lf 11611226252) (lf 891810587452260388) (lf 11611226252) (lf 11611226252)) (lf 14832853149) (lf 3506559) (lf 981890277923356724)) (node (node (lf 101717107957911) (lf 846770195682263082) (lf 101717107957911) (lf 101717107957911)) (lf 140753663541456) (lf 864785690750451752) (lf 1008926171620704346))))))
set_option maxRecDepth 524288 in
private def p15514 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x152c00945498a961522289c54b0a25141e2a585068a37158c28d45058ac614122a0c56f0ad9147e2b7851e8a1315bc28444ed8ade13b226ec56f09b912de2bc84b68a3315e428c450d8af21432275c57909d513862bc84e08a6f15042aa44d78ab6135a255c55b095514762b4851c8953159c25440078ace001a22fc58108bd14d62bd845e8a6715fc22f44bd8afa117a25bc57708bd10262a88408875b14d41d644a98a660eb2250c5370759039625e80e4802712a400940078942001a05cc0fd070e0e8c293856f096e025405c856d0886114c292857909d6077411bc287046d08e61438238867f0e2c19f42f3871a0bca17bc38d05ed0e861c383a0873b0e1c1ce439f870e0e7a539c0ff14e5148e1c98522853f124414f4019878e0062183c395060d0c061ca8300860b0e54182420d85220832107c291041d092e147824a848b0a3c122434587260d121a1c3930685082e148820a93e70a3c4f9434187260d02152c28d05490ea61c783a886c70e441b1435f87220d7a1aec39106b90d861c88360874f0e3c1d34a75845629d2193c393064d2b261488acc958f06740d587a9021e1c9a060c0c101f113962b184e4957b2af40de4ac187ba0fea55bc0a30199065623d819501f129d6148841b0102082a539c38709220e824bdc0ab12f5100e1498041080529be056803f01f10e961c383a484130a44040820894db14a42b0c5630ac1091e1478246899f13cc2674a698396002c0a380ab049106f608381bc917705bc0bc88ba94cb020410644d1956e1342124c28f049128fe05180d2942311fc205845293f700e4028419b8526066a151c28d05450aa624e82a8931b1ea43d0898d0f59148e04183428033041400c813e86a3015c00781ef157e0d42259c523096512d627984b493b31274153498d890211041e4836d08aa0fcc2b6856f0a89249e020805091cf0f5c1e583f290ef121414d4875872a0e4c15e452d893a0eaa26cc56709b11356033832e83f30a240fc429f850a0a7a266c1fd02410b4e01082d289830e4c53b84b18016027c07c44a78af21342252c527094715bc25b444b80420b5221ec28d0551062e1eb811703150c0e1ca8049060510e61c380ff053e0e8c1ffc4fd055b14bc296429f81fe0a7a118c067038d06ce053800a821f0f741ff4045808a29c2038c43d08c610e2022ca73131a043c563810f159229d4534802111ce003403884cd094612fc0228add03b628fa038c10f14d20084473800d005627ec1e28ac90202005453a813f04622b2c26284a709620bac5378331066a29b4493805703de2b04038410f94ea26340808adb14e6002c2258927001e12940d989d90766043c25f84c50946129c29982ad05560f0c1d641b394ea263400584a515a206ca156c2ad14d11296202840714da019c51f41b3931a112c493800f14ea2b6c0808111097e128c29984cd098a129c0058a7310ee06cc4fd83c502c20ab453482ab00320eb409e83b1030a299409182bb06560c9a156c2ad05ad06ce4c6844b124e003c53a8adb0202044426084a509aa21d453a898d15b629cc47381770896249c00781010222130425284d5097e128c26c800b00a628441f48acf030606cc0c28151046208ec0df8a3e959f05340c281b290eb29cc56a8a7310ea0534508818507d206ca43aca73159e29d2225c98d14ea2b6c005805d147e101c539844b10ea21dc56e8ad911cd2b76080800d02ee044a225c4c5094e1554207844b066a29ba56dc1ef03b6249c51f805d00152b66025805895a7090407c410f820629d44c68a730252043c088815302c205d40ed8ad313f52b5e226840e95ab05ac5084ad3829e296c11d8a3e95a304cc508451780b2002a156c5170aaa0ab4207844b14dd2b3e0f7800f0202054c0bd835114b6131422684a70aaa103a022ca71020221d443b835103a2044c493812903d601744ec81c9038e296c103811f047a002c02280f8959b1074044820a9597002453a898d001a044c0ed81c9147d2b260b0817713f6007c4734ac794e62b1c17288e6958f2634563892710ea21dc562c01d15892b1e5398a750202003c0f78ac711ce007c4fd816106a2131425384b105c229bc1988a6d00ae01ba563c2e514e52b1600d8359811603e21a8c1ef02250c9e20e808906850ab61a8835914da0ab42028057064d2b0e03884c50a8212c2560c00d020202dc537833114ea29b40f7805702262afe26284a7096201ba201c3dd03350eae1c783aa87fb0ff4232840280b700ac16a405980b6016407c4abd89b2159c2a9430387be0c0a0ccc29303312aee1ca8302957328f407c4ab78af2150a001c567099900060018001078a04f255ac08301f114e62528538832f0a4c0cb4a77810e002a520c085001528f603f800a854f0a3415349f384e60a9a14ec2850539265602e81c68f5f1ebc1108213043e191a3d7c9950f5e08543314995842e088c31e48d191a623440bb89f291a705ac0b4815511a5256e45d897702ca256a4c7c9bd12e605c446248cb939225e40b888ca931729dc0f5898e83a3040408741cd839a262c0e889a3039e29224bdc46908c2051412441cd92f607840e681df131107460e881e512f9262e4c5897b932a075c0f5897a932b26540e98a409317262c51e81db14c5286e55a83eb07ce286a55aca1d07da2a52559c0ff0535) (q (ReplayFast.packedGroup 6 0x99c3d640db85461e140c080db0ada18e20c0c7a905461e1424780db0f22060414e850d0a860fd431c429d85461e1407d85d101b21ea406d831f0f2e0f542c082f705ea1e6c15782cb059a020c3d08345014a0df4235836083031ea4151878501820f340c0872700820a8c3c287a901820a742e88039159614ca14ec7a905461e1424780db0f2218e41fa854f09fe0a720c0c7a905461e1424780db063e1e5c060803d15d6060456385d100722ba451f853295d71ea406083cc8303013c0c04ac785461e1414ec29d0f59060601e84f5094e060409f42a381b603044ec40db81b61ea415187850eeb06bc31c44d195d61afa151c7a90182036c15384650546062c393804103360fc611381208317069431c40db8f4a0fc407f878501b603643d4848d01820a8c15382270f5a11943ba86390792062c39383f3808204840cd418b87ae062c26883f2879b1afc1e68ac70f590fc63d483f10f492bbe07c8adb813e0284005445d814e03e21f8c48d0f5a0dcc1e482350a5615241f88adb0f210a662468375046a149c29585410a92030415387ad08ca0f241f9845d07aa0f5c22a87970e4e0974137804305312bb6041834495d706ac31c451f840e071a069c0c1147e034c3bd8093014a1e8457184450a1f147c2874ae987ae0df43d087ad15c60f24286854307e52b9e03b8090958f099450e45338ef61eb424780c10792110c12a8ac706ca0db42994ae586e61eb2571c2cd15c30f6417a4adf89360a9a09fc3d9027d2b6e1dd863895b313f415683a49597028c5654ad58f0a27643d245338a66034a0c0c13903012b4604a825301750a76133848505392b3e223824885331afc14c877a959b0ddc2418234828305042308465049203a414c4acb82820a642368248956b0e4c55a4ac7853a1154532c54109ed2896283852a93d701cc005498d8a360cfa2c0c31f0f2216043cb457d8652148a2b9c14f032d111622282cd06ad15a601e82f68a8b00dc005450b868e0ac420b807d067d0fde02082998282066210cc3c909020de404b8441059a1154285835681830a641fb87a504321e1407f87ad0906030431c824d06e608d447385270a6206a40d1854109fe1afc39383510af60f740208137026209f43bd819909f600e422181430642115416a89ad05ca231a27dc1a903461afc393804113f50a661fb87a5062e1e4210cc7ad0a8a086427d80c104ee0fdc3d285690d7e126c1b98299144915a613982770c72032c3bd86bf124e0144393803f033a04ec0a489ea89f70fdc3d287ad043213ec2e842198182126c10c45458a8a1eb22b3c48306e60f3c2aac5670469151618483f70f4a120c060824d06e615142e8827704e61afc3bd83cf088611542ba856b055a13ac11a80d5047204e409d8a648a8b0fdc3d284fb86e6120c07e82350a4e15a428486bf00620f3c17644cf864611f21fbc3f7018211f624c83aa87ef0c8c0604299958e18e210cc3090f220c2c3cb83db08010306267863901821ea43d2831b08ca11f412687ad093e0f241b98219046a035407e85d104ee09cc35f877b0356110c1fb84550e4e15ac020819909d6155210cc24d0a4e14ac2a0854908aa117422183f30ef606ac13886be818318e43d484cf08fa119c234849d09f61e140d787ad079209342a2879107760fc42a784ff0532084410c8775010203041d380c9012103060408091009a03022a2c4590f51142e279857489f71e140d787ad079209342e88379159a13dc27d85410a92115422e83f308b30c643c8443980ee033a1fbc44308720f5c09d8543094e13ac2be813e87e30fdc22c83f0899f18e43d4879107760c6412687ad09020f242b983f70a9a15142a782ad0a16150427f8acf0ba2133c3d28373046a115407f84430f0a09cc3bd44cf8f2218e43d4831907761eb42b983c909020fdc2a6850b0a8a15042a784ff159e174412684cf08aa1174565898c959f1ea43d683c909020c64126837908aa110c3bd8acd0f0a09c435f803105d92b3607d8acc8ae70f24240824d035606bc0d286bf0f0a1c9c020827704e217443bd8379012a110c22a856b0ae613ac2a4823907de04e41e98198959b123c14e4acb86fa28d2559c041033129be25280ba94cb1c9c2bbc0410aed239e248829d11770ffc11a4877804200ea2c0c3d505620bda2bfc2b1059115f606f823887eb0c24191831f0f521e5c1dd83d507e915ee0d781a30f521c9c2bcc041028215de1ee81988adf0f7c0cc456d835e0c8c3d445698a4e128c29284eb049a09c43bd8095088608e405d8139005e05fa2b3c4550ac7150429342a9851a0aa2267c3650751128626784a08a6702943d040e581ca14ca2adc4eb046d155609c82388aa3019c0e44195852606522a5c29114c910e624088e6831706940c54285850a10e2297c39114dd14860ba88ba874702040904351850a21da0c4c10106a1042e080810a827f0a2c0c44105820a04fa09ec105027908d61c383a283f70a240fd411b8206046a0fbc28903ed06fe1438234831b0a2c0c6411182020442086c1010219044e0808112820f041c0df4501850a2aca14dc28505350a66142829886af0e241ab42f5871a0bd227fc50109fd13c628084f089d3140427444df8a02137a072c52f01c912ee29784ba8a1714bc28545158a5e1452279c52f0a41132627984c88027) (ReplayFast.packedGroup 6 0xcec17881bd03ca21320dec0f3057a0cec178846708e61e8442640f390ea213c0798473037206f41058120837b21d4427812110820bbc02a81f503b2003c4328133037a21321aac68b062219d219dc87506750af61c9839505790cee266884e80df003c03742bd857a21aa178c393072a0af443942ef811e00aa169c01f029900ae41980f7101a0e441ca82d305b20bbc40e810105b203dc406802b009e20aa015c02b05e220d41aa82ab075a14e41f3833b077d00ae1e183c5105200ac41042ef85de20c2169c2d310510d561c98391080a101c41684d510450d4e1b3880081ef11dc23383fb071e0e54192802f01ee014219ec47708ce0e3c1ca88368677108441842f187260e541d882bd104d0bbe1618875104d03961c78393070a0e441ca87d10fc21f743eb82f105de0e6c1cc835506a60cf419d80e4909b0e4c1ca82bd10fd017602e81c890970e441ca82d2897b158425e4849871e0e441c1483787f60c923f5ca6d085d0b6616c88b30ffa222c19882e1115d0b663f5889e80570e441ca802b05b11fae3f588a5067221d443e47eb8fd6207e23b846707f51ff61c8839505a11fb6536839c8fd71fb41c78393072a1ff43f5830f103d1ff63f68393072a1ff41c78395103d1fb61c78393072a1fdc3f6830d103f0c9444b47fd862a0c743e747f581fe1244220836904c618e453284528fe3120c22b47e9845a10f23ecc49308751eb627682368f532afc56e47a581060d022e9c2f90571132e26b84ca837b101c08881bd09b212fa0bdc17b0ba5046602a8abe820f073c088812510c5040e0e78103051e0a4c08c8007002a0542002c005020d05760e78111022604940a9815d0ba6217a250c40515ad0f1e0bb81d080330f1c2508018839f1afc0e747a1886a108c039479b85220a343934797803e0542385c02b02a1072e0ee81ca881b01540ec870a8397101c210840c80cf0a3c14880670395174e14782930f09094e129877c895712ac26145cb819a02d42e4c5cb0b9209542e94791884201ca3c2c01f02911dd6007870b957e04420e7c28f0522073c0e2884a886f044c20685370989073e41b81cf052210dc14687730c4e0a4c38547278ef608ba385c7270e3110de21b808f103e1e4441b800f0f0a107c3ba806f0966155c385884b10b6101c2064791851e0a4402980550386212a21bc78508d211d421b47858eea0a441468073045e213410d821d0c551dee234847508651dd641b870b1096073e0e781d9109a023c40f472783462122385c28f0522071235fc2910526047231cc26306a117be1438443096d115622184548217003c085442988260d2c21445ed88ca0eaa2eec03d15c11746231847107f5062e1b48441090603f4566826d0315111e057844706bd16ce01f800a8b030e0424ac495075115ee04a8443046d15e620b807d03f515be0cd857308ca27ca2b6c56308ad145e00f85168aab29bc1d0454f8a9e05dc0b889748a9f23840b588c68a87150c46a816b1179150e0bb817112d914ce47481691325144e4e28a3902d223fa288c5110e160dac2dd451186d20ddc2d944fb89f614441a487dd06d21fa2288c5dd06ee1f6227dc34d068e1fd41b487fc89a3263c268817702d62372268ca3102d223ea1e5c3cb08ad0196220814080c3019403080f8893b0dcc1ba83670bd912161c083a688fb0a3c05180f887eb0fd4401445986360fd618687f0879b01d4005437d86520d0a06dc3df01b50b2e24e83a8854703f418d8acc853b110422a429986e60de42f7426f8a2614aa0c0c07d030108e602e81c2833302241a2418b8ac6114a0c0c38b050e105c0dd81f909d2117a0a0c4830aa9036e024819a81a7263428840c1815203e205cc3770171027e024856e80e7027c3d4807306121e4418b8180813f1164039c09f01b6034c039878509f618e2039c0db01822b7c03984d10f51036e04f80c1142e01cc35f80db053a1e1206dc0730d7e030404f8adf0f5a036c3d4413f807e0142039c0c101a600e404f89fb007e01ca09cc0ab0365034e2e8809f01821eb406986bf04de0f3c54040d38ba21eb40a080c1027e099c12e87850ef62b7c0698138827f17443d6809f03161ea409f818188fa1e9209fc5d10f5a06043c2848506f2050409f82350a4e128c11c802f15a2066211cc0c1030506663bd857b0c71062e0c087850eea05020c0c09f01822b7c3d483c91501050609f809f0182285c133878513b22b7c3d282990f5104fe06080fd01f62b5209cc72703161ea206dc3cb1451034e0a082a6813f036c09f80c115be1e1404f86bf035218e204fc0db018204e401c80d30e4e0f740208199028601ce005809f00e60332069c0db06461e940608adf0f0a124407f813915ca08d4292850d00720c843cb803d01a62b8c1bf87a08273036c19187a501822b7c3c280ff092217441ba82350a4a13ac0c0872707ba01042bc81990ef604e404a82530472110c3d6418181b6030409f8adf0f0a068c31c413f81b60c8c3d280c115be1e1407f80db01822b7c3c2813f0d7e060414ec2650f59060606d83230f4a2b94473413f81b60c8c3d280c115be1e1424881810ba22b9411a88e70a4a129c286813f0e4e15e43bd82550f5904fe06d83210f2e030401e8ae3027e1e8409c80a50f5a0954567877a8303036c19187a501822b7c3c2837511ce))) (q (ReplayFast.packedGroup 6 0x1421d8c9ab121207744bf41918aa2083a0b8c15d045206441d8822d05fe013c0b883cb09a20b0c1f8887d105706840d58873076e188a1d8c22903220bfc027817107961344161886a82e323040b889a8832305740c883f107c2010c0288479011a20aa0c8c15d0452188402083df10d620cc2508191057221941d882bf134d222e4da81711185188631081ad034206ac30b487f90e621f6336819d0ea521ce0d081ab0c3121ae43581ad0356195a435c66d03521f02431c6610d16140424880ff09fa0ab411a83730d251d1643189c48c431d14330819f0c411f1e3e383110f910d561aa866c90cb26f40ad896282b3259c0ac88c890c7056c4b2485d82b625a22b9c17102b622e20c8c9b5032e05c40c882d31185065e4da815b12c103a60748573032d215605780a50501137e26f845e8e8b06a40ce87448fd72a7c1f48aa0845308a442a860b08ca10ec38987eb0e26182c37883bd132110ee23284710875216e0c0870090b311fc205842c90ab08a40ae88590e26215430582270d92048437883bd07e2255408b86a687e301041f8883290b308b442a4857937604b44a948558c161b8c0d186a707be1be4305847110aa1c4c04686f105720ef41a289a705621c0242ac04104560484419482b90820bc2114c15d045220aa410c8210d96084c37248538bf206bc358482b9056119421e846508e2214c0d786b1044610ec36748539016010423b85ff0bf2084c361808104f611f4141485192b224040ee8948909f0c7c29648378bf2069434b42299062057441b822907d2013402788c707e220cc1f082fb05ca26b2419c47908ee1ea4046857301f108a641882ff138a26a44198601077204b4379895704520482101c203024120c642783eb1061213e4e283ed136920de238880b107a0f7c41b83eb07d226cc17f89a71052213604683448fa703fc3e94841803a030c01d483d8db206bc3004837938a0fb44da82ff135220ce16189bc90630fa44d94519867e1464281482d938a108c4e4482b93260fa44c84829904606bc36d86d905621b72411c603104618022bfc57f104f28941d245738482009c2b9482385621812361c6c3035e17ea410c21704421b0a407c47908ee071c0e2823d00be03e2406c0ef147a007c0cb480b9016069c0d785f6901717fc0d2869c900303fc1a687d28fd7089421e86e28fbb010c1f043ff94e60ffc28047d389222b6428046cf8dca06bc306454f88ca11c4219415d82ba153c36747d1869a1fac1d2454f8a9e267a217c415085d153e0b784650a9e11940b783c90f57183c0d782a70dcd1ea602081968f431a5c13186aa8d9f05744e242a58a5615241f7415d8d9e05743d0847108ca10d40ad816f07d20a943d481370cc21a4410d84230c8a280404084a104191ea60ad816f07d227e425089d7025a1f4a3d0c3e908ca0a943718471086a1c5438987a107d21af4205822114c51b3e3d4815d0fba055c23282a50fa21eac09b86cf094227f23e8c465054a06b40d587d08fbb11c42328435054a2a6453087cf884604dc3e6c691035a198a3d4c46502ba0a9423889a113260a5c21d89bd084e1b92367c12d026e277a12ac5ff0c1e09542fe415d8d9e0fa43eb812d02ba05bc0ad894d0942257a0aec7a908ca1c54289844d12b213340ae47a988ca11c44d184331336108438946cf8d9e1f3c1f687a90f991b3e4d0812d12ae12844b381570d9d1f3e4da87cf009e05b23d4c7a913411f3e3e789a08faf182c3e9c3cf0d251ea623287a908ca06b415387d18cca09ac31547cf88ca183c2fc8263054e17fa3e6c9a10c1604b436789568f571a4c13286608f531ea41358265054e1e0a3d4c7ab04be0a9c3e647a188ca153e289854f0e2905b63d0816f02da23223d0c8bf02e2268217fc2ff05711b3e232811f099a06440ae898712ce144c1538233035e1b3a2f3c60f0b26099c2ff454f8d7a098c13686e313e616da289c7150da6095415386e28943064408f415d88da09141238191004e0532083c15d020d0aae00687a880330aac00c444583da1282032c36900c91036007840c8797153c289436b89020f2a05cc2590171025e1b58096878f00341e341cb83ba072a0b2c03d15c5027604e8444802f059400b45e5893610f22bdc25d0af5177e07e8acc8a03124428040b7816e216229cca05030e278a1dfc0e900a10ec616282c1134904f614180a30495005e00b83c50279066620e819887230dfc1c843ad882a07e21cdc23504de0bda1c8c32907210e6624683c90ada0a8a1c8c0a506bd0e161c281d903de29321c2c93703b6247a1adc35b03b60764499435b923a07bc525433b867629640f789228677076c0ec894485e30e5402180f885df039c17741f3837607ca177c0cf006a28f2142c49105090af6014835b05ad044600f814e818314bc0058391018102ee24b87e8812f025c07e80ba81e707bc0ee883c81db003c5618110816f215407982c3016e0e4c1c8839501ee00ac40783331096214c42883390f9e0b343e940e586e2179a05bc0f3058601ac1c780ed07220af442b80e510a2212c40780cf016e17842ef83690bc90af607982c308ce0e4c2398433057a1f5c198833910a50396079880b10ae2174161846708e6108421980e4839701542038abd03950af642e842110a906f6187867281e721d442080f3057a) (q (ReplayFast.packedGroup 6 0x14fc00184c900020742008c15d005e016c06380af02d205ac46984a1119e04942a882ff11e600441da8465054e0934184829501b206141f0814b063e09cc11d868b0d26169431b88e501fa076421a40d9836a046a063c0af08ca0a9c21e80c707960fc441540c788ca1fa205ec4e103f502be05781250266154406c83df05f6047c4f488cd05ca2782057c5510c16013423282a7087a180411483e1063e1824116860d076e0d34113808f0bf2203c49d81d914a1016e017815d08da02bc0b588d302d2132c31084a103260f7c07488cf00b6049447a80c70cea0b3434283610c420f7c435837b0179031e0b4816b11a618841ef805b11ea049423681ad0cb20c3c16688f90cba0d841bd8324815f00bc0ae80af0dc6182c0d181310266049435383df00821be423286f106160504386805105fe031c38082b102e213d41d483810b6e1c5407d826706a105c623c83d309c214342bc82f30d920b3404080c10e0d02be40583df015e06bc36d8041005e119402882b9064a031c41483a906f60b4436f86e7059a0f2454d40af805e05c4304880b0082014441e82ff07be180c18785ff091e11941e980c70c0a208c0ff823505920d2c1d486cf06f616043038593015e08643074235861e140c282850d0a8e0bcc1f782e511e107fe2328471076e10cc3674171872e202c1ef8041064a01420a0c49101fe1be437883110572031c38083470afd031e2388aec815f17fc0578592817f1884405860a817b19d423c835511f20bfc47982b1156a19f2057c26110a500be0ae80af02d6055401780bd024a08a4169811f139502f60178141005e0574057815502d602f4345822905a6013c50383170cd902f6017815d015e05540b581a104520b4c30f831b009e281a017c255015e18840ae80bf018e00bc0d481090f0500be0ae80af0c4202fc06383df02ce00bc33086750d16169407f849106ea0c3411a88630a4e128c05e81e30c6d031e1ef816b005e06b40d580c70cbe167424680fd06ea05c2063c1ad0ae502fe0578621008205740aa816b02ce11e423b8035096202fc06180cb018e0bbc07c40bf808211b423b89ff022211f4051824700be29a2057c0bf015e050642780d984520f82057c14102ba02bc05f8465087a1c34153813108f211b423b87150906036413f83e105a6010c1408841049603e40ff880e84ff08a405f40d988ca0a9c23c83d313e600d406186d30d7a036422183e105e2290453b885b0d91050605781a5017e057409983d3028208a42d586ab0d4a12041e482a306360a92114c465054e0fc421e41b1801628f422e419590aa0d820a0c465054e09344f980350186032c06380d9106e1a6c35581410d490366232843d008206542b740bf84aa08a40ae80af017e1c3437181a30d4e0f7c37c812502621c5406c824d0a0213f415681b1008200d406584b102420dcc4ed42298452095602785ec845305740578125026202fc371870d0e2a068c07f84910d4e0f7c37c80d9049a0a6c27e82ad0f5606c62db830d0bbd03660d186a707be1be424880ff0e2a03642db826706ee0a6c27e82ad061a08d206cc1a30d4e0f7c37c8041092203fc38a847708ca00d425886c9061a0dcc11a85290a62139427f85790a021c042898a7708f902fe0928133026206bc37086e7017e16bc1e9880b07be1b6c18a848d0bbe14ac2a487a8817f202c1ef86db062a123402083d308e200d425886c307920dcc1f785470a9a139415685150af208d436e80d914ee1d12057c60b08ca02fc21e81b110160f7c301846d0c1e08a42c985e704aa09fc22582190c0e02bc1bd836084ab182c1bc880b07be180c1e4821915220dec30342298c1e119421e880b07be01042ff847908ee00d425883c904aa0a5c0618228852f119421e880b008200d425886c314c2084c4294255901601042ff829704aa11f453b82b51052299a114c0f9024220320d8c6090c1e202c1ef8603062a17fc07f848f005e0f241b98171846a149c28482ec817f182c017815d09ee08a42c983990c12183c2fc8465052a182c05f81d10986135c0d88185109e0f8205fc379054e0934108800f045a18340b880bd817a035405f41718816120425c84bb0ac215d4508845708b605c21ccc4f702ba182c11485930bf21194153824d0c16183c1bb822d0c1a102c1cc422988ca0a9c12689f30196031c2fe860f0bf208a40a0c3c90902110c18d8373028211544a080d50ad607642ad44f78c16202c27b82830f57010423c84770186065440680f889ef1f3430585ff091e202c108802f02ba11943ee859301f6098414d84fd09ee12ec2a087ab07920de422b81ef017d1f76020847908ee00d43e7ca3d15dd1f36429860a8f530f241f744b188f211dc52084b08e8b0bdc2b1c2af0689132e0b3816b02d223ba0cac46d08ee11942388203032912960dd89f686d70ddc2ef856306d510d61bb85df094a02fa114c2cb0c1105c61f4842a8173120c05c415d82e208a4232815d087a119423883cb0f9a10d43e788ca82bb05c4232843d02ba08a40b8847908ee1884025883309961f743d4412b826e04ac4aa44cb89421d142328471086a132c416842310b920ce23c84771326056c4ae84a10fbb007c0748ab88f9b150c4c945738cb20c5432f44cb8f9a06a40d587ca82b315cc0ac41b5899606d22a8c9270fba) (ReplayFast.packedGroup 6 0x4ee267875081a7025c00880d3099e18d2069c0110032025c232843d044e0a9c1ed83d301a606b44f981b5049a0844205813b02ca10541e784cf08fe19cc327830b0886065422841ad8022025c0d681b5899e1a3a0d6c0190022025c0698465087a089c153824d04220f6c1e9813b02ca10540d684cf0b4506b620581ad0616133c33941ad88fe133c1e7837908ae19cc0cac5710aea158428a842d08560b0c2b44165899e190a09dc4cf0cd5034e1ee84cf0c3d025e00c8465054e093421e8227017600441ed83dd08e2025c03980d3033a1cc43b8875d0eaa120c18883cf02760dcc2e289f30e76110c0dd84550ace15ac06a855a82770c4424183770bbe14a4293851b0a82142c3b08083053a0df43b240d380220f7405d8019012e119421e8073044e0f6c33b86230d2a191c337803d01a6169c4f9814b038a194c1e7825e81a7120c18883d308e20ddc07e839b055e0ac4576867e812f0e1c00c8465087a089c108801107b60f741e98489012e0674069871f0e421c64394834d077a0c4420a842f0fa2157407e85ef0b7a27cc38d40d38032025c0ce8489072e119421e8227042200441ed83dd027627cc0b2875701a61ccc39e834d077a105421781bb0fa2157406b84e107590596232813b13e6025c00c819d091210f4113821100220f741e9840b02ca0d341de81ad0861059624483870e561cd412182288277006404b819d09120e5c232843d044e084400883db07ba04ec3ab80d30e6605942e3413b8032025c0ce848908ca10f4113821100220f6c1ee840b027610540ca834d085a06b62af8541045106561cb85c106c2048a09dc72b0e5a16fc1888122812f12241c38465087a089c108801107b60f4c0ca80970c5a18bc31d8627069a00f418884150276165c4f986290bde14940c0c373073904ee188848907a611c41bb80fd07360abc1588aed0c61025e00c801108ca10f41088227032a0a9c12683db07ba0f4c04b89f3029607140c0836b0c9219541a6813b037627d20c0c489070e102c0c08415045215c42b585610bde10b41a6864c8303102c244863f067606d204bc01108ca10f41088227032a12241cb8019054e09341ed83d308e2060420a81ad06d60e1433c85a9069a00f407e8375012e0e6c34482b10afa1a020d6c48908160f3c11485710ac210b41a68667035a167a0dac37307fd0656244838707b60f7423283d30c36186430886130c4a0d341888415081610b42b2855d055a17bc2ef8194830319242cc81810c8106b61868218832b16544f9861483030c34091c3cf04310066091801101760064267870e803306541e9801107ba0f6c232843d0422089c0918181099e0a2c38886ef0dee162436381b5053611fc1de838d007a105408b842b0aca157428a84a70bde12dc2ee8569031a10fc1598018832b0044091818b899e18220c0c5f70d4a1a8434c86970d561a7c1c68289082a11fc20583bd059610ac1bd81ad0d4505961de829682470e5c23282a7049a10f41138211017600441ed83dd07a611c414d841702461bcc38b80730d961bec24181650b7227cc36a844303021c0c04182b90689059601e837309060f4c23885df01fa14941cd850d05620594381857d0e11048e00883db072e0a6c232843d044e084424481230d661b042fc86ad069a0ef41b987ed085d048e00883dd0176119421e8211054e09341ed83970536105c113812308e2062c4f98077038a06541b5860f0d9a1b5c1de8117037627520cac489072e0a6c1c3824d07a6102c0ca83ff0d8a0f7c368419588f211b41b282a5032a0bbc29782d48317062c1b5860f077a0fc20c5c48908160dcc0c583ff0b61062e20584890bbe062c1cf834d06921bb42be86ea882f1aa434b86ab0d3e0dcc244840b07ff0d341da43f189120dac36682970b750f7e20a84430bde15ac50843b5873a0e7e29485270ac21504216845b1421025e07e839f0a4e00c425180968763008c0a6439987320ec40cf819d0cc90ec63a481a90c490e66355860f03461b9a1c2c36b070a067434783110cf10e1638883110df9027604e850f02c90dae37a819d0ce10d863a8830d0e950cfe0b5833e85db0bb4432435b8d420c4435240d38ebe1d5c188876a80fb01f40694243848615aa19fca0702aa26d219dc641061618fa132c2650fa50bee19d819d05f50cee3a181a90c3d0bee0cf865e81a70ac420b80d285ef0bdc0d4819d0e8d0bde311819f0cc50bce17981a9033a1cfa179c619033e195a176c15502d6282215ac6a503461b82152c36d06e61c12151c3730c110a6e14d831706161bda14dc6ef061a1ba213fc6d903461a7a134c26904fd0a5e07e84150fa109fe4d9812513c509a6099812d12a10566469815884bf04ec25242558476052a121c4150bdd08d639781bb0e6d08a6244826b079e102c1b98456841f022410742198912102c10c41fb84d207ea10cc3770bbe09b42b641fb88160daa08dc33b023607ec4e341ff870a26dc48581dd130107ee0ee81ef130906d635d840b0e2106b622084bc81a7034c17b419386ee099c1ff418584be1f4a0aec37502b905c6248815d917614020a0c413067d046e19d890e81f70d6c1d840bf817e188440586e303461a9a074c3130f89036612180f8818f0c7c1d540af80c603e202dc53907d627a40c38a0a805f022410640018a7a)))) (q (q (ReplayFast.packedGroup 6 0x7d420f84e503ee0eb409483b300f2038c03d828707a60f941598397059608bc04842b386ee0d3403682b307810e5e345865f05f7126c1fd40d5842e06ec06a42d589c213ac17d4049823e012415c411981fa1552056c0ad072d009601282d48217042c0078118872f02a40054361889e07ac1b042d780860c12014c02905ad0e4602189fa8043008400543558832148a0b8c0ff02e10b0e19082b8803300641aa40fb82360b0c07d438b946a288417288de853f123c07f831d053d064620e8190868b08ac2a542b58932100209ac1cf108604a4451412f88320d12093c2b5024e04d4097894686af28ac48b8a3b031225d2177c3b70c6d04c6092813113b90ad6509838b12d9035606b80d5056907e627c84f509ca13ac17781f883230224193811f03210bd6230846b08650b3616683d509020f241b6844107de1534279851506ae037c17a435386b60d4a1c6c623034e198a19dc05f0a3d057e0ac815e84d7121c135402f883a00ba093c9d3024e25d20dac1b506750e2e09489cc86fb013c1fe415f92b60df4468815f11c50e1e027818284d309a41c3435592e628bc09489d0839728cc51b8a2d141a072c48a433f867e0d543a981a30f810d560d281af0e7d06f61aa831b03790e1e4b88a270252273a1adc35b034606bc3b3435386a6197a1c2caed03690df64ad816111a10dee18787ee86d703fc07e859c86cf101c207436393da05845184361880a103a1adc7c9034a1d0a1a9c68b034e187a19fc6190cae069c336433b8cde19ac1a48668836b06d41a5834d0cf50c36445816b11f205a4445430b92ea27c40b08a3881d303a43df830b0f8103a63e3831d01d10a7e56c829e86170c543de426f815209ba15ac2b507590a1e1438415042e06ec22f84e909e20bee1d682ef81ba08da167c44308fe10540dd853509da15ea15ac7ad09c5095e12b82590bb50ace25a853a856307a449b42ad8792086204bc491012d0a8e1c582a2854b24fc4e081d914a90a8e209840b0bde1574214402d828a00b214ec043063e014214cc82705910a5e14b8299100d0a5e14c8352851329340e989b684ff266452181db150509be196836284d7122424587c884cb0cac1a142618fd60fb41f58aae84bf0dd41b385ea8487093c13082630bb108d623c84770453007400d80f8844311e423b814b07622b4a10fc063047a070a0dcc34d05f506de1de8660836b1a341a3867e835b0ae442641a9804e03e20cfc1970ff60d1c3f24197869a0d243ea4185869a0612084c109134d056e0ad895e832b150c299407d86220ac41d2826f0ad100f601e831100f906360778050830b11fc07e826d06ee102c1cf83a0830308842fc411583ba260a069c0d30e1e0d1c38140d3869a0d2c37f401990ae04cc09289e48023034c00c8011022a0044069801907ba133c15a860882770cfc0cb411587ba133c17d40d38022034c18483fc81a7045400c801107ba034c2a782f681a700441ee818101a6068c34b86ab01fe12441b988bb043e18e2069c01101a60f6c0c080ff09220e5c1e984710c0600f409d839b0546183a0c0c1150032153c37241658906060208ac01107b60f7408a8165031a067c0c2418d872e0a6a0b2c115003200441ed83dd02ca06340ca41658db60c4436c4115822a006400883dd02ca06b40d4819d0e3906b600883dd02ca06540cf81150c21065600c81150c55059608a8489003200441ed83dd07a611c435880ff0d661a5c35a834d074a14942868569055e0ac457686b682770abc5768822822b006400883db07ba045409d8165035206360ce82f306221d020b2c39704fe0d6c18881a30db504ee00883dd00320454111813b03520674179834d02ca1d2209dc01107ba006408a822304fe04ec0d187a1100104ee08a801107ba0f6c00c827f077a088c34e86db0dce0d34244846d07a6102c2188565055a14542ef839d0ad216bc1b482b10dbe0e4436e4115803200441ed83dd027606340cf811505e60c4432c4115831a004400c83dd022a0d34179416584d60dcc0ae4115827606340cf8489083e006400883db07ba0f4c23883990cb2102c135803d06e605940ae81150422152c3d7418d80220f6c1cb829b00220f6c09d83d308e206341108195100214043e986e909fa0d2428a86eb0ad2020c2b1419584c6183a0c6c01107b60a2c244838700320f8c1e986db036e16142c386d90dce134c1a68373073a149428685dd0ad20b3c15984a9087e104425b4165873a149429384a70a8206340ad87f082bb102c24483b48277006400883db07ba04ec0b2815d030b0e5c18b836082cb0f74110861682bb11c41ee815d069a061430b415d8e7e1d5c110826508160d243fa874d0afa1d3a09dc01101a70f742fb409781fe09840ae4019803200441ee80bb012e034c09d819d099e1a3209dc4cf0ed1034e04b801900220f74069819d0276133c391413b80220f7404b801901a6067409d84cf0ed504ee00883dd07b6119421e8227012e034c00c819d02120a9c126821107a604ec4f984cf081611fc11a87370eb21cbc0f8828708860e3420a84de827700441ee83db08ca025c0698019033a0424153828102760ef4267840b08fe1194153824d087a089c108847908da0f4c3ac872f071a0a2420a842b0aba157c25b84dd088207c43b181b910aa092c0a6808d0a5d) (q (ReplayFast.packedGroup 6 0xb40328105005a016c15c801b063e00c408f8187051a013c184804310ea0abc244802f069a028405180950b4a0dd41ce85290a3604e455a80f900f219f204ac28d0129028e1468875055e045c0d080950b29028614682af0c16045c2c9809584e6028c0d9405b839e19b2018c68b0c3e0684304402f823e04140168187051a0ae400d804f0612010c1a68489005e194430580310b4a2b6c55a82ba806302541ba825b00620462017c489069a21d415783b7022e0b24283852b073a0d94017859303421652017c28d15b60d64067402d8572006c17c831f009e0c240218105018e02fc15780c3005a00bc19f8661037603541a9826b069a07c4164805b06d6141c08680a10a562ad41ce888905c62062017c11f10ea0abc0db81bf020e03ac2d185a70b2a165c2cd85a9091a035c1db83d70546089c01785a081d70744075868c83a3121c1db81170c3e1a3c327863507ae001c15186430cf6089c017411781fa07c2083c11703a2041c231854a805b02ac01641f1891a0edc1a68298837f19b4337866b0ce218b4156859e836f0a3413b80a103670d6404940c38572006c18f83090086041405f811f055e0aec061828d156a02b456d800b014e018c06681070366035c338862d0b3e02e432641b38d1a187c321868f0b461a0c327863505160f5c1c482ce81af035c2d380eb8ca601cc05c869481af12341db834d053203f42cb859b0b52001c2cc40c38572006c18f804f0612041406380bf055e0cfc0dd80d506a609ac1a6829905920dac2838adb13d6033c29583650739016e20980d505320b2406b851880370aec15c804300a2041406380bf023e020c075846308e211d420e8abb00362ad40db805b030e0a9c061887680cb188c34881a10c19016e021839103660eac38581d1037e1a3433186230b4e030418e82a700b603f4343824d0d2a0fa403241d18cc2045c21e41bf876e098402d834d0c3d06de19f866d0cde18fc43982a70c0209c4316864d000e19c2075c0830572010c0288105018e02fc08f8875036e06fc14680ea839f21cc30041bf80a2061c19f86170376151406a8539112a1e5c0538ab4836f06dc19f83190cc106de021828d010603ac028419b862a199a095c7cb034a1d1a063c12b018e066c0a0c3230569031e08f8295030e04ac15c8021853a151418f8043018e11a401082ba825704ac0a0819b07f5050614a8353055e02fc14a833f062e06dc0dd80ff09220d341d285290a0a0b1a03cc079028106ee1c68690836f124407f81af03461db4098c34d077a0a62095c295020a02fc24f410585860ff2075c2290016018429140bf80e20414098804d017e02340758469086503ae43a80eb01f1041620c82ba817f06dc098804f017605fc05f40eb90ea009c15d800b00c20d52071c0e3025603aa07bc0f705ca041207bc1bb024a03da0ddc8cd026622da0dbc13105fe06a624983fa834f0c443d14131834e02ec09841a7892610040cdc3db057104c6098805100860ae2098c0bf006e151451e81310575061e0bd80be8037002400d417b802203820a4c93d121a076c490413588c610f206cc20701b1045e11381068043021c1c98061022e0eaa00dc00b0042006a098c41904c9045e2318342822709b43da410d8cfa18740d3865a820f18dc34986510d22001c3224105820a04b40998956820b271409289e8820709bc1c14101820204cc09289e0820326b4096894e81ef04b446340258086009200dc01b157503ae071894b025a2642071c13302610016119800502090386020819a81bf0c3c16640dd843a1dca06ac3b7036d034612680d102ce05b2068c52112ee05cc47140cd883a083a065ca0f03b2246205ec1ef055502be0ed81eb03de246a033c06703b207a452440679262074c492401788360d12000c29308d211e40e7806710f6229c05e8843002e204c0bd886102c202bc45083a9114604d443383fb030e0fa4000876706e60f42057c0171026019c43d80cb015d005e43388a71086073c1478293024a0f1c25f8003002e218438582e51105005e0c38016817b0a3c14983c5078621843858882815f0a34147806704fa21ea054c5c90486095c2eb4067815220bc126828f05220a4c45581ed1086003c05e8107097e131429b88a7089a11143be858d0eee1ca444e806710da015411980ae817b02a4417824d051e03ac14685cb102502a642180a906662272057c10310c102a6455828f052208e443681d3039e0a4c14680a9066a2282054c44f06c21e1c3bb87290ab21df408b84c904a2043204dc1af053d02660ee8978800f096400340338292008c0d4400d801a044c2558032810b0a4404280af0836082a049cadb019901ee1a68489077a087408b842f0fa2157406b80bc80db207c036884b110e0e3c1ca88b105ba0c94449406d81ee205a009c0a900d1001e10b81bb082a110c23f840b03f20b5406a84db0aba15ac1a881f303e22164215845308a201ac007810106ca01ec277857b046e06fc06f80dd01c2024c04c809b078a05841d6828709ce13a41d780e3077a04a403684ad095e14741b9834f01a212a400384090672004a068c1d10b0616442c5827701a10746165858e81c7003c0e884c7096601b203dc40b088611fc0dd821705aa15ac228845306ca10542ae842b09b607cc42c81f1001e01ac0fc80d506a2) (ReplayFast.packedGroup 6 0x109454440ed8846109c54640e788d211e41fd40cb94c6297c2108a5a816728f405a4053814e02d2018c053009e032c018815302f500c61fe80e70166032c0c7805301da007c018829302a605540b7899f058203cc4cb41558526271416089a901e70aec15c84c110ee0c0a073c031106221ac4ec82a70fbe118c24b801b0fca2bb40cb80e681db00c44cc816f1369039e01889bd02de266a059c03102ae039a029c16d0063032c0a9817b02d6059c0aa89ff019605a44778153031e2a54099801f0526002c02980f3125e00ec059803101d904f609e8a8282af055c0d940cb82a606dc169816d02a606dc169816902d6032c47741b78196039c065815502d627fa065c15702ce032c0d9c16f12cd032e0a982d301a1026606580988363208435686b1043601ca0d3c0ad06bd069657680d281d303a404241a382fe09040c140cb83de032a0cdc19d0e420c443914193832a150c50a406d80da01ca0c0c62d0c5e0c4431a40e981d20d4c0d181af067e0c443ad413d83de24a202bcaa3126a2a7447b8aa100ae26ba05ec13d017a0c4c0d340bd827a1e5418e879280db0604036405780ae02f20bac17502e705cc47d40c38d8216b435886bb018617e20c0c34d06961e620b8c0b702cb0a3c13e415d829207bc0ec8a52827b1e3c3c483150f1901a602883bf00d216ca069c0d30de61bac1a486ee81ab0a4404080b4818304f412240b1808202d2033c06701aa241a042c085016219ac16b819a81630c7418982d70ce50216336868b06220b5c33a402b809a02041158a75016a0304042802b15b6009c058414f851a17940208403029e080c05a414f8aee2b7c1208027029d056e0408095051a010455980b5004e018c00540d98f5e189c039821b0c5500ae01580d8806700ac019408580560212094c02b0451049e015835881f300ac23e40f38056145a030c02b00c103260158ac480b300ac02c40b7805611ea05ac0f90057119c239843300560b6405a833d016e1e4444d40b7816a119c239843308ee0cf41fc82d9071e0e5405b83e7116a108422c837a816f02d42338473086611dc19e83f905b20e3c1ca83f5084222d416e87fd111d02d619e88a911220b74442884b05d22052006c0b502e60032036c78d06921e2a015c06d011e00ac2338473086602dc06488ad03de2112064c38f072606d205bc0f300da04a426680b680db056c43c806d10e207ac41f406d82b621e4093806d107e07bc41280c9024e2124036415b82b6049c19a806c82b7056c42381e71039056e0f181e5106904fe3bf878106d21e1a08cc11906ee0da42e641358d721aec1b486c08257076c1b3412985b204b4094883a81e703cc43781d9108d049e3fe8127009e04aa098c1190f4d04ae09582e705c22202095c88d05b62262093c12710360b8c446412785d60b84408400586e605c2001c407089a0f1420785530006136400241198b9e0dc43cf40b9887201dc05c41179232244c0ed8902821b2b6c06740d5934607744be4099813225aa007c00f080e035202dc29500b500861268020807b0d1c01e407d868e01f2083c24f04ad03f6041812e81d72a944d881611405039e0ad89a081b7002c2a2813e81af1f8c2f083710fb503560ed8436819b09743c3403d87b200f2063c4930fd101f61ec807c818708940c940bf835e0a1205cc0e7012102be176836312e501960bb899a80b7019402d40a381c6049a033c0af00cd02861028120812b089c0408135041502264e181d914ad01ee0f5898280f30604306406584ce02a202dc0a90486094a024c49b044e10f2018c92f134207bc54c4021804207ac0334021804224440eb8904804307540f68988803700c415d81210112008400d82b9013e012443a8343052603e40308027001500c600d80db057100be13a8ab6805b0c841fe4021883a0aea00dc11f10ea031c08282b9003600c402d802f00ca00b40108742805b010c427876b0e4600b439b800700f21cba032c187109e1a940d58766805f016c018801b023e00bc03d81ab00ca1a7a03dc11f020a016c018801b00ca1d4a017c05b0062006c15c8043020a21d403d802f0e4a1d4c3b78223069a00b418b837302ba096439c402f80f60ae4146805b008621d404a871f0eae00b418d8735017200bc2e040958062006c08f806480f700c400d8105023e019419f405b8062006c15c8105023e016c0c3833f004201941ad405b803606740d280310572010c082811f10ea213c02d870d005a20143d187b9000e1ecc03cc081044e04d4106405b803606740d28031020a047c02d86f100cb0d3400c405b8036069401882b90086041443a802d00b6122443a82af006e06dc028830900ca0ef41a68131059203f428385f50a560592032c7e70f6e1e3c05c85e280b70a3400d81a500620ae40218105023e21d43e7800b147a03e4031805b0fce1edc3c780070f62089c104405b8572010c018801b034a041408f805b009e0c5c134405b8912047c157805106120aec09880cd01fa175420a807a8063006c15c8043020a031c05f887502560a3442780310fca1db4401819d0e2600b440480730f760c5c05c802f0be500c615c80bf018e041400d812b109e0a3402188750356069435487550ee201cc18c802d0e761da405c85c5005f00e40db87ce805b0a3413882a712f606c200dc105017e))) (q (q (ReplayFast.packedGroup 6 0xb944764137870e021406940138a5e004c00540e580660a5c27d834b0ff203943f9402b836a04dc1dc802a81a303440738aa8826f1f7c3fb834b100500ae1dd87e08007286451b8a35141a000c4f7400980120cac015409d8d6a1a5c35c809d0d5d04ce008806a80b7016c24e85f106da17a200bc0170799048e5468a8513360624495411f823e048c0f081df1385016e1ba805a8007058c001402f807200ba074c30901d1014e1478052825b1c4438283710b69049e36085ad06ee1aea031c1c700c60712091c99d03ca2a4a065c05d0195047e4c58a5c8197073401680cb00e5046e01d81c280b70de402d40f581ea11e455d411382321e72033c02d00ce044c0394117950e2ab40f589b8811302244a1411394fa29fc2108a82821f0b1408d4109822a033c0da410785221c9a054c2f1056d027e150849e80f3027c15c405b86de1ffa003c6710c9a18fc0038148805b01e4054805b005901e602d80790151033631a83770b2d019e033805d0199040615e8106819b033413f40fd86aa0c9c11740cd819a0a2203dc0fd0202075c03d410194a6074c4df40fd951a29140ed899a80cf019c07e89b703da242a023c0b50572011c00540ff820203fc039821d0d59041e17e80b4820b00ec0e341018c1a17ec10b85f881ff088c10a86ca80c7018c12440d780760722068ca4f127207644dc406581a2019406b40fd83d60ac2033c13d133101960bc80648043008403340fb857a0c0202fc005030d00ee02f803a81ef153c07040f381ee0402067c11b026604b442840a5814a033a062c23d018a09f2067c37f019d039e03980e70c5a0ee43c740e7877a0bba066c1d703d62602063c059039101ae03581168187031c06680c311c5033617482dd11b1031e46d8a1f05ca28a2061c2df144502c61df8246801b07a4006400383ae000a024c0110615008e14980b0802f008c0138126800b133c1be801700920204148800507fa028456d8183034609f2053c0ab001501660bf823b030500ee03180b4802f0df4002803b051e005c1fe817f028a013402c40978c5a167c33580970cad00ee1be80170bca00ec1fe804d06120014073818302fe029c05180c30239029e13e824d0176029c06680c70fa50336331863d0c961994003862a818f06d40418ae68187050c02c403b802e00ea053c6430d1e18d434680070c9d026607d811480fb01340d180b480f303343bc402d820e044a015ca770685005e1fe804d011a039c05a804f000a05fc0d180270242100c0a84005805a029c0c5802d014e02642f285ff000a124406180790522029c04c85e5005a17fc07f8493002e180406383210c060ae407e860500fa00ac2fb40c7821e047a061c02d014e02642f285ff000a17ec10985f8800b0ff404c85e50009028602680b4813300b405380990c1e029c0168adf0bf2031c30682270bf6001c2fe82730b26084430081850315026610883fd000b0c8c01680a70bf2183c2ff860904c60c24002406b80d60262016c0c30102028401686bf01e615dc02080b1004e0162079c11f0059030e090802c805700ac2bb40a1805a0484115802d011a04840fe8049099e028404786bf014e04140d283fd009a02d456d8115018503b611f81c4805b03b4053802d08e20f6c05181ad0032133c069402d81460bec0a080ed014e0064069802d035a107411740ed8a9e06a201ac0350015037614180f904f5030e0618072815b0b1415f8a7880a7014c0054087815a0d72014c0ad005101a60c680688063021c01840bb8f5e02ea053c0a707f9036602a877481af23140ba88ea80b328f400580590121034654581731379029e027815f014e124c0a980d1003e2b040a640d1810a029c068849302a62b0412a8a7481a3013c0af80a70926054c042812108060fec0a38220807b18c431386110c6a00f431740bb81b201cc11280dc815f004442f886902c220e2053c04d009e0c8c042815f014e0a3c12080b5015e126c046843c815f02d404680d5156a13440c987af00d9029e027815f010a054c13d8153029e052a042c01101a225bc46b8177143900ee2e887d88067127406b403186560d02008c03101e6013c1be86210a5a00c4027801b0096054c079837d0c420044182828d10fe00ec0468129016a002c0538785027602bc0428033058a0afc084403b80620df40798621051a02cc027801b0096054c05d8011060a10f4230803a80a728f402940b380962b6c01a80b2806703cc0cd8180806303cc018815302b20f2c091862110fe0a3426882c5061a013409b808d01da00ca09bc4d101e6048c31080bb10fe0f2c00d8195087a0aa409b84630709048e079815302460bcc00882fa824703cc1fe84d10646048c1fd849305f606e417b412382a60042071c061065d00ee0a980f3006200ec091801f037a05540714157825200ea0a4c0bb0cdd048e0a481ab033a1d9c3b785c30eda048c3924155908200ec14081290676092a0a4c14902a605542d286910d261a2c3eb821882ab068431185950c3e07ec31241498c22068431b40f381e6054c0088ab281e7054c079801102b6054c00883f281e70524201818f0062054c079827a829300c40a9804101e6052409080d515b609e20a4c153030d051e046843a822b05240ae8115137d03ce1498147048202ca076c2410169032e06580ed152e) (ReplayFast.packedGroup 5 0x12c029803b005a019c0108123015a286c3c74015820e000c19880fd000e0d94046822b0a9e048415d801505ea03dc00e8157010a009c010801300d20064184809c804f04141d88062803b060c0be80530f2d00365538ab1127606244dd400780060cc4046800d000e089c13e82910031003e09c80d4800f0034001808d001e08b41468331000e0a0400cc05300d204e4050400784e2054c1468331000a004c1c1852d063e048402782d1000e039c00c80f306ad006631d86370c66037c317400780d6025c0678006801f000c0468107001d0056178804301f60404183400f850609f4198805300fa01a2006c003001a089c13e80c5038216cc06a400d8006023410f80ed001a0a3415080b501420eac2d9802502050036046821f020e02d4025828300b209f2005c1b5127226e42068a4e80070cdc046800500060064007828d044e0b2c05482310042039c039802700da0cac2d9800b156a005400e800d00660d34098400d951e24fc4e0800d11f9009e06881190079003e00c8003066e0234108822f020e003c19581990b66002c55a80ab004e01e40c8400f866e02a4007802100560e9c02680e28057001404d802a802301ac04b8011019e180201ec11501ce2ac449d89bb14a204ac02a8557096601ba015c00501a201b40da82a5011200ac210819f07761f0c0d7806a8033000c19b808d000a00f411382cb04620104194812100c20a5c0198019012f01ac00d809880c3034403080e7127e27044f38a551466049406c4061854a022403584210036033c04c866e803304c408c834d003218ea020c33704620b2c00280410502054c090804701ce01b449d89bb14a200640854047821201aa020c2cb051a0cdc00280a904e201040688115026a039c0088a2e808301b409980d2807b000c19b808d042208bc083828304fa07d4029807d074e00f419580a7033100f619b80a9000a003c0238051008200f2023c0e5022a026a01ec0d1039601b404b833e801f02a426a4003866e0234108841f045a08ac24a8231007a1dec17a80a900b6003c195812f0016011c00d80270005003e007832f00960182007c231004202fc058802d001e004450c40a9865a14bc005400f95262674496800f148d00f624a83370ef6153c141827d00a600f4195812f014f029c0234053809604a4029403d80fa00f204bc115021e07fa01ec3f7023a08c4054805104d207fc021803d012d02a61fb800500a20efc02180a9017a03a4035412d81ce01b453841138a2204b205fc00506120e1c04285f9024e1aec35880bf0d7901f6147807c813704c40198119022604fc12f863b068e026a09dca7b152a)) (q (ReplayFast.packedGroup 4 0x2c0da80e706620032004c04d000a000400c807500120724007899480130014000804d00320cd4045807100120aa41d480dd08c211a40658017018100260028001009a0064199833500e2005456480950506002200ac0050002013400c808b066a0ccc1e6801500e20484051801d036a1e9400d85d300b60e2a00ec4d101fe011200cc071012203c404083a3020a028c00880e7079617e2009c38702fe005c1468164801706d40058115019a00f2004c1370025000e02d811f017a29ac07581b08003000c04680190096013c01c80f9090a0444059803508ea1dec00080af0012034a00cc005011a000c03b80a501260064242801d15b604340118331099a008413b802f020e11240e282f1045608041f0809f016d008612a805102be010c2d982b9053600c402b82690c0a18041a38608803b00640018077021a0cc403440198006023456d879b0141000e0478002802b14bc23781a680270194009807b022e044c223805c80271b040938aab155a1134543400781ce01242fc4003800e000c198808d002a089c090828d054e2764230846507060384009801d004d005600a8005020e000c19880fd000e023415d801902ae009402680a1027200a401680d70042039c09d4025845e01a402881fd004a017c0614019800a054c0c1838701b6) (ReplayFast.packedGroup 3 0xc03b8001000a00e40034005800601dc00080050126002413b802f00e202e4048838101de03c40418081023602ec09683a3008d0026000800300ee024407780050031000e0048001000600dc51e800a80070014000800910ee01c4027800701160cd419983cd074e021c0648235003e0a3423a829108d211bc07a81710005001e00280710096024400680f10102007c09080a3000e0414008400d947a0242004c00100120634028803f00170f340484009800a0004004815302fe060c0098071012201fc0418a3d0746031c0a280a300160aa413e400b808e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15514 : (runProg 6 (evenMask 217) (s15514,get4 s15514 0) p15514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h38 h68 h72 h76 h88 h90 h98 h102 h108 h126
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u67 := (R u76 (R u72 (R u68 Z172 68) 72) 76)
  have u84 := (R u76 (R u72 (R u68 Z184 68) 72) 76)
  have u100 := (R u76 (R u72 (R u68 Z185 68) 72) 76)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u106 := (R (R (R u98 (R (R Z1760 u66 66) u97 97) 98) u100 100) u102 102)
  have u114 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u100 100) u102 102)
  have u42 := (R u106 Z2136 106)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u98 Z2570 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2573 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2575 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2577 98) 113) 114)
  have good : Claims4 f s15514 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5868 u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1371,(R Z7443 u122 122),Z1371,Z1371⟩,(R (R Z2910 u88 88) u116 116),(R (R Z5198 u84 84) u100 100)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z6604,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R (R Z1551 u90 90) u126 126),(R Z7716 u118 118),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,(R u63 Z3266 63),(R (R Z5302 u84 84) u126 126)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z7037 u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2025,Z3620,Z5405⟩,⟨⟨(R (R Z1126 u88 88) u118 118),(R Z7220 u82 82),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,(R u106 Z2387 106),Z3886,(R Z5538 u90 90)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6112,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1407,(R Z7542 u88 88),Z1407,Z1407⟩,Z3085,(R Z5219 u84 84)⟩,⟨⟨(R u79 Z646 79),(R Z6674 u108 108),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1645,(R (R Z7825 u108 108) u118 118),Z1645,Z1645⟩,Z3317,Z5319⟩,⟨⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R Z7102 u108 108),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115)⟩,(R u72 Z2066 72),Z3739,(R Z5423 u90 90)⟩,⟨⟨Z1186,(R (R Z7246 u82 82) u118 118),Z1186,Z1186⟩,Z2477,(R Z5067 u84 84),(R Z5579 u90 90)⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),(R Z6200 u82 82),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1481,(R Z7577 u122 122),Z1481,Z1481⟩,(R u63 Z3127 63),(R Z5239 u84 84)⟩,⟨⟨Z703,(R Z6908 u82 82),Z703,Z703⟩,Z1824,Z3489,(R (R Z5339 u90 90) u126 126)⟩,⟨⟨Z1051,(R Z7168 u118 118),Z1051,Z1051⟩,(R Z2237 u108 108),Z3823,Z5456⟩,⟨⟨Z1273,(R (R Z7287 u82 82) u116 116),Z1273,Z1273⟩,(R Z2670 u50 50),(R Z5092 u100 100),(R Z5714 u100 100)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z6330 u108 108),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1512,(R Z7641 u118 118),Z1512,Z1512⟩,(R u127 Z3248 127),(R Z5265 u84 84)⟩,⟨⟨(R u15 Z734 15),(R (R Z6956 u88 88) u116 116),(R u15 Z734 15),(R u15 Z734 15)⟩,(R u38 Z1932 38),Z3572,Z5369⟩,⟨⟨Z1083,(R Z7195 u82 82),Z1083,Z1083⟩,Z2345,Z3860,Z5497⟩,⟨⟨Z1301,(R Z7374 u116 116),Z1301,Z1301⟩,(R (R Z2855 u115 115) u117 117),(R Z5153 u100 100),(R Z5784 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5872 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1388,(R (R Z7481 u108 108) u118 118),Z1388,Z1388⟩,Z2935,(R Z5204 u84 84)⟩,⟨⟨(R u79 Z557 79),(R Z6618 u116 116),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7724 u108 108) u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z3270 63),(R (R Z5306 u84 84) u126 126)⟩,⟨⟨Z875,(R Z7044 u82 82),Z875,Z875⟩,Z2030,Z3672,Z5410⟩,⟨⟨Z1153,(R (R Z7226 u82 82) u122 122),Z1153,Z1153⟩,(R u63 (R u15 Z2417 15) 63),Z4297,(R (R Z5543 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6140,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1427,(R (R Z7550 u88 88) u118 118),Z1427,Z1427⟩,Z3092,(R (R Z5223 u84 84) u90 90)⟩,⟨⟨(R u79 Z657 79),(R (R Z6684 u108 108) u118 118),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z7843 u108 108) u116 116),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z3345,Z5325⟩,⟨⟨Z974,Z7121,Z974,Z974⟩,(R u106 Z2110 106),Z3760,(R (R Z5430 u90 90) u126 126)⟩,⟨⟨Z1193,(R (R Z7263 u82 82) u118 118),Z1193,Z1193⟩,(R (R Z2503 u80 80) u108 108),(R (R Z5072 u84 84) u126 126),(R Z5584 u90 90)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z6238 u88 88),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1497,(R Z7587 u122 122),Z1497,Z1497⟩,(R (R (R Z3175 u117 117) u121 121) u126 126),(R (R Z5246 u84 84) u126 126)⟩,⟨⟨Z716,(R (R Z6915 u82 82) u118 118),Z716,Z716⟩,(R Z1843 u4 4),Z3496,Z5349⟩,⟨⟨(R Z1070 u81 81),(R Z7175 u82 82),(R Z1070 u81 81),(R Z1070 u81 81)⟩,Z2248,Z3829,(R Z5463 u126 126)⟩,⟨⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z7292 u82 82) u118 118) u122 122),(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,(R u38 Z2767 38),(R Z5103 u90 90),Z5747⟩⟩,⟨⟨⟨Z455,(R (R Z6394 u88 88) u118 118),Z455,Z455⟩,⟨Z1517,(R Z7662 u108 108),Z1517,Z1517⟩,(R u127 Z3252 127),(R (R Z5271 u84 84) u100 100)⟩,⟨⟨(R u79 Z748 79),(R Z6980 u118 118),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u38 Z1940 38),Z3579,(R Z5374 u100 100)⟩,⟨⟨Z1088,(R (R Z7201 u82 82) u122 122),Z1088,Z1088⟩,Z2351,Z3868,Z5504⟩,⟨⟨Z1305,(R (R Z7395 u116 116) u118 118),Z1305,Z1305⟩,Z2872,Z5183,(R (R Z5788 u100 100) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z6072,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1394,(R (R Z7507 u88 88) u108 108),Z1394,Z1394⟩,(R u63 Z3019 63),(R (R Z5208 u84 84) u90 90)⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z6636 u108 108),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7728 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u63 Z3274 63),(R Z5310 u84 84)⟩,⟨⟨(R Z888 u50 50),(R (R Z7052 u82 82) u122 122),(R Z888 u50 50),(R Z888 u50 50)⟩,Z2035,Z3683,(R Z5414 u126 126)⟩,⟨⟨Z1168,(R (R Z7235 u82 82) u116 116),Z1168,Z1168⟩,(R u127 (R u79 Z2443 79) 127),Z4539,(R (R Z5549 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z6152 u108 108),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1447,(R (R (R Z7559 u88 88) u108 108) u118 118),Z1447,Z1447⟩,Z3097,(R (R Z5229 u84 84) u90 90)⟩,⟨⟨Z669,(R Z6696 u118 118),Z669,Z669⟩,⟨Z1770,(R (R (R Z7847 u108 108) u116 116) u122 122),Z1770,Z1770⟩,Z3417,(R Z5329 u90 90)⟩,⟨⟨Z981,(R Z7127 u122 122),Z981,Z981⟩,(R u106 (R u98 Z2167 98) 106),Z3764,Z5441⟩,⟨⟨(R Z1203 u8 8),(R Z7274 u82 82),(R Z1203 u8 8),(R Z1203 u8 8)⟩,(R u49 Z2597 49),(R Z5078 u100 100),(R Z5614 u100 100)⟩⟩,⟨⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z6264,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1502,(R (R Z7624 u108 108) u116 116),Z1502,Z1502⟩,Z3199,(R Z5255 u84 84)⟩,⟨⟨(R Z720 u80 80),(R Z6932 u88 88),(R Z720 u80 80),(R Z720 u80 80)⟩,(R (R (R Z1918 u97 97) u102 102) u117 117),Z3536,(R Z5353 u100 100)⟩,⟨⟨(R (R Z1075 u81 81) u117 117),(R Z7181 u82 82),(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,Z2295,Z3841,(R Z5469 u100 100)⟩,⟨⟨Z1292,(R (R Z7315 u88 88) u108 108),Z1292,Z1292⟩,(R Z2775 u50 50),(R Z5113 u90 90),(R Z5766 u100 100)⟩⟩,⟨⟨⟨(R Z484 u42 42),Z6452,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1528,(R (R Z7679 u108 108) u116 116),Z1528,Z1528⟩,(R u127 Z3257 127),(R (R (R Z5276 u84 84) u100 100) u126 126)⟩,⟨⟨(R u79 Z752 79),(R Z7006 u116 116),(R u79 Z752 79),(R u79 Z752 79)⟩,Z1990,Z3596,(R Z5379 u100 100)⟩,⟨⟨Z1092,(R (R Z7208 u82 82) u88 88),Z1092,Z1092⟩,Z2358,Z3876,(R Z5508 u126 126)⟩,⟨⟨Z1310,(R (R Z7408 u88 88) u116 116),Z1310,Z1310⟩,Z2882,(R Z5189 u126 126),Z5835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),(R Z6090 u116 116),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1399,(R Z7518 u88 88),Z1399,Z1399⟩,(R u127 Z3050 127),(R (R Z5212 u84 84) u100 100)⟩,⟨⟨(R u15 Z630 15),(R Z6648 u118 118),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1628,(R (R Z7732 u118 118) u122 122),Z1628,Z1628⟩,(R u127 Z3298 127),Z5314⟩,⟨⟨Z934,(R (R Z7094 u88 88) u122 122),Z934,Z934⟩,(R u38 Z2042 38),Z3716,(R Z5418 u90 90)⟩,⟨⟨(R Z1179 u88 88),(R Z7241 u82 82),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2466,(R Z5060 u84 84),(R Z5573 u90 90)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z6178 u82 82) u88 88),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1471,(R (R (R Z7564 u88 88) u116 116) u118 118),Z1471,Z1471⟩,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z5233 u84 84) u90 90)⟩,⟨⟨Z694,(R Z6902 u82 82),Z694,Z694⟩,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),Z3454,(R Z5335 u90 90)⟩,⟨⟨Z1023,(R Z7163 u108 108),Z1023,Z1023⟩,Z2191,Z3794,Z5451⟩,⟨⟨Z1235,(R (R Z7283 u82 82) u108 108),Z1235,Z1235⟩,Z2665,Z5086,Z5702⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z6284 u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1507,(R (R Z7631 u116 116) u122 122),Z1507,Z1507⟩,(R u63 Z3234 63),(R Z5260 u84 84)⟩,⟨⟨(R u15 Z728 15),(R Z6951 u88 88),(R u15 Z728 15),(R u15 Z728 15)⟩,(R (R Z1923 u97 97) u117 117),Z3553,(R Z5363 u100 100)⟩,⟨⟨Z1079,(R (R Z7187 u82 82) u122 122),Z1079,Z1079⟩,Z2326,Z3849,Z5484⟩,⟨⟨Z1296,(R Z7338 u108 108),Z1296,Z1296⟩,(R u63 Z2826 63),(R Z5137 u126 126),(R (R Z5778 u100 100) u126 126)⟩⟩,⟨⟨⟨Z512,(R Z6492 u122 122),Z512,Z512⟩,⟨(R Z1547 u90 90),(R Z7702 u116 116),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u127 Z3261 127),(R (R Z5291 u84 84) u126 126)⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z7020 u118 118),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,Z2004,Z3616,Z5394⟩,⟨⟨Z1096,(R (R (R Z7214 u82 82) u88 88) u122 122),Z1096,Z1096⟩,(R u38 Z2368 38),Z3881,(R Z5521 u90 90)⟩,⟨⟨Z1364,Z7423,Z1364,Z1364⟩,(R (R Z2906 u116 116) u118 118),(R (R Z5194 u84 84) u90 90),(R Z5859 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5869,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1375,Z7470,Z1375,Z1375⟩,(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z5200 u84 84)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z6610 u108 108),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1552 u90 90) u126 126),(R Z7717 u122 122),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,(R u63 Z3267 63),(R Z5303 u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7039 u82 82) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2027,Z3652,Z5406⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R Z7222 u82 82) u108 108),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,(R (R Z2398 u102 102) u126 126),Z4175,(R Z5539 u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z6120,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1409,(R (R Z7544 u88 88) u118 118),Z1409,Z1409⟩,Z3086,(R Z5220 u84 84)⟩,⟨⟨(R u79 Z647 79),(R (R Z6678 u108 108) u116 116),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7826 u108 108) u122 122),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z3318,Z5322⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u115 115),(R Z7104 u116 116),(R (R (R Z969 u67 67) u81 81) u115 115),(R (R (R Z969 u67 67) u81 81) u115 115)⟩,(R u72 Z2076 72),Z3756,(R Z5427 u90 90)⟩,⟨⟨Z1187,(R (R Z7247 u82 82) u122 122),Z1187,Z1187⟩,Z2478,(R Z5069 u84 84),(R Z5581 u90 90)⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),(R (R Z6214 u82 82) u108 108),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1490,Z7581,Z1490,Z1490⟩,(R u63 Z3128 63),(R Z5243 u84 84)⟩,⟨⟨Z705,(R Z6910 u82 82),Z705,Z705⟩,Z1826,Z3491,Z5341⟩,⟨⟨Z1052,(R Z7169 u122 122),Z1052,Z1052⟩,(R Z2238 u108 108),Z3826,Z5460⟩,⟨⟨(R (R Z1282 u81 81) u90 90),(R (R Z7289 u82 82) u122 122),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u49 Z2706 49),Z5099,(R Z5715 u100 100)⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z6358 u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1513,(R Z7642 u122 122),Z1513,Z1513⟩,(R u127 Z3249 127),(R Z5266 u84 84)⟩,⟨⟨(R u15 Z737 15),(R (R Z6957 u88 88) u118 118),(R u15 Z737 15),(R u15 Z737 15)⟩,(R u38 Z1933 38),Z3574,Z5370⟩,⟨⟨Z1085,(R (R Z7197 u82 82) u108 108),Z1085,Z1085⟩,Z2347,Z3861,Z5499⟩,⟨⟨Z1302,(R Z7380 u116 116),Z1302,Z1302⟩,Z2859,(R Z5154 u100 100),(R (R Z5785 u100 100) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5890,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1390,(R (R Z7486 u116 116) u118 118),Z1390,Z1390⟩,Z2978,(R Z5205 u84 84)⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z6620 u116 116),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7725 u108 108) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z3271 63),(R Z5307 u84 84)⟩,⟨⟨Z885,(R Z7046 u82 82),Z885,Z885⟩,(R u38 Z2031 38),Z3677,(R Z5411 u126 126)⟩,⟨⟨Z1154,(R Z7227 u82 82),Z1154,Z1154⟩,(R u63 (R u15 Z2420 15) 63),Z4299,(R (R Z5545 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6144,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u76 Z1430 76),(R (R Z7554 u88 88) u116 116),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z3093,(R (R Z5224 u84 84) u90 90)⟩,⟨⟨(R u79 Z658 79),(R (R Z6686 u108 108) u122 122),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7844 u108 108) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3375,(R Z5326 u126 126)⟩,⟨⟨Z975,(R Z7123 u108 108),Z975,Z975⟩,(R u106 Z2113 106),Z3761,(R Z5433 u100 100)⟩,⟨⟨Z1195,(R (R Z7264 u82 82) u122 122),Z1195,Z1195⟩,(R (R Z2505 u80 80) u108 108),Z5073,(R (R Z5585 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),Z6242,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1499,(R Z7604 u122 122),Z1499,Z1499⟩,Z3194,(R Z5247 u84 84)⟩,⟨⟨Z717,(R (R Z6916 u82 82) u122 122),Z717,Z717⟩,Z1871,Z3501,Z5350⟩,⟨⟨(R (R Z1071 u81 81) u117 117),(R Z7176 u82 82),(R (R Z1071 u81 81) u117 117),(R (R Z1071 u81 81) u117 117)⟩,Z2250,Z3830,(R Z5465 u100 100)⟩,⟨⟨(R (R Z1287 u81 81) u121 121),(R Z7305 u118 118),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,Z2768,(R Z5104 u90 90),Z5750⟩⟩,⟨⟨⟨Z459,Z6416,Z459,Z459⟩,⟨Z1518,Z7669,Z1518,Z1518⟩,(R u127 Z3253 127),(R (R Z5273 u84 84) u100 100)⟩,⟨⟨(R u79 Z749 79),(R Z6987 u108 108),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u38 Z1944 38),Z3589,(R Z5376 u100 100)⟩,⟨⟨Z1089,(R (R Z7202 u82 82) u88 88),Z1089,Z1089⟩,Z2352,Z3873,(R Z5505 u126 126)⟩,⟨⟨Z1306,(R Z7404 u88 88),Z1306,Z1306⟩,Z2875,Z5184,Z5824⟩⟩⟩,⟨⟨⟨⟨(R Z113 u4 4),(R Z6082 u108 108),(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z1395,(R (R Z7509 u88 88) u116 116),Z1395,Z1395⟩,(R u63 Z3024 63),(R Z5209 u84 84)⟩,⟨⟨Z618,Z6640,Z618,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7729 u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z3295 127),(R (R Z5311 u84 84) u126 126)⟩,⟨⟨(R Z889 u50 50),(R Z7082 u88 88),(R Z889 u50 50),(R Z889 u50 50)⟩,Z2036,Z3684,Z5415⟩,⟨⟨Z1171,(R (R Z7236 u82 82) u118 118),Z1171,Z1171⟩,(R u127 (R u79 Z2446 79) 127),(R Z5057 u84 84),(R Z5562 u90 90)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z6164 u118 118),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1452,(R (R Z7561 u88 88) u116 116),Z1452,Z1452⟩,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z5230 u84 84) u90 90)⟩,⟨⟨Z671,(R (R Z6704 u116 116) u118 118),Z671,Z671⟩,Z1771,Z3418,(R (R Z5330 u90 90) u100 100)⟩,⟨⟨Z983,(R Z7144 u122 122),Z983,Z983⟩,(R u106 (R u98 Z2171 98) 106),Z3765,(R Z5442 u126 126)⟩,⟨⟨(R Z1205 u8 8),(R (R Z7275 u82 82) u116 116),(R Z1205 u8 8),(R Z1205 u8 8)⟩,(R u49 Z2598 49),Z5083,Z5647⟩⟩,⟨⟨⟨Z406,Z6272,Z406,Z406⟩,⟨Z1503,(R (R Z7626 u108 108) u122 122),Z1503,Z1503⟩,Z3200,(R Z5256 u84 84)⟩,⟨⟨(R Z721 u80 80),(R Z6944 u118 118),(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R Z1919 u97 97) u102 102),Z3545,Z5360⟩,⟨⟨Z1076,(R (R Z7183 u82 82) u108 108),Z1076,Z1076⟩,Z2303,Z3842,(R Z5470 u100 100)⟩,⟨⟨Z1293,(R (R Z7317 u88 88) u116 116),Z1293,Z1293⟩,Z2806,(R (R Z5114 u90 90) u126 126),(R Z5774 u100 100)⟩⟩,⟨⟨⟨(R u76 Z486 76),Z6460,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1529,(R (R Z7680 u108 108) u118 118),Z1529,Z1529⟩,(R u127 Z3258 127),(R Z5288 u84 84)⟩,⟨⟨(R u79 Z753 79),(R Z7007 u118 118),(R u79 Z753 79),(R u79 Z753 79)⟩,Z1998,Z3613,(R Z5380 u100 100)⟩,⟨⟨Z1093,(R (R (R Z7210 u82 82) u88 88) u108 108),Z1093,Z1093⟩,(R u38 Z2362 38),Z3877,(R Z5510 u90 90)⟩,⟨⟨Z1311,(R (R Z7409 u88 88) u118 118),Z1311,Z1311⟩,Z2883,Z5190,Z5853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),(R Z6096 u118 118),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1401,(R (R Z7519 u88 88) u116 116),Z1401,Z1401⟩,(R u127 Z3051 127),(R Z5214 u84 84)⟩,⟨⟨(R u15 Z632 15),(R Z6652 u122 122),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1629,(R Z7774 u118 118),Z1629,Z1629⟩,(R u127 Z3299 127),Z5315⟩,⟨⟨Z940,Z7096,Z940,Z940⟩,(R u38 Z2044 38),Z3719,(R Z5419 u90 90)⟩,⟨⟨(R Z1180 u88 88),(R (R Z7243 u82 82) u108 108),(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2467,(R Z5061 u84 84),(R Z5575 u90 90)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),(R (R Z6180 u82 82) u88 88),(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨Z1478,(R (R (R Z7565 u88 88) u116 116) u122 122),Z1478,Z1478⟩,(R (R Z3122 u108 108) u116 116),(R (R (R Z5234 u84 84) u90 90) u126 126)⟩,⟨⟨Z695,(R (R Z6903 u82 82) u88 88),Z695,Z695⟩,(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),Z3456,(R Z5336 u90 90)⟩,⟨⟨Z1025,(R (R Z7164 u108 108) u116 116),Z1025,Z1025⟩,Z2197,Z3800,Z5452⟩,⟨⟨Z1236,(R (R (R Z7284 u82 82) u108 108) u116 116),Z1236,Z1236⟩,Z2666,(R Z5087 u126 126),Z5705⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z6290 u122 122),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1508,(R Z7638 u108 108),Z1508,Z1508⟩,(R u63 Z3237 63),(R Z5262 u84 84)⟩,⟨⟨(R u15 Z729 15),(R Z6952 u88 88),(R u15 Z729 15),(R u15 Z729 15)⟩,(R u38 Z1926 38),Z3563,Z5365⟩,⟨⟨Z1080,(R (R Z7188 u82 82) u88 88),Z1080,Z1080⟩,Z2330,Z3854,Z5485⟩,⟨⟨Z1297,Z7339,Z1297,Z1297⟩,(R u127 Z2840 127),(R Z5147 u126 126),(R Z5779 u100 100)⟩⟩,⟨⟨⟨(R u15 Z524 15),(R Z6514 u108 108),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1548 u90 90) u126 126),(R Z7709 u116 116),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,(R u127 Z3263 127),(R Z5299 u84 84)⟩,⟨⟨(R u15 Z761 15),(R (R Z7029 u108 108) u118 118),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2006,Z3617,Z5395⟩,⟨⟨Z1110,(R Z7215 u82 82),Z1110,Z1110⟩,(R u106 Z2375 106),Z3882,(R Z5530 u90 90)⟩,⟨⟨Z1366,(R Z7429 u108 108),Z1366,Z1366⟩,(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z5195 u84 84),Z5860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5870 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1376,(R Z7471 u116 116),Z1376,Z1376⟩,(R u49 Z2920 49),(R Z5202 u84 84)⟩,⟨⟨(R u79 Z550 79),(R Z6612 u108 108),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7718 u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z3268 63),(R Z5304 u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7040 u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2028,Z3654,Z5408⟩,⟨⟨Z1129,(R (R Z7224 u82 82) u116 116),Z1129,Z1129⟩,Z2401,Z4269,(R Z5540 u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6124,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1412,(R Z7548 u88 88),Z1412,Z1412⟩,Z3087,(R (R Z5221 u84 84) u126 126)⟩,⟨⟨(R u79 Z648 79),(R (R Z6680 u108 108) u116 116),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1655 u80 80),(R Z7828 u118 118),(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z3320,Z5323⟩,⟨⟨Z971,(R Z7106 u122 122),Z971,Z971⟩,(R (R Z2077 u100 100) u102 102),Z3758,(R Z5428 u90 90)⟩,⟨⟨Z1189,(R (R Z7260 u82 82) u108 108),Z1189,Z1189⟩,Z2479,(R Z5070 u84 84),(R Z5582 u90 90)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z6216 u82 82) u108 108),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1495,(R Z7583 u108 108),Z1495,Z1495⟩,(R u63 Z3140 63),(R Z5244 u84 84)⟩,⟨⟨Z707,(R (R Z6912 u82 82) u108 108),Z707,Z707⟩,Z1835,Z3493,(R Z5342 u100 100)⟩,⟨⟨Z1057,(R (R Z7171 u116 116) u122 122),Z1057,Z1057⟩,(R Z2240 u108 108),Z3827,Z5461⟩,⟨⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z7290 u82 82) u116 116) u118 118),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,(R u49 Z2707 49),Z5100,Z5728⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z6368 u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1515,(R Z7655 u108 108),Z1515,Z1515⟩,(R u127 Z3250 127),(R (R Z5267 u84 84) u126 126)⟩,⟨⟨(R u15 Z741 15),(R Z6969 u118 118),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u38 Z1934 38),Z3575,Z5371⟩,⟨⟨Z1086,(R (R Z7199 u82 82) u116 116),Z1086,Z1086⟩,Z2348,Z3863,Z5501⟩,⟨⟨Z1303,(R (R Z7389 u108 108) u116 116),Z1303,Z1303⟩,Z2860,(R (R Z5156 u100 100) u126 126),(R Z5786 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6032,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1392,(R Z7497 u88 88),Z1392,Z1392⟩,(R (R Z2989 u42 42) u50 50),(R Z5206 u84 84)⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R Z6624 u118 118),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7726 u108 108) u122 122),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u63 Z3272 63),(R Z5308 u84 84)⟩,⟨⟨(R Z886 u50 50),(R (R Z7048 u82 82) u108 108),(R Z886 u50 50),(R Z886 u50 50)⟩,(R u38 Z2032 38),Z3680,Z5412⟩,⟨⟨Z1155,(R (R Z7233 u82 82) u108 108),Z1155,Z1155⟩,(R u63 (R u15 Z2421 15) 63),(R (R Z4419 u90 90) u126 126),(R (R Z5547 u90 90) u100 100)⟩⟩,⟨⟨⟨Z244,Z6148,Z244,Z244⟩,⟨(R u76 Z1439 76),(R (R Z7557 u88 88) u108 108),(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z3094,(R (R (R Z5225 u84 84) u90 90) u100 100)⟩,⟨⟨(R u79 Z659 79),(R (R Z6688 u108 108) u122 122),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7845 u108 108) u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3412,(R Z5327 u90 90)⟩,⟨⟨Z977,Z7124,Z977,Z977⟩,(R u106 Z2116 106),Z3762,Z5435⟩,⟨⟨Z1197,(R (R Z7269 u82 82) u116 116),Z1197,Z1197⟩,(R (R u49 Z2524 49) u50 50),(R Z5074 u90 90),(R (R Z5586 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),Z6246,(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1500,(R Z7617 u122 122),Z1500,Z1500⟩,Z3195,(R (R Z5248 u84 84) u100 100)⟩,⟨⟨(R Z718 u80 80),(R Z6929 u116 116),(R Z718 u80 80),(R Z718 u80 80)⟩,(R u38 Z1873 38),Z3517,(R Z5351 u126 126)⟩,⟨⟨(R (R Z1072 u81 81) u117 117),(R Z7177 u82 82),(R (R Z1072 u81 81) u117 117),(R (R Z1072 u81 81) u117 117)⟩,Z2259,Z3831,(R Z5467 u100 100)⟩,⟨⟨Z1289,(R Z7308 u88 88),Z1289,Z1289⟩,(R u38 Z2769 38),(R Z5110 u90 90),(R Z5751 u126 126)⟩⟩,⟨⟨⟨(R (R Z481 u12 12) u42 42),(R Z6430 u108 108),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1519,(R Z7673 u108 108),Z1519,Z1519⟩,(R u127 Z3254 127),(R (R Z5274 u84 84) u100 100)⟩,⟨⟨(R u79 Z750 79),(R Z6989 u116 116),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u38 (R Z1950 u34 34) 38),Z3591,(R Z5377 u100 100)⟩,⟨⟨Z1090,(R (R Z7203 u82 82) u88 88),Z1090,Z1090⟩,(R u38 Z2356 38),Z3874,Z5506⟩,⟨⟨Z1307,(R (R Z7406 u88 88) u108 108),Z1307,Z1307⟩,Z2878,(R Z5186 u126 126),Z5825⟩⟩⟩,⟨⟨⟨⟨Z194,(R Z6084 u108 108),Z194,Z194⟩,⟨Z1396,(R (R Z7510 u88 88) u118 118),Z1396,Z1396⟩,(R u63 Z3025 63),(R Z5210 u84 84)⟩,⟨⟨(R u15 Z621 15),(R Z6642 u116 116),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,(R (R Z7730 u116 116) u118 118),Z1606,Z1606⟩,(R u127 Z3296 127),(R (R Z5312 u84 84) u126 126)⟩,⟨⟨Z917,(R Z7091 u88 88),Z917,Z917⟩,Z2038,Z3686,(R Z5416 u126 126)⟩,⟨⟨Z1174,(R (R Z7237 u82 82) u122 122),Z1174,Z1174⟩,(R u127 (R u79 Z2447 79) 127),(R Z5058 u84 84),(R Z5563 u90 90)⟩⟩,⟨⟨⟨(R u72 Z275 72),(R Z6168 u122 122),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1469,(R (R Z7562 u88 88) u118 118),Z1469,Z1469⟩,(R (R Z3119 u116 116) u122 122),(R (R Z5231 u84 84) u90 90)⟩,⟨⟨Z688,(R (R Z6712 u118 118) u122 122),Z688,Z688⟩,(R (R (R Z1812 u97 97) u100 100) u115 115),Z3420,(R Z5332 u90 90)⟩,⟨⟨Z985,(R Z7153 u108 108),Z985,Z985⟩,(R u106 (R u98 Z2180 98) 106),Z3767,(R Z5444 u100 100)⟩,⟨⟨(R Z1207 u8 8),(R (R Z7276 u82 82) u118 118),(R Z1207 u8 8),(R Z1207 u8 8)⟩,(R u49 Z2610 49),Z5084,(R Z5662 u126 126)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z6276 u108 108),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1504,(R Z7627 u116 116),Z1504,Z1504⟩,Z3201,(R (R Z5257 u84 84) u126 126)⟩,⟨⟨(R u15 Z726 15),(R Z6947 u88 88),(R u15 Z726 15),(R u15 Z726 15)⟩,(R (R (R Z1920 u97 97) u102 102) u117 117),Z3546,Z5361⟩,⟨⟨Z1077,(R (R Z7185 u82 82) u116 116),Z1077,Z1077⟩,Z2304,Z3847,(R Z5471 u100 100)⟩,⟨⟨Z1294,(R Z7329 u116 116),Z1294,Z1294⟩,(R u63 Z2814 63),Z5124,(R Z5776 u100 100)⟩⟩,⟨⟨⟨(R u106 (R u76 Z489 76) 106),(R Z6474 u108 108),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1534,(R (R Z7681 u108 108) u122 122),Z1534,Z1534⟩,(R u127 Z3259 127),(R Z5289 u84 84)⟩,⟨⟨(R u79 Z754 79),(R Z7014 u118 118),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2001,Z3614,(R (R Z5381 u100 100) u126 126)⟩,⟨⟨Z1094,(R (R (R Z7212 u82 82) u88 88) u116 116),Z1094,Z1094⟩,(R u38 Z2363 38),Z3878,(R Z5519 u90 90)⟩,⟨⟨Z1341,(R Z7418 u108 108),Z1341,Z1341⟩,Z2884,(R Z5191 u126 126),Z5855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),(R Z6104 u82 82),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1403,(R (R Z7520 u88 88) u118 118),Z1403,Z1403⟩,(R u127 Z3063 127),(R Z5216 u84 84)⟩,⟨⟨(R u15 Z634 15),(R Z6654 u108 108),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1630,(R Z7818 u108 108),Z1630,Z1630⟩,(R u127 Z3300 127),Z5316⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),Z7098,(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,Z2047,Z3726,(R Z5420 u90 90)⟩,⟨⟨Z1183,(R Z7244 u82 82),Z1183,Z1183⟩,Z2475,(R Z5062 u84 84),(R (R Z5576 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R Z6184 u82 82),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1479,Z7567,Z1479,Z1479⟩,(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z5236 u84 84)⟩,⟨⟨Z696,(R Z6905 u82 82),Z696,Z696⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z3465,(R Z5337 u90 90)⟩,⟨⟨Z1046,(R (R Z7166 u108 108) u122 122),Z1046,Z1046⟩,Z2198,Z3810,(R Z5453 u126 126)⟩,⟨⟨Z1259,(R (R (R Z7285 u82 82) u108 108) u118 118),Z1259,Z1259⟩,Z2667,(R Z5088 u90 90),(R Z5709 u100 100)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z6292 u122 122),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1510,Z7639,Z1510,Z1510⟩,(R u63 Z3238 63),(R Z5263 u84 84)⟩,⟨⟨(R u15 Z731 15),(R (R Z6954 u88 88) u108 108),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u38 Z1927 38),Z3564,Z5367⟩,⟨⟨Z1081,(R Z7190 u82 82),Z1081,Z1081⟩,Z2343,Z3858,Z5486⟩,⟨⟨Z1298,(R Z7340 u116 116),Z1298,Z1298⟩,(R u127 Z2841 127),(R Z5151 u100 100),(R Z5781 u100 100)⟩⟩,⟨⟨⟨(R u15 Z531 15),(R Z6592 u116 116),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z7713 u108 108),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,Z3264,(R Z5300 u84 84)⟩,⟨⟨(R u15 Z762 15),(R Z7031 u116 116),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2007,Z3618,(R Z5396 u126 126)⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z7216 u82 82),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,Z2378,Z3883,(R (R Z5531 u90 90) u126 126)⟩,⟨⟨Z1369,(R Z7432 u118 118),Z1369,Z1369⟩,(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z5196 u84 84),(R Z5862 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5871 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1381,(R Z7472 u118 118),Z1381,Z1381⟩,(R u49 Z2921 49),(R Z5203 u84 84)⟩,⟨⟨(R u79 Z551 79),Z6616,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7723 u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z3269 63),(R Z5305 u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7042 u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2029,Z3656,Z5409⟩,⟨⟨Z1130,(R (R Z7225 u82 82) u118 118),Z1130,Z1130⟩,(R u63 (R u15 Z2411 15) 63),Z4271,(R (R Z5541 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6136,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u76 Z1426 76),(R (R Z7549 u88 88) u116 116),(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z3091,(R (R Z5222 u84 84) u90 90)⟩,⟨⟨(R u79 Z656 79),(R (R Z6682 u108 108) u118 118),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z7834 u108 108) u116 116),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z3324,Z5324⟩,⟨⟨Z972,(R Z7113 u108 108),Z972,Z972⟩,(R Z2108 u42 42),Z3759,(R Z5429 u90 90)⟩,⟨⟨Z1191,(R (R Z7262 u82 82) u116 116),Z1191,Z1191⟩,(R (R Z2502 u80 80) u108 108),(R Z5071 u84 84),(R (R Z5583 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R (R Z6232 u82 82) u122 122),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1496,Z7584,Z1496,Z1496⟩,(R u127 Z3166 127),(R Z5245 u84 84)⟩,⟨⟨Z714,(R (R Z6914 u82 82) u116 116),Z714,Z714⟩,(R (R Z1840 u4 4) u34 34),Z3495,Z5348⟩,⟨⟨Z1063,(R (R Z7174 u82 82) u88 88),Z1063,Z1063⟩,Z2247,Z3828,Z5462⟩,⟨⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z7291 u82 82) u116 116) u122 122),(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,(R u49 Z2719 49),(R Z5101 u126 126),Z5729⟩⟩,⟨⟨⟨(R u65 Z452 65),(R (R Z6382 u88 88) u108 108),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1516,(R Z7658 u118 118),Z1516,Z1516⟩,(R u127 Z3251 127),(R (R Z5269 u84 84) u100 100)⟩,⟨⟨(R u79 Z747 79),(R Z6977 u108 108),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u38 Z1938 38),Z3577,(R Z5372 u126 126)⟩,⟨⟨Z1087,(R (R Z7200 u82 82) u118 118),Z1087,Z1087⟩,(R u38 Z2350 38),Z3866,Z5503⟩,⟨⟨Z1304,(R Z7392 u116 116),Z1304,Z1304⟩,Z2871,Z5179,(R (R Z5787 u100 100) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z6040,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1393,(R (R Z7500 u88 88) u122 122),Z1393,Z1393⟩,(R (R Z2990 u42 42) u50 50),(R (R Z5207 u84 84) u126 126)⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z6628 u122 122),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7727 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z3273 63),(R (R Z5309 u84 84) u126 126)⟩,⟨⟨(R Z887 u50 50),(R (R Z7050 u82 82) u116 116),(R Z887 u50 50),(R Z887 u50 50)⟩,(R u38 Z2033 38),Z3682,Z5413⟩,⟨⟨Z1167,(R Z7234 u82 82),Z1167,Z1167⟩,(R u127 (R u79 Z2437 79) 127),(R Z4515 u100 100),(R (R Z5548 u90 90) u100 100)⟩⟩,⟨⟨⟨Z247,(R Z6150 u108 108),Z247,Z247⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z7558 u88 88) u108 108) u116 116),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z3096,(R (R Z5227 u84 84) u90 90)⟩,⟨⟨(R u79 Z660 79),(R Z6692 u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,(R (R (R Z7846 u108 108) u116 116) u118 118),Z1765,Z1765⟩,Z3413,(R Z5328 u90 90)⟩,⟨⟨Z979,(R Z7126 u118 118),Z979,Z979⟩,(R (R Z2135 u97 97) u121 121),Z3763,Z5439⟩,⟨⟨Z1200,(R (R Z7273 u82 82) u108 108),Z1200,Z1200⟩,(R u49 Z2595 49),Z5077,Z5606⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),Z6260,(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1501,(R Z7623 u108 108),Z1501,Z1501⟩,Z3196,(R Z5254 u84 84)⟩,⟨⟨(R Z719 u80 80),(R Z6930 u118 118),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u38 Z1874 38),Z3525,Z5352⟩,⟨⟨(R (R Z1074 u81 81) u117 117),(R Z7180 u82 82),(R (R Z1074 u81 81) u117 117),(R (R Z1074 u81 81) u117 117)⟩,(R (R Z2264 u12 12) u42 42),Z3832,(R Z5468 u100 100)⟩,⟨⟨Z1290,(R Z7313 u88 88),Z1290,Z1290⟩,(R u38 Z2773 38),(R Z5111 u90 90),(R Z5762 u100 100)⟩⟩,⟨⟨⟨(R (R Z483 u12 12) u42 42),(R Z6448 u122 122),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1520,(R Z7678 u108 108),Z1520,Z1520⟩,(R u127 Z3256 127),(R (R Z5275 u84 84) u100 100)⟩,⟨⟨(R u79 Z751 79),(R Z6990 u118 118),(R u79 Z751 79),(R u79 Z751 79)⟩,Z1989,Z3593,(R Z5378 u100 100)⟩,⟨⟨Z1091,(R (R Z7204 u82 82) u88 88),Z1091,Z1091⟩,(R u38 Z2357 38),Z3875,(R Z5507 u126 126)⟩,⟨⟨Z1308,(R Z7407 u88 88),Z1308,Z1308⟩,Z2880,Z5188,Z5833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),Z6088,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1398,(R Z7515 u88 88),Z1398,Z1398⟩,(R u63 Z3037 63),(R Z5211 u84 84)⟩,⟨⟨(R u15 Z622 15),(R Z6644 u116 116),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1617,(R (R Z7731 u116 116) u122 122),Z1617,Z1617⟩,(R u127 Z3297 127),(R Z5313 u90 90)⟩,⟨⟨Z922,(R (R Z7092 u88 88) u116 116),Z922,Z922⟩,(R u38 Z2041 38),Z3703,(R Z5417 u126 126)⟩,⟨⟨(R Z1176 u88 88),(R Z7239 u82 82),(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2454,(R (R Z5059 u84 84) u90 90),(R Z5564 u90 90)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z6170 u82 82),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1470,(R (R Z7563 u88 88) u122 122),Z1470,Z1470⟩,(R (R Z3120 u108 108) u122 122),(R (R Z5232 u84 84) u90 90)⟩,⟨⟨Z689,(R Z6901 u82 82),Z689,Z689⟩,(R (R (R Z1813 u67 67) u97 97) u100 100),Z3452,(R Z5334 u90 90)⟩,⟨⟨Z988,(R Z7157 u122 122),Z988,Z988⟩,(R (R (R u106 Z2185 106) u108 108) u122 122),Z3774,Z5450⟩,⟨⟨(R Z1208 u8 8),(R (R Z7277 u82 82) u122 122),(R Z1208 u8 8),(R Z1208 u8 8)⟩,Z2664,Z5085,(R Z5669 u100 100)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z6280,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1506,(R Z7629 u122 122),Z1506,Z1506⟩,Z3203,(R (R Z5258 u84 84) u100 100)⟩,⟨⟨(R u15 Z727 15),(R Z6948 u88 88),(R u15 Z727 15),(R u15 Z727 15)⟩,(R (R (R Z1922 u97 97) u102 102) u117 117),Z3547,(R Z5362 u126 126)⟩,⟨⟨Z1078,(R (R Z7186 u82 82) u118 118),Z1078,Z1078⟩,Z2319,Z3848,(R (R Z5472 u100 100) u126 126)⟩,⟨⟨Z1295,Z7332,Z1295,Z1295⟩,(R u63 Z2815 63),Z5127,(R Z5777 u100 100)⟩⟩,⟨⟨⟨(R u106 (R u76 Z498 76) 106),(R Z6476 u108 108),(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1540,(R Z7684 u122 122),Z1540,Z1540⟩,(R u127 Z3260 127),(R Z5290 u84 84)⟩,⟨⟨(R u79 Z755 79),(R Z7017 u108 108),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2002,Z3615,Z5393⟩,⟨⟨Z1095,(R (R (R Z7213 u82 82) u88 88) u118 118),Z1095,Z1095⟩,Z2364,Z3880,(R (R Z5520 u90 90) u126 126)⟩,⟨⟨Z1363,(R Z7421 u118 118),Z1363,Z1363⟩,Z2885,(R Z5193 u84 84),Z5857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z226 65),Z6106,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1405,(R Z7539 u88 88),Z1405,Z1405⟩,Z3071,(R Z5218 u84 84)⟩,⟨⟨(R u79 Z645 79),(R Z6664 u116 116),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1631,(R (R Z7824 u108 108) u116 116),Z1631,Z1631⟩,(R Z3316 u126 126),(R Z5317 u100 100)⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),Z7100,(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115)⟩,(R u72 Z2065 72),Z3735,(R (R Z5421 u90 90) u100 100)⟩,⟨⟨Z1184,(R (R Z7245 u82 82) u116 116),Z1184,Z1184⟩,Z2476,(R (R Z5063 u84 84) u100 100),(R Z5577 u90 90)⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),(R Z6188 u82 82),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1480,(R Z7573 u108 108),Z1480,Z1480⟩,(R u63 Z3125 63),(R (R Z5237 u84 84) u100 100)⟩,⟨⟨Z697,(R Z6906 u82 82),Z697,Z697⟩,Z1823,Z3488,(R Z5338 u90 90)⟩,⟨⟨Z1048,(R Z7167 u116 116),Z1048,Z1048⟩,Z2214,Z3817,(R Z5454 u100 100)⟩,⟨⟨Z1260,(R (R (R Z7286 u82 82) u108 108) u122 122),Z1260,Z1260⟩,(R Z2668 u50 50),Z5089,(R Z5713 u100 100)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z6294 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1511,(R Z7640 u116 116),Z1511,Z1511⟩,(R u63 Z3247 63),(R Z5264 u84 84)⟩,⟨⟨(R u15 Z732 15),(R Z6955 u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u38 Z1928 38),Z3570,Z5368⟩,⟨⟨Z1082,(R Z7191 u82 82),Z1082,Z1082⟩,Z2344,Z3859,(R Z5487 u126 126)⟩,⟨⟨Z1299,(R Z7341 u118 118),Z1299,Z1299⟩,(R u127 Z2852 127),(R Z5152 u100 100),(R Z5783 u100 100)⟩⟩,⟨⟨⟨(R u79 (R u76 Z539 76) 79),(R Z6600 u122 122),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1550 u126 126),(R Z7715 u116 116),(R Z1550 u126 126),(R Z1550 u126 126)⟩,(R u63 Z3265 63),(R Z5301 u84 84)⟩,⟨⟨(R u15 Z768 15),(R (R Z7034 u116 116) u118 118),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2009,Z3619,Z5404⟩,⟨⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z7218 u82 82),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,(R u106 Z2381 106),Z3885,(R Z5537 u90 90)⟩,⟨⟨Z1370,(R Z7442 u118 118),Z1370,Z1370⟩,(R (R Z2909 u88 88) u118 118),(R Z5197 u84 84),(R Z5865 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15514 ok15514)
