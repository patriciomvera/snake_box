import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s36848 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 972854491232010252) (lf 57349)) (node (lf 103914386137229) (lf 900827140340645946) (lf 909834883848290372) (lf 103914386137229)) (node (lf 1663171) (lf 7896134290838605381660) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 801722103908155412) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3440955) (lf 1062930883168108564) (lf 13624254603)) (node (lf 58827831877675) (lf 8855139796094808195088) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 9297969756748374245422) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194347) (lf 6376095800) (lf 16175194347) (lf 16175194347))) (node (node (lf 1319057) (lf 3244381) (lf 134148204068902) (lf 1319057)) (node (lf 1089973376620322962) (lf 7526974227183351070744) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 63228026216531) (lf 7527136373262611120182) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986913337) (lf 1062968272133914712) (lf 7986913337) (lf 7986913337))) (node (node (lf 14429905047) (lf 963877532305375248) (lf 1098981670956531768) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 7600977376260437671960) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794139) (lf 9298122895628379537484) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 945859281344233480) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1204359) (lf 3391773) (lf 882782499758440460) (lf 1204359)) (node (lf 516111) (lf 927851479636181059) (lf 972886378143219782) (lf 516111)) (node (lf 56630687899719) (lf 819754091852234796) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047258185) (lf 1062930883168428052) (lf 7047258185) (lf 7047258185))) (node (node (lf 42334217805837) (lf 3293509) (lf 8707754996888236507156) (lf 42334217805837)) (node (lf 59926403964941) (lf 7600842263873569800208) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132458688525) (lf 8855301942174068244526) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200706664) (lf 103361073111100) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 12013756563) (lf 3260781) (lf 7969876238833885413418) (lf 12013756563)) (node (lf 12148170901) (lf 6641611576436974796824) (lf 12148170901) (lf 12148170901)) (node (lf 14564352149) (lf 8855301948771138011194) (lf 14564352149) (lf 14564352149)) (node (lf 8389615731) (lf 76969572139016) (lf 8389615731) (lf 8389615731))) (node (node (lf 84628054252200188107210760) (lf 927825091356811288) (lf 1098989367538040888) (lf 84628054252200188107210760)) (node (lf 35738221912093) (lf 900805692213264412) (lf 35738221912093) (lf 35738221912093)) (node (lf 137453652033690) (lf 4228317192) (lf 137453652033690) (lf 137453652033690)) (node (lf 1958079) (lf 108857825738760) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1220741) (lf 3326247) (lf 76972794019852) (lf 1220741)) (node (lf 2214830097) (lf 963883583041880142) (lf 1062964968028962898) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 918836583665713196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 882810541734133802) (lf 16040943787) (lf 16040943787))) (node (node (lf 918820095354028164) (lf 3293515) (lf 1098959680724336660) (lf 918820095354028164)) (node (lf 1581231) (lf 9297978747454954586128) (lf 1581231) (lf 1581231)) (node (lf 130305886822541) (lf 7084369478396991160372) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662547) (lf 1098986074036666436) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190675) (lf 3252619) (lf 1062947375842525234) (lf 99516071190675)) (node (lf 93696104730989123407757334) (lf 7600869289869380583448) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 9298059838636526469184) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846250171) (lf 1062930883167813640) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 963877533110681628) (lf 7453367414664683094076) (lf 6107389979)) (node (lf 139100905971869) (lf 8855247889082935050268) (lf 139100905971869) (lf 139100905971869)) (node (lf 1777825) (lf 129755190755336) (lf 1777825) (lf 1777825)) (node (lf 3187075) (lf 134148204068872) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852274697) (lf 3522863) (lf 765693307493105684) (lf 40133852274697)) (node (lf 417827) (lf 7084234350616960499728) (lf 417827) (lf 417827)) (node (lf 13490512069) (lf 963882476215304236) (lf 13490512069) (lf 13490512069)) (node (lf 139104127639757) (lf 105015306682418) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13892968591) (lf 3359063) (lf 945859281344233510) (lf 13892968591)) (node (lf 92484965266054652776169490) (lf 8855355968876922372112) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1071970524325265550) (lf 8855337974269622157364) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139104664461493) (lf 1062960569982378058) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1677910035) (lf 3359103) (lf 945853785262669874) (lf 1677910035)) (node (lf 11511056563710617616408) (lf 8043618169236979400728) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1108003719927611542) (lf 7896134315027861192776) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139105067245757) (lf 97862709297160) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33537050976269) (lf 1080971124630487086) (lf 972880880585080892) (lf 33537050976269)) (node (lf 1581121) (lf 7527136358968959959068) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 891789698409218060) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 1062926485121449996) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548869) (lf 3227925) (lf 1098955282677432332) (lf 548869)) (node (lf 846764701413228684) (lf 900825483422728227) (lf 972885278631592004) (lf 846764701413228684)) (node (lf 11953940561512800755778) (lf 8855401011470265925660) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7449944167) (lf 860290892853379092) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624369291) (lf 3350935) (lf 7748479269057321205780) (lf 13624369291)) (node (lf 90068884532266470469812234) (lf 837748699420786704) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410416439435) (lf 8855256906177794457646) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911055) (lf 134148203733048) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 3514795) (lf 882798990016839722) (lf 3422724115)) (node (lf 33538661834773) (lf 9297861658262689251352) (lf 33538661834773) (lf 33538661834773)) (node (lf 12470512453668972421186) (lf 7527172402059630149686) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7852597337) (lf 12818645084) (lf 7852597337) (lf 7852597337))) (node (node (lf 31337759301653) (lf 1134986279256612880) (lf 107758314094648) (lf 31337759301653)) (node (lf 35738222026797) (lf 9298077831044803428376) (lf 35738222026797) (lf 35738222026797)) (node (lf 67626072694859) (lf 9298122896727891165262) (lf 67626072694859) (lf 67626072694859)) (node (lf 909407) (lf 1062952873400696840) (lf 909407) (lf 909407)))) (node (node (node (lf 1597587) (lf 3522845) (lf 891789698207891468) (lf 1597587)) (node (lf 1319063) (lf 1080973869248479267) (lf 1062958370959196230) (lf 1319063)) (node (lf 98531217821735768226848834) (lf 918833285130780716) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449976939) (lf 105015306240038) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017453136398098442) (lf 3227975) (lf 8707773011286746021908) (lf 81000834017453136398098442)) (node (lf 1351139264859291660) (lf 6715425569931664982032) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 59928551661581) (lf 7896107279136445759534) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248952557) (lf 1098981670956818492) (lf 17248952557) (lf 17248952557))) (node (node (lf 1220629) (lf 3285391) (lf 891806191687614506) (lf 1220629)) (node (lf 16443220149) (lf 7379481339386699038744) (lf 16443220149) (lf 16443220149)) (node (lf 16443449541) (lf 8855337977568157040698) (lf 16443449541) (lf 16443449541)) (node (lf 8255332443) (lf 972854491231649800) (lf 8255332443) (lf 8255332443))) (node (node (lf 87971199107220) (lf 981891931351760920) (lf 1098993765584617528) (lf 87971199107220)) (node (lf 68723570810925) (lf 1080949679992438812) (lf 68723570810925) (lf 68723570810925)) (node (lf 51133398229021) (lf 103360468844552) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067569) (lf 111056849027080) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1006706695) (lf 3309867) (lf 9003074034455920082956) (lf 1006706695)) (node (lf 4362346513) (lf 981902379597906006) (lf 1098997064119681112) (lf 4362346513)) (node (lf 57729259987013) (lf 900825483422728236) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 972870984376451114) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973575) (lf 3490125) (lf 882798990016725030) (lf 1140973575)) (node (lf 16174817455) (lf 8855274904083629555728) (lf 16174817455) (lf 16174817455)) (node (lf 43435743043599) (lf 7084387492795500675124) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 108858027245638) (lf 16846315731) (lf 16846315731))) (node (node (lf 12147925139) (lf 3449251) (lf 846774593460338738) (lf 12147925139)) (node (lf 1107989974220161174) (lf 6863008534118911098904) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804250415315) (lf 8855355995265201438784) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732084845) (lf 118753161691144) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550643867) (lf 107215269134380) (lf 882808888037507132) (lf 12550643867)) (node (lf 1135012671898730652) (lf 7379517370382741323804) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942181) (lf 860268902083624972) (lf 942181) (lf 942181)) (node (lf 3252619) (lf 6936642381429482881036) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205143286557491204) (lf 3277107) (lf 7231925398996240449556) (lf 9740205143286557491204)) (node (lf 15302295684) (lf 7895891089861657165840) (lf 15302295684) (lf 15302295684)) (node (lf 118760746303684) (lf 1080977167783411756) (lf 118760746303684) (lf 118760746303684)) (node (lf 1080994218402152652) (lf 1098976173398679602) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 18143082815497) (lf 3490135) (lf 1062952873400696870) (lf 18143082815497)) (node (lf 102816619602099) (lf 9298086833846011674640) (lf 102816619602099) (lf 102816619602099)) (node (lf 13893214353) (lf 8855355988668131672116) (lf 13893214353) (lf 13893214353)) (node (lf 974963) (lf 115455097012306) (lf 974963) (lf 974963))) (node (node (lf 3691175955) (lf 3473791) (lf 97863514947634) (lf 3691175955)) (node (lf 67623924883483) (lf 7527136356769936703512) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973401625) (lf 8043744296414825070664) (lf 5973401625) (lf 5973401625)) (node (lf 141304224653501) (lf 107756703383560) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85835946946058649289785356) (lf 900818886352863267) (lf 1062952873400959036) (lf 85835946946058649289785356)) (node (lf 11806492703664705601568) (lf 9298023790048298139676) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990851) (lf 972882532268441612) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 7305676342096147333132) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3375385) (lf 846753701934104588) (lf 155659)) (node (lf 270359) (lf 918841539252813888) (lf 1062957271447470148) (lf 270359)) (node (lf 11953940561512599404548) (lf 837765192095219756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986798631) (lf 909808494965243924) (lf 7986798631) (lf 7986798631))) (node (node (lf 15944059559947) (lf 3473729) (lf 8707709960891962720276) (lf 15944059559947)) (node (lf 129204361715851) (lf 927820693310373904) (lf 129204361715851) (lf 129204361715851)) (node (lf 8634004080183119200394) (lf 7527109347266800336942) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 882808887433527356) (lf 1974385) (lf 1974385))) (node (node (lf 5570453523) (lf 3260771) (lf 93465468141610) (lf 5570453523)) (node (lf 64325524332597) (lf 837753097467297816) (lf 64325524332597) (lf 64325524332597)) (node (lf 14698602707) (lf 7896125297933001785398) (lf 14698602707) (lf 14698602707)) (node (lf 7047159865) (lf 129755190755432) (lf 7047159865) (lf 7047159865))) (node (node (lf 31337759285257) (lf 878287699444989976) (lf 972886377069330488) (lf 31337759285257)) (node (lf 33539064504349) (lf 8855401009271242670104) (lf 33539064504349) (lf 33539064504349)) (node (lf 104576584825608357357961290) (lf 9298140915524447191126) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105591) (lf 972885277557686280) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409359877) (lf 3473695) (lf 909804097522712588) (lf 1409359877)) (node (lf 1269903) (lf 1135017065582231619) (lf 8707836091368343273546) (lf 1269903)) (node (lf 98531217821735768159698950) (lf 1135006070465789996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255266891) (lf 107758515421222) (lf 8255266891) (lf 8255266891))) (node (node (lf 112709673787531) (lf 3375433) (lf 972858889547218964) (lf 112709673787531)) (node (lf 25841409253391) (lf 7527082309176361648144) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980293) (lf 8855355985369596788782) (lf 13758980293) (lf 13758980293)) (node (lf 7852679251) (lf 909834883244310596) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004497941) (lf 3457393) (lf 9003074050948594499626) (lf 29139004497941)) (node (lf 31339772796967) (lf 8043564126041450856472) (lf 31339772796967) (lf 31339772796967)) (node (lf 134154915823812) (lf 8855401027962940342330) (lf 134154915823812) (lf 134154915823812)) (node (lf 8255135803) (lf 1098955282677071880) (lf 8255135803) (lf 8255135803))) (node (node (lf 118757994471574) (lf 85766403620892) (lf 1098997064119550008) (lf 118757994471574)) (node (lf 106115557187741) (lf 7527055294175667142684) (lf 106115557187741) (lf 106115557187741)) (node (lf 1567303803656044572) (lf 108858027065352) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 8657969217) (lf 115455700910088) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4765048839) (lf 3457325) (lf 882786895388786708) (lf 4765048839)) (node (lf 10805780625) (lf 1135026965952036954) (lf 1099008059235991656) (lf 10805780625)) (node (lf 57729259986953) (lf 1080969471201902636) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722662957) (lf 1062954526829281322) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5301723143) (lf 3490127) (lf 107756703383590) (lf 5301723143)) (node (lf 1974417) (lf 8855301925681393827856) (lf 1974417) (lf 1974417)) (node (lf 12322920488879339913230) (lf 7527136372163099492404) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2007157) (lf 945866978798223434) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 3187075) (lf 882803390479368242) (lf 99516071190661)) (node (lf 3825655861) (lf 7600878297068635340824) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164807) (lf 8043744292016778559552) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329235005) (lf 882798990016725000) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627467) (lf 112163272884268) (lf 8707755018878469062716) (lf 12550627467)) (node (lf 532543) (lf 7084387479601361141788) (lf 532543) (lf 532543)) (node (lf 942147) (lf 801717705861644300) (lf 942147) (lf 942147)) (node (lf 3318163) (lf 7969660049559096819724) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033271307) (lf 3424565) (lf 846758097833099284) (lf 5033271307)) (node (lf 56628540137479) (lf 702640709660016656) (lf 56628540137479) (lf 56628540137479)) (node (lf 50032947060747) (lf 1135039055815114796) (lf 50032947060747) (lf 50032947060747)) (node (lf 1957999) (lf 108864469516344) (lf 1957999) (lf 1957999))) (node (node (lf 1224996691971784716) (lf 3277145) (lf 107759119400998) (lf 1224996691971784716)) (node (lf 133603213615283) (lf 9298239956233342550032) (lf 133603213615283) (lf 133603213615283)) (node (lf 1679561) (lf 8855364995867386429492) (lf 1679561) (lf 1679561)) (node (lf 7986896951) (lf 1098993770618060882) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268893331) (lf 113262784528419) (lf 9003074055346641010738) (lf 10268893331)) (node (lf 103916399648923) (lf 8855301930079440338968) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384969) (lf 9298140907827865796680) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606975676) (lf 118753161838600) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85837127663780156267462668) (lf 927840484519739427) (lf 9003074060844199149628) (lf 85837127663780156267462668)) (node (lf 1153027620231151776) (lf 8043681221830785957916) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852597349) (lf 105012756545548) (lf 7852597349) (lf 7852597349)) (node (lf 3260685) (lf 801717703244398604) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 7305793435686459179020) (lf 1138821)) (node (lf 221199) (lf 1080971125838446656) (lf 9003074065242245660740) (lf 221199)) (node (lf 15369609413) (lf 927837185984806956) (lf 15369609413) (lf 15369609413)) (node (lf 135255904018630) (lf 972858889748545556) (lf 135255904018630) (lf 135255904018630))) (node (node (lf 24740152582149) (lf 3178821) (lf 882786897804951572) (lf 24740152582149)) (node (lf 128655344099466) (lf 6715398548333900709904) (lf 128655344099466) (lf 128655344099466)) (node (lf 51132458688581) (lf 7379562416274619760686) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323242088) (lf 972882535489667132) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013707411) (lf 3211625) (lf 846770195413827626) (lf 12013707411)) (node (lf 11363716799950966136852) (lf 927825091356885016) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14698569875) (lf 7379562422871689527354) (lf 14698569875) (lf 14698569875)) (node (lf 13872483031964266987576) (lf 1099008064269221996) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 84626873552489231146975240) (lf 878304192119652376) (lf 1098987168514752568) (lf 84626873552489231146975240)) (node (lf 68723570860061) (lf 810733698323677212) (lf 68723570860061) (lf 68723570860061)) (node (lf 120410684874907) (lf 81370235961352) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 1098986069003108360) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 972854491500707852) (lf 4630683653)) (node (lf 1564815) (lf 927853686511222860) (lf 1098989367538286666) (lf 1564815)) (node (lf 127007486173319) (lf 1080963973643681836) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846266603) (lf 129755190755366) (lf 16846266603) (lf 16846266603))) (node (node (lf 702640716170477700) (lf 3162443) (lf 81370840530964) (lf 702640716170477700)) (node (lf 11745452175) (lf 8855247882485865283600) (lf 11745452175) (lf 11745452175)) (node (lf 130305886871693) (lf 8855401021365870575662) (lf 130305886871693) (lf 130305886871693)) (node (lf 7718199347) (lf 107758515617860) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182836929063844724740) (lf 3424627) (lf 945853783786061874) (lf 10182836929063844724740)) (node (lf 65424767508503) (lf 6862999526919656341528) (lf 65424767508503) (lf 65424767508503)) (node (lf 134154513055892) (lf 7600959383852160712768) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980598971) (lf 882786895388639240) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 918820090991108124) (lf 129749620686904) (lf 3959660571)) (node (lf 139100906021021) (lf 6862999529118679597084) (lf 139100906021021) (lf 139100906021021)) (node (lf 778331) (lf 118753631862792) (lf 778331) (lf 778331)) (node (lf 2105585) (lf 6980075528) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13745036271623) (lf 3408175) (lf 1098959680723795988) (lf 13745036271623)) (node (lf 1319057) (lf 6420151563962208682000) (lf 1319057) (lf 1319057)) (node (lf 57730333745161) (lf 963880277192015916) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792233005) (lf 105015306289202) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13892722831) (lf 3227987) (lf 6174474278) (lf 13892722831)) (node (lf 30240126951443) (lf 7896107262643771342864) (lf 30240126951443) (lf 30240126951443)) (node (lf 13893197967) (lf 8855301945472603127860) (lf 13893197967) (lf 13893197967)) (node (lf 13724936101522781798452) (lf 111057050501194) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12147990677) (lf 3441021) (lf 9002902918560800620594) (lf 12147990677)) (node (lf 35737953542169) (lf 7379535382582227583000) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108004270019068102) (lf 7896125307828606435400) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 114852675792889672658288700) (lf 846774590507466760) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 878304193596047406) (lf 945859282820808764) (lf 1286173)) (node (lf 1581247) (lf 7896044218846057807900) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 860290892316508172) (lf 1925349) (lf 1925349)) (node (lf 3449251) (lf 76969572352012) (lf 3449251) (lf 3449251)))) (node (node (node (lf 5033517067) (lf 3522871) (lf 945837291111645204) (lf 5033517067)) (node (lf 1400875) (lf 7084252365015470014480) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 7527082325669036064814) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 118753161895992) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 3473755) (lf 1062958370958917670) (lf 9731956877)) (node (lf 837769598330101906) (lf 6715317487938654404632) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1646737) (lf 8855419039062914973748) (lf 1646737) (lf 1646737)) (node (lf 16577781975) (lf 118753631895640) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 878307490117713936) (lf 972880879511109688) (lf 12282159251)) (node (lf 138001260109995) (lf 7896107267041817853976) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777865) (lf 8855365009061525962828) (lf 1777865) (lf 1777865)) (node (lf 1056891) (lf 134148203675656) (lf 1056891) (lf 1056891))) (node (node (lf 103914386186381) (lf 1080971125033140276) (lf 891820485338775620) (lf 103914386186381)) (node (lf 614467) (lf 7896125283639350624284) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1098955282677751820) (lf 7852564549) (lf 7852564549)) (node (lf 3408145) (lf 882782497342423052) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 90117) (lf 3391763) (lf 76971988418572) (lf 90117)) (node (lf 6936696433977169445004) (lf 918841538850160698) (lf 8707773037675025088580) (lf 6936696433977169445004)) (node (lf 1728707) (lf 8043708243428550230044) (lf 1728707) (lf 1728707)) (node (lf 2007269) (lf 81368088772628) (lf 2007269) (lf 2007269))) (node (node (lf 11476787339) (lf 3473723) (lf 1098959680723943444) (lf 11476787339)) (node (lf 58827831894059) (lf 9297861653864642740240) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410282221707) (lf 6863008546213539004462) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194343) (lf 12818645048) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 3277149) (lf 801734195918815274) (lf 1204243)) (node (lf 1482805) (lf 7600761203478323494936) (lf 1482805) (lf 1482805)) (node (lf 50033618214931) (lf 7600923349557583544374) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986815065) (lf 1062968266563772504) (lf 7986815065) (lf 7986815065))) (node (node (lf 7896026202252887867526) (lf 981891930814890000) (lf 891820483057057848) (lf 7896026202252887867526)) (node (lf 9224227823600260169882) (lf 7896125281440327368728) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398278219) (lf 9298239989218691383372) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007727) (lf 972880879511109640) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597575) (lf 3440925) (lf 8707745985290935238668) (lf 1597575)) (node (lf 778255) (lf 927851487487967304) (lf 8707836089169320017990) (lf 778255)) (node (lf 47833655336967) (lf 837768490630152236) (lf 47833655336967) (lf 47833655336967)) (node (lf 7584161865) (lf 1098983322371915796) (lf 7584161865) (lf 7584161865))) (node (node (lf 80999653353768227677749252) (lf 3342661) (lf 7969903248337021779988) (lf 80999653353768227677749252)) (node (lf 59927477723149) (lf 7895990169053459496976) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551710733) (lf 9298023799943902789678) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194349) (lf 1062954528037240892) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161240211) (lf 3309933) (lf 882798992432857130) (lf 14161240211)) (node (lf 16443154611) (lf 6715398552731947221016) (lf 16443154611) (lf 16443154611)) (node (lf 16443400389) (lf 9298023806540972556346) (lf 16443400389) (lf 16443400389)) (node (lf 8389615723) (lf 846753699786227720) (lf 8389615723) (lf 8389615723))) (node (node (lf 84628054252200188107194376) (lf 927825091357073432) (lf 972892974139195448) (lf 84628054252200188107194376)) (node (lf 68723839311917) (lf 918820090991181852) (lf 68723839311917) (lf 68723839311917)) (node (lf 137453651968154) (lf 12818251784) (lf 137453651968154) (lf 137453651968154)) (node (lf 1153058960071049406) (lf 108858631045128) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 13221666949) (lf 3162411) (lf 1062926485121892364) (lf 13221666949)) (node (lf 4362346525) (lf 981897981551394894) (lf 118754235875416) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 927843783054671916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 882798991828877354) (lf 16846250187) (lf 16846250187))) (node (node (lf 918820095555379332) (lf 3342667) (lf 9003074038853966594068) (lf 918820095555379332)) (node (lf 1433745) (lf 7379535378184181071888) (lf 1433745) (lf 1433745)) (node (lf 1062962225558880396) (lf 7379517383576880857140) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662515) (lf 1098986069003329604) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268876947) (lf 3375481) (lf 1098976173398360114) (lf 10268876947)) (node (lf 135801968418967) (lf 7896017195049270280216) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215052822) (lf 7600977398250670227520) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846119099) (lf 1098959680723648520) (lf 16846119099) (lf 16846119099))) (node (node (lf 85232590957988797898440714) (lf 1080971123422527516) (lf 7748515319844572790844) (lf 85232590957988797898440714)) (node (lf 864795044787683484) (lf 9297969746852769595420) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 17181638816) (lf 129749620613128) (lf 17181638816) (lf 17181638816)) (node (lf 3195139) (lf 1099008059235991560) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9739988966106397196292) (lf 3162419) (lf 9002776801278559600660) (lf 9739988966106397196292)) (node (lf 1482885) (lf 7379382255796850196496) (lf 1482885) (lf 1482885)) (node (lf 119310502125765) (lf 1080976068271767596) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104127590605) (lf 1062954527366152242) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7600842263877932630150) (lf 3408215) (lf 972880879511109670) (lf 7600842263877932630150)) (node (lf 92487031319406406334308386) (lf 9298077826646756917264) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 13893214409) (lf 9298059832039456702516) (lf 13893214409) (lf 13893214409)) (node (lf 16980549813) (lf 1098989367538212938) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910023) (lf 3383707) (lf 9002956961756329164850) (lf 1677910023)) (node (lf 1531963) (lf 8855274908481676066840) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 8043708267617806041160) (lf 1777753) (lf 1777753)) (node (lf 139105067180221) (lf 97863514603528) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129237020685) (lf 1135002771931029550) (lf 8707836083671761879100) (lf 51129237020685)) (node (lf 11806208975238779568160) (lf 7600923335263932383260) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892547) (lf 909804096918732812) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 1098955282677284876) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 90119) (lf 3277077) (lf 7231970430594467725324) (lf 90119)) (node (lf 846763051944411276) (lf 900827140743299136) (lf 8707836088069808390212) (lf 846763051944411276)) (node (lf 11953832472922519257092) (lf 9298239962830412316700) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047274567) (lf 882810540257738772) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3375425) (lf 7969840197942238478356) (lf 13624500363)) (node (lf 90068884532267569981440010) (lf 864770297587662864) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314768011) (lf 9297978763947629002798) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911023) (lf 134153237332024) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 3162467) (lf 909820588183715882) (lf 5570207763)) (node (lf 64325524299827) (lf 783709901133545496) (lf 64325524299827) (lf 64325524299827)) (node (lf 12470404365078690807826) (lf 7896107283534492270646) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7852597305) (lf 6980100188) (lf 7852597305) (lf 7852597305))) (node (node (lf 48929945346069) (lf 1135014318145765392) (lf 107759119401016) (lf 48929945346069)) (node (lf 35738222026781) (lf 8043708241229526974488) (lf 35738222026781) (lf 35738222026781)) (node (lf 50033349713947) (lf 8855419053356566134862) (lf 50033349713947) (lf 50033349713947)) (node (lf 909375) (lf 1098981670956531720) (lf 909375) (lf 909375)))) (node (node (node (lf 873778601320824964) (lf 3359007) (lf 891789699013197836) (lf 873778601320824964)) (node (lf 1319055) (lf 1080973869248479299) (lf 1098987168515031110) (lf 1319055)) (node (lf 98530627489893313900199942) (lf 927840484519739436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742795) (lf 12818251814) (lf 7315742795) (lf 7315742795))) (node (node (lf 81000834017453136196747268) (lf 3260743) (lf 9002920916466635718676) (lf 81000834017453136196747268)) (node (lf 11068532865973856059404) (lf 6862999522521609830416) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59929625468941) (lf 8855337970971087274030) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974509) (lf 891820491177246788) (lf 1974509) (lf 1974509))) (node (node (lf 15944596496403) (lf 3375473) (lf 972870984980430890) (lf 15944596496403)) (node (lf 16443154581) (lf 7527055291976643887128) (lf 16443154581) (lf 16443154581)) (node (lf 14564237461) (lf 9298059835337991585850) (lf 14564237461) (lf 14564237461)) (node (lf 8255332411) (lf 76971988058120) (lf 8255332411) (lf 8255332411))) (node (node (lf 972865490711134356) (lf 1080971123154092056) (lf 118753430536248) (lf 972865490711134356)) (node (lf 68723570810909) (lf 1134992876326191132) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718605853) (lf 107764957872136) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067521) (lf 111057654333448) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2617319431) (lf 3326251) (lf 801722100888158228) (lf 2617319431)) (node (lf 10805813401) (lf 1080981571400237142) (lf 9003074076237361938520) (lf 10805813401)) (node (lf 40136939708425) (lf 918839882200645676) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 93464864456746) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 3359055) (lf 97860293378086) (lf 3154255887)) (node (lf 16174669969) (lf 9297996761853464100880) (lf 16174669969) (lf 16174669969)) (node (lf 12322920488879339946054) (lf 7379535397975390371892) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846315699) (lf 108858631249990) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321931657349) (lf 3473785) (lf 9002857882564526833714) (lf 86321931657349)) (node (lf 135252682399894) (lf 7084369463003828371480) (lf 135252682399894) (lf 135252682399894)) (node (lf 119311441748119) (lf 9298077853035035983936) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926889558125) (lf 6979633160) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698127515) (lf 109955994976291) (lf 8707746011679214305340) (lf 14698127515)) (node (lf 1135011022429913244) (lf 7527091322972686172188) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 876647) (lf 666609717040283660) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 7231790286609372577804) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1138699) (lf 3309875) (lf 801722103706828820) (lf 1138699)) (node (lf 30239724199943) (lf 8043465042451602014224) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 1135020364117164076) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416012) (lf 105015977410616) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 10035172900632860393480) (lf 3539287) (lf 1098981670956531750) (lf 10035172900632860393480)) (node (lf 100617462112403) (lf 8043744265628499492880) (lf 100617462112403) (lf 100617462112403)) (node (lf 1695945) (lf 9298077846437966217268) (lf 1695945) (lf 1695945)) (node (lf 974935) (lf 115461539561554) (lf 974935) (lf 974935))) (node (node (lf 5838659603) (lf 3506559) (lf 1098976173398655026) (lf 5838659603)) (node (lf 94905178124558541550665754) (lf 7600923333064909127704) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973286937) (lf 8855401035659521736776) (lf 5973286937) (lf 5973286937)) (node (lf 139104664527037) (lf 108856349229064) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127537679366701088780) (lf 900818886352986164) (lf 1098981670956793916) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 7527172387765978988572) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1089999768121016514) (lf 972854491702034444) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3326217) (lf 765688909446594572) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286739) (lf 3408153) (lf 846753702739410956) (lf 286739)) (node (lf 270351) (lf 927848738507571264) (lf 1098986069003305028) (lf 270351)) (node (lf 13758963909) (lf 864786790262095916) (lf 13758963909) (lf 13758963909)) (node (lf 6912794663) (lf 945860935041040404) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740152582155) (lf 3506497) (lf 9002857866071852417044) (lf 24740152582155)) (node (lf 102266259726474) (lf 1080943082922672144) (lf 102266259726474) (lf 102266259726474)) (node (lf 8634058123378647646346) (lf 7600896323561772761134) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856946281) (lf 909832140706365500) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82814444134824463330082835) (lf 3309923) (lf 1062942977796014122) (lf 82814444134824463330082835)) (node (lf 64325255864341) (lf 864774695634173976) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 8043699250522946633782) (lf 16309215443) (lf 16309215443)) (node (lf 13872528069060857757784) (lf 129749620686943) (lf 13872528069060857757784) (lf 13872528069060857757784))) (node (node (lf 48929945329673) (lf 83567380365336) (lf 108857825738808) (lf 48929945329673)) (node (lf 68723570860085) (lf 8855419023669752184856) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608357357961242) (lf 118760074371160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 107758314094600) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 8707773006888699510796) (lf 4630585349)) (node (lf 1564827) (lf 1135017070347386952) (lf 111057654480970) (lf 1564827)) (node (lf 118211393167559) (lf 837769590141796396) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255266859) (lf 108858027065382) (lf 8255266859) (lf 8255266859))) (node (node (lf 112710479093899) (lf 3424585) (lf 972858890352525332) (lf 112710479093899)) (node (lf 61026049777679) (lf 7600869285471334072336) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906480331) (lf 9298077843139431333934) (lf 15906480331) (lf 15906480331)) (node (lf 7852679219) (lf 945863686705791044) (lf 7852679219) (lf 7852679219))) (node (node (lf 29138736029701) (lf 3482023) (lf 846774590507515954) (lf 29138736029701)) (node (lf 31339772796951) (lf 8855220865286147522584) (lf 31339772796951) (lf 31339772796951)) (node (lf 118761350267028) (lf 8855419042361449857082) (lf 118761350267028) (lf 118761350267028)) (node (lf 16980599027) (lf 801722100888010760) (lf 16980599027) (lf 16980599027))) (node (node (lf 118757994471572) (lf 878300893853155356) (lf 6980075576) (lf 118757994471572)) (node (lf 139101174472891) (lf 7600842270470639566876) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839492372788972978204) (lf 111057050353672) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 17249050865) (lf 118754235842568) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355835527) (lf 3506477) (lf 972858889278373908) (lf 13355835527)) (node (lf 12953329817) (lf 1135039060579942512) (lf 12953329817) (lf 12953329817)) (node (lf 57730333745221) (lf 1135012667535654956) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930637) (lf 1062942977796333610) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5301985295) (lf 3539279) (lf 111055640920102) (lf 5301985295)) (node (lf 131954281660560) (lf 9298023783451228373008) (lf 131954281660560) (lf 131954281660560)) (node (lf 100949364644899552838074382) (lf 7600923348458071916596) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566579) (lf 972888576092618815) (lf 8389566579) (lf 8389566579))) (node (node (lf 10268876933) (lf 3219847) (lf 9002893911361545863218) (lf 10268876933)) (node (lf 35737953558553) (lf 8855256894083166552088) (lf 35737953558553) (lf 35737953558553)) (node (lf 118211661586583) (lf 9298140903429819285568) (lf 118211661586583) (lf 118211661586583)) (node (lf 68726792364093) (lf 891806189405683720) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111115) (lf 113262784528428) (lf 909830485801779260) (lf 14698111115)) (node (lf 516155) (lf 7379535384781250838556) (lf 516155) (lf 516155)) (node (lf 942115) (lf 76970042261516) (lf 942115) (lf 942115)) (node (lf 3326211) (lf 666609717644263436) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2885804043) (lf 3359031) (lf 882786895388934164) (lf 2885804043)) (node (lf 10846928735012479320070) (lf 6420169578360718196752) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979607051) (lf 6715425586424339398702) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584211051) (lf 111063492804664) (lf 7584211051) (lf 7584211051))) (node (node (lf 1224996691971784712) (lf 3359067) (lf 1062957271447273510) (lf 1224996691971784712)) (node (lf 102816619585683) (lf 702645107706527768) (lf 102816619585683) (lf 102816619585683)) (node (lf 1974477) (lf 9298086853637220974644) (lf 1974477) (lf 1974477)) (node (lf 7986667575) (lf 1098993765584724050) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893319) (lf 878285499884830736) (lf 882808885621522488) (lf 10268893319)) (node (lf 103916399583387) (lf 9298023787849274884120) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384969) (lf 9298239987019668127816) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606910140) (lf 6174474248) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 85837127663781805736230924) (lf 927848737702264884) (lf 7453376426261984362564) (lf 85837127663781805736230924)) (node (lf 1597507) (lf 8855337961075482624028) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 76972794044428) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 801717706465624076) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 7453367388276404027404) (lf 1204357)) (node (lf 778267) (lf 1135014321366990912) (lf 909835982554611782) (lf 778267)) (node (lf 8412634141899923931268) (lf 963865983540641836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584161895) (lf 81370236551188) (lf 7584161895) (lf 7584161895))) (node (node (lf 24740957921293) (lf 3195205) (lf 8707745989688981749780) (lf 24740957921293)) (node (lf 1053944579064422538) (lf 6862972500923845558288) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 59928551710789) (lf 7527136368864564609070) (lf 59928551710789) (lf 59928551710789)) (node (lf 1657386792662171752) (lf 105015977672764) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161191059) (lf 3309929) (lf 9002857878166480322602) (lf 14161191059)) (node (lf 12685058227) (lf 963853888912719896) (lf 12685058227) (lf 12685058227)) (node (lf 8929206034056095482002) (lf 7527136375461634375738) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528069060052320312) (lf 1099008059235991647) (lf 13872528069060052320312) (lf 13872528069060052320312))) (node (node (lf 84628054144109948558278664) (lf 878307490654584856) (lf 972888576092618808) (lf 84628054144109948558278664)) (node (lf 35738221977645) (lf 819740897712635932) (lf 35738221977645) (lf 35738221977645)) (node (lf 138003407790235) (lf 12818104328) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056383) (lf 909835981346619400) (lf 2056383) (lf 2056383)))) (node (node (node (lf 10000375941) (lf 3227943) (lf 972854492306014220) (lf 10000375941)) (node (lf 855771900466610318) (lf 963882483530252364) (lf 972892975212986450) (lf 855771900466610318)) (node (lf 8486466157489772093634) (lf 1135007169977434156) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726091) (lf 134153237332006) (lf 15906726091) (lf 15906726091))) (node (node (lf 7526974222789667537028) (lf 3195211) (lf 1062930883168403476) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 9297969740255699828752) (lf 16040452267) (lf 16040452267)) (node (lf 15906480325) (lf 9298122879135705120814) (lf 15906480325) (lf 15906480325)) (node (lf 111830139851395719213236274) (lf 107764958167108) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10182836931262867980292) (lf 3178869) (lf 972875381952938034) (lf 10182836931262867980292)) (node (lf 30239992635415) (lf 7084360455804573614104) (lf 30239992635415) (lf 30239992635415)) (node (lf 134154915709076) (lf 7896107289032050409536) (lf 134154915709076) (lf 134154915709076)) (node (lf 16846315739) (lf 891794094777597960) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 918820090991370268) (lf 134148204068920) (lf 6107144219)) (node (lf 106115557138589) (lf 7084360458003596869660) (lf 106115557138589) (lf 106115557138589)) (node (lf 778327) (lf 6376095752) (lf 778327) (lf 778327)) (node (lf 17248952513) (lf 129749620588552) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 40133315338247) (lf 3440943) (lf 765693304271880212) (lf 40133315338247)) (node (lf 1581217) (lf 6641512492847125954576) (lf 1581217) (lf 1581217)) (node (lf 12101460469257547055112) (lf 1080973869248479276) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 110016824881924623630630988) (lf 882810542271004722) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11745222795) (lf 3277139) (lf 129749620293670) (lf 11745222795)) (node (lf 63225878454323) (lf 8855337954478412857360) (lf 63225878454323) (lf 63225878454323)) (node (lf 16040714439) (lf 9298023803242437673012) (lf 16040714439) (lf 16040714439)) (node (lf 16980549875) (lf 111063493050442) (lf 16980549875) (lf 16980549875))) (node (node (lf 12147925125) (lf 3473789) (lf 909824987438334002) (lf 12147925125)) (node (lf 4362543157) (lf 7527109335172172431384) (lf 4362543157) (lf 4362543157)) (node (lf 972895731106496662) (lf 8043699260418551283784) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 114852675792889672121417788) (lf 882803388063301640) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15944730714125) (lf 900827139535339566) (lf 8707809062073997606972) (lf 15944730714125)) (node (lf 1564859) (lf 8855274910680699322396) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 846753702135431180) (lf 1990885) (lf 1990885)) (node (lf 3482023) (lf 846753699786440716) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597722763) (lf 3178809) (lf 972858889278521364) (lf 9597722763)) (node (lf 32438747504683) (lf 7379400270195359711248) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233316286277107722) (lf 7600869301964008489006) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449960527) (lf 118760074313784) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187983) (lf 3490139) (lf 6980075558) (lf 1187983)) (node (lf 1089973376620331187) (lf 6862891440528599253016) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1974417) (lf 9298239976024551850036) (lf 1974417) (lf 1974417)) (node (lf 16577781943) (lf 118760074444888) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 900827137522073616) (lf 103360267518008) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 8043681219631762702360) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777817) (lf 9298086866831360507980) (lf 1777817) (lf 1777817)) (node (lf 1056887) (lf 882808885621522440) (lf 1056887) (lf 1056887))) (node (node (lf 88521223348365) (lf 837769590745808950) (lf 8707755023276515573828) (lf 88521223348365)) (node (lf 680003) (lf 8043699236229295472668) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 105013292875796) (lf 16443613413) (lf 16443613413)) (node (lf 3440913) (lf 891789696731381772) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 76972793724940) (lf 155653)) (node (lf 720662262378037388) (lf 981891933633462330) (lf 9002920942854914785348) (lf 720662262378037388)) (node (lf 1613893) (lf 8855364982673246896156) (lf 1613893) (lf 1613893)) (node (lf 1876165) (lf 105013293023252) (lf 1876165) (lf 1876165))) (node (node (lf 13624270987) (lf 3506491) (lf 7231970434992514236436) (lf 13624270987)) (node (lf 90067113590792198824411146) (lf 783705503087034384) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243915) (lf 7084369475098456277038) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943823) (lf 129755190755384) (lf 16040943823) (lf 16040943823))) (node (node (lf 1543675923) (lf 3342685) (lf 9002812842170206535722) (lf 1543675923)) (node (lf 31339638579221) (lf 7895909108658213191704) (lf 31339638579221) (lf 31339638579221)) (node (lf 63227757748243) (lf 8855301946572114755638) (lf 63227757748243) (lf 63227757748243)) (node (lf 8658002025) (lf 1098997069152944216) (lf 8658002025) (lf 8658002025))) (node (node (lf 1253401) (lf 1080971122617221136) (lf 909834881834975288) (lf 1253401)) (node (lf 1548349) (lf 8043699234030272217112) (lf 1548349) (lf 1548349)) (node (lf 67626206978123) (lf 8043744299713359953998) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007711) (lf 103360267517960) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1204363) (lf 3473693) (lf 9002893890470824935436) (lf 1204363)) (node (lf 86441664369572614215221262) (lf 963880284506996808) (lf 108858631225414) (lf 86441664369572614215221262)) (node (lf 56630687948871) (lf 864790088797028396) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160193960349040712) (lf 1098959680724262932) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81000833945388945089052676) (lf 3162439) (lf 909808494763917332) (lf 81000833945388945089052676)) (node (lf 1351112876580225036) (lf 8855220860888101011472) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 59929625468997) (lf 7527172397661583638574) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974511) (lf 1062952873400983612) (lf 1974511) (lf 1974511))) (node (node (lf 14161436819) (lf 3342701) (lf 8707746001783609655338) (lf 14161436819)) (node (lf 134702322573461) (lf 6862972505321892069400) (lf 134702322573461) (lf 134702322573461)) (node (lf 14161584277) (lf 7527172404258653405242) (lf 14161584277) (lf 14161584277)) (node (lf 8389615707) (lf 882782497342062600) (lf 8389615707) (lf 8389615707))) (node (node (lf 119307280507029) (lf 927848735823216664) (lf 115454895603768) (lf 119307280507029)) (node (lf 68723839311901) (lf 927827290380140572) (lf 68723839311901) (lf 68723839311901)) (node (lf 1126020317460381850) (lf 6375800840) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105473) (lf 1062958370958917640) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1613957) (lf 3195179) (lf 1062926485121990668) (lf 1613957)) (node (lf 2214797329) (lf 1080977173353726030) (lf 1062968266563747928) (lf 2214797329)) (node (lf 1646665) (lf 1080966172666970156) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 972870983906484266) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3391821) (lf 93462246801446) (lf 1171471)) (node (lf 1974447) (lf 7600896307069098344464) (lf 1974447) (lf 1974447)) (node (lf 1695823) (lf 7527091336166825705524) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 945864779774967878) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 3408249) (lf 7231970451485188653106) (lf 99516339626131)) (node (lf 104465887019158) (lf 8855247886883911794712) (lf 104465887019158) (lf 104465887019158)) (node (lf 103367511432038389123694614) (lf 7896125303430559924288) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9298289549712696230074) (lf 3758407688) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 1135014318951071772) (lf 7969876248729490063420) (lf 10537361555)) (node (lf 1135012671898730676) (lf 6863008536317934354460) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 843877) (lf 134153237331976) (lf 843877) (lf 843877)) (node (lf 3219847) (lf 666609713215078412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760533807327459983364) (lf 3195187) (lf 801722101290909716) (lf 79791760533807327459983364)) (node (lf 1876149) (lf 7526956208386795044880) (lf 1876149) (lf 1876149)) (node (lf 14564270279) (lf 1135019264605519916) (lf 14564270279) (lf 14564270279)) (node (lf 9298240007368016167116) (lf 1098976173398417458) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1187857) (lf 3424599) (lf 103360267517990) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 8043708236831480463376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1695949) (lf 7600977391653600460852) (lf 1695949) (lf 1695949)) (node (lf 1135041812513980596) (lf 972892981051457618) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3691192343) (lf 3408255) (lf 972875382221635634) (lf 3691192343)) (node (lf 33539064487979) (lf 9297996766251510611992) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973401673) (lf 8855365006862502707272) (lf 5973401673) (lf 5973401673)) (node (lf 141304224719085) (lf 1098976173398310920) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569877) (lf 1135014320159031342) (lf 9002983988851651575868) (lf 51131384569877)) (node (lf 11806492703664705601592) (lf 8043645193033766928412) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990891) (lf 945832893937762316) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 765688906225369100) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 7453331359479384997900) (lf 155655)) (node (lf 846764701413179532) (lf 918839882200645667) (lf 9002983993249698086980) (lf 846764701413179532)) (node (lf 97926681079912863791333380) (lf 810743593928343596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 882786897200971796) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 846758099980615700) (lf 7453250302387237781643)) (node (lf 102816082649227) (lf 900799095143497744) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634058124478226456770) (lf 7084387489496965791790) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040714415) (lf 134148203995192) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422773267) (lf 3195235) (lf 972870983906426922) (lf 3422773267)) (node (lf 64324987412501) (lf 810731499300421656) (lf 64324987412501) (lf 64324987412501)) (node (lf 12470512451469747699730) (lf 8855337975369133785142) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852466233) (lf 129749620613212) (lf 7852466233) (lf 7852466233))) (node (node (lf 31337759301641) (lf 702645107102547992) (lf 1062957271447273528) (lf 31337759301641)) (node (lf 68723839311931) (lf 8855364980474223640600) (lf 68723839311931) (lf 68723839311931)) (node (lf 67626072694811) (lf 9298140911126400680014) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138689183988937637950) (lf 891820483057057800) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1089541) (lf 3408159) (lf 7969903243938975268876) (lf 1089541)) (node (lf 1564833) (lf 1080973874818842696) (lf 945866979402203210) (lf 1564833)) (node (lf 98531217785703672605851654) (lf 963869282075574316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742763) (lf 105015977410598) (lf 7315742763) (lf 7315742763))) (node (node (lf 81000834017453136398098436) (lf 3293511) (lf 945837292588253204) (lf 81000834017453136398098436)) (node (lf 1351139265865949196) (lf 7084360451406527102992) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 12249124496039062568972) (lf 9298059828740921819182) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1990771) (lf 891820484734795844) (lf 1990771) (lf 1990771))) (node (node (lf 29138736029715) (lf 3408241) (lf 1062942977796407338) (lf 29138736029715)) (node (lf 1098981675319574676) (lf 7600842268271616311320) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16443449493) (lf 9298077849736501100602) (lf 16443449493) (lf 16443449493)) (node (lf 8255266907) (lf 76972793364488) (lf 8255266907) (lf 8255266907))) (node (node (lf 972865490711134356) (lf 1135014318682636312) (lf 118754235842616) (lf 972865490711134356)) (node (lf 68723570745373) (lf 6862972507520915324956) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718491165) (lf 107758515421192) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056881) (lf 1062960569982205960) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4764803079) (lf 3375405) (lf 81367618863124) (lf 4764803079)) (node (lf 12953329821) (lf 1135024766928781398) (lf 129749620686940) (lf 12953329821)) (node (lf 57730333745223) (lf 927847081589604396) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930667) (lf 105014769811498) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301739535) (lf 3440975) (lf 1098976173398310950) (lf 5301739535)) (node (lf 1581201) (lf 7379562399781945344016) (lf 1581201) (lf 1581201)) (node (lf 12322848423038629232654) (lf 9297996781644673400884) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16309182643) (lf 1062958370959122502) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339658901) (lf 3506553) (lf 7305793456577180106802) (lf 99516339658901)) (node (lf 35737953558581) (lf 7379517368183718068248) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804250415303) (lf 7896134310629814681664) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366109) (lf 93462246801416) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 109955995164716) (lf 9002893916859104002108) (lf 12550627475)) (node (lf 1135012671898681500) (lf 8855256896282189807644) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 942183) (lf 105012756004876) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 7305577262904345001996) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1812045835) (lf 3326259) (lf 801722104512135188) (lf 1812045835)) (node (lf 56628540203047) (lf 8855121781696298680336) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033081294923) (lf 1080981565829988396) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135037413930598604) (lf 107764957872184) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10035172900632860393480) (lf 3178841) (lf 909834881834975270) (lf 10035172900632860393480)) (node (lf 133602945179827) (lf 9298122862643030704144) (lf 133602945179827) (lf 133602945179827)) (node (lf 1974479) (lf 7896134304032744914996) (lf 1974479) (lf 1974479)) (node (lf 974903) (lf 115455701016658) (lf 974903) (lf 974903))) (node (node (lf 3691175943) (lf 3539327) (lf 1062947375842918450) (lf 3691175943)) (node (lf 94905178124558541550600218) (lf 7896071238244798824472) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1549287205854838808) (lf 9298122893429356281928) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1153060609606975724) (lf 111055640920072) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85837127663781805736280084) (lf 900827139937992756) (lf 1062952873401057340) (lf 85837127663781805736280084)) (node (lf 12953559201) (lf 7600959364060951412764) (lf 12953559201) (lf 12953559201)) (node (lf 1876069) (lf 105012756447244) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 8707628891700623392780) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 8707709956493916209164) (lf 77978150488493595035746308)) (node (lf 778273) (lf 963877535526600768) (lf 1062957271447568452) (lf 778273)) (node (lf 15369576645) (lf 900815587817930796) (lf 15369576645) (lf 15369576645)) (node (lf 16040911047) (lf 945837291984273428) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957888523) (lf 3522881) (lf 7305793440084505690132) (lf 24740957888523)) (node (lf 128655344124075) (lf 1134986279256424464) (lf 128655344124075) (lf 128655344124075)) (node (lf 8634058124478159274122) (lf 8855274920576303972398) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 909830485197799484) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10134659219) (lf 3342691) (lf 1098971775351849002) (lf 10134659219)) (node (lf 64325524299797) (lf 900803493190008856) (lf 64325524299797) (lf 64325524299797)) (node (lf 14430134419) (lf 8855355989767643299894) (lf 14430134419) (lf 14430134419)) (node (lf 13872528069060857757752) (lf 134153237332072) (lf 13872528069060857757752) (lf 13872528069060857757752))) (node (node (lf 48932092846101) (lf 107212584615960) (lf 108858631045176) (lf 48932092846101)) (node (lf 33539064438813) (lf 9298239960631389061144) (lf 33539064438813) (lf 33539064438813)) (node (lf 104576584825608357357895706) (lf 105012755791880) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 107759119400968) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 9002920912068589207564) (lf 1409392645)) (node (lf 1237135) (lf 927853678659469347) (lf 1062960569982353482) (lf 1237135)) (node (lf 127008023060679) (lf 864791188308672556) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 12818645030) (lf 7181262891) (lf 7181262891))) (node (node (lf 112710479126669) (lf 3457353) (lf 8707836061681529323540) (lf 112710479126669)) (node (lf 11142328850567594852366) (lf 7896017190651223769104) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980237) (lf 8855364992568851546158) (lf 13758980237) (lf 13758980237)) (node (lf 7986896947) (lf 945863680263340100) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182728842672787832836) (lf 3506545) (lf 882803388063350834) (lf 10182728842672787832836)) (node (lf 65424767508531) (lf 9297942723055982067736) (lf 65424767508531) (lf 65424767508531)) (node (lf 134154915823764) (lf 9298239979323086733370) (lf 134154915823764) (lf 134154915823764)) (node (lf 16980599019) (lf 81367618715656) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 878307490923020316) (lf 129749620588600) (lf 1269787)) (node (lf 103916399665309) (lf 8855220867485170778140) (lf 103916399665309) (lf 103916399665309)) (node (lf 12839492372788972978204) (lf 115455096930312) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2105597) (lf 1062968266563715080) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13355901063) (lf 3522861) (lf 81370840088596) (lf 13355901063)) (node (lf 1319065) (lf 5756068777307456864272) (lf 1319065) (lf 1319065)) (node (lf 48933166948361) (lf 918844280247222316) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930605) (lf 1098971775352168490) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956875) (lf 3162451) (lf 115454224302118) (lf 9731956875)) (node (lf 1466419) (lf 7527172381168909221904) (lf 1466419) (lf 1466419)) (node (lf 13893198023) (lf 7896071253637961613364) (lf 13893198023) (lf 13893198023)) (node (lf 8389566565) (lf 972888583004946506) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147957909) (lf 3391869) (lf 891810588928819250) (lf 12147957909)) (node (lf 4362543159) (lf 9297978751853001097240) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164759) (lf 9298239982621621616704) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672658419804) (lf 93465468026888) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698373275) (lf 131954482479148) (lf 8707773033276978577468) (lf 14698373275)) (node (lf 516151) (lf 7527109337371195686940) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 105012756152332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3350935) (lf 8707529812508821061644) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2885902347) (lf 3424567) (lf 891794094777892884) (lf 2885902347)) (node (lf 10847144907794593103878) (lf 6641530507245635469328) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385855918146) (lf 7084360467899201519662) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211047) (lf 111057050353720) (lf 7584211047) (lf 7584211047))) (node (node (lf 1224996691971768328) (lf 3391835) (lf 1098986069003108390) (lf 1224996691971768328)) (node (lf 133603213631667) (lf 6420169582758764707864) (lf 133603213631667) (lf 133603213631667)) (node (lf 1679505) (lf 8855401024664405458996) (lf 1679505) (lf 1679505)) (node (lf 16577880279) (lf 118753430536255) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282175639) (lf 878287698908119056) (lf 909830483788398648) (lf 12282175639)) (node (lf 138001394393259) (lf 7527172385566955733016) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384921) (lf 7896134317226884448332) (lf 14564384921) (lf 14564384921)) (node (lf 1139548161054703804) (lf 6979780616) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 86322065875085) (lf 963877534721294388) (lf 7969885260326791331908) (lf 86322065875085)) (node (lf 565315) (lf 9298059818845317169180) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1062926485121916940) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 9002812825677532119052) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 7969876222341210996748) (lf 1597573)) (node (lf 188431) (lf 918844288233209928) (lf 909835983359918150) (lf 188431)) (node (lf 1630279) (lf 1080959575597105196) (lf 1630279) (lf 1630279)) (node (lf 7047274569) (lf 105013293416468) (lf 7047274569) (lf 7047274569))) (node (node (lf 42333143965709) (lf 3227973) (lf 9002893894868871446548) (lf 42333143965709)) (node (lf 33538124898317) (lf 7379481334988652527632) (lf 33538124898317) (lf 33538124898317)) (node (lf 42336231399437) (lf 7600923345159537033262) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657395039200723052) (lf 103361072848956) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013723795) (lf 3178861) (lf 7305793452179133595690) (lf 12013723795)) (node (lf 103915996995733) (lf 1080947480969183256) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564352197) (lf 7600923351756606799930) (lf 14564352197) (lf 14564352197)) (node (lf 13872528067960540692536) (lf 666609712007053320) (lf 13872528067960540692536) (lf 13872528067960540692536))) (node (node (lf 84628054252200188107210772) (lf 900827138058944536) (lf 111056849027128) (lf 84628054252200188107210772)) (node (lf 35738221977629) (lf 837755296490553372) (lf 35738221977629) (lf 35738221977629)) (node (lf 137453652033738) (lf 105014769303560) (lf 137453652033738) (lf 137453652033738)) (node (lf 2023663) (lf 945864778902454280) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1155205) (lf 3260711) (lf 8707836057283482812428) (lf 1155205)) (node (lf 1318945) (lf 1080976073842098252) (lf 115455700992082) (lf 1318945)) (node (lf 7896134315035445444742) (lf 864793387331960876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726059) (lf 93462716678186) (lf 15906726059) (lf 15906726059))) (node (node (lf 918813498284261508) (lf 3244363) (lf 1098959680724238356) (lf 918813498284261508)) (node (lf 16040452239) (lf 7084369458605781860368) (lf 16040452239) (lf 16040452239)) (node (lf 13758931085) (lf 8855419035764380090414) (lf 13758931085) (lf 13758931085)) (node (lf 16577896691) (lf 107759119622212) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182836931263069331460) (lf 3277173) (lf 97862709346354) (lf 10182836931263069331460)) (node (lf 65424633258023) (lf 7379508360984463310872) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 8043681241621995257920) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 81370034634760) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959644179) (lf 918841536836894748) (lf 1099008059235991608) (lf 3959644179)) (node (lf 139101174472885) (lf 7379508363183486566428) (lf 139101174472885) (lf 139101174472885)) (node (lf 778319) (lf 12818645000) (lf 778319) (lf 778319)) (node (lf 2105537) (lf 134148203970568) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13745036271621) (lf 3457327) (lf 7231889370199221420052) (lf 13745036271621)) (node (lf 319523) (lf 6715299469142098378768) (lf 319523) (lf 319523)) (node (lf 12101532535098123534344) (lf 1135017065582231596) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 110016382146554406048989228) (lf 882803389875388466) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13892706443) (lf 3293523) (lf 134148203675686) (lf 13892706443)) (node (lf 32439284424723) (lf 9298059812248247402512) (lf 32439284424723) (lf 32439284424723)) (node (lf 13893165199) (lf 7527172400960118521908) (lf 13893165199) (lf 13893165199)) (node (lf 139104664576181) (lf 111057654505546) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6641530511650192507012) (lf 3506557) (lf 9002920932959310135346) (lf 6641530511650192507012)) (node (lf 3825639449) (lf 7600896311467144855576) (lf 3825639449) (lf 3825639449)) (node (lf 1108004270019068054) (lf 8855355999663247949896) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 114852675792886373586534460) (lf 891810587452260360) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 18143888187405) (lf 918841538044854318) (lf 9002956967253887303740) (lf 18143888187405)) (node (lf 1564855) (lf 9297996768450533867548) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 882810539720867852) (lf 1876163) (lf 1876163)) (node (lf 3514795) (lf 882782497342275596) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10403029131) (lf 3359035) (lf 81370034929684) (lf 10403029131)) (node (lf 25841543503883) (lf 7526974222785304559632) (lf 25841543503883) (lf 25841543503883)) (node (lf 99740291233317385788735498) (lf 7896017207143898185774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 118753631862840) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715085) (lf 3539291) (lf 134148203970598) (lf 10805715085)) (node (lf 1089971177462849682) (lf 7084252369413516525592) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1080977173958426768) (lf 9297996782744185028662) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16577650871) (lf 118754235899992) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 918841536031588368) (lf 103361072824376) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 8855337958876459368472) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564270233) (lf 8043744298613848326220) (lf 14564270233) (lf 14564270233)) (node (lf 1056879) (lf 891816085010481160) (lf 1056879) (lf 1056879))) (node (node (lf 103914654638229) (lf 900827140072210486) (lf 9002902928456405270596) (lf 103914654638229)) (node (lf 1614019) (lf 8855355975473992138780) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 81370236108820) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 909804095509299212) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 1062926485121597452) (lf 286725)) (node (lf 846764701413228692) (lf 1080971125435793466) (lf 972885277826285636) (lf 846764701413228692)) (node (lf 55530505183301) (lf 8043744272225569259548) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 81370236256276) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3522875) (lf 7453331363877431509012) (lf 11476885643)) (node (lf 90068884478223274941366282) (lf 810727101253910544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 7379517380278345973806) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 129749620613176) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812111379) (lf 3318163) (lf 846770192461004842) (lf 1812111379)) (node (lf 64325255864371) (lf 8855139800492854706200) (lf 64325255864371) (lf 64325255864371)) (node (lf 63228026183699) (lf 9298023804341949300790) (lf 63228026183699) (lf 63228026183699)) (node (lf 8658001977) (lf 1098997064119607384) (lf 8658001977) (lf 8658001977))) (node (node (lf 13745439023113) (lf 1134986279256350736) (lf 972885277557686328) (lf 13745439023113)) (node (lf 35738222026805) (lf 8855355973274968883224) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398212635) (lf 8855401038958056620110) (lf 51133398212635) (lf 51133398212635)) (node (lf 974959) (lf 103361072824328) (lf 974959) (lf 974959)))) (node (node (node (lf 1597579) (lf 3490077) (lf 7453376395475658784780) (lf 1597579)) (node (lf 1319067) (lf 981894683016511560) (lf 1062958370959097926) (lf 1319067)) (node (lf 47834057990151) (lf 900818886352863276) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925227) (lf 105014769303590) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017446539126980612) (lf 3211591) (lf 909808495569223700) (lf 81000834017446539126980612)) (node (lf 1351139265865949226) (lf 9297942718657935556624) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 51132458639373) (lf 7600959373956556062766) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248952557) (lf 1098983325056270396) (lf 17248952557) (lf 17248952557))) (node (node (lf 7748434236364146507923) (lf 3211631) (lf 9002893906963499352106) (lf 7748434236364146507923)) (node (lf 12685058197) (lf 7084333434206809341976) (lf 12685058197) (lf 12685058197)) (node (lf 16443400341) (lf 8043681238323460374586) (lf 16443400341) (lf 16443400341)) (node (lf 8389615675) (lf 891789696731021320) (lf 8389615675) (lf 8389615675))) (node (node (lf 119307817394325) (lf 963877532842246168) (lf 1062964968028782648) (lf 119307817394325)) (node (lf 33538661785629) (lf 963856087935975452) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725718605901) (lf 105015977410568) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056893) (lf 1098987168514752520) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1105927) (lf 3244331) (lf 1098955282677825548) (lf 1105927)) (node (lf 4362346521) (lf 1135020368882270286) (lf 1062968266563846232) (lf 4362346521)) (node (lf 48933166964805) (lf 1135009369000722476) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772246187) (lf 972882534281707562) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973579) (lf 3457357) (lf 846770192460890150) (lf 1140973579)) (node (lf 12953444497) (lf 7896044212248988041232) (lf 12953444497) (lf 12953444497)) (node (lf 61028197556295) (lf 8855256909476329340980) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 972886377539240006) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312403) (lf 3424633) (lf 7748479285549995622450) (lf 10537312403)) (node (lf 135252682399922) (lf 9297969744653746339864) (lf 135252682399922) (lf 135252682399922)) (node (lf 119311441748167) (lf 8043699256020504772672) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 103358119854088) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 100060054863916) (lf 882808887232200764) (lf 10537361547)) (node (lf 9298023808194401697948) (lf 7084369465202851627036) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 876645) (lf 134148203995144) (lf 876645) (lf 876645)) (node (lf 3227907) (lf 666609714423037964) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9740205138888510980100) (lf 3227955) (lf 6936777493816350752788) (lf 9740205138888510980100)) (node (lf 1876101) (lf 7600743184681767469072) (lf 1876101) (lf 1876101)) (node (lf 14564270277) (lf 981897974504865836) (lf 14564270277) (lf 14564270277)) (node (lf 1135039063399416036) (lf 1098983324385181746) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9346855575561) (lf 3473751) (lf 103361072824358) (lf 9346855575561)) (node (lf 92487031319405306755432466) (lf 8855364976076177129488) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16174932173) (lf 7896125296833490157620) (lf 16174932173) (lf 16174932173)) (node (lf 2023543) (lf 972892974609006674) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 3441023) (lf 9002983983354093436978) (lf 5838675991)) (node (lf 67623924949035) (lf 7379562404179991855128) (lf 67623924949035) (lf 67623924949035)) (node (lf 48934106505241) (lf 9298086864632337252424) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304224719037) (lf 103358120001544) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51131384569869) (lf 878307492533633076) (lf 103361073086524) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 8855301932278463594524) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925315) (lf 972854491232067596) (lf 1925315) (lf 1925315)) (node (lf 3260681) (lf 7231889365801174908940) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286727) (lf 3326229) (lf 7969840193544191967244) (lf 286727)) (node (lf 270363) (lf 918839882200670272) (lf 107759119597636) (lf 270363)) (node (lf 11953940559313576148996) (lf 819750793317302316) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927719) (lf 891794096455729172) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 3440961) (lf 846758100785922068) (lf 1155085)) (node (lf 129205167055019) (lf 918813493921415184) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043708269824413548682) (lf 7379535394676855488558) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8855513644349823500462) (lf 882810542942093372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570256915) (lf 3228003) (lf 93464662835242) (lf 5570256915)) (node (lf 33538930286613) (lf 819738698689380376) (lf 33538930286613) (lf 33538930286613)) (node (lf 12470512453668770955282) (lf 9298059833138968330294) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8657772601) (lf 134148203995228) (lf 8657772601) (lf 8657772601))) (node (node (lf 48929945346057) (lf 702645109250031640) (lf 1098986069003108408) (lf 48929945346057)) (node (lf 33539064504365) (lf 9298086838244058185752) (lf 33539064504365) (lf 33539064504365)) (node (lf 67626072629275) (lf 8855419057754612645974) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105595) (lf 909834881834975240) (lf 2105595) (lf 2105595)))) (node (node (node (lf 872488965) (lf 3440927) (lf 909804096717406220) (lf 872488965)) (node (lf 1269911) (lf 1135017065582231587) (lf 972888577166475338) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 1080962874132037676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960491) (lf 107764957872166) (lf 7449960491) (lf 7449960491))) (node (node (lf 86321394720907) (lf 3342663) (lf 9002956945263654748180) (lf 86321394720907)) (node (lf 1433647) (lf 7379508356586416799760) (lf 1433647) (lf 1433647)) (node (lf 12249124504285601103884) (lf 7896125293534955274286) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7986913395) (lf 909834889686761540) (lf 7986913395) (lf 7986913395))) (node (node (lf 15944596496389) (lf 3441009) (lf 1098971775352242218) (lf 15944596496389)) (node (lf 1499191) (lf 7895990173451506008088) (lf 1499191) (lf 1499191)) (node (lf 16443285653) (lf 8855364999165921312826) (lf 16443285653) (lf 16443285653)) (node (lf 8255266875) (lf 1062926485121237000) (lf 8255266875) (lf 8255266875))) (node (node (lf 118757524684948) (lf 85764860043292) (lf 1062968266563715128) (lf 118757524684948)) (node (lf 106115557187765) (lf 7379481341585722294300) (lf 106115557187765) (lf 106115557187765)) (node (lf 1567320846287716428) (lf 108864469516296) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 1056833) (lf 115454895603720) (lf 1056833) (lf 1056833)))) (node (node (node (lf 2617368583) (lf 3391789) (lf 846758097832951828) (lf 2617368583)) (node (lf 1319069) (lf 1080983770423492698) (lf 134148204068956) (lf 1319069)) (node (lf 48933166964745) (lf 963875879145439276) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129722712109) (lf 93465468461098) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5301723147) (lf 3457359) (lf 103358120001574) (lf 5301723147)) (node (lf 1974465) (lf 7527136352371890192400) (lf 1974465) (lf 1974465)) (node (lf 12322920488879339945998) (lf 7379562419573154644020) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9224480056519836713138) (lf 1098987168514957382) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537345173) (lf 3539321) (lf 882803389674061874) (lf 10537345173)) (node (lf 31339772813337) (lf 7527091320773662916632) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441649815) (lf 8043708263219759530048) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366077) (lf 846770192460890120) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111123) (lf 109964249595948) (lf 891816087292264508) (lf 14698111123)) (node (lf 1564735) (lf 9297978754052024352796) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 765688908842614796) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 7453151215494289850380) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2885787659) (lf 3375413) (lf 9002812830075578630164) (lf 2885787659)) (node (lf 56628003266567) (lf 9297843639466133225488) (lf 56628003266567) (lf 56628003266567)) (node (lf 58829979623499) (lf 1080983764853276716) (lf 58829979623499) (lf 58829979623499)) (node (lf 1135039063399366860) (lf 107758515421240) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1224988445433233416) (lf 3211609) (lf 107758314094630) (lf 1224988445433233416)) (node (lf 102816485367955) (lf 9298140877041540218896) (lf 102816485367955) (lf 102816485367955)) (node (lf 1695889) (lf 8043708256622689763380) (lf 1695889) (lf 1695889)) (node (lf 7986896983) (lf 1062964968028889170) (lf 7986896983) (lf 7986896983))) (node (node (lf 5838921751) (lf 109964249595939) (lf 1098976173398753330) (lf 5838921751)) (node (lf 103916399648939) (lf 8043645190834743672856) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777879) (lf 8855419050058031251528) (lf 1777879) (lf 1777879)) (node (lf 9445872513900345131196) (lf 115454224302088) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663781805736280076) (lf 918841538447507508) (lf 1098981670956892220) (lf 85837127663781805736280076)) (node (lf 17248559293) (lf 7896107269240841109532) (lf 17248559293) (lf 17248559293)) (node (lf 7315726437) (lf 76972190040076) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 9002776796880513089548) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3473689) (lf 9002857861673805905932) (lf 1106053)) (node (lf 221207) (lf 981891934036115520) (lf 1098986069003403332) (lf 221207)) (node (lf 13490495621) (lf 918829986595848236) (lf 13490495621) (lf 13490495621)) (node (lf 16577781959) (lf 972882532805312532) (lf 16577781959) (lf 16577781959))) (node (node (lf 15944059559941) (lf 3547567) (lf 7453367392674450538516) (lf 15944059559941)) (node (lf 128654538793098) (lf 6641611572038928285712) (lf 128654538793098) (lf 128654538793098)) (node (lf 1679437) (lf 9297996778346138517550) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323242088) (lf 945860937725395004) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403094675) (lf 3178857) (lf 7231970447087142141994) (lf 10403094675)) (node (lf 11363716799950966136882) (lf 918817891967926296) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16309248211) (lf 9298077847537477845046) (lf 16309248211) (lf 16309248211)) (node (lf 13872528069060857626680) (lf 134148204068959) (lf 13872528069060857626680) (lf 13872528069060857626680))) (node (node (lf 48932092846089) (lf 878300893584719896) (lf 1062958370958917688) (lf 48932092846089)) (node (lf 68723570860077) (lf 783712100156801052) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825607806998102042) (lf 76972189384712) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056439) (lf 1062957271447273480) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 945832894541742092) (lf 4630618117)) (node (lf 1564823) (lf 927853678659469379) (lf 1062960569982451786) (lf 1564823)) (node (lf 127008023109831) (lf 900819985864507436) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 129749620351014) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 3490121) (lf 9002983966861419020308) (lf 112710479093893)) (node (lf 11142328850567594819598) (lf 8043591143241168617488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886871749) (lf 9298086850338686091310) (lf 130305886871749) (lf 130305886871749)) (node (lf 8255332403) (lf 972885278027612228) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182836931263069331474) (lf 3539313) (lf 909824986230226994) (lf 10182836931263069331474)) (node (lf 31339772698647) (lf 6715425574329711493144) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098997070428668052) (lf 7527172407557188288576) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16980599003) (lf 846758097832804360) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378259) (lf 900827138327379996) (lf 134148203970616) (lf 1946378259)) (node (lf 139100906021045) (lf 9297942725255005323292) (lf 139100906021045) (lf 139100906021045)) (node (lf 1567320846287601692) (lf 118760074313736) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 17249050817) (lf 1098997064119549960) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 108861718642823) (lf 3359023) (lf 1062930883167961108) (lf 108861718642823)) (node (lf 12953329809) (lf 684626311150501904) (lf 12953329809) (lf 12953329809)) (node (lf 57729259970569) (lf 927851479636181036) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722466349) (lf 97860763189298) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956871) (lf 3195219) (lf 118753161838630) (lf 9731956871)) (node (lf 32439284441139) (lf 7600959357463881646096) (lf 32439284441139) (lf 32439284441139)) (node (lf 16040714443) (lf 8043645206227906461748) (lf 16040714443) (lf 16040714443)) (node (lf 8389566517) (lf 972888576562495562) (lf 8389566517) (lf 8389566517))) (node (node (lf 10537312389) (lf 3416479) (lf 891810589734125618) (lf 10537312389)) (node (lf 3825655833) (lf 7084387477402337886232) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 7600977402648716738632) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658419772) (lf 97860293378056) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8043618171440365453450) (lf 878300895061114926) (lf 9002920938456868274236) (lf 8043618171440365453450)) (node (lf 516143) (lf 7600896313666168111132) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 76972189745164) (lf 1892581) (lf 1892581)) (node (lf 3416479) (lf 9002677717688710758412) (lf 3416479) (lf 3416479)))) (node (node (node (lf 5033385995) (lf 3506487) (lf 909808493555810324) (lf 5033385995)) (node (lf 10847144912192639614982) (lf 6862891436130552741904) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99739700883462732043010058) (lf 7379508373079091216430) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 115461539381304) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956877) (lf 3440987) (lf 972886377069330470) (lf 9731956877)) (node (lf 133603213598867) (lf 6641530511643681980440) (lf 133603213598867) (lf 133603213598867)) (node (lf 1974473) (lf 9298122882434240004148) (lf 1974473) (lf 1974473)) (node (lf 16577880247) (lf 118760074346584) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429659287) (lf 878300893047848976) (lf 945859281344233528) (lf 14429659287)) (node (lf 102816351084699) (lf 7600959361861928157208) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311441666201) (lf 8043708269816829296716) (lf 119311441666201) (lf 119311441666201)) (node (lf 1153060609204256956) (lf 129749620293640) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 103914386186389) (lf 981891933230809140) (lf 891820484533469252) (lf 103914386186389)) (node (lf 581699) (lf 7600977378459460927516) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1098983321835044876) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 846753699786588172) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 882782498953134092) (lf 1138823)) (node (lf 778263) (lf 927851479636181027) (lf 945864780378947654) (lf 778263)) (node (lf 47834058006599) (lf 1135002771930857516) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584161893) (lf 81370840555540) (lf 7584161893) (lf 7584161893))) (node (node (lf 42334217707533) (lf 3260741) (lf 891794097059708948) (lf 42334217707533)) (node (lf 59927477723179) (lf 7527055287578597376016) (lf 59927477723179) (lf 59927477723179)) (node (lf 59929625469003) (lf 7896071250339426730030) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200723048) (lf 105015977771068) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161207443) (lf 3244397) (lf 7453367404769078444074) (lf 14161207443)) (node (lf 134702859460787) (lf 1134990677302935576) (lf 134702859460787) (lf 134702859460787)) (node (lf 16443449555) (lf 7896071256936496496698) (lf 16443449555) (lf 16443449555)) (node (lf 2056315) (lf 765688905285599240) (lf 2056315) (lf 2056315))) (node (node (lf 84628054252196339615170568) (lf 918841536568459288) (lf 1062960569982206008) (lf 84628054252196339615170568)) (node (lf 68723839311925) (lf 864776894657429532) (lf 68723839311925) (lf 68723839311925)) (node (lf 120410617757850) (lf 97862910623752) (lf 120410617757850) (lf 120410617757850)) (node (lf 2023615) (lf 972886377069330440) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13221601413) (lf 3309863) (lf 9002983962463372509196) (lf 13221601413)) (node (lf 2214830105) (lf 1135019269370642508) (lf 1062964968028864594) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 900822184887795756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 105014769418282) (lf 16040943819) (lf 16040943819))) (node (node (lf 918820095555379338) (lf 3260747) (lf 1062930883168501780) (lf 918820095555379338)) (node (lf 1071961176664260750) (lf 7379517363785671557136) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15906480269) (lf 9298239972726016966702) (lf 15906480269) (lf 15906480269)) (node (lf 16846332147) (lf 1062957271447494724) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321931657363) (lf 3309941) (lf 97863514652722) (lf 86321931657363)) (node (lf 93696104730989123407855638) (lf 7527082313574408159256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 8855337980866691924032) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250203) (lf 81370839941128) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107127827) (lf 927848736091652124) (lf 7305793462074738245692) (lf 6107127827)) (node (lf 139101174472861) (lf 7527082315773431414812) (lf 139101174472861) (lf 139101174472861)) (node (lf 2105561) (lf 6980100104) (lf 2105561) (lf 2105561)) (node (lf 3162371) (lf 129749620686856) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133315338245) (lf 3506479) (lf 7305676346494193844244) (lf 40133315338245)) (node (lf 352291) (lf 6862873421732043227152) (lf 352291) (lf 352291)) (node (lf 12101532535098123517960) (lf 927853678659469356) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 110016824868412175078228012) (lf 972882534818578482) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11745222791) (lf 3342675) (lf 882808885621522470) (lf 11745222791)) (node (lf 63225878470707) (lf 8043699229632225706000) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405532717255) (lf 7600959377255090946100) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549861) (lf 1062960575552520266) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 3539325) (lf 945853784457363506) (lf 1237015)) (node (lf 4362543129) (lf 7896044216647034552344) (lf 4362543129) (lf 4362543129)) (node (lf 1108004270018969750) (lf 9298077857433082495048) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139105067245805) (lf 972875381952888840) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129505521677) (lf 927848737299611694) (lf 972880879779774524) (lf 51129505521677)) (node (lf 1564847) (lf 7379562406379015110684) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 882782499154460684) (lf 1925351) (lf 1925351)) (node (lf 3383707) (lf 76972793577484) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11476770955) (lf 3391803) (lf 81370840236052) (lf 11476770955)) (node (lf 58827026571307) (lf 7600761199080276983824) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410416455883) (lf 8855247898978539700270) (lf 120410416455883) (lf 120410416455883)) (node (lf 110620845065368920025317422) (lf 12818546744) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187981) (lf 3178845) (lf 129749620686886) (lf 1187981)) (node (lf 1089973376486105234) (lf 7379400274593406222360) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1728595) (lf 7379562420672666271798) (lf 1728595) (lf 1728595)) (node (lf 1112522164304265398) (lf 1062968266563715135) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14429642887) (lf 927848735286345744) (lf 1062952873400696888) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 9298059816646293913624) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564270233) (lf 8855401037858544992332) (lf 14564270233) (lf 14564270233)) (node (lf 1056863) (lf 909830483788398600) (lf 1056863) (lf 1056863))) (node (node (lf 103914654638221) (lf 981891933365026870) (lf 909834883042984004) (lf 103914654638221)) (node (lf 1630403) (lf 9298077833243826683932) (lf 1630403) (lf 1630403)) (node (lf 1941733) (lf 860280997248581652) (lf 1941733) (lf 1941733)) (node (lf 3490065) (lf 945832893065134092) (lf 3490065) (lf 3490065)))))))
set_option maxRecDepth 524288 in
private def p36848 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32c02f805d019a039411081d905b61834000800704ea20e43e288bb00660d8401680c3017201fc04084bd092e0024001911f097e11e4315912486c318340048001000e09d441f87d1115a10b441c87c51176219441b87c110f600b4317860504d218141fe802f006200b4004800306c23f34230841b092e12c425d8fcf1faa1f5e315847886c30c0c190832b064e18cc80b90091fea001c002833106c20e2c17046338e161c2429590008c5f00cc0178031005a3f2c7fc863304d20cac31746338c0618be38590248b2f22f44a088d885b700cc0168285018602e403f84bd22450a160178033006200b4003800500021ff493a83031fa60cac802904705030cc4359827305ca20e44a988648443032c02f8223044208641098033005e00c4003800300020a0416d860d04ea20dc41c87c10f8a23fc48b884511ae0a1c14285c70b9e18b431786330c6a18943d6869d125624b43ef87d711e6258441088c50f1a07a40f584ad0dd60e642cb472b9172172e4a8891c85b70b6c14081d9019603340728033005e00c401687fd018602e404085cb0c6a49ea2e5c00700060a1c42487d111824a021f4c95310710b6e14081d90196039410c8213005e00c4003800300020b6c13a883710721f043e2887b108a0a1c142862d06ca07a441087d7111a00cc1b3836500ba0394019802f005a219c134830307d10d9e30285ff24290b6e00380030002172c14388450f8a20e4139833105b50c7625e841a8503032c02f8223044208641098033005e00c4003800105020c743068275106e20e43e087c511fe245c42288d7121a0d9c2e385cf0c5a18bc31986350c4a1eb434e892b125a1f7c3eb88f312c22084462878d03d207ac25686eb075a165e93b85970b5d0d9e06582210432084c01780310012001c001828b072a07a440f88250fbe1f6c43e885106d60ab439585ef0ba90c7614080cb000e00041b3827510721f14422890d03b2032c0728033005e00c4016800700060c741ca828b0c6a1ff4061927f01711ff69419274863b076406580e5044208641098033005e00c40168009000e000c0f4881f104a1f7c3ed887d10a20ab4316828b06d61cac2ea85ed063a09a21b3c28103b2032c06680e5000e000c2e586070c260d9c1ca828b10921f444608033005e00c401687fd25024a0e7f983211fa54a06016800900064a0406143678c26181c14081d901ca00cc0178031005a0d9c3fe48238fa223023fed27504d2030c05c85db0bba181400f80251d7647e484c915102ba499c17e86fd02ee0d2a1b3c0e5006600bc018802d063b0c7406184bd23920c9c84c431d9fe6404c18e8fd285b700cc017802d10cd0a06065805f0446088410c8213005e00c4004800700020b6c3fe88230c1a09d441b88390f821f1448b890d250e0d941b3828103d2207c41287df0fb6258442882ad0bde175431286e90d261a543c6482383b2032c02e80e50432084c019802f006200b40038001104609d441b88390f821f1443d928706ca4a0a411c1d90196039411182210432084c019802f006200b4307861110460d941b381e9103e1f7c4b0878d0e1e219a3fec2db0196017c02e8219042600bc0188009000e00043fe8275106e20e43e087c510f6245c486928706ca0a040f49285104220943eb87db111a251442883e9055a17bc2ea86250dd21acc3d68716a50f21944228007000a000c17385cf05154a163fe80010196001c13a88370f8221ec16d81d900ba039410c8213006600bc018802d250707a441087d7111a219c1f4c22104260cc41b087af07d11ff6065860d03b203340728033005e00b400380010ffa22ec3e2883904e60cc4433d005018612f48c547fd8c2618342e58033005e00b400480030ffa219c940c497017211e493fc08124f712f4900527992a220da433c033005e00b400480030ffa125c23c9021096240c2423c60524011ff606187fd20420ff420d902b08ca40ea411c5cd0b96001c002800305ce0a2c43387d99282211a16dc0cb0432084c0178031000e000c00083a703d220943ed8851055a18b43ec827310721f14422828b06ce0b6c00080cb000e09cc41c87c5121a20dc3e0891d005e0e9c0188219042607a441287db10a20ab440f87df12c20c0c072802d0012001c41185d50bda09a293bc009000a1432411c30303b2088c1108033005e00b42e2860d0c1e18443c687a70f5a49dc32d47d9805e0e9c0188219042607a441287db10a20ab431688230fb221c441087d7125a207c3ef89610606032c003800300020cf419882d706320a2c2fa8843108a1f043e2891d107209d4306860f24f249ec32d927d8f5a1a7a93dc22304421d2c3a4878ca4f307640728033005e00b493bc497018649d613487fd8c0a4082337c9330ff905ee0bd817f005519ae33785d90cd549ce0be8179005505c60b98171005549c639b926f83961682936c0cb01e549ae1e883e881d7026c075526986b60d741a88b4aa4cf11042718442a4cb0464931c6c305f94986114822f0411497e92f9189093a467292fc4a1094e461292ec1c70396124a92dc79307fe10042705259a4b2467c2549184a4b3128c24e918ca4af12a48e05255845608c41045011a022405425391e8a02312a425290109f3f112422b84531f3d102e1fa840aa4a7494c81e84a72489494e25484a52071) (ReplayFast.packedGroup 6 0x461c1fa8457081e236c44e87c9123e22643e0890b108618148c383f501024004045910d1606097c03580250c0646c47ee862d21de3f1489d50f38e9a12ac32f50f1a4ea2262877c5ed0bb6197c144874f06c645e418d82fe88130fd420450ed923a254448550df87f218ac2ea50c98d621acc8d181252275428e3a686d8a143076409d509787ea104282fc0b903ea07ec11d505d881a197c82bc89d20a7250448f50518e9e1b627eec49b0952466c04090009f9f131426a91910c1601342164fcd8f9a24f436c4fcb8512210c3e0889908213f1613085ed0d66175430690d69c5f1bf40c0834896070a8446dc5ff235d22e645c8951113123262fc803908212316365874305fd2306085813a91771bf40c0855c914f0fec358810b0a1d214e3ac80f312aa255c3fc480b9252202a422c8b912a21fb2420c03f083520e60b386eb03421f7e38d87dd903224244a647778e6e1682319c07f017112b620084ac8c5f18ac24f865e895b191c0458490850b41c4194908285030ca418d906e84430ff425e84670835002608b81150475001e06280e5019a017402f80cb044200241428031050212f401680c3017a01fc016860504d200b41fe81590836118400386ab0cd60f043718632800f415c00390a0850300cc0188777050212b425f909a895b00cc016862f04d20cac25f84ac8c5f00cc3174777850200b401980bd00fe030c01887771c16426c2ff86ab04d219ac33483c10c6e0afc16987b7049a0fc23bbc02d017a01fc06182010eed1f46431895112751dde016862f04d20cac25686338d5619ac33486390c6e1dc43ca87b7057e0b4a317c6030bfe12b690c870b23190d9e7ee8836850300cc1b38033006200b484c828110810a163178285095a12ec016860504d200bc0188fd5065618cc82444ad8c5e0ff40168605083611840178031095a3f340038fc4895b00b4317860504d200cc017815902aa2bcc57a8b0116060f7c34684e108d612b446487dd10a60aa413c82be80130884065805f00ba033407280c500123f2a3bac68d09c10c763ba878f0eed09ce1929264801300c413980090fbe12f4016860507fa106c05e807f01020c7482684670e22414a18ec007063a1c4441c862b0fa2118482f483988ce428a18ed05b20ee18ac3e84009806600c40048003063a211424b84b5212e18ac23c88bb0f8a20e48929050908b00cc018802d017a01fc040905d212e23143e890508faf05d40d447d18bde0024001860d224a20dc41c87c10f8a245c42288bb0c4a43cc32b8478863b00cc01688c104d20c9c195800900060c7424b8e2f0fae229a18ec5ef005a02f446d807f0102231418e90c921be43b43e848c18c0617bc01980090006230446d84971c5f12d4902862b08f222ec3e28839224a43d246dc02d018602f4100807f0102484c8e688c5224e3f3c90248c1805a00cc46087d711b607d410081fb016643bc27185dd1c5e437c868823b062205c41328b3ca1df177471790df21a208ec188817104ca2d023ebc4970012000c89288390f8a22ec38584b50fae4612460c02d0bde030c05e820100fe020418e90ed118a180c46090dea1db43bc24f90ec863b449441c87c5108a1c2c8b99109053e43ca139c031005a09cc87883fd0c0a0c7413987df21e300cc0189099006600b4420c84104d20cac90b48418c06485a139c031005a09cc1fe860510820c7618e905508c2001c84f484184e61f7e25e87de8fab1f5442047df805a1f7a003c009000e00043098275085a22b641f8847920e22b2139c033006200b484c8273050309a4190918b005a09a41818007000a00048a8828121e109ce018803321324a0c24b80090006176c25a918b108e18ac23c88bb0f8a20e48788007000209cc197833122a2046419082fca50700cc01680c3017a080403f8081240223142fa86d1241e47248918fcf893e1f427e5c221019603347e58fcf0c5d172e2e58842a4ff1e3434f8961206b258c4954fcf8c0a125c0178031005a0024001828504d249fc81a832b09623f3c9418fc4a06b125c004800309623f8c81a9283a24a18ac23c92819072254c45d527f805e00c4319870b1f8d447e4a888b88c5f18bc1424fcb80ba447c7e583fd005a181420d802f00620a143ef84671fa21c447e347df8c0a09a429787de9f9700cc0178031005a3f2c812927b865649de3018268a23f017488f52758f822292892c0070002183413a511f8da200b4142862f07fa1814134841b223e1f7e0ac87dea23f00bc01884670e123f427eec951122d1f7e325832702aa2bcc58086570cb22c1c58487b30eed0a1614287de918f24cc463486592a2210a3fec2db117508863fe822103b2032c06680e510ca3f7446d50f3800e000c31682869fbb076401684bd018524660bb823a91b700cc018802d018602e403f808120a2125c01688db04d20cac19390c921da43d486f84bf0c6a17c43e890f2918343243e8c009000e000c14f8287108621243e087d1123a230432f84790e9e481246dc603114e43d2462c62d0c56447a453c70b21a121a63e688da90cb08843fe886910c921ee305842c90d300b43028269005e00c47e28fd906561c2c7f148678f8a2462432c033005e3f723fec22101ca1f7c0ec802d018612f401990f08fbf00bc7ef47db8f9a21a21b0c46120550b6e3e288a68443)) (q (ReplayFast.packedGroup 6 0x70a480c941120122f64a088bc8fdf25043f7467f92a619fa477c95311dd20ce4a888328f7f25443df48d592a223523c6c9690f1924564b6878c922725943c6491192d61e32487c9670f1924364b0878c8d7724e435d467f924e19fa2eac9110ba9242e48785d4906b24342ea483392161752418c9150ba920be48985d4844b20cc112482b9062089240ec8350449200e41782248fa720ac11241c3903a070a089c803022500563e980148f9f1f3c00a47cb8f9600523e3c7c700291f0e3e180148f7f1efc00a436b87a60daa1b6c3d306d9164e2dc85928a8316ec2a045458b7615122a1c5bb0a8513362de84cc89a716f426944cb8b7a132a268c5bd09a111de1fc847688f70fe423d447587f211d2287c3fb0a1d0df61ed837ca06b0f6481a48db87b6236a95dc63525754a9e06f92a6a5071004941528588024a12946c6cd25193f762008fdc91930fd44645315849e170a3f1c3f70fc5010e1fe804290830ff44204221807e088215fc3df057d106e1fe841a892b100424a448f8802123a246c40109190d1e1ee834686970f741a5438387b60e0a1bdc3db06f5146e201851a88830ffc220434587ba0d121a4c3dd0691110e1ff8442887f0ffc21f443b87fe10ea21ec3ff0879124620084908927100424943f187b20fc292ec40124b938be1ee8e2ea52704241729293027520564a48814a6273f6486d82a1218920b64168224a62300e4207530fa55a103a986c5e10dc921de43b88e9921223a243ac94910e94c2e2be81aea613228449f530782124bca863d0e9218e0a847ed53058572020c14b5303901a24fa980c0df01b600aa207c3f5081d4bfe2bc85c2a5fb1cdc3b84829912e20a297dc25103510df639c837c8d031a0c34085eaa5f30f740ba8344928f25244a352f7a5ee4be40f281e71e394be679e81e11e554bde79b8f2303c63e1297ac7910f2e1db2979c3f5007204e4956840ea5e3100c1fe8536886b1be421a855ea5df11a426a8442a5db00ec31952eb8afe0954974c7b50b850dfe1ed837ea5cf089c11781a8a5cb09542e152e38c5a01bc2ea8287122a212e444884aa5c34b7c125822f040d0b9613082e4a5bf092c0d448db8e720dfa3d9c7b311b540d63db83f0923701a442bc91b0fd3241c3f446b5a06a215a308c0cb056d0cf630886b5067a175413b87d512290e061ed8380a5bb0f6c39c8380a5b7072410452d98c8e022c14c52d78f4e1b5c3ac52d58c060c8c13452cda59a4b3a969c68b0d0e17aa967c25f00de0a22910cad517d6026c62a51f5a442482422891f49f970a847e5522188ae112c910502fa05e065c0c98fc6a05f40040c88fd0a03f40bc967901f0936410a967d02f259e126481152d188ae17cc20752cf893e40ba819c4d7092940be819902f094a406a966c8650fd94b2e93492cb06ae0d7c66052cba4d22cdc1aa8b3aa59301040ae52c782ee1572962c3db0d7e1b0c1c152c38942127490852c1806e104295fc227045e06aa95ec3db0d7e1b0c1be52bb84be01e414452b98d8214ca208c5f708213f2e25485f70c5a0fd412f806f006e3f2a450c90711414ade113822f03614ad630186e4901b241c40652b3807a09a2958c5fb0ed61b92957c3f5094e078c4648837255b228c407c889101d4aae25284a71e5d4aa62ef85e10e894a9e3cd8799057d4a961ec87bd04b60fc2951c5bb1196233c4b189330fee239c07882110a854a863db8772a53f19e41eb80cb05694a763d487250ca6169c3ad869d253725544ab892ca53319e432a869ca52f1eac1f352958bea1d3c32f529383662012948c19302714a3e15f808501c21242431c6b302121b643e882e68367254443141af835e08a40d9528d824a146a19fc3d5067d4a2e3e4889aa51300cc206528787fe014c0708442a50b020424752838396071c247526582f600ac0e2823aa40b258c42b482192ae2082893c1770361449634f90f5a06a232a877c7350e6617aa061c63f0d1d02fe05f8019018543b610c80f0a1bf1cdc3b950c98cf21a7a7eec08109253f3e39d85170b412c0e31d8668923f0f6c3a088db8d021e8a452c3db0e861e8a021c04308350836366812505f9082e10582270419210e2ea90ed0cbd20de186810902751f8e3098051085d1f264a987e2808f011c8d647c581fe02f23e0c899081d011e7b88605230e115c3e2804723360fe42f685ff235e126c206889d0f92247c31587c1106e196a3e0c5ed0c0646c47b887c5008e466c2ff91af0c0a461c22b83f90936103444c87c11216435c12e860d0da6437a41bc8430bfe46bc7b88605230e115c3e2804723360fe42f6849b081a22643e0890b106e180c8d885db04ca435c30d804b04ee437c19786b321920bf489d484384ba435a3e2c0330f89011e42185dd0bb2011c1fa83f7230e464425884d509211f363d9876c808f011c3e2c605230d011e4218f710bba176422b88db11321f0445280471f9e1252023c603080a14ec58184970b0246ac30191b110863dc422b88db113e1f3449e889d0f92240444d87c50fc622643e088d5008e040c864811b0a1e468a023cf710c0646c42f685dd0bfe01048d7802b0e9a011c2da8fdd00d207640c2815c9fbb0c0c19086d91f8b1acc89d4b0390863dc422b88db11321f0445285dd0bb23f3c24848db8bda103a421cf710bda0204800802f0c0a) (q (ReplayFast.packedGroup 6 0x19dc34e54439eee064c840544186ae0594a1fc6ed068150f6a1e91b90e1a4942a1ec7090e2246f2a1dc1e503ce3f42a1cc6eb0e2d47fe80f894923fe12a491a54378246047c11d5231a46240f424e920aa86b14442ac5253a4a6481aa19c16502ce3442a18c247073e1eac1ac83e6a85f085c0cd542d87b6072411d542b83920e02a14c06127854fe60b793f8a84f0c849d1542586da5084935542386da508643f888ca83f01fca0ec63d052d506e12792daa833092494f87b1282f481444583eaa7ff1cc49ff53bd921a4ef2876c2410ffe209c87641438286054c01553bfa77e03c2a0ac5110ab94b0696081e8a827012c13b541180c20682a07c64505315036392875a918b0bfc46286cd0b41502e0bc8344a81307140a38204a80f046417c54058302157aa01c51b0a71500620184010b3d14660e581470a32081425a859ea7ff09ec94f93e706d94ff613d929ea7f7072410353f98de60cfa9fbc48327eb074c2d153f3836206bc0a98170a7e300840ae4813902607a29f7c7a9048219549f6c09b21454e169c288cca7d7207446952af81e64abc0f653e9905207ba9f3c87f10b14d3e0dc8727269e07ba9f2c81510054f8e025860d24cd4f8601d80b8a7bf0f4c43e87d306d6057c16a8348a7bb029c9edc7f511454f6645e87c6a7af219c44d53d58f361dca9e9c815111e0faa9e8c61708814d4614b82930c8e4d429e7c5ff04d14f3693593cb83de4f264138892a78f0334078539783724e5a9e2c1c5038e00aa9cbc399272d4f0e0b281a0a783072c10453bf8cde20aa9dec92b0d394eee3c8834aa74b19e406588d311962004430892b253e4e9407853b98f221e5c3b953b78cbe4ed63fa8924a7674bf42938206a7631eac1d1938aa73f1ed49cf53af8dea1e8a9d6c46d275719f426746c78d8e1e8a9d4c67d05694e9e12692daa74b0a8434e53a3808209a29d0c03701554e7e39c8772a5ff1ed497f539d819619e48515343874a4d0a968d2d101e14e6e06580f0a5431ce4950539983724e5e393836ca72b18f414a53938f564e46935875b271f24a4446538d8e6e4d029c5c249013e4d629c4c14b027e00aa9c3c27b06d94e164728542a24f15d489342ad909e0ab29c1c06101e54e0696c937f81c20afa9bec14f035d4ce60e59338a6f702dc0ab8204a6f319e49aa537781364dc29aac7b126a94dd640a87faa6e708649ac5371819609ec078929f240a1fda9b7c46d0b294db61f3931903414dae939834aa6d3034c26853678caa428a2d2c7430b494d9620f93638de605bc2a153278cee4c9a9b0c0cd09a2114434f535f8bb60bf29aec0cb26b14d6e01d80baa6b349ac99880f085ef1cf40e682f707054d5e1068382a6ab4cdc9a9d31f0d394d460ea85a2a69f1d6c414c82912bd4d360e0873106d94d2e0f792af01e14d260ba834aa68f4cc4935534582ce06829a1c7ab24d54d060e585a2a67f19dc267533d8e4a165299dc87d20654ce623f85a2a5df1c9c4aa867904f624ac902887d25de0ad23bec1d50e86168a350c79d0abd1a6e350877d0d354cde12193358f6249aa999c75b0f061a72998c7ff11254cbe93582ad10a22242996c66326571b7c3b653298f7e201409c5327819a133a992c66f01e54c8e498869ea6431cdc2d1531f912a24da98ec7bf11314c6e05086570559204e4108812a63320644495317883e1172977c21906d94b8e82f80f2a5a3232c3fb52c384aa15ec2e152c181ea4abe3378824a53321a444f52978e4a164a948d29b0eb54a3e11a81b0a513228441752678f9e20ba876d0ed03dd43ce1128910a14703c434e905f900224da82ec0cd01e540ce13c836c92db049436682fe8f8317e43e0496b8076417a4b4c40125dd259e12f92e292cb1004819496387ea417219ec25d0679218e130886292c3100494748398ad220e24abc031252125563d4929892a717d485149518bea43ca075c24101d5252625192c2928312a4960493d80664b423d9c7350f6518461eb861092730f4494b441187ea1042499c3f52511242601c92ae90f70fdc43d4837807220da140c32705010b8613082e087d70f441f542b587ae0ad2144c25f05110a2e12f828a850f097c143447d87f211f2483c24924d910a61fb8428885f0fdc217434187aa0d0213bc25d04ed09d612e8274856f0f5c15b447987f211e2173c26105cd0b8e13082e287cf0f441f343e587a20f921f1c3d107c523ee1ff9266881b0fd420648978072102a286c3fb0a1910ae1fb842a885b0fdc216443187ee10c2284c3fb0a11142e1fd850a8b2b16e42ca44cf8b7a133a2c8c5b90b21207644b881c912b225c44a4887912e221a43cc89710f1218644b886090ab225c42a481b912e206a400c897100108964848224904f242441348d19212234245bc90911f51ffe48487fe9113242445b48199212206200ac88900291fd644487f48fd722243f5486d911221b23e7c9070f9d1fce48387f291bb241c46e4931926624c2467c933119d22d649988b490bb24cc42e48519266214235dc9490d7521c64a4887091cb252447248b3929222ca089c957022524a64ab895491eb255c47a487f92ae21fa427c957109d24364b1890c8fa7258c3e948f392c623ca470c96311c1232e4b188ca90fb258c43e487392c621ca493c9291279240e494890291e324a447841c39282) (ReplayFast.packedGroup 6 0x1c949c854f38bee53caa99c6b70e4e0b9aa98c3b711b554be9eb8624aa5b014413a552b8d5619aaa70c07109425382a94c5cf0a1d549e2f2829890d7237443555258e6e1672a91c63d0cd1548631d8490aa3f191c249551d80e2128c053551b8c1a012c13a551986de0bfaa88c0710c565442a8bc60b08a2013421652cf8c5a0a8496755158c1a504aa89c3e90f8554462518478aa1f237ca86c80f0271542e254840caa1317642eb84d5087e541e00f8490a8370ee4a0d55058f5e0f9c73b8716aa071f4c445550184864f32a7fc0ff017d53f61988e84a923044435c850ea0a3527c4884f19832601a2778c01105cd3bae1c68c249cef22544a74e73848e0faa738c7af0e2e253c44a83ea9c471ebc1f54e13874a311a704c4a50821013e12e8073009e00526ffc5830a1d37de3ea88a29bdb17341724dd98dc60f226e4c7bf1009328e3cd87950ee109b61ed83dd04da181e17c82fb0036176c134426d9bee501ca7e8e29164e0974181831b1c4609b47368e051cee375473583f500721ac40858e3920a238fc49d893f0c5a235441988a10a1a181c30988c9081e14f4738849b088a10ec26a8e7284db388c18d83031bee53eca0394fd1c522c9c12e826d1bba3acc7478e3907f61ac48288e41127618b4419860d1d7509b61818b2704ba0fd41368e131b9238243588e390e9e37fc36c862d127620cc3068e1c84db0fd43ca864b0f361dbc18183dd0e163bac3588dd91c72393474f829f0e9e4144651893b04da0d5461d4dd980723764828893f101a23040f28dec99470f741ef83d919460d546454e23860653eca0394fd2922388c7458ef11e2a37140c894fe9bef53eca808df7290e3c62a7dc3db07ba53eaa80d5011d0a1c2c7885501a90e54046ea540787b60f741909406aa031c2c6f854ff88ae4bcaa7ed4fd0be217e475d54fd87b60f74a4885f31e2a53ee361832305f5524616a949106463b02a7cc01b004a02f2a7bc01f017953d624b80bea9e7425c82b865ca9e3228484b4ef182063bc2a77c5bb0a1953b6025819100c54146358905084db2c9c12e83db07ba0f6461a8c3d04da0a0c41954eb8ca6428aa74c01b004a03fc05d54e78d8614e2a49c4b92925539607f94dca9c718b44a854e18b0611eaa6fc451296553761ef83d905a5215e03388570c49536ea6d8033005e3772a6dcdab006e3652a6cc60b0c491ff63fe84789d5736ac2288eaaa907520ca6bc8490fe65212a6ac35719fd3bc608583db07ba38a418086c31de1534e03780711c8252ac75754d18066103c9458066a99f042470254cd908e20baa65d2752993226420754c79f9a22aaa62c03311461fac1ab8068a9871fac03454c186ae0d7c61a4daf8892115c6d754bf90ea200aa5ec5df0cc952ee46788e6a973175c2ef8668a96f059ca1c94b58fba0672a59c04d00d152c62f286e4a95f01340c88068a9230f6c1ee8ec12922396aa56c06f014d52ae1ed83df0537191c045829aa95323a448854a78c5a20caa52c5df0921528e21785cd0a19528643488aaa93f16f40698224a93b0b6c3e1549b94ba0d545305497a4ea21eaa4ad495292e3c14a4cc70b1df5525e388870d1e29525673d8e830e123a2aa49c63b1fb9521e1ef83d90d5603fc169547fa79207b2a3dc19700d149de26a84ac9c77182c2144e3580f218d423d4e2d80e202aa715c399187938a61ed83dd1c4f049436683009bf718ec3324dcd8982106a6cdc3571a092c9e71592771c6a2c9c6fd832b1c752c9e6e68e391c4e38ac93b823707b608b41ee8129164e51fc19183291c5238b41b28d9b035206441aa8b489c771c2c71d4b278252373471c8e271c5608dc1ed822d07be0f646cd81a903222d5c593827b162538e61ed83df28f1373671592771b9a0ca4a3d8e3a9b9b37347159277045a08cc1ee83d91c5a38e4a3f832b1bf6080c0f08b9b06aa2e7aa3fce3b1c5651ee3858e349c730a8c14e8e391c4e4cae1ed83df272949de93b8dfb265638b4a49823707b608b41ec8d9b035238ac0c88b3b16720e24586532ba4ee521c1ed822d04660f64a3d947f0f361e5499592b2a9270f6c1ee9492a90f37ec1ed83dd291e38b4a439493862a0c2471d8e2929231b0c17d5487a91637346fd948f1c5a0784116823304060f64a438bbaa91f522ca46c3db045a08cc1ec947ea90f522c1ed822d046638b4a43820317720e245cc548b8bfe4acaa43c3db07160e846115277a4ee0f741ed94071c5201043cd879507be0f6413485d90bfe0a5471c8e27290e52263b683c4a90f192c71d879b07b61e54716876f06161d3c1b28ccca90b01bc0555277808249daa41c3650c5a4b3aa40c455081d51fe10283c2a8fb2eec5dc838d178551ee1ed83d9078951e603f8292a8ef11443059475809a10baa39c6790d39512e2b4944aa8e30e7c49c546f87a61c9c486546da8da333c1c68ccaa8db0e4c1cf8d18a8d721cc44554698f624d661249358a8cf225448a46c78d961b1aa32c7270eb5518e3008840a8c31b6c36f92d2a8bf09540bb945d8b861e442af545b8dd6159438953ab81a64eaaa2cc1770355515e025803300d24a2c205545583aa1d0c2d05453a6620faaa28c1b90e4e0daaa27c6f302de0d02a26c3ad04f64e62a25c1670dd615029a7c5ad269d512625f866aa69f0e649a75447a4e600ac1758348a88b)))) (q (q (ReplayFast.packedGroup 6 0x59c624d8410acdf06041a54fe99e3e3fa42288fea9113222449a52299f7e48542259228aa5b184ca96564582425912b36c243074a24e2904d247207612a490453e983764fa4a0641f3ac92168a0f8c1f1041e07ca0d1c56f2629067e0d18211033d59ae2bd95d4acd315bcaea566790ea57c2b32cb7506be34dab31cabd06a22ab2b30c7af26d92976b308a5b06a22972b30c35706ba2aa2b2fd65d198e0d5c5a2565d86ba0d445a9565b86ba298ab2cc35d16e1546618f9518acaf46e47bb8457231959565c8841f17194db6123936cac7b01f4b1e56538caa352ab28c6550cae357a42ac855126d1f7e37687df2851593e025961aac9b1834a8d836786ce1892a35c7af048e51aab25c3e71cee1c6a7cfc6d728713e467d98f9f1f213e9e7d38fc108923e62099c6d70f4e03342de82450e2e25344a1881911a20894a37890d033a0684267810700ee1c94098813300b2070e0e187c6ac9307540e583caac8f01542a78440ac8b0dc417f5643902a21d44a395f1033a0c3438b56418f4e1b5c38b563f8dda0594879556f802e55bab1ec1f9017158ee24d8932ac7320fc42387e2ac6f128c26753458ad24d12b1ac41f262e150c458c8e1116158ce1af8c48a8d75104a3583e6ac630d54587562f86e60a62b16c35106b630d2b15cc310ca630a2b14c41f0a85589e8238fd3061a3fcab12c72908f5588e08c82fcac4300240ae561fac26252a8fdc45108ae47ea925c70b24955876a1b851a815b1bb438d40a9815a000c054561b8066019cb0cd28b1265585e34b871b2c2b251c497561392621a5ab08c8a12b2d583e36b835b23015836b06839f070e311ab06cc3d0726314a806d00d0936402ab05c49d2029582603f80bcac0f3194620838d189537266e4813aac0b00cc22b804b2a36580ead78066ac031acc08482e6aa5f54bc20655ff82125732afec9430e2d1f061fa87c091fb098447e54838546520aa5bc569296d259e150896692cb18fc4b249638bee258aacfc06f2b3d55fe01c957eaa771594a9d5429848a50a2977c39725dd4d76124935c90c70c34431496187be2582ae5c0372afd557e2f995caa93f00dcaaf4eab87ae527a6d7cdaf1d554eb606993acabf709249cd428785420a1aafcc17d069557de1d09336a8bf15d4a2f5451873251429a1c24326854f0612793c0abeb0954893494187ea250249ec3f5127957ce1e283cd03920e0aacbc5f32b2d0a1e037862d050d52062fc9480a80b1bf4a0255f18dda0cfaaf7c51124dd48ee91792430b0648eaaf6c055087957ae1178229040957a631f8494abcf185421f55e580a608ea269c0d30cfa134aaf1c60d04e9578636382feabbf091c0ce487782de1bcc1a682d70a8221dc9fc49a7934e17aaaeec2430492091c52a558d8932160cac685b5120223629b0c677019a224c44887ff11a224c49b080f2abb71a142f555d98caa1ea434e55d7819a19dc26855d584b61ef42e155d380fe0a62ae8c7930f321db2ae7c24d07e1573635982e4ab97112498855c988262bfa6ffc10b1bfd571e360851aab8b1b0c37255b58bf618f4ada52b18bf64ac43b585e50ccd570e18f86e4aa53160ca9494e0ab832fdc2098becab7f0c0cab355bd804a006c05c40018002103aaddc413017952be01894aeab7304a429c55b781fe4bb2adac76b0ccd56ce01082fca5e700e4207889903660424172944125e556c63e48806ab5f49e43f055ad80fe0a5aad5c7eb115d37362fe803f1b9956a63a3866a85970b2c05e54a784be17bca53535f82320c849af9426ab4f0d64ad2c19d26320f9aad1c0ff0c6556860ac80beab3f0a740f380aaab3b0fd4a7190571281566e012815cab3304640ae53dba12e4f6c05552af84824abaacbc4571265531622b94c4ab2b18f414c53eba7d6133a0efc4a7006e077c07480a4884f140c21387be8027160c1fc94e1117e208c434882f0026143aa99c1df01d254cc05248fd87f2563408888fcab27161c2c290f2ab23046417f558f8c7a199aac6c5832921562e301832904d156263618119064a0bfaac3d48527b61042ac2c713128e243aac1d27511aa143428585cd08da10a2a99d55100cd4e660288613085923063589303118123f643487ca91ef0c0c9d1404f8d66203c2fc83f5061a20dc08486d9047e06eca9982e705ca16ac2c9839902ca23dc47e8875110e2074a20804f2731560624d862b11b221a445e889f08f6000c2084fcd9f9a227aabfc49d212d55f62f082fcaaf70c0cabcc605008a09a2a71c2a129c555de2f2851aaa1b543445155758116191c24a55738d860bfaab8c03502160fecaaa8940aadf007c05c40cf819e03443df556d8d56199aab5d5432ad3522c10255678c064acaab2c36f0789558e1b783c2aac3550c93d876caabf129c84b555d8dc61dc2aadc13926074c0c36c53a981a64ea2aacd28d0a7149ee020927aaaaf05349d15555a55a04d2477c56d11de226aaa9c10b0d62499aaa8c7ef0fc9553e3d886770492553699183eaaa971fbc3e355498f620f92991d3231121551e08d851aaa8b0464964528d88064a32aa1c5ff274555062ff953f864e4e8aa9ec63b09194f363da9314a6e716b404e82410f520e949b993ccaa771bac0b387af06be0fac447881511ca251c0d095398a86114438d55378e8607541c05535874a0e645ab53918f56) (ReplayFast.packedGroup 6 0x5a261ab9688a6d319f49b454818066520228bc73b0a2d59be37e966eab2716e4ac953eb8b7a4faaa99c02f2a65109e1fb8426af2f136caf35795845e1682bc9d0972f2316bcbc7c90111395e360f1813b00220292bc5c08109720302bbfd77f2ecd5e26315862d22155c86b919720af0f5dfc99a57859e42115c7fc57838d1e576a793cf2708923cb2915c457089648aaa9dc2472a755e0631187ad0ef55dfe98f9758aefb5d6c628577b84ae0ef481a577980a2499aaaec3bd2ab95606ac09490ae1f1ac436c44df86aa2d42061c4df01854ede0b881b0a447482c91192472e1e3ed287cc04d009643e2053c62d054201bc9db80a6aeeb5dd45ef8c49072a3462bbbd4c116254c8e3d89323266d5dd6bba83a1071630fabbacba107122f4abb9c2630055340e1ab8d02ac635304b184d27837606e469354b586ae52d2bb8c88310ba4ea2bb7c24706be5d9abadd75b17520e245ed572d86be5cb2bb6c6e30ed95dae13d93a8aed3188c34f5633ac662c52b87c04d2e1d5d9e3d883eaaecb0d541af8b4eaec7112c815576184ca19a2bafc19320e15d7698f9334aeb70e841c58c44ada30df4b6888daaeb31ec434e575787fe0ff423457558e4a06ec2d58592abe317ecae252038c7e135c246487987a61bb41a882d7122a21e444391ffabe2407e10b836a9293407c8ff89490956129c90157538ad650a2ba6c56b2e995d4656983ab155904ce1ae85690dd6059c099400f801e10baba7c05104ed5d36030819e8fbb059c3ee9438ae970564105563580c2188c37581672c6956962b495a4ae9304a40ce57478af25752ba2c2290b855d0e1c8839317d120a61d58828adbf5b7c6a554718dae1e9c124835b28e25d0673b9438ae7f15d40d6573d848e08fc53c573b8c6e1992b9cc35f16595cc6b988b66acc7598c1ad835d14c1598e556835f14b52aa6b31835b06aa2aa2b45c2e92d160dfab39c6ed06aa592aa4dc0512ce52af6a4d835f06ae2af2b9bd737073e0e9453a573795060e7455d5735823614c2b99c96d2b1214cab98c35d199d5cbe22494d8ae5b2bf41aa8af8ae5746448d68449230d5ca624c84a720611e863d09679823a59e2b25c7af2c953f4601780311fa15c9e5a9835516e1366e1af8d9aa1ef013402590f6ae4b34fc1af8b7ca88f57e4a2356cd8b765b32b91d72308a611647bd5723a39211547c35721a3c2471422b8f82ae3f009417f5659acb23362b8ec61508755c6e12c85c28d1f175c3475719803e005c9398056ae2f48dc24c9214ae2b0c248a156aba30241c418691329a17059c0b28d0a8e3b5aac38e49e793ce0d6c1af899693cf279c1ae899aae270e1c1ce839f17b956960b395a4ae230d7c1ad8b3cae1f17ccb0d56ed8d865bb2347c5d90d1d583e2fb961aa7930e7cb0743e784860e741f393c903d15c363118fb92e174894225920eae131b0c95a570780fa01ec11d5705802e0064071570380a610fa8fac6eb083e47d42a1570189fe1502b7fc641052d5bf6043823aadf715ecb6a56f986360e0ab7bc57d2da94b860a692e0adeb512cb79c4ff28a95bc6299853b0d821b92b77c40307fa14c2b76d6a90a6d5bae22b8f2892730d7c49c56e9803e10fab73c1bb044920a639285ab037620a29abd45526a24d5a639c35718e51c66b0a8718adcb190414a56e391d2224ab70c6dd2ba15b7e2d58d46adbb195432b8ceaadb715e498a56d9807a18cab21c1650dda590ab6bc8d111255b560aa81ae87cf090c1ce83e6aa73032c60c536d8bc21794347493982ce1bac2b582470f5e0e9449c936d111e23944a39538905307b441492d6a96b059437694b4973b2e745cc838b18452e761ce838717395b4e27f88e528955b460e88296accf599c40156c9ad920d22b67c88506d55b36375946eac3f1eb436b86532c3e1c52b65c4130a755b261178382ad8f13fca2556c580760572b61c6370ccd5b060e483b505d20dfab5fc7990f261dc2aedc6370cd11a2634495daad5b144c2b796acad7b2ea41d28c70ac174754b0591caad77007401380c0ad730d64ad256b787562e7a28bc51724dd5ad6a3095d08ef71decb4356b3a35e461c2549000ab4b091cad256b18c465a9aad2c131073a5692b57c2ed068d5ab62ae855902fe10fab55c40307fe1562b54c4030d9a17aa4cac9950bd55a9e1aa80ac8ef71bac47089430e351c760bd855e8e331c743bd8718a3e73e6c90e845723e55a96255901ca70b034c0b79384ad47059c9b6482d90fe20b29c2c41f0de64e12b50d6a106be0d6c58656a196260d74612554baa9602aab4fc9450e2d52d6a5a871683e3028409881f08ebb0dbc14a41f18cb216b40f888290eb95a7604e8ba0ad37009401080e2ad33158ca02569782de1502b4ac4f10cd55a4e1d983bd05fd5a46b1c952cad1f089c2d05385a70a13429b7c3a123894c5e0dd936e91131eb431185650d2e222498b568d8ae65012b0bc7ad2c2d5a1e2b581672d0d5a2e1178348ad130594af847c38f921f0a409c13110255a1e20f96858dd6150a4a2c9291289204e11f881303395a0e11785a2868321d41a051f5843a13427c8d1f51f215a0649c938f281959fe0048182acfb1bb41ab871aacf74f940ce5679824208ea3eec7dd0341496692c90071ff2126c7fe56778ea61d3c8db56758e922432609cc1306be2c2ab39c6130861)) (q (ReplayFast.packedGroup 6 0x3b06150911490df47c4150911a87270e4c4374ebb85263ace04196fc9d5f09049bb4e8f942200aa4cfc99f005539b61ad835f167d067e0cf8e5b848e4f4a4fac9ed13e65a1c4fa4e4182225fba705d67f047531067058c65071a3102705c3a3071234b26eed6312eed36ae2fb85f30bf24942642c5e70bba1992641c5d70881303e625835f162d0bae175834493f70114302841a938f544c13a47dbaa265452171c26b0f7d0b865938c831cb63aec6d58e6d0c1a012c1988277107a1f6c4fd89c705c20b8c08486b31c1649ec76049c7938e39b46418e5b06060c1cab38ec093f7271c71c8e41164e3aec3068c831cb639b41988dab009609dc41e87db190a0d9474797c31d820c1cae649c7964e3aec3068c831cb639b41988dab009609dc41f8c0f04ba0f746ee94db29a627ec64287cf07f2271c757827b29563902642cebb1906396c6428e6c93f73774a6994db164e3aec3068c831cb639b41988dab009609dc41f825d07b60f744fd87cf190b0424705927b0e163b02184c30903c22ee2641ceb31cd9303e593879b07b61e541ee83df07b239b46418eb31cb60cc46428c0f07123a3cc279541064e49eca44584f9b5639b411b822d07ba0f7c70581a903222c8a759cb2707b60f74713826d29f6501c75994d31d82382c1fd810b006a0c4c6d5932984ba012c0c89328990739b4593823707b608b41ee83df07b2320c646833106a6396c59294070351613601a81e10155612e3068624ac630f84b1853858cfa4e12c24c62d0cbd611e12f806f0f7d611609c95b100d15de612e9778af9b14fca3b5463897a518a8ffc0ff27c121ce3d586552f9a04f2287c6b10a1d21be1a882d70e4e1b5c439886f062d21ce439887d23fd610e3ab87830d3161060e5983f849e081a47ac0cb277d238e47a88e2b07b0f7c34587a2839f074c0e7583b92be1d5ac1cd78f0b6160de3a195eeb06b0c8c1bf5833affa3ad2c18c5fb0cc960be39d85eb090e168a35fc6bf0d8249bac16c1d50e860dfa4afc95f112a49aac15c5973005607e20085fb303d073e0e7802aafcf0d5cbf345a583aa169239dc73b0e7e17aac14c5f9293d5286a50842ab04f0c6c1345825807a02e2c09c5bd0b72604ac11d80303c622fcc10c9030b61607e31d85eab03b14446bb581b806e600c45c840c88fb16f42dc80790c6a11f2c0cc77d2ba55fe6c0397f9301d605ec088eb4897312e404080bc8f8338ec93a87c0b02b16f42dd85791ac1604e4549275117a226423b80030819600e2de85b93005604635885b90b761422c07c5b9301d4a662dc85bb0d624a64208580f8e9a16ba94cd2990a11603643497fcb01716ec0c9856d2ffa23544765809a9425ff2c03c5bd0b7218ac23a4e3b8b7a16ec71d580591e215b2c01c07108ed60062cb97fcafff078c2d857fd8b7216ec085850aaff711dcbfcd11f11fd5fde114855aafeb013421557f390ca01d414481bd0f7d5fc62fe84bb08355fbe35c82e4afdb18ac23d57eb805e019abf4c60d00962264a6292792825599e08381050212599abf3c56b0fbd5f962b5967caa3f022ca8f511d87820c727a8d11d224611447a85029a08240a42288f2aad3b027cb4e57e398ba1b5c613540f8df2157a854c375281d426e85d909b093242a2364c6c90d8a1e8a2b0c6f50f461b242b057e1894e565abefc23f04822992beec6bf0d7a1e8aba0c2490f5e5d041f541ef84820eb404d81eeafb71ce41c157d984925f5e1d1926aa7db09049f657d5828e055c9804e7b9cf608eabe9c6232ed215acbe8c7870e355f3e1f5821d111e2054a08542984920d4c9e99428af9b1e0c3ab54538492514abe5c7872ed15f2637585690e352116a8e88452a21514ea2980f285b30b6419f568582ce15a4b4257c78776573aa08c24528214c6698c97668913122427057c58f0e1a7abe1c3292acd561e2549586af8310ecb8e97bf8c2e1e8abd7d46d2f5d5ef633b8679194d5eee2b297a4af73052c09f83df260208ec0e39388af6f0924bc347198c461c64bb440b5816a4afe127857b029e4afaae3c53b2b8e14cabdac05308795ece33c9768a57f4afc10257b1849249aa775c6230cf23baca2d57af9a820e1c69557ad8cf20adc35a97698f5a5da2bd5c27b10bd5e9633b87ad0c461a7c497893511ca5e9205ac57b01695ea606697a7a8a603c2b0ac6232c2925164a28756af4b23448fa414d8c461c6a05ac4f3049e57542e193cd097a02cc05b80b5029a06b4bd28170addf0afc16940b58f2a02d24b5c1ab184e31241cf8c5c835706ac66783a319c506ae1cd83a91a8102d6b7780b5016602dc0b881ab12d604fc98082d2addf17742f486e52ddd25ae059896b03555e962018532911319dc44457a38cee5e1abd0c6eb0aca58a29a3d34701e9273e4e7802aaf33175c2ef8666ac2b5e6434f4eebac2a1a7a611cc231dd630c29f4c241075a026c9f4579f8c861232bcec6390ccd407e447888b10ea21f480f833ea84b096c97f53538dc60c7299ac38904f61ec433c9335056a084c10c9424a66b2164902887f11160db4107933490bf4ea49d588d110bd04f63d8935307c904de09e8005026d25ae05a896a8b2b11b433b87a90ca6169c3928697126a22dc46885952f3708642675799ac2a1c4aa76c03129d95cf6122973cae130c8cb84554586425512b57c6f72d5d) (q (ReplayFast.packedGroup 6 0xb144bc49b582b21b924cdc5310a661b8c0ae4979a91a26d427e89b5142252345098a190cee25e43d6899b141624d44e4869c941703343ff88d101e24cfc04e846d142d266e1fe83ff048a266c2bf84689393195c4e449b592f25294278948d1426286433b80cd141601844cd80b5136a285450d93ef1391285612a83ff0f6a170ca2f85632f4a2852a52c979143252345098677019a529407984f10ffe282c49a9768a94b090412289b5016a266aa50c9350ffe03baa4cc7b525853ec62c18fb0a92b10042019524a91b1a34a464a17942e50044da548d87fe100407084e0a90708bc1148206a8fb46cc22b8f72a803072ca00547ba41e3e4c8fbc45123ed501e25f8027003a13ec05e53ddaa621ce419287708eeb03843ba53c3aae625b40908776a68f15bc9745329849a0eec103530f849650b2970c5fb0cd14aee1c694649dbf12a424e8ede986712c461952b98c6e18e43d1524b8bb252c28b2d24b248d457e1ef80db011208ea8adc941006e4f728aac5df0929453e01c840c81b3036406a8490a0d717e42f991ba85cf1acc1734f618be61834a974ef186ca3bc41444f05899e52ec2a04f01a61e04da77dd4d7259d3b068de8ec120113bde025947a9dcb0abc7234ed5809a0fec93a87bf0a0a51da2e6c4a90b9a12ac8a74e99ad3a2a3273dc4d52bd9397e081853d0a35391ea8b88ad2a3538a60458647052d385ec0288aa9bd3021426c848e9b6f56aca5945cd895645a42e684ab20d614bc295916b0e124592619d50909aa106c00b8019294a10fa2e6cc33003212ac24b8db722d61804294852308363d848b285cd22bd36de255849713f6119c70b4c33895638a461984ab22bd30ce25584971b6e391c6f485d90bbe128c25584970b9a106c00b806522aa10fc26a915a80cb064c08583fb006a013422780648b9b064c08583fb006a11142309155009a019629f8c330ba6173421788af101e1fac00a813501220192619c193021600d4026853f0a1a30cc46f4e4789563d826f4c4ab1bd2457c714c52322d6147470bd1650e1245a26f4c4a30956125c085915b092612442c084c509aa3d848aa8cfd1b6f45946c9c46713f533f6026844f0a7e52842854c33901e1fac09a809d00c92f16066824307a216f4bb3954f11265b9c5e24bcf84aa05d40d84bc5912224c444988d10ffe1ec412494450cee03342f784cf01e218ac04d80910cbe1cacbf6492584920e8404d93468ebb4cc4077414d8dd615940a6462f82ca52fcb4445cb853e197c2e592ba8c1f0d4c9e14309a5721b92171d47d2e265d0c5e8426f85c609bcabc82e085c70b8c72f8309280e385a184c2e31cbe38a409494fb0a690b8e593822d046608dc11c82e31cf60cc43ca832b1e0a0c2474c879b07b60f741ec8ef70ee21d446838cfd06be0e2c5aa92e1179d0b8e1848e99164e09743cd83db0f2a08b411983dd07be385c0848ef7040e07943078e4705364cac71c8ed51e021dcc6f483f900e20a8c3a98035079e2f3c5db82e30fd9183e593823707b608e4116823307ba0d943078bc4884f1d4c31743cf80e2079c25080aa861308dc11c822d04660ca478294991cf509be5938237047208b411983f504de3c049958e47079e00dc03784271c2e0c24181875d1cbe042473d93291b6d1d7621384050eb90c2621384050612397c3aed4fb1c5214da184c26f1e020f3c0478427291a3a649958e4706ca109c70b83cf011e0f6c11682331d32080c1844427879e09bc780932b1c8e550474c829d280e397c1b28b27046e0f6c11c822d04660f743ae43cf879e49eca4a43cf84de3c049958e47080a09b472f83cf1d320d94593823707b608e4116823307ba385c73d81ad06622d240c88db6879f10141378f011bd2522cbe183270a7509be1378f05079e53ec72f43cf884e0f3c723826f1e0a180c4928e9906524aca492cb27046e0f6c11c822d04660f7414f83650ebb30cc307c3311cf5109e6f4803709520f3c723826f1e0a17dc21381d90c1e3a641b28fca8c1f0f6c1ec83290785109e15083db07b25214a4187f51d32249419498490e8e0f121e7c3df07b60a6c76a849b0bee192c20283f5164e09741ee8e391bd200dc03883cf1c2e042421384c31dee078c5d88bcb2b9609ac98e442787be0f6c14d8e39079e08b41198204879f3b541378f051dee149c77285832b0109be2fb83f507b60f741ef826f1c8e0a6c76a862b093638e46f48037128201c444c88a3113e447c407892708f6544477d8e17079e0c0c18683151cbe3a6417d85e50eb90f3e46a862b164e09746c983cf04e2397c7148ee50d62042c286970f0b12109c41981390dd65a143a5860f295109c60d9825d0d66042441987bf04e2573277dcb2704ba501c72f86b31df509be13784a51ded09be1378e5f0d6617dcbe29097006636dabe2c62d0bee0fd4593825d11323bee419860d1df509be31685f7080a0fd4593825d280e38a41368e171dca00dc037894102161ac444c87bf10ca20cc1378286aeef0b5c89956fdaaf2130ab3fc6c7060153ae3d494eaaa03176c33240f581425402077c0ef042603d2b18c7ad111e22444a389312f8a1c6aa89c3d502ca2072a6dc22f06fd534e0669468a9571ce43da941b077212fc3b9542387164cdc0dc9422a913213c42c4855854e215434c53d380964dde2f9845729a1) (ReplayFast.packedGroup 6 0x28eca8486230dd656124bdc4010932188c91b4979a49a1124913497189ea50041fe83ff145a293c51e85a713aa19643efd0272499162e372858b0af2273a2c5c66d1272101c37283fd0802273c2b7858b132226dc4ba89c31382252c3118061137e3ee47ca8fab09ca12644de458b8dca273c2b7866d1272101c3d383fd07fe100ca0081590fbe26642c5853913b225c43688979136a09144c2897b12fe260c272970d0b4e25f24dac6e507fa0ffc4ce89ab134a26a4311970d09ca56142d3950892f350042c583ff08021f7c4da8231138a19c42708a45134a25fc5208a230cf2188c03089df10720d7c4bc49c5a8021f7c4ec89990b161b4437289c512e256144e989850c4625ea4e9c0cb13a652344bc89a5148254ec51149d393c2188c4ed49c5a8021f7c4ec899912e22712076c7f701d925c62f485dd0bce178c20086eb134e26045258a25135a25c24dac6d1049e009c00e8207040a26d41c2888d017a24a43ab84e5148a19544e949dd876a4fea4ecc3d107a60f5c4bc8a11298a27624ccc5bb0b7229223efc6e50e3e1c9c3928a052d8226645138983149e27fc31183570fbd2716a00858b049e2434445892b136a06d411881c921e6271492d89dd2f8e28424eed26b071a2804bb48a06938b26940b38a40936b4ca41038a11070a49aa2c5c5bd131626745168a2512f6289c0b387a70dd619dc06682450e4a26d448890f311d22344a25858b099d26d61e883d72059262e1fe83ff0806262c4d6841f136a27144f2806113ba26124f2c3fd07fe100c4d589dd8c465c342c1921e938b0ffc2018fa10b063e724dac6e51306293cb1a89a8935b17a42ee85e707fa178c1ff8403134e26045258a4900c2188c7d8970c931717a42ee85e70bc61004238841f134e2604525897180c2188c7d5447187fa0ffc20091f2880f0ffc20084ed0f7213dc20384fb12ea25ec4bf940109e6068c4c1897d08e22602203c4f709da1b942f480290046177401385e70bc600741ff8401080e273c4c8899d134a15bca0084f3134e26a44cf8471883e11b42d3921a880f13b437283f307fa0ffc2008403139e15bc4c589bf148225c451184f3280205640308a391486169c7d48faf1f423cf47c9847108de140c2808421084600e42039266931710044c589b7280205642798a27143a11b42d390a51f5206448ce498b80c2252c37289cf0ade10044e0940109e6292451d846d0b4e3ea24a5c061019a09140b397a1264a239a49cc66d07fa0ffc2008403135a2714a00815914a214e44da86d10af215bc5198a4d1272294c27684fb09e6291c4c58a3f083e01842368f9a92731bac37287ad0c461c4c4a6894b11d224c4b438a47291a43244f2466d83b224e44ee866d147d277637284f5131613cc27884e5295215bc50d49d186be59b249cc6e5139e0764013801d1272030606084f5017124e6ae585dd0bce55b42b7857907fa100426180290046009c00e899f143a28ec4e887a7047e16ec0b386eb127225e450889dd07ae4a941d78a030e4e06e4a26905110fe28e448984ed2a1228f24ccc40108062662ae5c1d90cdb125c2ee85e707fa100433696bb1291536e0df9296a0a319f482854c583924ca2a54c6e5139d51fe3c885c28dcb51fc201856307fa14cc0aa85310bd2177412a92e90dc951fe2b1947f0ac600a41fe801d080614c4299832b02b951fe9e689b4a6df1eaca294a058e4e1c9450252f1883e4da234fc7b10d3d48eea3f97b083db090c0dd81eca4631c943d58758a447032c9f75121a23e2264ae550f783920dea816c97913b5273e1fe83ff1f22273c2ee83fd08063d7ca1385329ebf0d1c1a28f498f225d124fec2e9068e0d143cb94da939f5604bab89fd139e3dc42ee8f4906623d7ca13832325e1273ebab89fd22425604bab85dd0bce0ffc200840321ee273c81686ab0cce5254513923b2b2e53148d1919b0b0646aa816c5e7092e1aacbb049cf804e00a4011801d2eae273c1fe8401205a28b491184970cae1f149185223aeae40b41ff90f722420ff42008a1d24464dbc26153d7afd2565a911c3fd07fe583c911536f811e5d5c51685dd004e007407280b929522674122936f291a25e451187b106a65ea29b7c0e52baa0b4a816c0270052008c00e9757139e44842ee83ff0d220b3c1688a1112f640b450e936f017252a44ce8353235a46442f9959727ae53629b7c3fd0802130a816c027003a100424b809f017a40b481e512187fa56048c383fd2eae00a401180270bce00749b789791422276c4e78297224209ec50095ab875e4a929b7d7570052008c2ee802707fa00744e7835f133a06bcaab832726de26daac0c5dd003a09a2a92c5f72c7540b624d902caa1319e433b89dd291a28e2a6bd61900d152fe2c18e34a963184cba754a9aaae06baa52c3291d1f49ec105476f8f2e1dba50bc2cd1423285c27d8e8f142e13d42ee85e70cd22842747c0ff142f25e41698023003a00a40138a1709e63a3a50bca170d56284250bc497142d409e9138449242125e6161897894230ff420084c3129228424ccc9a90b4a266280dc22707e1286e5298a47135a2934b1a8a32936b17a42ee83fd080614cc4da8530943309341df903492f30b044bc4a17804e007405e4a1587fa0ffc2009027203611248184a1382ee156a505c2010a7127260ac853892f3))))) (q (q (q (ReplayFast.packedGroup 6 0x48de3d4865328e548d6098967aa44f059cad3521f8ad25a8a90dc6532efd4846065881e90530904414472bb0921cac71a51f58ad21bac1ae96409ce705940b38e72a3e709ecbb8944ca253023c10250ef80aa5792864c5ab27d1429604e90eca1471ea436b835b0eae4e3caa4509b81364d62828d1d3093e479a816c7b72ab9409e5268204a0375b0417489db944a276a7d8c6770cae5e1a7d7c24d0f6e0efc0e593b324e13eb610e81a09f530d541f14fa18f5619641d19680859701fca0f82cb2a453e76a66842c9f3721844a749958f52194ca0640ed819a059c030899501d93e3e2b785c30452505279ed5d901e603c4026802f00e201a4aa880aa9e3309140308eeba5c65da2739d639296132161939578986700c478c4a538c2a5efa456c8ad2a5929461d492d6803b0074c17473b803a1cea0e7c01d039d293e00e97d4949b00749e24a4b803a5ee2524c01d26d5291e00e93b6948b0074bb94a43803a5c62520c01d288d1a2600e8688947f0074b5a4a3d803a518251dc01d2711050e00e8142947300749694a33803a4fca340c01d0d0128b600e9264944f00748774a25803a49ca0b8c01d02e105ee00e817a8057007401545eb803a17aa511c62328b5101e2d384068e271a5c3c38712880f19dc32987a90e4a101c4ae8754943b1ddc1e34a1b806e102a50bc2330f4527e62ed89f8942b09241f549a9874a26a2508c7ab25751a7e33c869e829b1eb40a64a07893a606a4f7c7370ed90b660b482d893db1ebc4f746f58dea27b24c8c1cd13210bae2bf8bce82f305e41754a0588c230ca501c01d2601013e2dc804e94030f54b1f49ff806a5e324fcc5e12dd927de2b291f48ef7159c3bd49f586a2590a0f8c3a903e127ce1f0972c93df0d7cad249ed8bc25ab24f3c35f2cc127961ab975293c30d4ca3549df8f5e5a9a4edc797069127662fb865a93af07049ff4387813e195c851434d870e0d34bbb49d5806e52124e9c347068a1e444e7c22907e10a0e141833c84a7094c81a49c9afb60f0a4e2c7ab2fb1270e066945293830564102496f84921ec44b749bf84925d9a4dec56b2c6926deb6d84fc936b08d415f49b384925e8a4d6c1091b9126ae2d581ec935316ac91849a78a9a11024d2c7bd2db5267e3d486550ead267634382be9337093c102499983920f1410549978f2e1e441d7901b06fd265620f88cb11c213443c3962893230bcc1c1488390a2220a4c5c37f06f61914ad649858cee25ca4c1c56b2d612606040935a92ff00e40859555081d25f61cf8bfe92f3184cbbc49638066258a4bbd5dd07c525ce3d8954c92e325c47bd8451239125c622584491f0d25be9b09766903f0184a294819848e4c64aef48118bf2103a3e1c45123051c8e8c1918b08a23da2372cf6b08923dd2336c44b08ae46522f4c4c309f9179e22b91288bc70ec4ae745dd8066535a2c5c3b305a513ee3918721106911c637683550e2d100e92f900288031e5c3b843ffa41e4084250920081eb06ec2d483a101e90ff63e1806887e71eb431197e683d705941ab93e52ea500a6123976680473e4c7d084491f71007601183f3292a17a42ee85e707fa178c20094990f6a07ac524801d0af228944d3802909f613b44c084f31482018451d846d1f523e3c25384a5142a501c7d640298bce178c01183f3293217742f487b503d6269c00e8579144a292c31183f3293200742bc87b503d62894a4a8a4907fa100401484f509de28ec520846d08e23eac2259200805310044c089ad00c23eaa00ed49900520ff400e8403279a266a0f5c3ff080615bcbfb85c280470fcca4c8022804f0ecc81a40238a7a162c3368997102226440f588e111960fcc3719495135200a4011802707fa00741ff84030a6215e44ce8971133e16a437289730176027481446e588060ff437185310af2267437284fb09de26ac4d2867723e907ae1f99495135206ec37180290046009c1fe801d0806207c29c8531025215e44b8899f0b5207ac1218241142e25ca0f5c5e90bba179c2f1896f03d5162e40c881107e625e440a888f0b1625dc50b87af1ce5162e2c5897d0f5e0d7c1f5497987e620640b3897912fb28444bdc3bd254925e637186e507fa100c1af95b92bbd25de1af977b142125d62f894c710f520663368811003a00a40ae89b30a7a0fcc01483fd0802100ca4a89f72b8e14e42bc86d113da20644bb84fb09ea27e44f784ef0c4616a44f9846d246520664a589f3291a13b44eb893913f1204633683f312f2265c4ba816707e625e429e86e5279a15e44f68811282225dc27d84ef13f25e044f9481193da204440b881911c224c44a689f509da27e43d697d292f30ff420186e3139125d650c89e692e32674a4a84f509e6262c27289a492df26540148023004e0074050809b133e13d44b949398f5a3baa336c3032b01162e11f824512e911bea15878f2b9d0fceac083fd08060fcc0aa857b0a65101e46888b708da5e6c99e43f38cda24e4203858b09f252a42b783f3136e270c31189c307fa100427a8c85137a194cb8b924c87e713e412c87a70bce0fcc1fe83ff0802100ca0081590a72276427a89dd0da260c4502897112f225bc5128a27143a169c329909b249a489c908923f246a186c30f955f0a0211bc9444979933225f432983fd12f2188c90a497987fe25ec4bc497d8dca) (ReplayFast.packedGroup 6 0xea45f457a585e60f12a6ac35f29a95d965b496851a89427e84a976516d13c7678e909eadf30f24b7c83ccac5f021cb1757a3851e0dbcb8b83488e835f743a04c738af606ba591cc7306ba2c8abcdc6490bd55e360438298af0b1eb438d538598fe331c678938519e90e4e5a98b9507262d8a57ccaf906a22bdabc0cbbb06a22f1a3e8c7d112a55dee04083472eef1e5cbbb5697ad2e3aea76dcf0909323b6aba2d7450ed95de695c866696470d4459157638c8a5d8abbbc6492e2d389e7138538add707fcb7541d186360e0c0e881cd14895dce2fd924b0ccd5dc633186612e2d40660fe9018ad83007cb6045558aaa52a2bb1c37505295d7e6a086d7199d5d5e1498295003217641345019a74607dc80c5753a07640fe385903eae9f5f7495a55b3a1de1102abed5b304d2005c00d957d087d56ce2eb85db2b6610faba2c7372f3e2522923d7170f4540662eb94a29e4f406479384572ec53ed67da920b08ae491aa74d4e92d89406680c902108a23c92ab5c22b046255aaba1c12700555cfe31c873d0bd54ebe9d786f90bd556bead78068ae5b00f4b0452878b8215bcb5d47418d9214e217bc2f707061d042f5516587be294c94350b5a16a3d040ca8fb49e5350f48b24f1da05e3c740ca8f28ae4f401c7fe849f20055c663a69140adcf5b9c959509fa05e3c8284cd0010e12401284ac35f06ae340279dca53087d3ce679c90991e7e112c84f4f399e72115c2248f3a9e733ce42289094ae2f1bec37b85eaae270f7c146837302e208eab76c1cf0b4556ee01f95baadd753e405e81832e0d190e32187a2adcf1764ae956c1804a060ab5dc23b1c16060cb5ad4370a715ac61b983c2ad5b0dcc0439594ad2f0dcc11d56418ec61da43d14fe788ae3f9a811d0231e5e115c822563f86a233fab14d0132c52402aa57c3ad16e54c0e1158235295e06a2914d641032e58fa8fdcf211ff2112c7fd455780aa155a690cbe7072a34828f2d69723ca47bc38691e0a3cb1c2c38891e49f4b00dca974f55a60604ea7a9c17b2bd9262e0e4898a9ea348a48fd8f9708923e922f3cf511eaa179c7a94f558892112c7aa41ad8af606b23e4c7c922fd5a9e050809f14f55a8e04d8bdeac5b06940d3823a92e325c4b1691bea03b40ecb75901cad3b5e148025697a30245f43849178ad171dc43cb96818c32289a4c5c07f13160a4ab30c0892a41594603e80b89a0f341c1ab8b72ac8717fcac750b5832e064485a56419e6e06547c1563f8322422ab1dcf672ebe45e23e4c7c923d958e6118822b040d57feb1c95ff17bd58e61d183a117e958d601f84bd2c1158b68e784571ef958a622b8f22ac3b1d94bee5619897e13f2affc3ad1a8157962a7843caa5f17cca974841897a210242bc04b0c1a215a64ccc9906be2ca2a56d707017903f608c802a81ef03f407b823aa59b4b34a5655cb83920812adcc231046a049aad2ca270ed931ce6398b20ab0f2c3c5858b1516324e1458d4c21ac5a30841aa8c24ab0b008428d473b8e761672460c1e30bea23026cdcd9b2e4d56068d281e31ffd55fe1af8b76aaef1b1c17e49c1878a27041e4555d8c8612522e5c62d0b9555560aa832c83af1cdc0eb55518216078c01a93e9100a04eaaa6c96d0efa4a32287c5f50c560fe42c186b11216175445e88690a1d54d60e8802a8907120c2cf5529a27a042483e53d183a2073401545578aae4f42a8cc089092554361ee8175047552be0a081511405265e17483af132d51fe1b7896ca3e351fca0a51db8f4643bcbcb51d584aa05dcb9f51d1947237fe50182be8f9342448e88f89100e1fac45187c92abe472a3e4c8070fc249d43e491e32f9a1c248ed852323e1201e02684512a191f267c487c92a320c4c29491f08f9301143028805100e23543e494af083614a428e91f123b647a43588dff09624752a57c44508c652bc8e855198062064428e81390216476aa86c191006201a2a84c5810a354c462fc9310a9ef0c34aff54d7906e4ab440854bf893252faa66c73907661dc2a63c17b02ae57aaa62d4c518b631543298c5ca98b59446ae86591ae51246248848f0c861682a54c6c92c39528e877843ea92b17cc207548d8d865462280c5010dde1502a35c61310654c1e2fc9306a8c356b42ec92b2a88f1ac4a53541f8be655faa03c02505314fc600b93f0a8035fa449e53ff8542561a9c4c32327114c1e1869306a7e71faca5953e9a23e2354a9453e5ae1e0cc449d81b31c814d9e464889903660424aff835726cd225e01c950d112d4f16abb8494a76f116403495b102693c0601c8f00a76714fc3f1450fafda0044287538f804a146a9c4c6030d864e1e17e801b04d14dae2f98039212d4d9e46480392a1921e63d68878a6c3033433b9366a67b0f4406689c50492540a913c247244d20b641693869cdb39b45b4835d19a14ca60ac932891831d344605325858a2ec298cc2cf17c14c062f285db0cd14b8e00b94f6a4e7013493940ed848a03b296bd53515f60e3457e49cf8de65a5a4cbc9972d160d243c789cea5a70ca4c1a52bb9ac215a45bb52738a7e064c085856d11da49d446a94a2a4cf00e424c840a9de31acc2fa874f0c5a1b6449d886503663bc22d2c5f9094a1d347e6841083ab07543a1953706fe38a410685a489cf139c16952658f724b0a92dc2b50f064e1a91fc7ff01e1)) (q (ReplayFast.packedGroup 6 0x4422c70d331053e63847b358e3861a44d2a79c03729e5638622b917cb1bf5a74af29331054246e422b8f76a663444422b8f4c942b285499895fa811b0d1c1a29717046a18ec04658dd846a0232c6cc3ad0742341ac66cf211ff200ccc668fd8949f08ac5278204b19b1834c6657dd8d8e5f7419658cda00a54bc7fc5209abd60d1281fd03f24115f4ebe998cd094e12a48da58cda00e1294801589f868a1bfa0e8c3c903a20f3288bce6d313e427a805d00b222e0a848e55011a022402c8e584ab238d0c2e185831520c9581e1ae8b7298833104b035871b1b263342529870b1b7051c0fa90ef005563668c691b50932467ac6bd17d1ece45cc86780331ec1276682b89d8a803402c8098fdb28023c8ac5bd8b716e60e5c5ab58d597024da459558d3a35a3dc422b91869237246c31258d18db61b7c2f558cfb19e462c22c8f68b19f114c22a8f74b19b462424f9184afa746348c484ab1ff14b5e96b97d316e60e2c5b258cba9a62c62c64c4f7017e4f3433547458c8a1d12c63c09b1e4d6316b3c82fc9f1b11647c6405580aa11a2c61c55709c1630618183cc85230a4415f53818d1a4e043ba58bfacde10ecaf68617069562f6a9195db057d5846a8d9605107e027cb08537f8d1a4dfac5dc3470aae0d12c5cc4b501792676147899cb16f0e8c1c48b64b16b17fca9158b38f46294c37f58b1ae2e0d1ac57c0ff2c6962b62f985f7237162ae01980391e695fde840905b05423f1abf7d7ef2fee401ac54c4bf29fd629e10094feb14b2df432a8b7eaca7594c6a458a3897e02fac50c6e30a75627e18d8346ab6356c409b589da88a43d687a95d6a98719543d490c8912f225c451800d2985426684c9008b1370804a7452d1abae03349685899aa9a14c2b7fc2bb2dfd625e4488931312b195434d5893875219544cf929b0d3562467b9874d1eed623e00d851a824304841c047bb8f76573abd7d67905fd0eaebd78d4107562f7ac46c85d102d622e4a3814cafe71794bf957af873e0e745fa52a9a5521102a36d46d2f5e338aa0bc7af282e4ea2c34ca39057d2676501899cad035744b4041cf839e61a2c44cd450ad22da21bac37507892ece33c8677176525f64be8cd1177e0e94675497d92fa352c1d58be092fb0e744be52a9a552294abbec7650ebe491a17bc0a1055507360e682f6aeef07fc0fc823aaeb71e74bbb530d8bae4c32b95c2ff26da5782690d75b1a425df28cad71f0cd5100e92f8403232a12647fe5183a3065caa3bdc7ad0ef56216c4285650ad62c6ac43c5fb25721d7c33358358c7e123208ec121023a60d417d4643a6da5f7231fc63f0c854b3631692cca97b0eb41d08cda8d43175ca5e45618d421582c42cc590ad22c52c41cdd509523a128cad25f1ff1460e8c1918b088e46528c1c44d08a6460a9c9c7832725616ec2d8c48a48f0f7492350b1a0720784858588186360d12c3ec79d30f961fe58b856918c161f63cc86ceafe7176c33357a98f2e1e6430c571f8bf61d9495c8668a43f1ebc90f56b7ae2e2922a80c5e52a0158ae3d589c2a6cf0c349b3533d8b7a4cf284dc3a12135487e1af921e9de30c2c7784fa18b4e3e82947c22b251d292e1258a4a97735b74b154b9d97722e72ab5d7a92d6d2ee61cd8bb8a9af0f04ab551f18ade47c29ffc03929ad26562d3899488e31ebc2384a238f5a288a4fcc03727fd120e2f289f883a7074c24154cd8f6e5332a47d541291d48ee18d836f0bb61764b8f8298809f21b40274ed5848248ea4e3c25d138d18be1ea862e8ba7174c76a4873874621cab33c25f2fe5569e12395a6aa6f0f54b33446f876211ba4c1c7b113054f761db93dc9df70a8477d4e41aa6e4a32435d49110d63902a64c7bf299161ee5b3813117bd61e6b8b834ab0ef2dfcc3ac35f1a8158fe1ad963eb0e70d6c1a88d0096ab0d7c1aa8b54b0e3126c8ce586f9ed212a47bb586d89464672c35c7a70dae1c520bdc17b0ab9618e5de8ccf074a338a9d7d3af0f45617e61898631849308eb068c22b0b3617c58956b7b0b25adc62947a18f420be2c34c089091d619e3a68fb8b0bb6174589586584860faa709c38b1c25618e1d28b98b0c31e643b9585f963e0e34588585d963e0e94579585b98ba0e945d05859873e0e745d543e58dd631620a8c7af07c905060a88141005527264e483cca7a329349e840f783f203dac2bca532b654a0e9418948b0ab17c442b5853839e167a046c22f011a2892c28d7a917760e8c5e1584f872a2eeaa07c2e906f52ee61c483a1177115862b0940f0bd51be637c8618b06b0f6c11d405580aa05dc22143678c1a0d9ca8a583187464cbac17d5ff03925ee2c0dc31f2b894f469e883c8afef3f9414f8ff6af8b191414a4bddaf8a2f745e8839717d157968c68ff9054244224bcc3f712f1403632287a29fcf3f9c8065257a1de579411d4fe78946495a78fc2a3053e3fac7f38f1e9fd70a8c14f8feaafdf5fbc151829d22255fbe8bf82a1220d5f6e79385e705423d42beccf4d05423ddabead17f1fee12a48b956e99e4e3d44151897086e75d8cb7483db14a65ba41b994a285c75f141714bdd87120e8c5ee57d3a5ae2c22620cc411a360e5c6a557c587420eb41ca8d22af7f015c52656e9852a0a4c2ef96e8af735ee46a083971a315ee61d183891a555356a6a8b4d06aa2d9abd4c39b074e) (q (ReplayFast.packedGroup 6 0x64acd42fbadfe1e8a0abc39b071e0ea4691414782ae051c015412185fa048417d46cb8bfe4e1a17cd07122f6078c7fb41198232588c36582f8b2031dd416956d18c7a5b449ca5303a6061e8ac7fc7b50ee158fe2ff94b92c7e19aac7ed37f05a5613e5ce8cc9309e309297ec7b525f963ee04d8c28b1f3027c53a58f78af214ea15ec2bd05a563d66ff82d285af0b5c122862e8f3f1e443cf573fae7e0e02b55c0cb0c5d406e80d96aab1e311a42758442b1df46dc8d587092365639e55e809d13e501562bf825509d601540d858e197760d7c57b56df99b20d7c5a24d538f0604f25f4d6df17c12f966a98be517d1637eb2282049aa716a42d68d5297cb169c5f2563f8f6a58fac6dcce70ad22cfac69c3db05f1541e3c895070c2e23ea7aec4491eb9633e29897350a3563362b592d6b10314e42b7954cb0c7203c09b54038ade500ac2dc2452739607e0fd98daac2f1bacb0b405380a6038ab9ad7350a7556c6ad88068af7f25b429c573b8f5a1a72a80ca7b17be5d045f7515fad82457a08dc53b0a62046c96446a1aa021a842fd981f2e761382b62c03b2d8a566408b837aaf0337dca8a4115aa8a4b2408a8348aa430214a9057518ad6159458257459a7e35cc1d28bf2adc709cc1068532ad4f15e423444018f221002b41d71b09f959fe8ae849d1fe958fe51387708d971b2ca15562983c24102a97d63100515466b719684a63f4c7cbb351d1a41e410424e923285df0bbc8e855078f2e1e749d748f587ae23d2a75c09d01dd52be33b94eaa63f4c7c34d547d9f921274843479f8f2e1e743cf93aea8f718eca8c411d823a0bf2a03ca530bd54aae0fd94ac83af00840eb500d86ba4032792d2ab1f2e12ac7925401872a0eb4695522b8fd201a28fec3131f4f3e9c91591fd08a2485a981c64506f2501cb3f52df940658b2910c09b2f01484612a87d6a22f50f415191e4a0cf1c343889046833f49940cf503f8a5a0c7280ec3270799406e80d8313060e419a80dd093060a452a7c9c4dd294505c60b892de998758fc6614f1fa6060afa661ccc306aa333a76dc1a52e0e4f8274cc1192bc1067e355819e94173a6491047c38f86639c57e47c3874252ba387c17d31011b961b8834489171534c59419f8dca067c3dc82d1059e0b14245844509e613b438785c1141625243e198bf1b5f3d4479384ab095251ea3e1c4ad088a4b2c6ee87c32fb63c7c1948327142a15342a38c0f2e8a0f249418204981f0f6ca2a9834942b10ec21e85df2a0d282e6078445213e62fc7938f511cda05e4b3797db054612b44b8911706520c9c18d97630dee14e41a296830a351c3e222870f0e461f0cc5f8f511f2212ac254920f08b23e4a3e1cabd013e3772391d01d0e463cb42298f248e47115422c90208e1f111484f98ef2cde62fc7c89315311261fc1af98f089170b1416787b90dca067c16884f309da13dc35294d52c6658a4b88966507ba59bcc5f809f04c609940bc870f129217043918329064e0c6c3a08539068a0d1c28d8a2509165c5a391c9fd2f7e1c8a387d6652c66027cb888c990f860e1419483271e3a40fc5b3870f26b91f0ea6a971113fa4c54391d77528011b9627982d1007a02f4040807b003e02fc12786a52e5a0b3c372819f0f721c8c3e183dd2cde2854b5098e112e2282caa694a9068e4e343cb81f2942b13cc168803d017a02fc12787b9033e1b9416782c50d4a007c39187c307ba5c1c132901b0636509ca4147c3ae5a00f405e8081017e427c6ee98e112e2068cb7582e11b5e3b6a391c4f305a202fc27684450f72068c21e46e5833e0b4427984f7059e0b1401e86a5017e02f403e824f29aa5c44132901b284e0c6c103419f8d56067a1c6d7b9189230fc1c68c5c86e757fcc2d419f89e61ee41688691059e0b1450a8445319e595cc6984ed0b82067cb4e97d30f860a8cc31866d06e6637a336c7230cda1b923e1cc4b162e305c54787af2421067eb2b98cf05a21a4405f803d2e5a02f403e807b01025e24c3887c328fa5d441038c4b162e2a3c09487af00c2067aa3ec2012f8651f23e1d8cf31a61114170918b1ed2495c3e1547da8fa62ac4ec8f7908ae46ea50ac2c5059e13cc50a84f709da5f4ca974e99ad4e3a62a97c2d10d22633469b8ca515aa31546ab87af04920fac06580990cfa224c44588d1240a134415a82b70c2609e415095e52a5e46e250ac2c5059e13cc168808f007a02f404084f730e20b4469b8ca515aa1ebc50a49d98e9a2762c79c2492ce55efe930820924aa5efac78cb2b16d22c043d780cb213563be567835f14c963b601080e32cf10b8e1718c22b1d71ac44ba58e9a08a1c2c82456eb817e02f400f96eaad475a8c5665677acee46f43a891b4b0771eacc1d58e787462c22a9cd05d2a7203ca4c5d47913165b62c70c5e7053e3d42c6bd65705465a72c31d17d22e63d9c22b98d6aef72e841cc8c3eaea36384b2b4fdd896a18fc7ee573189523e4ab88d7112e615cde5bb835d19bd53ce25494f2a037406cbbd500d961e0d4458649d993b21042456c8ad273129e6b9b975114f10eae1d598629c7338e480695d2b0df61bc7905629959a408e1af8a62978f026c4f9c9f3178e0d5c57e4f1fac523c7c811501b807a01fcad696d928f2176480d92b2b1cb38a426158cdb19a4012505d7c314156386c709173053e) (ReplayFast.packedGroup 6 0x482c5d48b97058e2e9c4d889af261e01d61af87ad0dd615a433c80cb048a0f5c0b385bb2ede50644478893111620544728225121a0684a2580750b1a043c1b4805900ba070a905c2c7174e059c1608b9f058629c4905926d0ad20b145d488192e8204a4368960d174613ac90d8ba4a4db0b041af8b9ea4170b045cf835f058e2e9c5d08567058629c41608b9f02ce504440a888f137e0b145d442c98f52194ca2242c7858e2e8416484f717510b261648b9f058e2e842758ba524162e8c90dc6772d1e4b82905c2c709e22e822b9c67724350b261638ba10ae65752163d26d058e29c4be78b9f24162ea41648b970cfa13b45d2520b8cf2482a163c56b05a22ea43118679172e54bc1638b9eaa5f0d7ca97526da4da29c41688ba90c465a92936c061048a5f3c5cf966f17360fcc4f28ba9102e0b24337926d172d5f3e12280610ad61ebc1af97cf28a55a961668b9f048e0d7c4b9568f819a09141af976f2c6f5dfc44987ff11a258dc078530fae8e2e7a970c4f914e1494e1678b9ea4170b045cb51558c764b82806c3470d8617aa17dd0a905f50a2631682888d3f5d7434f4f8f860640320d2c1a524a5292e1ee82e11bba620a416c79330c106960d296a52415092e1e980cb1059069625384a52079052e2888f8f0b861e5cb474083834a052c09f824b261e007c0418a4b22a94c3e14c829714064c3ab8fc6c9275e146ab00c30d2c01269e25f92e30bf65864a2494b92e3e576c4d384e0b23f12eca95591d886e157a7d1c4551f45646e01895b0b233646467f8d3d1a7e346437687310f5a4ef2c8cc3d507a233fab94cbf314f62fb44d98bde97d32bfc2d68b7e97cb2f945f449e195822b4c4f08a6e9f47111c7d14c3b87e630eab29d6530cb25ca2c8bcbed01a62ebac8ad2d90985644e8749611239563364b898cd1f216446ad38d5cb0bf14ac261543b8cf21c62322c645052d477e93092db1d7542c68ef943b2161477e845900f03c6477ac2ac6792f0d320e641841ab09f130418e4c4f989e309a221c43f0ae6110a061c61501855dee5ff865517f95ca632b8d54ae3b15bc37f55a78f62569ab5ec0d505a2312c62a8b1718c6091cc2883e2810f38bc0c080870475313e06a82d1199e337459e8ce119be091c7d84c4d989a5eec62756818e9a5c3a621cbef0ad22bfa5f1c2610c16143a5ced6bd18a10e46621839117ae0e245f14391872a0e8468e438f973a0e3c1c8984eac0700c4c2a4e2b9c56314aac2c76d25ea5a02a9ad6032a29342e36284c296f356142214b4d9a162de40b78b4caa4f183413b46c593de55743b640d98c7e036230bc5510c2e1b1437f4e51853a0a8c728550f8f021c528e8c7b52e35110652984408b37012c7b343ffa3a25ca41ff40898112166c50b54bd80e25fb29eac62d11b5490691e90370956490297dd50f114d4a2e8bd91eb0e16479a8aac1a5001258b4a9a8ebaa24f17fc334459b8b36124a621cc4d174a0e2c621437792e2179c14e8f26810f021c1bb95272f5d0946b3c971c81ab03fc06a814f04a257ac0d450579b56415c90b85f52429415e2f785f1243130f63ca93d491b717d432f905711910dfeab5837e882f105c5d0839d18911cf6bba88db06e5105e1cd83a717bd07561aa8cc680c700cc84b928b00c5035e8aa843a81ab075411a80d501ae050c97d41d58af607540d781552a850b8eb68958e83ab15ec0d7927b0af60b340d7815503aa30f418e82e323c90dfea5e985e83ab15ec0d781550586094495b950d187a0754bbd837f0e7a09448938417319d5deeb1185db284d5006bbd940117ea0e5c5e9577baef63172713ce27065963168d9875122f91f26a6287c8ae3b63149b69576987b5264b7d82cd07990e4661e8391173d582e15f937f2e393f9e7f3960a9f9b17e47e653d1aca6312a810d3d1204241142529040a7a34f4490a84a724994f4625584a9241d4b36bed85e71e4e4b347a853c580ae4f42091c1232789621e3cb878f310d0e3e1c7984ea78b02242cc93c4b21b46cc83f81e32009105ec86857d082a105c0d7815504d12876a2a8a1cb21f06c429581a8b21b13d44fd473f82aa55e22ced45525b20a6439f859cb1a72fcc2d68d72b0a3188cb18574383c616da630cc6118aa318cbdd8c5eaceb1a4cb3a56cb863a0f0c39c876cad2b52a4b4d851aa247091447a4515a392485c8a891231de248520bdc0250a2a05eaa5ed4bd30a14e3e9c78492824f00ac09380b8aaef634cabb52ab817e00ec9555407a572501a31cc4f72d2905760fb815c891718e424592b8ab731becc1e4a4dabba2bf226fc4df16d51d563d38754918f2934ba1475b874a4792257c4af0eb6231c4ad51a5857e56e46ff406580ca4692a3ed47d2109049e5268126a507125c941450f893e143a9b0c7a926c158362bc96ca9de30a7c77840ed8ace03b20abc1572c194e9e1d893a6afaf1eacbeb429181b60a42027c039009d09c61868270a69709049a54f9d87ee3e72941c1f925051f762b487dca1470e7c851590b853a443ac84c6730cea20cab1fc4f12c7d641e9ca94cd2b1d63663be873727ee56524dad8d913e50bb61769717069628e44da4d0386be340ac82c7b72d15640e2909454ad875afcb6142f185f2079c0f28fc685df0bc41774bd1a012460414e9114871f0e9c5ce838f17a1566e4da834a9a47)))) (q (q (ReplayFast.packedGroup 6 0x45bc30682e322960a0431e962f005e17fc733806b004a022c8ae83f90d460abc16282bb138e563c08587690ec64c8459746a38116457401282e322960a0431e962f0bfe0c0c73393952ec654c433386a90d4645ac2d19551165f5c7c8b142e38c7a17fc1c2916f165e1aac1714b2fa19a3d9415782c52c225d84579c4bb22a50e6603787d90fde414c96780ab0732612255fc6ab2891285e3258753063a311a4d3c1ff1f265dda3edc04b06621f6a43cc8791f823e642298fb690f321e422a8457249121e690b8459241921de36b8c5c8edf12d405f475d8eba26fa185c30b2e2a420a3a0c7910edd1a163d78714816b27ec3364085a79a170404280b505a213cc3a088770f6a1db439986850e6e13dc4fd940290ef4f3405a8529033d1a1600d802129f2409a1dfc2bd29f20bfa15ed8df041502d63da81a30169047e5678c9b1a9226c45b440b5810a4f342e082bd040a08cc118820b0782506caf580b50f6a047c2ef85e50d0a1cd4bd7989f142d047e04293cd0b820af4102823104160efca0d80b509de1394275811f24ba0b4c3d0d60b0ee90af615e8741134e30f215ec0b509ca13bc04293cd0b820af4a41803d29590af605a84ef077e2bcc05a84eb057a4f3427781f90ec20efc3a085c10f6a1e8c370990121be63f2370c54d30ad0af605a84ef0e821ed418e95d125ea1db41dc83bf134e38e439b8fdd32021374b7740b5816a55e43a08085279a0f0488e86e10442082a05ac7b52db602d208fc085279a1704ae992c081f316ec2dc8d7c816b02d43a08085063a1b8cab3820a81af2cbc59997bb165902d61df83b90e8202149e685c1016a035c10281cb250603e427a8d251a6e35746ad8c550e624cd41618ca481f302149e685c101ae08140e581c704620efc3a082bd09f9035ebe187410f6a1db439987370e3e4bd4ae889a703f2023c05a83c1077e0ee41c28085279a158c2e081a3302a500c29c8b9901f213fca54811f0692031406b8d39199e346467f8d3f0cee21e206bc0d70f5e4d6206bcabf155e2b6443b8ac2816b0f0404293cd0b8202d406b8205134e19b4a5185d72565035e3a0928303f208cc118822f016a0efc1c28085279a158c2e0874701ae039427a82c32d2e5af4af298ab315a595cb4e80a72661035e0fc81cb038e02d43a087b509fa130c0d180d70cd902d61df87410f4213f405a8231038e072c0fc82bd8986437caf496ee816b1e8427e80b507820efc3a08085279a17043da8205096a02dc05982bc934f1d043da879b2f861db215ed2cb07ba289411d82d3057a0ae4acd8797265a5d6a3d0c3c1077e1d0404293cd0b82035427a8e6d250603fc1024741810a4f34901938d24aa0f043b586ab24e217fc134801b0e8213d498094028e83495404293cd0b820f04a4585ff04d2005caf5948f29ae49c4355876b0ec60efc1dc8385134e480c9c6864b0ac61ed4a0485e12602110c27880b50e821e74338834b0f424b2c367866d09fe068cc0a9919027a34a46b58d0d10ee3382a04d255010a4f342e083c129160814b5685ff29ae1aac1df930fb0d20b4a960d62f040903e62e094030a72502407c9436a4e349541e09578a4ab1aac042820b01fe021410584bf134e1ed44db49a7810a4f342e09255040e0714119823109d6082c6e684ef09ca13b4901938d2602269ca01525589de13b404293cd077e0f0492a96ad31f949562e09568a40702149e685c10c7612cc92e8205040e0f04a4550df8f6a258486f83b925b12586a8f84e52ae907debc79096810b07dc9e687b50a4214b4938925528364b041df92d9240657444b084f509e6139436280852ddd25860fb93cd0a5a1484938925528361ed490195d10eda1cd496092d9077e5e7c27684ef12c1480e0fb93cd0a5a1484938925528364b0496c83bf096654f490184ed09de18ec4b0c96105a54b069e685c1063a0824259947aa4ab524c100831ca07f2dd4c888d369d331aaca5c41f7a07e07dc93d93cd0a5617043da815925fe068ca4c95432746558418e95d125ea175c3cd8739070a0efc1008e992b6625241a3819f1cda14ac09485630cda33746ae8b4d16ea569c69b41f7a4f64f3429587b5046607dc18e84012572550c0cf9760a07f4f342e087b509ea52ac279930f28e24954104903f038e49ecaa196bf2f8e4b041695471a61e49ecaa0911d2df9511e15d9246a61f080425f903f27994b8662b8c49151a26cc62d52c1ab2a0afa936d485276a6122929c6772d1d482e11a98c2981b2c346178c27181a26c45434ba78482026c9604ba38d5647443354ba181fe0b4ca7c8dfe973f082c8588a7097370feca234b998a72081c1dc896c95e71a341694a7183862bcc5cf81af03862bcc0aa8b99173e035494792b704aa5264538950d09e213dc5cd8ba3017e19ac92983512fa52e7e0e1857b15e529c65d081c315e652645d581551732482c5d380d514e21594a3895d5173d494e0e18af302aa2e6429794992e8e2eac1e693c9173d486e2928468a417070cafa8af29eab61444df4ba988da4c9a5d2c41d0ab12e5e2f885678d6604247aa436982ce159ca0842c7848e15a4375835f1ce1070e0e18ba124162e5c1b48a7113622ea41638ba72a76494a4d8c0cb0cf23c621b4d20b172e0b1c5d3816706d226bebd0858da9764bc21b4c4ef1749070e27c8a7109ee) (q (ReplayFast.packedGroup 6 0x2cbc1a64147817a55e49d185db0e3a067c1698235028d0d368bd917722e644ccac69174846b08040fd81f5175600ec00f802500f637fcb16879d0f3250acac883470ade382a05ec71d029e0d349d1804724f600ec66480bd01024b8c5d592ab0e3a07ec10081f50bb655e4298823525960604c67954d26821e5c1a34235846a4e8c2ed957908de56444e98e0b0aa6311a664c71d016608041a693a32af22eac01d814f303e311e2348f91008e4a94b88471da746176cabc927b175600ecade93e12ade4b2404080a70e390d3601d834d2b7a4f84ab792c9010249ecabc93a30bb6158c38ed5f52586633c3c796ec869b158c9d185db0bae55e493d8bab007607d40fd834d01664c5427884b509ca1e443c785a329461c74c67434d829e00ec05e808129f22eac955927b2916080418e85632746176cabc85312baa4c543c7942b26820bfcaa3818125962cbcc388d2d1a2e33ac1a68d4a988303c49ba819c987b11542fb85dc984700cc2d24baba9ca0b440cf8b99897a5684abc4b2facee46048bd874d22fd2c0ea4c8b0695e700dc9ed4a1783ca27fe01c813b255a425a101d5d32f1a080a0abc15713fe336c6188389199927fe3a38c23072e0e8c6644119839204641bd415d822e057212bc7b704ad166e2cd90ce9237509caac48978c7a3acc14c486b8b0621aa422d0731f8e41f4bc88a1a900f15c4234425784ae0fc2171c63b05c51f961ea83d118691eee2aa828d05d21e743cc96c88d7717ac51c82908d535b0475945cd8f620f441aa86ed28ce26fa021c531008614d22aac02500320a346ff44c1b1ba5d6c1a544b98952583a1c5c1e5026d0b8e2fe84b70cd1069e35598a924e2512209fc4551ded029e0d380a6820b035409f95bc814f035476d40a39eca028cabc9153014e3fd4a459171112e12948b540a7a2de3d948a180a32af2454c86693d7094e45aa051c1051fea028c8b880a722960a8c8b5831d0ea6079cba58baa814f029c0cf828122d604147fa8035014e1a440519171228645bc7b290cd0bde012c0c8860d05c6111448d42e3a28606440828ff503c600d418189fb09624574ad8955108b2458c28e9166814f028c8b881051fea17348a1916f1eca4334017804b27ae454c05382af2a3620fc3f4882305c60a040c8880700d2456422c8a0522ce457428e862b00e211ec8b5858322c50b8e0519171014e0b040828ff504ca452c19682a322d60c743a981e70972555c53840a7814e45bc7b280a322e204147fa802f0bde0b4c1718ff522960a8c2e68e6722d61d4c0f3926d14e2441412691de85c7029c169916f22863d940519171020a3fd42e690cd27ae454c181828107da0eec1d783bd07de45ac2e68e6703c629c4bbd82a1096244148ae97631d760a4cb7295510f4608d49fb855522c5029e8b791431eca028c8b881051fea1734866830301ca0b0c053914b050253b43f387e510161fbc4ff916a814f00bc2f785cd05460b8c053875322d50b8e306825d009600bc2f785cd220a38a48ae83f90c5601c4a8e88450fda49e488f88330f7e546ca8a847b0a0e1ca437886bb10b64ea2082c0ff020a0e2c260832d07760b4c83791430d523d940188191219a012c8a182af26fe45bc171951b09fa20fc222922a8d53450c7b290cd2e5a0b8c8b744c182b20e2a171c49705c512e68a18b1f06be314a1c5cf65017e125c8a1916f219a0b8e25e93d722a5041608284bd033d0416082906f060602fc0ec91431eca43340cf80310322012c4fd84452b61041601e80a322e20c9c8a58105017a02fcb9680810f7644748b590f722ba127c620410582b20b3c0519171064e452c9769105053e29c401e965106f6028c8b8832722960a7c24b8105309e45ac3a98a170716314a082c0a322e2452c14f862d0d22454c2fb916f0cba248c45095971ec9028e082832d01463fd417184b922a61304ad044b99eca028c7fa82e3007a12e48ae86a9112f43348a193d722dd1aa624c916a85c7028c07f8ff4820b3d940518ff5020a454c26082e30cd60f04c5442e381463fd408291531b9a1114260828122860644018830305a202fc0ec95b100964332082c281228606440518ff522d600f418182e328920b4425c810485c70a048a1819101463fd48b5803d06060f04bc58105a2ba041422b916e820b1264018889724cd028e18182e3220a028c14e914b050204148a9916b1eca450c0c881e3094e04dc405889f2b2e45ba082cf652286064402290cd020a1f9c405916b0d47078c09b41058096064401a8af28147023c2ff91430d56098c0518f6522de4334017804b0d46454c082828103221aa416982af2a3620fc3f48af380d21114bf846a987761aa2082c5ff0d56028c13182e322960cb48b596c303ce29c40a28dff05a6286408246a3a7ae125c581967e820b43348b78f650d56450c335849727ae2bca051c6ab05c644148a18e691cca0b341618f65219a028c196810502b229c2082d14b03ce45aa051c04b005e0354072806f04be0e14140819129da264c58e8b1316161f843f282b10f7e1fbc08281070146090ca81933685c71aac17185ff2b1e1a8c14083c10d5329c40f1916a8d470cb48a585ff2b1e450c171863d011e45ac0f38a712aae498450c98791bb90b8e31e82e3229658bc2ff86a3283a565416295312b1d1a8e7b290cd0096) (ReplayFast.packedGroup 6 0x2f8c91c874d184606bc27b84eb09f257545ca8b8f14de2dcc386954e98474474abc4be3a45e487429189332459276607f94f491f71dac47d47a18be65cba09fc033027d08e607087a081b308e406c417b803605ea499c44f24e51916322935092371ed44f742cb834e0b2a471c79d241512261d992a0829715bc0a540dd81ba1222148c6870521230e1688932912f0c9c80c47c38076607a3cfc4a513b11d7e3e1985c8e7b164c471944a8df362fca0246c78af628ca1c8c3d50f4e1bb43c64349872256d4952834887230d241c885c109ca18f4363930509e2198c9959907299a1cf415d978d0ec6495cc8246c78ade0e421a4c4f10f6a198c04283910ac64cac499863d05a64c1415d86c70df20d2436895b50ebe1b8c296977d31a214a452992cb0cda559c1789500869313c41c886f90f6a198c042932b0c7a12ec27284b30b820d24c6c86a92952565429c87390ee258bc1db93f12d751be63da8663265618f49d788c30df21ce42a785c1112d1b1e3da866307224cac31e86c70bd6246c3cf86f92606153cc3c491b8f6a4cac3638663072218f448d86e32efa170408e491b8cc612ec25998d912350d2631e971706925df4b2095ed2d152e862b7928c96f308fc120824314c11cf61c885c126561ed431e87710cc60eccc839595288e1aa22b0c09b265d0e465bc82272c865754114824f04aa198c3da84bb09ca12cc27898d90ac218f44999879047a1cf414a82bb0722628239ec739076e4b4c3b843918c9649ecaa2954127ba5a2c20e83910e7a47921c8d7211a420e443d68623313a19dc55e977f235a15ac5304561a65618f49e78041002e006400d95950e723cec2b095c696f34ba4b2149d387865afa17cc54716f10bc617882f92006078483e493389ea62d247dd32b2c3a1b0c15d96d09187198c51393ae8fb712649b5446f88de1ec43d58d8288df35243d48d4a84ef2abc04d8bbc821f00d4c2681e1002204d2009c2770026427408790c308de1f6a435c03d01fe029a3edd0590026427408790c30ac63d0c860872b809600cc2fb959708ae22647b0961b0bba49e434a8245296a545238ec44b2a5a37dc49944958c5a599a087c013021e0b2c7eb410fa182043c009909d1e86565c24a9058821f17fc009909d021e125c24e86690c7642aa37ad8a9010a512200ecfcf0039004e0098f428aa7160c24f872a8027430400990c32106154c317c04508ce5fc2009d083218218bc7eb8605008a09a400985538e2242da009d059009617bc017846713f6147485e84b1215e42ac038801311fa0a8c2a9462f84ee0a06302822084ef42dc13b90c0821f067c7a1862f1fae00bc08790630d56430c1628e2921560fe403895792182416484185ef04ba004c151909305021f6c08890af0e22147485b410f8d56430c3178fd705423d0c01786ab218643042f7810e8c5f12f42f6c4f713f5154e14090928a2b0cc40514495afd2420a165c03d157e62a425f85ff0596067caed8a191741043e00990ab096227ec233851480274164306862b00e2128c0099413107e20ec3f9882320a602acbf684950cbd004e85e84a300e218ac0099059009654cc0878515a16e09de3889082821f01c41fc905900960974712851d215e538447e88c30fd600540338069021e039c3174013a0b2012c306825d088a11644fd90b7097612c425e851d217a430c8558fd7215e0fe43158071005e004ca7088fd0d5a230c05187d50fea005413b83cf02060cbc849828105f912562d590bc88df129485e437b809a5274a3b434da0fe00d48024235846208ac102417d841629c20a3d37f2f6a582a08cc0cd2695029e04098b8810704649f080812ade00ec5d58147014e1484c29852b2ca2020c1908327060649ecab7856f0af202fc03d84e5087a5b6411a834d0bce3e9c33698a30e163d4428a8ef102f90d364b884e50b82495a11ac579254a02fc040807b2db20decab79775314615e42b7849706f60c742df928725520cbc11a91e723a6452443591d8846b11bc6d584091132447c24a834d046a451a24ad11b23ba475ca5f91ea88df47348df91c3239645148e08be3238d08d6204889f124e1acc11a86d8869b102444f89272e1e08d63858b2e82ff43849eb917682fb45847b1916922da1ac4611414781060464193927b064255541328b9927c201ec01d814731464d4a0a3c0bf2baa5944b6c837b2ade13cc27882d3261e4dfc7e786f5319e178427888fb319a50048f2411982b2020a082c17d068902f6c5b9858810702f49d185d92b5a5b640fd820103ea574c03f85db2af249ec5d5803b01060414501802b047614c4c0f8a4302fe146cb11982c81074e8c2ec80bd2db207ec5d58083020b4c140044083817a5b6403f93a30bb2020c01d927b2916080418e95ad2e5a125c2f695791756280c015981f14860b04965866d020a10248b9857912d5041605e96d900fe2eacabc803b27461764041981f2b5a0b04501802b148649ec10092cb0cda522c597831d2e5a227c48181d9092e13c42db896b2515020e0fd807f175600ec0418a46817b1c7410092a5017a1c740fa9579175600ec0cf82d30232041496f4119a4f655e4a4593a30bb61c7405e819f05a608d49bf8201063a07ec0fa81d90bb22eac01d8521028e008487780df1bfe290c3cc9623023249bc9658157092a))) (q (ReplayFast.packedGroup 6 0x27fa247c4d5142906b612a81ac882f0c54254874f1ccd029e01f80a687bb423c20b908507ba27ec83884670e22422a1eec417210a12c4843908d211e105c84283dd212241c4247904e882f105c79b44e9aa22139e88f88991281105e273908f07ba42442748fc90952105a274c3dd212213a4847904f2fd241c2274d5251c71139e22b908e891f09743068711211614a428e80130a1e42221eecf3707ba0b2c7e443dda11e0f7484285ff011e19a4a3e8417a0e24f5c82743dda11e55e435584bb1b2619ac371908b07b71c2400943d9882e309c66783a117790b8627484e684df123c898829d209109b63bc8756846f0d747cf4233845e1b92116c70b0025070e13680450c0a09a413782e11baa0f74136822d046e643c1ed823307b239fc4e0974b1cd62f7496b81e703850b86170826d0f2b1814420426f85c209b4302884107b608b411983d904de27041eec2e104da01143cd87952fe25db2137c2e104da08b411b990f07ba0f646ee94d507b65d2c4f9826f17ba1b8c651426f85c209b44fd8045164e097474f8da70c1a116413797f109621474294852b1d3622047498e970a1e3a9a4abc0710c564f8a351ce5b2bbd01ce35980728a2b1acc9f140738c6a01ca26fc1910d450f7e68184de85c309b42338795045a170a14dcb792e7a2932136c26d1b7a09b414d83dd07b2067c6d194dd01aa4b2c194870b1b8909b614d82e1164e0f741ec80330096067ca6e80e501aa09b404783df0be6115c033961b0fc21fac93c88a32a2a1454965948f3105145618d851487bf537406a80e5164e3a0c1ef8a171c3a53b44ab87eb1cc2228ca7d88c91e29285e1ee83d9064e4b2a4abcb2706620f740c8830526ce2cdc1948f1484db0a6c0cf94dd05c209b44ab80ff1be1255e06a80e5164e012c01983dd07b2115c03387e10fd649e445195150a2a4b2c07f8dd48a2b2c9c194832712ae14547454957a6221c2c70243df894e3c221b2d2cb01aa2aa214dc29b05c24cac0cf94dd01ca03541ef83651b4e367414e94871b290d96170829b033e537407280d507be4cac1fa8b2704ba00cc02583651d0638fc73584572c0a0a7413e806704da37543f08e591756533c3df436585c20a6c995819f29ba039406a8b2700960f7c9bb8e9f1c9a0a741368df117562c9c1ed83dd1d3e0d9472643df87ba0f641ef89571bba3a0a1b2ce1d1cc2064419883651691255e9e98b2687bf0f741ec895685370f741ec8e63033e537407280d505360f7c4abcddd1b450f7e06a80e5164e0b842f983d90096115cb0d80ff14950a6e1708b27053609b41ef8dc112ae00cc02584572a690f7e2f98b2707b60f7c42b8d951b4e51e414f8d9c853717cc593829b0546215c6d3429b87b60f7c7518a171ca20a6c76f4e639e223a7c1ee83d9033e3a0ca6e80d501fe37c41518ddc942f2c9c6e093d71d09255e59394fd1cc5244e3d89864828b00840a29026910b40fc0988bea91033d948488fd503ce42ea43fc03103264eda3a5c1e31f751d261fd810b1b9119fe08480a28c530fd4026844b299118262518fb6891f0a7c1518fee86db129450b40498bea1acc0188eb326221d2c3a488991146226c40780488567020426a80bb3082123a039c3f900f24f8a024d3ff260e08fc0d99601037253dc359810904c200e41fa895705660db4316883300923b6c3048a008093012403987be85671bb41ea81650212098401c83f51102221443f8875128e089448992f32cfa033c30486930c520acc33f4fb7854618ac0389295276a61327d5c29f06ca01e41444f99ab2e228c3f5889924f2115c025951b2a2a515cb5580669f27115c7b04f659eca07940f090429ecb40540f191e89e8717d42b34f3b9e7607940f190129e7758a48f34ef782164bea778c6b325253b6ea89894f2cf9399e73385cf11b53aee02b8a449d673f344084e698bfe19a631d86ab096619a242dc5f30d661d4442d4e678bea1b6498489409ccb12c46c94e3990d6421a712c3f728d5382e45086572b2d216e36c93091279215e025803308ae215c32b961a86830d0442d4df7a25a0a748224dcdabb219543d492909b571ef40d14d7da7525224155458d8b1a5a1a696ce291d765f14b7288e30f450b8e2fe82e30a3a1cea690cb39164209ec586439d82620e7418c47798ef2543a666c5eb144e4ae43b94361892e27ec66683609a2f0c6cabc4ccd9a2e192c690852f199a3f4a690d037092e27ec233903b1e5a11148238d21032e4012690c6b10a7e01346908069000a143446b82db27663f7a690d8050fcd345e28e85232076411c686c70d200933fe8238fd31fe6589c6864ccd8a52148c920903b12663cb2664c31f2ae527660ec94fe92772764251849b093e125c907904113f6119c921893b2f863334927493b93b2127c24d920f092e27ec230922508ce490c7dc9051127642e4664923d0a4633fa686c1090d66556a67fd24f2486333638691b29993013424b89fb088a042c29f95830fc230ca49dc49f0936483c24b8fb913f61184912804d08ce490c222852f0a4a493c91e85f50e9e1ac429f8cc912765c3c18898ee999349d446a842b08da1422623c0ff01052f8e19392c893b3276481884ab246527664ec9201094a48ca4ecc49713b2429c4fd84f90105276624b864b0252276491989fb08ce11847d5922f0326) (q (ReplayFast.packedGroup 6 0x14747718ef330be5444c0080129d9f3b3c78a8f1708a2371a797c0371e213c566e385bd0b76013421588a9117a3cbc6fc8f151dbe21ac7714f159e5e37e42de85bb009a10ac45588f11d8618141108f149e5f16f42dd804d085649d444c88a9117a22ac478802f2a223b8c7888ec31cca3c56783856d032e3a32788c5f72a153c262de85bb009a112c2154edf8936601a2c9c8cb11e613443c185929db71e2476f8edb1a913b7e2dd8d450b72351c3dc814a9db716f46a184eb1a6e088c76f8acf1db63c645b44edf8b7a13bc6a14edb8b72351c2dd8d4504aa05dc8f84341868218425dccbb9185e33a432c8cfa9d6715ec9be420783920ec41034ea3937e5b5caeb4e9fa42612ac90c4e9b84925e9a74bcf911d2e114c7d14e979d2e113c2268f949d2f3e348fc4e93960a10f2702d897138933fe07782ad0ff1333633b9354988709e415f4bc985ae1cdc7024ad987465e1a3a5c7a9269d10662e08dc483874ee430c81c287cf5d44621405f80be1b8cabc417ba48e55da02fd499083213d404280210f6a125c3a383e706062b6427984f109ca12f425d831d0eda4bd4ae883b70e3e0b4cac2953f1d2610f4022831b0ade05ec6ff827900be19444f994d51d4e3a6c3a54651a37a46e438491ae80bf017c3288ea71ef23dcc79a8f570bea00d474b46519e623cb43858f2080bf3a7c5e4902f199a377455e8d9b29aa017c328845919fd3336802870920112f260178ea717926434751845919992f265e48459227e41fc7a191ba9d47643404d845915862b6ca118acc9d3f3f4474f8ea31d4f2f1c6ee4ea3a35a41ec89d91ab236217c474b4bc7978e2af274fd75320012f265e495c117be29ec5f985bd0cee173274dd04508b240f274bc1e30acd3a4e00f90a9254d3a0e86a8fd9209a434caa890d89cff39fc1694ad989ca13c420c84bb0f6a4bd4ae895a506960604af6861887cf12ec741421782621ebcb5c9227042e316456c809b07cd3a2e13b8e85955e333c67094d319bd1d2e7a0874b1e5d3a0e3da876d0e72008418e8085078539fe34582be9cd7566c1694c35962631441f98c34999b29c461f8c5b284631220e1c1c3199934b60e18d2c8d53070c35449a78386269a370c1c30dc10bee0e182fa8883070c22040878386021a128c1c304a1399e0e194068917070c2454e6383865a52730c1c32dd5396e0e195068f87070c3e14e59838652b2728c1c32fb939360e192a89c7f070cc594e3983865eba715c1c32cf138760e197789c27070cc43463f838618fa702c1c33069190e0e186429be3070c8ca4dd583864eba6e2c1c324ad03de0e180f69b7b070cad94d2183865aea5eec1c32e9d225e0e188969757070c8ed4b5f838652a25a4c1c329452c160e190ee94a7070c5294af983865882516c1c3257124660e195e0908b070cb8346c983861b223e6c1c32f811ece0e189188f47070c51640098386002216bc1c30f4508ee0e1823a83135054288979481c7070c3e687b331a1035e19383f08043096c9748085254a0ef427a802109ca15ec16081c31a464fc40718009259100860e192a5077a0ecc12d92e909ca13d404284f309e21d1c3de84971b7a008406b81890af615bc29c82c1160a2d7ca01858112361cdc25984bf0cc2198cbe085a3316206d416b835d06a23e3c5918a5d2cbe2be47578b4885af158c3369815108a0b5cac38aff16fa2d646ea8a6285af04c453d991717a60b5c5e44b5f838615bc61685390af6158c27a80852eae2c146d1940312361cdc33086632f8262c433685e7270a2c8c52e89b11a412c160e1936d0d91062695283bd2af1035e12d92e90a52070c95287610f7a096c27a84f109e6021497484e5077a0ecc2bd856f2f82035c0c48c2c9607188c58e418994e2147c0c495670d8a3ce4793813103c65c3458e41898ac619b4c0a8c59151a315c61f8b151b8a059c12080cd07a648d206bc1c30ec25f043b583bd0766035c1608da303125f0cbed4189a8f2639206bc7610ed60ef41d983850582070cbe086d10ac606243368b0301ae2c145338a6d2f7629a2582c1311e71035e582835d01ae2e347578b5c960b026c12080cd01e21fec3fb87f9102a232c42782a5160a035c978827b16bd2c16120813100c250bc5d34b0386ba2bd458189391609062628f8563302a2eacb9b965b03120d7457f4189819a090404d80f10ff220846e28bdd03d206245be8b591bab3abc5944dc5836a1ddc6934bdd8482033447a93bf07a6323a5d5c6d1092e2eac83f8f35210241cc395904c9757125cab39757098657942358bdd1756026c0988f211b83515c7ec4c2d984e30bc61597bb18590086952801b2b160082362c35d162900863de825b09ea021427292a5004256f401283bd0d8a5bf2010c1c3004200943b584bb0582038cb5a4dbd87660ef41608da783865cac01298ec9b472abc6708bbd19963abc63b4d039a06316a6cecc3f01362f4a6cad5d33229340e04d8bf299472a7404d8bae97bb2b5c56197ab15392eae5d78bd32f562fb25bcc24527052c9e5ee8b268c1f091c3074b37849219dc0669637137d2c9e5388e131c552aa61608b2a949b0b0463c4a4bad1211c416a86d10659285e1af83e293832b3cbf38d00910309041218b6901aa2b3a363c2550d8d1e6e2e0853a8ef309649a341eb848a07aa372c109060a) (ReplayFast.packedGroup 6 0x3aa476e8a051d96375e6df8dd18b76064c2278e171731248607f89208bfb13fc22c85fc973316f42dd97f492432e640fbce8d1bb637440198dd70106374474680331bae376c0018c030b723c3c78b89211d02447c46a8f15302207dc24b84b51c8623247708f0d113e11f44818e530b620764b6c41f79bae000c60185bd0b723c6c0fb8f031dde37e42a38ee1093211f423a80f91ca6189cc0c4f1b80063c3477c8ee908fe37e476c4f179ba23a3444c893d1e163a346e880330006300c0fb8f129e2b000c6018ec903ee3b32787c0031806386c0fb8e209d1b3a346d64ea9893e5fe2746cdbb0006300c74680391d513a367468ddb01063662754c1f71b85376e6ed80ff1d1b11dc6cb4ddb88ee376c74641f78bf207da6edc0331bb53a3607f8dde9d03112c78490f12621390e60185f9212e227c481847f301e3ba476c8ec91df211940914ddb81fe375e60185f908ee000c6fa8def03ef12940fb980e9b13020403f8dda940f00cc01c8d98924316eca40819308aa23ba23fcedf117259c223bcc031bae17d423f803709524a6484b889f1206281c774847f1806375c23b80370bea12a484b889f1206281c44c92751caa3b6474081231d923c246dd447f98063aa423f89211b1212c428e8e8c9b1311fc23b89fa92433aa46eb8c0312423b44c0888d91202281c76c492188fe11dc25889fa8ab715bca1a8791029515662ad8f490ab111fe6018dd708fe3ad4c0888d91202281c75c447f9d523ac46eb8003180616f42dd8eb90e9a12acc0789031242538c721896112363c3c23f85111b113c3e2888d809d9f393c7184ea99806375c25185bd2a2222fc481980f1d72128c2de9511117e240cc07886930223aa428e8ee89d53128c2de9511117e240cc078e819df21c347404e4f8b7a16eca4d4e4980e216f42dc8e4e9baf000c6eb8f031c923afc2de85b90a5638847868e651dc201c4727c4a12ff63b8a6ebc0031bae300a724c0031806393c7244e7d8a22358a091c54709aa10f409185c11609393e60180031c9e3bbcc088869113e60a47864e4f80063c340018c030b7260a4253889f120616c40f185211c41281e255980e8bfb16f42dd85fd11561c247278eca8bfb21a4c0887091dd911de60185fd140e119c23b4a078006300c5038e499e06375e3848f12940f17f42228c030b7a16ec6eb8e491d7a3b2c6df804d085622ac4548869117a544476e84b130223bb450384ab1e1539262308ebc9baf300c384870b1cf917f62fe8dd68f83371c78845fd8bfa11146018037000639243e08ecc9c9300dc2548f111132227c93a89031c76603c7644dd78bfa00dc22280031d963c4c6df8f1121e23c22503c4eb102316f42dc85bb303a35d22fec445180600dc0018465102217f444f8f13120612a4c078f0a8bfb300c01b800310221c2444f8f03120612a4c078ef88007300c16580031bae1c2c6f94003800613c42fe84f70c76449a2fec6ab180617f46e885f90006111450384f11d9e19aa2fec00308ce17f40018c031c9219a47464e4988c211147248ec70e123b2a724c5bd0b76392471d8e4f885601346df4e49897622a445e847d1c921c247838e4e9c933c1c7244e8d9dba1c2476b4ddb9c8611f47584dd1980611de75e870b1cdd000e63380031d52300c74682cb1bbe37447068eb90942600c45f88690a42605a001ce8d180617e472a8ea91d1a37441658c031b9637bc001889911aa60442908de4800712642fc85bd0b72425c001954108ee376c45f87511206317a754ce8d1ba2319c1658c031d5217e472a8ec39bd61c246f94ea98b72377c7068eb90942600c45f89030b62079caa08e909d1b37446338e690596300c6f18eb11c223b6474687512a823a526e8cc671cd20b2c60185b91ba23aa47588ed93052129c7614ea998060b2c7348c671d5217c46e88e551e1e22fcc0184a11d713c3e6e88ea90be239544818ee31d713c1e2ff8ef38d56548a771c5b909425ffa6e8cea90b7a16e46ef8de31dc6125c4648def1132227c0d9911f120611f423b84750b62373c035862703ca0a646ed836306de58046e84ee39dc6227c3ed8dee9dc71aac481866b0e8e317c6f74ea99be63aa476e4ec39d86227a767c7471d1a3b62754cea91d793b0e0f198209d5317e472a4db38b7236cc6dd84a130453a362dc9829094e5e4272ac49d2242600a6fcc4650a8e123a3e0c4490f81371e8788e3a98cf12ec4fd4c5f8b7212642d74c0398be3c6c60182cb1bf1300e6018ee318be39a478d4c039caa300c63389fb1d85319e6e3849d18cd39566e38c5f1e36125c25f84bb096637e47618ee318cf600c88f88992b2e3c5a601c4eb18be3c6c1658df90b7a16e42788639010a39546338d770142300a72acc5f1e3617fc33482cb1bf218e42788ee31b8e16f497e95411e1e4bac0098e8d094206445c04c5f9de613c47678ea91dc62814761886b1bf212a426a85bd24ee39541508c5e9de73b3c7548ee3140a3b0c4358df909521354779864b0b7a16e46b18d57123613cc6b38d650caa315a754cef31d523b0c2fb8a0709363b7c6fc88bd113a453c07f808300253aa676785b90c0a0114230841b0f2a125c6fc98071e1e22fc48185b103c6079c009953f1d513bce2228f171de61e5476184571b8d3bce78b864b0b7a37e46e3845908ae3c1c7618e651b26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x135410d8475090e08540a584a90246575476d89210b7603e46bf84a10ab62fe210dd5d51db616e4111877f28be50140c48d5b170a344c56f8353103d08560918a7f000616f42dd84eb09ee13c48aa87c110221a9c6ba414b94fe121c0018215096618ec332821b1e1607dc76484d5142a052ca9e421b8246000c53f84b30c76199498a848708ea16e42dd84a703c62fec0c48bf8842b048c23a8487006e16e43e08f0d1e063c4c572983908fd048e53f8475090e00dc2dc8bf1094e085410d81e30b6223fc48188d5113e5ff44a0936b0816111409184191d95048e53f8ecd02463bba10dc56314fe248424380030da2383c23284191bfa38846cc872b1c3d085623a8487094e158c4908bef1c3e11d424384a7006e1e243c285bd0b72086c10a821f044616ec0f185b111fe2414481886524ea203c3fa889f1e12393c4a0949f0816171c2e28431001600349d080a5027604d407987fb0fee1fe440a920510fa213ca0882b7060a0c3c1b5828b054d2fc64908e1b090e000c6dd851f1dd25ff4434889f127a3c2a5f7c4870be611d401b84491b8e103253fc47514fe2fbc53f8921090e11d42dc8ed91c22078c2d88903113e4dac76e4befb00622fc481848708ea39542f989211e163b8c70f4b8b8bf61d943308a530bd5156e23a878903c60784764855b26452b9649084751c42078c78645978b2e11f2548c791258529fe2438475093a129c76c46a78b7a16e4aea855909aa06246bb8d8b1a9e13c427a8d6315ca1a9c96197cf17151a9e3c485bd0b72088c3c892c71e322e2a0c4c14b0f220622332c5fb0eca1a9c33247c1890e11d425484a71e191a8600185bd0b7216ec293852d28aa22ec6c284eb1ad116ce001958904e616f42dc85bb0a4e14b4a2a88bb09ca36122adc475090e00dc22487c0890f11d4243855b0d4212c453f80030a5e16cc6cc84590a5238622d9c0030b6614a476b8e491df129fe001852f1e16387c7248edc8d43156c243844513f516ce001852f08b211346cc8db1140a36ca2adcebd1d72121c23a80030ab63afc2fd85b3117e2fbc3348eb08b6721a42d980030a5a147cc198e0c83131e3c0c4455b9d72121c23a80030b7212ac2ad89030b62078c706852d0b673adc22c8dac8ab711d42de88bf2a223ac424385b30ab636b22d9c4751d72000c74881e7054649ec0be455b907a111400184511d5a13541948e312a2a0cbcabe855b1cdd106625984d52a42598420c455b86623972243c4751242156c24385b30b7a16e427584f109ee021431c8ebf0942362c6bb86531b1916ce70685bd09d613c427c86a10b662fda350c5bd0d4216bc53f46a18b7a028404e8a908b67078c75c45af813e29c2250c1cb1335121e490855b1c1a11d400185bd0b7216ec2d78eb903c616cc5f68bf117d613bc27684a109563ac475f84870bf637ec3b287371b9516be2d7855b1d72248423a85bd0b72093c10281cb1ac6139426a8d5b09423ac22d7c55b1d72248423a80030b7a16e4042824f040a08c40e58d6309ca13b46ad86a109563afa2adc9210ab6000c46c820a8ab711d42ad84b1199216ba46cc3292af116ce2788dda8b5f33f425884bb092e386c7108e11300622fc43489030b660f7400186010b7216ec29185290b5e385470c874711b2142470086ad2b8533f66cc84b11993125c00185230826376c0f18ee91db260acbfe455b800611d42ad846108ce148c6648d991b6236d4c048c02999333244558ec71733602c76248ab97323744455980d1dcd332670c873b9c3e1c44703455b800618042dc85bb0836148c294801b0ab61cec6cc8e1b1c2a38640f383dd11b2380418f86c319920bf4a2a88bb1ad123662de85b90222524467e88d91c1e22f45028e1117df1284c01473b83c63be46dd980b1dd1156e00186010b7a16e42dd8bed17de2fc42ad8437140a1cea6edc5bd09ca2fb26e7c52f1d5916ce2dc81e70ea616ca6e5c4fd010a135c6ea8bee9b2f14b40014c5f8a5e000a601ce3b173236fa23ac4751b96248693d80028bfb149c001447d8d720444a774475800616f42dc85fd1bbe00e423e8497180637d42598de3124237ac28f8de52ffa236443488bd113e11d42e39096924311f46018df50966378c2fe8ddf1bde16ec62f9267113e23c4490856c98bf17f462f8dde980717f46ef803908fa125c00185bb0822226444f88d511e25ff46f2851f1bd6300c2b68c5f88a637ca601c0030bfa377c01c847d092e104444c88d52ffa379428f8deb1243064c6cb447d8bfa377c00182230efe11f46f18def1806226446a97fd1bca147c6f589211bea11dc25287531022575427784eb09aa3b6c6f09359088e2b52601c5fd1bbe00e46f78e091bea248623e8de3000617ec334447f88a6525223ecdef000617f46ef803908fe37d42fd86ab2a46373c23e88bf120656a462f45fd8006148c2948de51bd6365cc0584591be511de2dc80390bee1294bc941f78892371caaf400388ee24840fb8c030006379428e8ec28007300c2dc84771242376c6e588a711b222f400181f70bfa27ea001c477000624846fa81f7092e12c4c038de29bb711dc49081f7180614ac76145fd88ee24846f981f7180611842338deb0bfa365a490c1f7097a364c0018c0312423c0c77c8ea910d63b5a490cc030e1224840fb800318063c4c70f8efd1e16) (ReplayFast.packedGroup 6 0x11f43b586df09811246248979a88ef1b0c18f847705f9142608080fb1c55136e2a68e3e8933469c8cb8f7712664202243cafd06b62bda23fc48707661b0c18f80852b7a0bf423f836f05a61d9c3b095b931a228f43b7864888ff121c3b3847f015e247c34198d088ff021424395bd0d860c7c17e80bf06de12d423f44878d860c7c04295bd05fd11fe36f975a88fb0ae414944778036562a23ad3b90695112626d843a888f52e437f44318ed63a3c371948a83d70aecb724001800207aa1c8c001072110ae0008f988093000402444298002173220cc0012245092e000824a881f0004b3a436d800223d21a9c00121e50c9600093bc85cb0004b3d42b7800249fa159c0012a2509ce0009536844b00045004223800251ba110c001277d087e00093de8437000448742158002200a0fdc001105507de000822483eb00043e941e5800220720a5c0010f19048e000891481f3000448840bb80022432057c7670ec20b5a01dd64709ba08ea002c1f9134d000e62e8a9500c22c7a000c0030c0602bc01d8005029636b40018603000a052c73780030c0600140a58eb9024600f443582cb25aa00047588ebf1cba0cc424f980725025452057c1230006559c93d80af2f8621ac16580f91d42387c78980bb1e1503e622b80f91cea088c74340f988ae048c00197c303ca088c75281f701f23c320f2ce111d2a3b6407cc4570be6064418781e51e0102ee3a98476815f36fc00181232f8600f42f98da924f6559c96a82cb1b320c0c6cf8dc302120db46dd40018002048c719807d1c610016002800102463b1c03e8eb6807700140918efd04423af2002c0af000a00ec01c81230b7602ec22a81930ada23c444f840f0bee0b2c78940bb9b7e02be00280af032606546d240af800a00ec01c85bb08a623bc23f403b800a0004091800300763ab43008841088a36c42918b98807700ec6d6803b1d7a00140c980bb007604a409180030b7a116401e97c301f202bc10d8eb109aa0acc06a8b76817700ec22280051b5a04a4091800301f2362410d80af1d62135494284f9007a5f0cc2080ba81f300140c985bb300a22fa057c0af043e3afa057d807093e3ae201dc123015e000a002c0010246000c002803b1c1a383c057c60100fb1184420403b800a048c03e81fb00760adc06a8c5f015e02fa01dc12303f6000c01d812303f6035413940af81f2000a03ec005042a158c09180af00fa0b940fa8b0514750b9600280af01aa048c2b1807d04e7000c9ad8c5f01f3149c75a821b117e21a423e85b31cb901f6091800300f6020403e87b30a4e3acc06a85bd0b7216ec2cf8c071b0a2bac27685c32baa13946c787b51aa203e49b98d90815f048c13982b7015e020a15bc0030656348a139c00304e600ee29780030a4e00ec75a8303064a397473781110d7211f446f886d05ca0cc4718403b824600ec00185272b3253a475a8e5d0b2e086a139c2150f86048a10ac0011b9e000a002c003000a149c09180ff0246158c10a82731c4213ac27880051c361294408427389e26322111d52511723b7a10acd9908aa0004707800509fe16f42dd82151ac213542728e110446356210acd9908aa00142de85b91cfa366422a80011c1e001427f85b909aa139470882151ab6088e24c8222842b1444002c9211c3e24846cc8a071c2a114c00281971c0d00162dd856d0b7216ec47688f111aa227c28485c9081d000620e8001000a08541398e97180649d444c82b71b6a24f477642b78bfa09cc5038215000a107474b8c0324ea226420785f31dfa375c70f4273800a085475b800300023ad46d685271ba23832111ce1b0006149c77442158006147c10a800500023ad42248eec842b000400282151d6a088c76882730bee126cc098f091b6909ce09182cb1ddd088e4358122843f0b2c091421b8246125c25f84b51d7e601c75842158a3e000a0fbc00306563882002c0030a52000c000852f0a4638547738dd11b690006091800309fe0014000860103ee14bc4208e19088a22ac6dc41f78002052e29480028003001400080031d6e052c2968e0c82970004bfe88d705b63b3a002c001000a235c16d8e4f1c62001446b82db0246000c3008841088a300a002c0012ffa11f4002844d1c3e113c001852f1b59001639d80030a5e397413986a12b1100062de85b90b7607dc22380010a161424002814a800316f42dd88d710d20b6c44f84290856171400041f783ee226493a88d51e125ff410a41f78b7216ec0fb97fd0a16142400285c9081e11242258db91b2e387a0fbc8d705b63c240fb82159b723c246cb8d9883ef235c16d8f0903ee36fa0a5c00d0b92532c21541239242121c091814b1c3208542298e1e842b086c23a84871242052c70d84a7042a16f42dc8d5b09ca358a10dc9210296387c23a84871242052c70d84a70246386410a8a7f0b7a16ec2298bef1c1e062426a8d608297048c0a581891242052c250821b09e6139410a81232baa121c23a87890b7a16ec6008d611a9a088c6c3414b843613cc27282150296048caea8a7f090e11d43c485bd0b7225846b18d4f1b16087c111c1e103c64c8c2298ef8843f121c23a8941113e240c25485b90b6227e4725421b88ea121c10a814b0952087c27684ef0435087e0918921090e10144088532843711d42438215029612a40918a7f09fa)) (q (ReplayFast.packedGroup 6 0x1d34832825d0c1a012c359842720ee0fe4038862b105e20d4419833d10460fa448e95112fda578c32d93a90b0a19e434a88610245109e01f8fc721020c0415180450c0a09a4142842720fd0c0683f840911b2004c1809077084f39942134301a0fe102446c80130602119c213c70920f5102601f81a6860327ec840862b007e3f1c79a802f20fa004c3a68951123a248c88f87f329c2547483c80e50a3a06bc02f800285bf0cbc432862d259e20cc1b182df0d5a0c0483241a785e205f201fc2cb034e158c01f907320fa4204252840920fe1b44826872b1e69102601f907320fe16cc840907d094a17dc00984091132228c93c87eb084e3cd22d9c4571e69109ec5585b2834f41fc83e803f20e641ec84084a50bee114c204889d20a614ec0d3886b2f8641dc2139070834f420401f907320fa12942fb840901fe226493c803d2f864b54838904d053e3cd4a8d905b055e262a01fc79520fa16f483b803f034e420201fd07f08c241d4233907b1e6a00fcbe685c6807f12f424f80ff007e582482d907f08ce41ec45488bd1c6a160c2e3d0790a460f6a2e2c7fd2a2d16f604084bd007e1f122ddd64f209916e619492b08b67023c83f904d0096546ca8a806700d21c2412280cb02ca3102103c24d040d16c63dc81a28b3f0bc416c459784920914589456d8bfe62d4987454387824d4c165974a88671bb415b4429837209ec92d42d98ada2f843d7843308522fe437585971602035453e824907d6223c4a382d909ee2fac2b2871b11ca09542cf84510a86057c2bd81b08b3f10a45fc856d17c2165c58082d909ee2fac2b284330af63dc216cc4330ada2f843d785971602035453e824907d6223c4a3887510e210a45fc86eb17fa05345f582eb1796513c2d894992dee2ffc5df897d0dae61ac16c85b309d6167a2d9c04b10fe0c622d8c42917f210cc3d785971602035453e824907d6223c43a93f9289e251c5fe814d17d62244498889311a223943758e710e364d8c4e786b30be204442758bf70b3e033499394451d3618ac038802f12f1165e3d7843308522fe4123856902ce54ec16383eb0d462fac2c5c6d1111e04a42bc88e5289613fc29a456d886610a45fc858b160215a453882cd14fa0b3c5fe82c1176226c45f594250af22ffc3358655235d10ce2cb8be108662f2c2d98bfd0ada16c4580835d177e0b044cb8bb117aa29c4977942517fd10ce2cb8be106ae10ca2d9c597263116c62cb858b17c1165e1aa835f17962c042adc17515220d2a214c55b17c210a45f595f51602165c16897cf14f9165e2ad8be12bea2c041af87af048e0fac2148beb0ad661445fe455b8b2e10a45f5858b16020b3c5fe89b10ab5165e1668a7c8867162c5804429885229c4a12859717fd10a627b8be109f210ccaee87af16020d7c1f588911262224c4688a7d09d62fdc066853d137226ec5fe859f0cee511499f954f2bae3a6c315861b0c3e1074a3b80712d1a22a416d8bcb117a20d4b1284288b3f29f45fe87b113862fda2c5c2cf0b1615fcaea45978b2e13dc5fe459789d62fdcb348be108662c0433b8655048e2b62136c7a90b2e251c136871512b61e1cb0945978f5224bc4ac98428b1715b45f58bfd0c461eb41608bb12f6624bc4a3814d17f259bc5e580ad0aef158caea456d97fa2fac2b68b0101aa0b0453e8bb12f6624bc4958947240a4a7c2bb8bd504f629c22bbd2a50c461eb41d783b3177e2ffc1a886d71796516cb378bf88adb0b341608a7d13622ec22adc2c1176110ce5f0843306aa59bc5e544338f5e035453e824907d6224c468856d083a10cc2ad8bf72bae2ff22b6c5771426486c2bb81ae8ab71ebc06a8a7d04920fac44988d1083a10cc5fb93692649142e20a95a48a13223c438831889af027474d44c187a606e4110449199b2279c5a24481984e338c32a8ce088ff0924a82447d8a621b24c6744778f5e3a6a1dcc0af06110c5e18b845508a63efa18bd21508b23e5a179c93b23d9085e1da974a83d746bc8d584ab200104063628c2681c707ac48c802508fa38aa068c67708da132c99f80d1085d037e3da8772803b1b7c00e8217063e1dac46c96e32e660dbc1d98101062e02bc37e879d0df65d6c0cf82d3057e037c4b4401d863e007410b88d92dc5007636f88d9062e02bc3b5831f042e1b0cb99836f2eb60bcc3b387610df6038cb229247284e067cae3801d09025a0a18bc6df0202236410b831f0d861a0451c858b2e65040610b87672e35038e18f821711761b0c09296930ece1d84a028a530dfa02bc3b596450dbe28f40718689169204041694217842e11dc361831f2c8a1d9c3b58761070a0b3428480ff020203ecab9948d04760ee41a1851f09f22eac0af836301aa0b44072856309de13d460785291292637401692cd189e22145ba42e1a6fe13f210bd4990d861dac248958b00365a4ca46847f11b2130c10b84d909ae0afc17042178d861dac248958b00365a4c042831f0a5a523423f88d908ee158c3b38761070a0b543688603033e59bc169930f22ca13c410b97db1d165c4418b8871111e25dcc3d96a31f8d085e53896a1185a19b458a82171891124623b831f0ed60214260956311b21b0cb2287670ec2180c134819f00320b4c28f95b914724dfc24844c18d865a4c012801b063e0ecc9e1876b08fe11dc1f68e2b1bd2) (q (ReplayFast.packedGroup 6 0x173e3d5895f2461172e3d3969f0eb116be32987a90dae172cb0f86970f0216ba2e5c6d70f0e1e0c4a2986a8b8b1c9c2d7d29b0ead05f609481e302f915c6c7390948a672d1466c921f19e900360d992790662573400695268a1701040d74505805e17bc4ab44c791a203e221ad781127907ee0fd885d05690e2618d947e862315e42d9430f84164bdc16c41eb813a16ba0e3d37f2e0506de34d905f29d505ae012855505fd03f6ac8855501f9034e16c98f914e102ae8b9829d2211029e1d18b0c80ef0c441878012808f3dc48d690d7008e01dc8d780a7230e16cc63340a7814e011c03b91af0596400473c833d2355029e0238077235e111422b8c67230d011e8cd8047014e19a48d740a7a336029c4359000814f02ac07380e9014d02ae017919b01a6012c055806702d61f8203bc62b00ed029e01785ef009639e48cd80d3014e05ac3f08899122e01a47889187140a464473981c729b2443434983f7005e17bc306804b04ba01bc31693e312163e743ec93eb037a4b3a0b5d19b0c1a49d493c951b055e05ac8c38a0523220fdca8b94a710bd05ae1fa94a702d5029e8cd802f011e192c73c85cf014e461cb5995971ec222643499279086a546c15082af02d738a488640a7a33617bc0258a052322029c349984b2c9a245c33e9496814f466c50291910b9e023c3258e79036e029c0f5816a836f17442e7802f009649d493c951728ee549ca8d885f02de0a84b3393ea81a7114422b9191140a461a055c02f2336012c03384b90fc2461c93a9279140a546c8c8951710be4eac03788cd11ca0e2203bc0ab01a606dc1fc85ef0096097405391870066115cacb960f0bba3e4c44c80e5048a1a5493c95272a36059406593a5098e400420c808300ee00fc264c2730f7d131e88f80712a22131caeb40a7808a029cabc9001054645e4ac5831b1f8a46c2069c0ab036e0fe42f7860d00960974023882f1142565c8c380a72af24004017807105461f3c8bc953f063600fc084913a815706dc1fc85ef0c1a012c12e8e790156242c41788350fde22f482988a107d21974acb95270d26461c0539001005e01c406995111c5a1f3ca8e97ed019a134412081bb02d2079446940ab836e17bc26486930cba248c4509597015506de25181b72001132673c84350157461c0539001005e46ac05591b10d621accabc91a32276149418d8b9e886b115c21a8962836f126c053918682d717bc26440d38bde09742288e79005e01c4251816b0b8a034c33e81b7098e132648e84350cbd131e356804d07ee49d488f87bf0ba651dcbf68103234614f4a8444358dd21c8436987a7017657f20dbc4a300e200bc2f7825d0c16013422883f71c4a242c9f1883510861f843f688bd07d21e9ca6f97eb1c5a5fb4a938245036e1c941124389809a49d493c85d328ee273ca93416b80e2128c2e284c7099200bc12e860b009a0fdc2f7964d2a365a444e38695107e20ec1f4816b0fd21fcc4119053106a537cbf58e2d2fda197c3778505048a06dc39295930e79071e25884ad1c52131477240a7a35a17bc3258047097a210403e84f92322020cb9683f7009a00fc886803104be029cadd80bf2af2466c03581c703b20c0c3a48dc923460424291913b2356308c99491b10636127c3a691791a96172c1c48c64815701c4297803f03c602ac3f6911f29c2148c8d1442796d22e1c53294d31701046e21388070ae2046c213853325fe08a421a850b0b661b7c51380df003a634437182272cd21ed4042855105ae19044e444278ae24bfc11484350236142c23084268237046c2b885b3064e4d4a08dd27b0ae24bfc11484350f6a526404285b32b4a105408d450b8f6a16cc285853a8c6315acc284601acca2dd46ae8d371ab2244c0b386eb058e223c36888e52e0214e208fc11f1a6d17f60dc84188b9b0f5c33c82b68b933acc53840f781ee07fc72c45c788c627ea2dec30d1de11676045859d2a3d16ee9e781f3311d16ce27c85ff0d5613c431c87b52baa170c169822b3179109e2918558881300d40188f22816302c403f807b1cfd0f6e01883310322042418443cfab7a18cc6ff430982720c24402438bb17e290a184d279036637b4a0943018462293a16fc3cb2c921d0c9fb9356850b3de48db803f00620a144fd8c670f2a12c480491a103c601c41fc82df2af24374181831b04ba012c33f8dc885bf00fc8db900903c646f4315803123020c74597820b05460f3c3f6911f29c246a428e81af2362064c5844285807e119c8d8819308c2466402691b7088a00c461987e7101655e41818139071604248c0831b014500fe01f8fc707b64204142907105461022142cf3507b6420401f8fc7060241cc01b907f0b663c4445187eb113249e42fb907d094e0fd41c2819f0b76413407280e904ba18347c9804b2a2a546c0348165055e0b4c2138013050a1cac301958b0ac6006c18482df09125d5c82d4427ab3a1c2494f988d03390f6e83f85ff0cd241dc79a864b007e3f1c180907320fa380c2d9904d067b01c4bf088a30fea077c44c911f24f217cc01b84a700963e4cb2795152bc617743d680e702ca1bb433c83252b2618c423d43018c0a01141808c670d5612ec233907f0cd609a483d86e307b50c060228605007e3f1c83e8e03210212ac83f85ef1e6a0c0415082a304d241c4142831b209a) (ReplayFast.packedGroup 6 0x13ac21343518dc61b4458b8367170e0ecc5b487b1167e0e6c04282d9266e223c4488947126239b41a88b750c465f2c38a435187662da41b38b87162e0e6c04282d9266e224449887b109f22994275835117010ece1b38b87059a299450c82d9162e0b045958eaf16b60ecc95243bfab220efa1b3c2cf06ce106427b8b7488330b4453280cd16d21ebc20c841f17062c5c84d85b105b1106658b82d114ca03342628b690f5e426c16c80851712271444988d1058a63521b3c4ed17010d4633b80cd2bb2426c5c4808505b10d3e0c48b850ef22e2439283912cde2d3a19ec193007d0cee5ad8c4328450be64998ffa853b009403f8dfe84ff0d7c1ad8b4684fb194c3a54261acb20d7c1ad8b4484bf09241228b7083ab0754682835119b107561ad81d483bf1ebc93541db86be2c1a083c243049229d2055c5d70bbe62c203cca95163e317461d8c7080e71ac429f850c809f481443e8428809333745ba834f1a1100b601686ab009e16e4027927b007e00b43558e1300660124734925f0c96041c0ed82f1015601cc883825f00de166c03c810b021245dc89986c106460484052d66f2a9901e61fa80350f8e1f2c3df87ef10162264052813500c2286a039c107053a442c03c8072821b04244ff4079853a38f413e9110809f00b40198049009e02ac024802d009e041c0178bd10d5600cc734925f0bfe192c03c803f2746509c181827f00e60984359810c83b7642c8bd410d8bf20fd484b8899113e249c36c87470cce189c419860d318901e60278049020e01e403941079e9a0a747b34079809e2f440168033009239a492f88c9113e240c03c9107221e1d44ba140798096013c5e8812905e200b401980491cd2497c46488a3101e20dc3fa8899006e0fd414e806f308e45ec08381df085645f2039d0c5053a433a027c02d00660124734925f0bfe54fc01f8035009e078c0ed809503ba46248878f73233a46dc31a88c9113201cc16a990d08564362039c5f907ea00fc89e827121b1013e01685ff2a7e00fc0198e690092192c027807900e60434139827f061a46ec86e8e89236e3de413e91a084ff395c7ab9137227a44fc865827d88ae0cf2139d8e3231d043601680330bfe54fc734804f009201e408640738bfe1d1ca9f925f00e6043629c86cd021a59149904073807e00d403940798e8e00fc01a925f06060c6c039c07300f2462c8c78b972269013e024802d0bfe54fc01f8035006639a492f804f06060c6c03980791ed2461488490d1226a0fe4038825f009626b203cc03f006a41ac4ff8011020e0424a948f57219644fc0ef842a80e700fc01a87f10fea202c451813b021254a405198292269013e01685ff0d565e74bf980332a7e39a402795f307de387429c853b0a9216ea027c5ff0d565e7473481f3006654fc0868538809300b47f28049213200b47f28033009239a480190091ff2013c01f85ff274654fc7909427200a0c0c7fb885b1fe1013e7908ff920063ff47f290090806232444c911f297e3ffc03c863508f2131423d858124ea00e42fc825f0d56013cbf9979905f247ec7fd90050c1618a472f9474809f3fe48018ffd1fca402420188c91132447ca5f8fff00f218d423d8581113e249c4518dd30e8e5a74039810d1fe2013c983410d86364a34b37820c80e7232444f89030252400c17885b6809300cc7fc85fb200619a47fe840300923c847fc90052b2e226488f94bf0a3e3ffa024cf2124f6011c78e84551b8100ce25d8c671b2616ca016d7ef005a00cc7fc88d900e6364c84c4033805a3c84139802d200e17dc1fa8fe50c5a097c019845700925fdc93d8ec126261834025885706ce1414319951b1fe209f4359833b10664f8c3f0810d083201a2024c27308ae00cc01690070bee0fd47f2825f2fde01247609313009609fc7f881090a0a546c13e87bf11321322282c457006617dc41f92791142132648b840d0cae612a1b3c4570bee54541b38e0b107d09fe00e9708809300b4139845704fe3f9480397ef070a4c4444c80491fe214149894049861a012213fd0072fde0e14181832906363b040248ff084e74014016d7ef04e63b0446c83292b1649ecaf2801b005a00fc98998ad2fb209fc88882a1237109fe1fa804b08ae132493c9515065e498c13f82a1308e04248a044c98fc2145213fc457009609741fa91132206215c788810901264c72139c6d104e657940398d930ca2011c1508709222109ce13f84c91eee46e413997f726be0cbc21a931284e71324889806f04be1014b2b91b91eee00dc1fa93111132228c93c87eb26265844025951505621efcbf580e904e5132613f84a905423d348889597113249e4319803f0952565c44c92790bf200dc1fa931304ba215c025951501d2024c07384c88c674d7c1979515262509fe2fc803707ea09fc25482a11e9a440c13086b32222565c44c93130c1a3e4c327883284ff4504359911304be3ddc2fc8037080a0fd48dc965726265844025860d04fe20c441987eb0a2b2264bf5809f0819141693c860d2a2a2e6c197820d1ffd01cebf7957911b212c418d832726263b0401f825d00e6401c79090051ffa3f947f897890bea00c41fc807902121452039c25d006a01cc15091111e9a440c88581090d660fe4282407384ba3ddc8dc91132282467c2f8810900e517463d787ad18a1)))) (q (q (ReplayFast.packedGroup 6 0xad41e1899100665504734877d0a190ad620083090ade13d497a82cd088e1bec3cb879109de1f341c280d5010a0b441db82b50586118c1719724869f0d7c69f42e385a20b341a78be705c635221a7c2d101aa076c171835f069d0b8e16881ed0142230c1658f2720523fa417185a904f634ca15ac6fb0f2e1e443e6864b01aa1b9c15a8369096e0b0c60984292e723ec4666824715e912de1b482c3193a5eec64f42b58c96035415a84b72c6659945ef8d391a3209ec0508d7c896f19e41eb88c30c96035416887ad0c4612dc34b832512561cc49028c4d04f65dac2f382e31a9d0ad633c975926f261544958a710426091c90282b504f62bea25bcb571a3e163468e444785a24c04223446381aa0b44599835f194110a6657833b2a76326a1b4c0d505863262184c7912e3504de302804504d204dc7e9832b208e3434295903a826f40141818129026e3fcc1b4830920750da679681371fe60da419490470d66042480283030062064425b844508c610a4026902a896f1814022841b0a3a410481b81391dee20342c1893f2062254c25b9044885300c4084984486d304dc0948529065904de302831b0646411c7968fdf009640140c89013060601148208f3b0ea204dcc8d8809088a240420d84970b6d0c267e98109032a3cb47ef8031061107b62c581d90d0607b46368681163a059c1b4860f152610a41af835d06ae31446178c39132e0b0462285fd18390da63408b1d03da31b41b48a9309f2172a1b4c6a10b1607643418c630d022c740f68c6d08520da462d942509d6314463480cd08ed1a862c5868318c61a0458e81ed18da183c54986a10af2316c1b4c06106d2205c33794ea8d43162c0ec86830c1e2a4c21480bf03da31b43408b1d0ad2318c63885ad2071183e27c8681163a07b463685cb98b654ec3074591876a27f22c5ca7103da31b43408b1d02ce15a40428c710f4e164462882472a760b1c1af8e230d46162c62d459194e2021463887a70d06318c3408b1d03da31b43de85910b96169c1668c6f15265b6c0e5824518b64ca40308c2f0dae1f722c8c7bd0d022c741ae85908b9729c40428c7103da31b43408b1d0ad21bac952838507760ec46178c450dae1c9c2e5469f87764a92341c68309e2316a341c681163a07b463684f509ca2a4c4a58c688d0307b4636857b0d0205bc5e78c388d030354549949918e21e9c759966b173a3144bd8888f11ca224c53881ed18da173c63184f109ca316cbd08c688b9f16b485241ed83da2c742e7873f03da475458e45cf83da2c7406a8a931d6615d45388241293206246388c6f037616acb348c51173a1eac2e78ed50da204a429d460f859a314229ac35f02ca277c238860f2882580caef41ed83da36ac29a4591af8e30ba29ac1ed18a2091c0c48c6f06be388c44988b711a214d462d97cf152613d42778c6318d24eb41618c1c8a6b0214638818918de1c942b781a30f2213ac27c84f118d22a4c631846d019a169c2c884cd09fe2e920f6ca710d0231c4b348c51173a1a0c9a1888d1252224c45b88270b5626a4baa81ed0da213fc094856f0a691a0e0c48c6e8d0359a43bc811b18a22a4cbe78c5a8cff169c918457d8dc663fa215c57d256d10a60f5809b18c5034e069842908550fb61f682d286170c2c80d46698bfe3872332c6650e163efc0c890be8ccb004c0c88fc28cbf088c495465d8482027413e465b82520e14c20447f848227b406480cd06be16ec3758569243e223c449847f2c960184472821131d65a121c1c3831bb227222a0c9470435084647487ff0a82087410880f08ca316b4b3683a52795193e1b9856b0ebd18fe792863e8c933a7c81246418ade517231fcf2b2e623eea31dc27926fd18e606282190c6b40cc15f463389aa130a314d43d1e52011a184c331061117b60cf84f30bd918566318a8f18aa26c460b400d860e00320bec08f02f9051600d814488f71e5c23d430b80ee0c2a044c63f01110a7600c829c88cf119c2d944498c2a1122313c01d3035177e11f88808b77091c50b41898ade06222a4c3270652004a28ad6bf2d151436a01853a8a0b1b24731437b87ee0dea264c2a124d90e6614f8398881f1a54207448b8bca122a23dc7910dc110aec7d8ab08853034c0f580a1150d0d8682283612041109e9c9978688331cdc816436785760a6439a82d686770d4416c834f16ea0cec5c48367170e13e42758a65170219dc06693ef162d0ece37480ba86a30d3c5ba8351134a2da21a8c34f16ea0d9c5c3833b17122c5c32a83a306a229944d984eb17010d461a784f916e90d3e19d8b8906ce2e1c1a78a6506a22da458b86231c090d461a78a6506ce2e1c19d8b890f520d4416c97df162e195404d939d15510d463de833b17120d9c5c385e32f8e2c5c5ad8b3f0c461c9c36b9892869f0d9c5c384ef170219dcbdd9769170624c42b7834e86772c5c1d98b6906ce2e1c04282d92bee2244498888f128e0e84440841916ea0d442b78b830c460534bdd97690d361a7c7368b810f0619c43258b2b26a60edc070833a86a30d4458b8367170e021416c841916ea474453280bf0136188c81d4351962e0ecc5b48367170e021416c95f71126209c1d0888108320d443d8856325d24744532809b213608640f4812913f61e6a20cc4f9162e0ecc5b48367010a0b641d08a650136) (ReplayFast.packedGroup 6 0x47b205cd01301720bce165886b05e502e6014901301060f7401c803d1d3a232444c88a3223e203c165886b23da474c31586cd002211e4bf691e70f3e16942c286770d5e1eb415b4011802201ac85080b88d9b0c4c8be4681a0c23f4c15090be89af48ecc1340d581aa0e8434040d58f5e035456d809d26ba4d6465580cd1aca0f8426b8651816a05aa26bc0d515b602743d7824309ae086432844d781aa135c56d46518ca252646b946a9813a4f1a26bc4e509ae3572324c6490cbf00a456d464983da16ac0dd81d9048207bc68188250cde4e6c2a6c2c11955106e0c492c31ad65154b638b7c840b023c0738205036a07da1a7c029159907ee1eb81fa864317b4b924203805202d42f682d2816b13e4b5780b504ca098c51c82032d6d02d627c8179052202d4082ca450642041205ac4f905221a1c0bc8263083629143628dff133a0414aca83230e8202d2161c265064262c205ac4f90d9a27f43548649058659bc2f698772c6602d42a68b6714c62df45ac98a504923814393870b307502d62f6834f0f5a61dc27c89fd2c66153432a83dd0322197c05a937f2b2a3e2232fc65f1366408a32fc6771a763464b9d86eb0cbd1b3627c81790d521b12363cb6714c62df45bb98a513651b163878a448d5313e40b596af0406099451c420389f20a44101822904ca61e2101c4f90c921eec00c81791bfe4b6414e82912d5e17b435483470642099418d86bb04061864bba98bf09ca59944fd98b51fcd1aa613297168c934be4190921082d713e4b88934925f21e7437b816b0d8d15361c289fd2f7106b60aa81ac89f35354b7d8cc289df16b482143378e4a06ec065812306a6218419b8610895b09041248bde811b023431e98b08047008cb85845723ed10ee18d95648837098c52043ff8e6e11f21c5c1792f4a502a1b4d79d2be5058e0b081630f9d0bee0dc81f681f31bb407c42d1b0f6333a156c7730c2a0f720abc37f0392055a12cc28d05f5095e85181a5873e354a07fd75d0d350396156892c81b33ddc7b486c51e41030e35482fa816b55fc69c4089867604c416c402989ea13e44fd80b509ea00a416887790cd500a605a802901ca0b0c07f825909ea0b440d285bf1b5e25242a7854d01860364044823a834b00a407280ff09f20b342778e97317e0b8c0d286cd062d02d601480e501fe13e427a8369016a36bc2478948816b0da405a802901ca0b0c07f84f909de13d4168866b29725e0c5d187b50876095c6f88bc91f4e1c2c1ff436989ea13e44fd40b5805203fc27c84ef09ea0b4405a848f087610f42eb94b9002e106c92c40b589ea13e405a80e480530b3406a84f50052427c19d80e509de0b44b37873c8053035427a833b01ca0b0c07f84f9059a13bc1688369005a09e41c5856b005262fc05a438b9a9232c46bc8247282d00a6c2880291936350c68093a90f5a188c7cd97e486d3035419d82d103da312c0e7c56b30a200a2072c4f5059a13e407f82c301ca32942778d570cfa073c1688d5d1a6e035462a94c5010a0b64afb888b240a4ea413c96650059073e1688d5d1a6e035419d82472cca5dfa072c2cd09f213d406a82d101ca073c5d185bf0cd65c4412b8a2d2ec1073e07284f5039e364c27a8ba2839f03fc17140e589ea13e44fd80ff05c6039407dc70b2041039616684f901fe13d407d84ef13f6252425682e301aa5354b88838b317e098c0e780d513f60b8ca6a97110c7e252416880e506d2415c324873b29a2531487c436985a20cac19486e3294a0da43e4473d86be35246a297bb1a851cee3da891b09de13d4bcf876c8e57080495245d38c56182c1fb85ef106601341fb911f0f7e174ca6d97ec8e430544447894708e11c1e38087070e160ada38dc24702ca5d2452546ff8952456a171c2e32fa51bee5d085388d9f1b3c51c4487b1c20d7424346ef845e08c49e246e9ab8a492c37446858dda1a1473b8e228dd362c496546e18cee49f236cc0cd0cee449499f459fafa6167a366c0d505a2377432b8d9a8d8b27e47a646b99ece078caa0803e8d4f007caf346a1813e0aaa34bc0e703d119ee40a88e5128e111c9a2804d0cf50e5e27f929685ef0e5c13d944d11060bda33dc7ab07a25f24b4282c70dd617c4a6c860b0da6245c4339275106613ec43d867b02451a0e3358431017d18061e6824f0c0118561c7873906fd183e4f680748c032664102458d813648fa137c58d04de405a2fed2b71b79172e1ae80468b1b09bc437458b8b163d747b1458b8896115c8ab450b9626295c4d98b1887cf27cc1f38046896f08344b6966f1c81118e2278db72765111e12395191c451106afb888d109e0e8498d43519d660d42214caf115ce2a9454091f31591100e30a833a880306e43938352821f12a408741db83b62f9a1dbd2292c750da6593940f06fd0c261c097a92e7d0ad628593ce84af13d43bc84ef056a230c12b82cb005a0b446308d9305c739a420142b584ae4bd4294852d059a0b442b180d50f2e1e442b784f5010a13bc07f87cd0cda5f4c30082d884af0b3415a86df0612095c9dc86270f221e5c29486e301aa4b2cb8886fd020a13d422080d51cda0b4413096a10cae3d4212bc7910f2e0ad418485290dc603543b5825725965c4437e96a109de1f3446182cb06ed0ad618480850f2e10042b784f525ea0b3446184470dee)) (q (ReplayFast.packedGroup 6 0x2fcc0138d3f0f5e13946b280cd213607b209cc65f004e34fc7598b7d048e0c847118893116e1ffc4478815010a35cc06a8d6f145228ac09c8d6b0ade068c3c8813f26de41740778219043a3594047819909ca04a46ae95eb0b4e0e5c2ae413f804e34fc0428d731d662df419082471c46223c4388893049e1ebc1e8813f0326063c0ca8d5d09ca35940668e9b03ee023c10281b502b2082467083850dae0c620cac0271a7e3acc5be824701aa35bc0428d7306423e840f6413f9d662df45158a29004e34fc0428d73064204e46b5856f008d04e6123841b1c45009e06a8d6f0f7a009c75981a3262a2df41668d6b0ac62b6c0b38245027213946b280cd027e1fec078808f274e34a41e981c1042904fe0428d730f4e3acc5be87bd128e08dcbe38ce082730b3456d8eb316fa02146b98c5b1aba19aca6285a7013e410c3958fbb217606448da402781aa316c12d8d6f17e606ec3248d732cd252640138d6b059a2df4694816715b609141ca87310496153206ac1951a7e04fc6ae865f027235cc0428bf3013a1cdc06a8b7d031235ac3d789ed19c215f41c2847f26b1065609f8d5d0cbe04e46b9808517e602743da81891ad603545be8167048a57541298419032a158c1c28ce104320d74409413981aa2df409f81891ad6197c3a381390f4e15a419f8d3f254a0ec41dd83851a523384a6287270dae251411b433f96fa15a43d3816707c20d7c231865b0d4504e606a8b7d027e357432f8bf3067e027409c8d3e81ab04fc6ae966b1d66035469f413f8cbe13946b280cd027e12546b9833f1a7e5d1423c4495892a04fc0c48d6b00421cdc02f94990afa0f642524495831235ac1c284951ae6008402f9499094b2df40b38d3f06421ebc2b482c70b761a8c368888f02525b4c29c4495870a197c09f84e51aca033419f8d3f08f31eac6819358867f59ac19f8b7c827f197c2728d65019a06246b580851d66093c0e58d7316fa09143d38569027e0e1423193290762338469486d7046e0d741e994b70fba253409a923e88c71e9c5be8245145228ac69f83212f62106e44788950cf504fe0428d7327824a94047813f1a7d094e20c8ce11f5e2fcc3db87370ee240d4129822716fa1ddc098835d0a4e00fa19fcbf3047e1d1c3de86491ade06246b582cd02ce2b6c6818195019a35942728d5d017e19aca6298d32085065607887fb11ca106c2608d2882732fcc12387ab0e8e0f84ba2926b112600a456d85cf0272357209fcc5b07461eac09cd359019a13946b241358252061c10240d581aa2fca081c179148903a60b286f101761adc19f40b984065c42052c4592b91018e3be86452f8a4fd201cd17d01d24724052810300c60f7401c80b923c2104445187eb1f0e04fc87340b981d24724052806307ba00e405c901323ce3824451880f026a137c7c34135814a03a48e4806307ba02e479d9013062647bc09a9571092904d603183dd03223e1a05cc13523ce029407491c900c60f7401c8e091132447c25a91d3011e17dc01480b923de169488c94bf092904d6081806307ba00a409c80bf1f0e06441a84103814a03a48e484a523cd0296052849708f204e2052c06307ba118c8f08195014a06bc19d40a581d2472403183dd08c647840ca91ed096612fc8f391d31e760294c318102814b018c8f684bf07ba3cec25991d323ce03a48e4846323c20294081c8a32e46499a052c06307ba0c148a4831323de03a48e4830323c2065401c880f026a040c0859263014a476224ac51f23b1119e12480fe88c700a48f686ab08c6018c1ee84bf1e76082c233849501d21394952857b13e662fc4b8449589ca4a94b94446788c6018c1ee84b323a6479c07491c90072111423292671f0e473c451819127e5118e35586f50273479c07491c900c60f748098f3b0416129c16c40e981d204e431791ec827303a47c3806307ba14a428e91ef02724762074c06307ba3e1c0c88031005206bc074803323da1e544fd90130962082c8f38f3b23a62bfc4c6898f14aa18ac02d82f323b2148c8f7831d0e9a2c22179c07102164f64a7040e981d2119c8f640e99f0e018c0d783dd0322104c19d80e9202612ac8f340e980c60f747c3819105e60cea031c0630a5612e2031c6af23da018c49d91d31f0e439c02580290106404c8e4819f0a4a478407484650bd2131427440e9a39201c41fc8f870096097401791cf12e23cbc44c9275223e1efc3f197ed0a061b32031cf870d5e47b4873804b0052020c809802f1d3a11ac03180e701d2118c8e483f50bee12a429291e10e1e3cbc2ee8899031a49d439d91cf0e3a4e6433e885f27d60a8424a473b88ca1354c5f92a509f11c3e231844512e21354c5f86af23da00a404190132392250444f8927254a3e1c873804b095214948f085bf23ce17dc2968521258647bc8ec92692d0114960cb8c3c88c7439c7c380290106404c0178e65140a47848e78525032e118c8ec406380c6472473284b98a5e4792031cf870d5e47b4873804b0052020c80984050bee12a425c844512e21354c5f8063030a4a9455e46af8bfe3e1c0148083202600bc73490e7284e49ec8e9804b229247bc03886af23ce148447e91d88d9b14848ec46af8da2479209cd17d0062042c3588313032204e4406893f12a6479a2d2d6d9007a125c0ec92d522921b948be44798596) (q (ReplayFast.packedGroup 6 0xe14469894f035a15f403384f70929019e0bb858b0e961d44254881704860c841c287cb0b76223c469894f035a019c2b4833f03120bec2be84eb0bba21d4b4488151116224c0b282470f5e24dc37683d50cee048c074872d01a21c540cc83210f5e17d434c4199867e062417d87310afa13ac2ee867703421d443a588630332012c0d986130995068623681a083671cb44178831108e1f543f182751d56163c26940d1867e062417d857d09d617743a8874b0c1a187c417884701a20686278831880cf21d4b44881502ca091c3d7894f0dda0f540ce81a113ea02b438b85350212012c018860d0be21acc03387e10366642441982e70e5e048a0d6c5bb111e20540b282470f5e260c2b597e5092a068422884ed058a17749b4863482ef090c4a784a9102e204c40e9265092a053419f81770359204e75983cc87c719dcbb442438952205c1c2889510260c841f185bb0486162c759841a859f0b3c24a481dadee15f2409c4a9102e59ac2c5816510260b3c24a86790e3a57542b185790ade15f419f8623135e585c2ee865709ca0c6240bc35706aa162cb35832090270b0431a4811a9320cea405d8f1160a11a20e1c82d038518e6a10863890132d5c33d94d316b917a62b7853a805300a42f4401180520042363c0290d8d142e014850a80a700a40294807805263d2214c02908510fb601483ec880700a420141078052041a2b8c0290ae101e60148078900b00a4b4d411f8052047a069c02901a50f3e01483ce85c300a417040038052000a2b6c0290ad9200e0148e848ffb00a45e347f380523a9a3f8c0291d151fbe0148e6a8fd700a465147e9805227023f3c0291b4d1f760148da2853700a414d47db805226da13bc02904ed1f660148c0c8fa700a497043bf80520efa3e8c029261d1f2e01489e08a0b00a428241278052049a3e4c0291cc11f1e0148a0a8f8b00a4ade47c380525a8a3e0c02913011efe01492e28f7700a453c47b7805255ba3d9c02930491e7e01496d88f3700a4add478d80525cb23c4c0292c311e1e01497de8f0b00a4b31477f80522af23bcc0292e091dce014963c8edf00a452e42d380520b4a3b3c02914d91d660148a9a8ea300a44c4474b8052261a3a1c02915551d060148aba8e7f00a4556473d80522aba39dc02915691cae0148a5a8e3b00a454a470f80522a1a37ac02914ad1bc60148a8a8dcb00a456446cd80522a2235bc02915951abe0148ac68d0700a4561467b8052297a32fc02914e5196e0148a848c9300a454c464580522a5a31ac029154d18be0148a9e8c2b00a456245dd80522ba22d2c029154116660148a668b1700a4537457d80522b722aec02914c515360148a8c8a4b00a456a450380522b5a27ec029153913d60148ad089d300a455944e780522ae226fc029154513060148a58897300a455844b7805229d2256c02914d112a60148ac0894f00a454044a5805229da24fc02914a912760148a7a892b00a4578447f80522a9223cc02915c1118e0148a60883700a45414419805213f2206c029159d0e5e0148a8e867f00a4576432180522b4a18cc02915c50bee0148aee859700a455b4253805229aa104c37f0c2a1dca102c6b30fa253da0efc24303bd05f61e982fa81075c9c255986c801b00347bd805100663e22028c00d1ef600e47b380510a560812028cf6700720c640418f23001a3dec02884b11efe3e141ee9579060655442918f8080a3020c7918f85095600e40068f7b061e14ac2978f830e123e2a006c0831e46003402883dd02fa3e12028cf6704a600e2006cf6701063c8c01c80511e9e0a847c48e691efe00347c0820907ba094e93d83188413020c7918039283e042c44c93e91f0900360418f2300a23d3c1508f891cd23dfc24e8f67007217cc1048899001a0f7412992f70dca3d6419184b684a70c6401c400d8bfe00e429394271f163d640068f468413020c7918e691efe127401b80390be6425a028cf6701063c8c01c84051e8e067c1048f8909521c447c18051054e139c12942a788ca00a42f492d91c5255d42e082b928aa16646e2425381063c8c26284d504a5014601c80831e4600dc2f984051efa25c420688990e1649e47c5805129623d641979388841300e47a38405033e09e40418f23006e17cc32598b5054e125c427892d059608247be8971081a2264b9d92750cee4e62104cf67007210140cf98b50bfe0824ac742cb880a067cc5a84970bfe563c01c8f470c1a3d9c0418f231f4a25c4104c319021b384c47d8b8a817f19541254083859600a40418321021a02fc4fd8d9326160822086c86b1efe127c7c240bf9ef60c8401c85ef1ece00a405f81d9063200a404183dd007a559c96a8303021a3d62190c3211e9e00e47b3802901060f7425a84bd1f0a3dfc7bd87db1132447ca5f8f810e163e2c388851f1f050c867b3802901060f7401c972d2c6a5b6424b8f7b03b202142f986e51eb25c2418cc70b1f150b2e1658f88859b00a425f868284a754447bf424b8bda009a028c33100a2549a10ac3f525123cba104c3b7067506560ca8f67040b1c447c14195880a5c840c284a90bde177402590cf0e22438a09fc58b22a245342288f5a82732ca413d8b5881eb09142568eb316cd035639881c10c69009e09f8d5d004e34fc3d780d51ade04e45f980f503d904fe27a8adb0272) (ReplayFast.packedGroup 6 0x13ac66943958eea167415f437199a613ac1ac8cd90e7e333c1c7837116750e3e31187ad0ad60e3c49b894f2fa25da21c7c80110362de410e941086e30dc41bec4e519a10dc67598ccf06b23364311837086f30d6466c86532932336a1b8cbbb0e7e027424b94ff20090dbe27f8511289633521acc73f24ca2cec27b8ccf00c209142768cd320ba1fdc47987fb102a252c66a84f319a21a943dc89e519821bf416b85b10e3e2eec1ac818919ad0d662d493168593334439f8cd919ae334c5d488cb12560d641648cda86b31cfc66b8cd919a2334c5d488d3100202141ac8bba86c30334a5741b78f6a4b0c59d80851776336439f83610c96009c00d857909ca333c668862300c206da1b0ccd9010a0dbc39b80df06e2334c2728cd109d6333c31194ff06c10dc63da92c31676062466a85690dd6059c042873f019a19dc4de8ccf25fe089c9908a1d08d613fc782436f8e7e02145dd809b18490da66d78f391e4e0b640f1802286cf333c66f873d057a2ef21a4c05d1df50c363558348840b0c34102435984821aa21a1c6910ba10c261af844685ef196417b40f781ee53fa07ac24901e90bfe3559126859b1aac16642fb8d565e6217ac303004d0bbe61a86f085db06142b842e789b60b5a168c30d0acd0b3e17698b0857b2cdc5e2404f872a013a15ac6230ef50a4e6ce868280030f54000425186b20e7211bd717201908d631b848a82e30a8c20b414f829e05c207cc18916de03e411a81a315fa15bc272823716e62bf4231833b013a2dbc2d4869129fe2c4c81c86572086009cc5a802d0dc6419a11bc23708c508d607c84eb031208d45b74237a9862c4a11acb670c461ed45b9869109ca0cec32985a70cd6493207cc18916de15bc3488b6b046a1ed45b980f9067619ac32985a7080e1654384924481f32dac23184f116ce03e41f1841d21e908d60d18afd046a2dcc2318b6b019a19dc9f78b12846b1a442b7811b2d062dac07c811b16ce188c5b58463083a575c465892b0dc103e62b7940516960f542788b670ab213fc33b8463019a06245b7823505362bf40dd80f90b8608a42af86e70c461eb41f18eeb056e1b6449587250b0a164c5b9844f0896017c90340f983122dbc2b787a50f6a2dcc39280f92ea908d62b7940516960f542788b670cee06245b78085262a2dcc3d287250c4610ca07cc67708c623e445b88cf2bae1074a028b4b07aa03e20e3c2d3038e1f42116c6ab0cd1083635585ff04c6280c3e841cd8d565e64b2185ff04c60bbc33381cd133907ce0f98013007e0c1c834904b28ae3cca0f9c1f301460c1413990dd28ae3de20f9c30d062609cc7ab9457219506ce0f68bdb01361b920bdd52b09ca006a0b5c6ab2c85038e58284428037038c00d81b2823b5a843eb8c20803755e4a4586ab003604340bd811d1e4e05ac169401b804e1aac00d85790831006eaa195792916009c355801b023a0944169816b02f6008c79c81e30af6121a0bdd8bf2af9006e9e780190bfe009c355846502f60b4ca0e81f300360c24113822f206a0fc49dd829280374f3c00d86ab2ae658fa0bdc02708ca4f3c00d80192a86522c35582c102f655cc30382ff2b2a1bdc1a597f32b3657ac4e9417ba79e006caa195790bfe05ec106863714721a2cb5494e6841b083416093cf0036550ca4585ff057e55dc1188235045a0c22106c7910f26566c15f829304621da496e417b8bfe1aac31e817b2c85038e0d9820d01c505ee15d837906de05ec3b2963e81c71aac16993cf0036550ca4585ff004e17042df8e6904a208dc016863d01c60aec1bc817a84a3009c2e086ab010a5fcc15e4237aa8655e4a4580270d5629c417885b907861df437d420d83664f3c00c954329160b04a0e802d034e07ce9e782c10ef217fc35585b907da0fbc3f3825106e253340f9411da79e17fc35592a50f7a096c16085b90fce1de41b894cd048604740f9c237047506ce355810d0bfe00cc20c84b303664a9401082b52a824f3cbf9979d003607cc28641b3821a009c2bd86ab083200cca4585ff004e4f3caa18017059e0b440d9820d2e225a843c28487087a631a168c6ab010a0da410541b3805a009c538856f05e210f41c2866d03650b3e35583492c850ad635592b1254908367178575259506ce35587890c965c4401687d2835b0d74016410d8af2009eabc95430a7657542d982cf0ed610c40d686ab2af206cc013838f07b20df40868e96804f0b3c21882b5053649ec3b586ab0c960f741db820d05a22bfc58a855d004e1ec42b041b3859e1d942fd86ab2a464c040d985c2859f1aacbb9420daaf25c820d9c22b0fa106b60d6952b0b6608340d981ad8b6608345e780852a8a0b3c36181ad13f6120a167c7b5041a575435585c3045208ac1a597710ad908362ff9387041a1b0cabc95430a6d0a4e35597f30d9509d6355930084871aacbf942378d56563cbcc822f06865cfc1f78e1c845b0f0c1e682f50e72198c33097710ed260f42f541b3abe206b625d84b309ca1be4c4c41a18fba309a0ccd09920ce5d4a0bbc3670525018e714806281d31e9c37585690a8208da068c22d007d019e121893701a2162c033856b0afa13c427584f70632177424a86770e3a195cb9d40678952019c1218817059e1bb44a797850c4615f42bc804681a359ac033c1770b1612a440b82430642))))) (q (q (q (ReplayFast.packedGroup 6 0x2504a798fcb01b21bfc44c889d0d2a07840ee81e310ca414c143984901961c9c429414d823e3de40a1d27b007d047e7a28f211e9a01bc31682a11ed200dc2fb83f50c9661bc08f828705120ac41b1814302e223249ea800d01b222643a381d904e20f2c18d8f5682873d347b48f212b3a01bc15080370bee192cc37894101b222740dc8399255e1bfa08fc5f729e22122079cf2101ba00fc306825d0bde3dcc07984b11eda047c7bc85231ede55ecaa8411f9ee6078c25580350c966244304850f05a213240068f6f1eae0e247a640f39e423dcc255830f1b262364041804681bb14ac023852f01071c247bc40658c9612ac041852f140a148c01f806523250296867825d0b363fdc8bd84ab001a00bc01f820b05e20b64258917507f218ac17991770a3a003402381af076e029205dc175001206a2021c40302020b8a004d2650af65264759800905b209540d88173179e10640aa95f50252050c97295d50f1e1e4c05685df12fa077c447894701e6047c02180bb01b9047e0569873008e15946c08d7f1a221b5c311868481e733a466e8ce7198a0d540a640439abe14944148d5a801327eca4c8bcf251e106475992e52baa1e4c00484e11d2e1f0427c82e280134b943c78255251e00240aa92b7036257d42fe8e7b0bae178498685a30a36010a05dc153091e5bb2056c0011a8a10340568747010a0b642ef80bb0ad2059c0798d49023e239c47588e10cde22d4498881b128605a469b80610c465da451180ef08be066c34d86730136236a0b4c4eb015a021416c811f11ce19bc2ef837d0819047e0798d490f5a00046a280bb02ce15a40c280ad010a0b642ef86eb141e1034bb2944b09fe05a43bb8d470376140408f84eb0af2350c2d980cd0cee10940b681b527d616241a941b59dea160c769416d8cee03343d6846b2a3e4a1436c93eb1c8a187c1eb8eff12ce379a08fc0ad0002351405d944b09fe05a43bb81852eca1074079840d1a6e047c4a583591a8505a60008d450176512c27f81852eca107407980ad044e08c497f811f08321a341ca40f3817600046a2840d09da350c4a584f71a6d02ee40880ad80023514375840d015a0b142768c9b1a86032c05d82d901e634dc2b2841f26d20b2495140f389ee02b205dc0ad0f7213b46a180011a8a10341a8894b2db634da056cd4b0f4e00046a2840d1a9202b416c8eb306a202ec69b811f2f76188c030838f1a861fa41ec8e6d083a16449c040bb815a0b641a880011d666224a9580011a8a059c20682451a92352c3d386eb141a283c2bc84eb1a86033433b80bb036e04cc9e88efe8177093c206815913ba346c1e9872704460d4c3fb81b5225203c2056cd491a9600046a286eb081a07640568d370aca188c625952b29fe594c1d6809b2986625480a8d47126a0f24b798210815b15e4a9581d91a9600042068c4b29fe594c1d6809b202a40f41e696f731110006b378a0d141e1034680816d1936032c00081d91d6602141a88d4b048a05940568d3709d613dc6a18d4908de19f484f86ed068209ac0c480bb1a8e1fdc495872501e203ccaec822500da00bc0de954a815b00042228eb302da16c408f400182d2352427b8d3705b210340b68c9b019634040c48d47037602b4a4c8001067502b60c48d4702d2352427b8d3702da326c2768d430cfa0b642ef840d019634041ea8d4b0e4a0e4437687a70cde233c19b821b01e64da44a38451089e02b20b4c69102da05a408d9499023d05a616c83711a021bb4348846f1a9605b464d867907aa1c9415b83910246188c337816906c234da0b6cd01081a0b146a483790f6a352c0b68d3707e60d4416c818906de351a0b6cd0106f21ed46a587a5058a07bc6a482af0a7a11142758d4306e219dc37683d5081a1c941c8821b0246233c43a81692bae0b64b48944106a105a620680cd07aa283450785df0376417407881e5056600bc048816d02d10e762ba92e486f30b140f7840d03460b642ef837906fb350c06682c901e10de60d182d9058a3524680840d09d634dc1f9833b0312351ca4c836f1a950dc60c48d4686df530c62541ef9a921fe441087f7081a06246a380bb05b206ec1b7833b2932352c5f281ee86df06246a381bb0bbe1fdc68083d5081a05940fa80cd1a8613ac1f98d36817706246a38d491a020f54206808506a2352c23786ed07e61c9405d8d370cee0d862758d4283df07bc625435986b21dd20dec1bd037e346cc1b8d4686b3547c9bf416982d20ff2164c09b189506de0db837106b2336433b873f019a0b2466d949909e20de459d42c986de2eec39f835919b20dc4066867727de30920dbc73f06de2eec1208371098a0d6466c8cd1059202740db836119b50dbe7598b3b06e213141ac8cd90cee1cfc066836f059213c41bc436f9d662cec1b8835919b21cfc0c48cd5137a333cb6d878f268249bc235836f29764c9a1bccf19199d0dc6669835919b21cfc1b8839d199e188c1be868d01c20de459d92cb00c259bc15f8c2519aa0f6420e84e107da512c27f84e50b390fb639f806106b23364473866f126203bcc4a809b19b602145dd43d98ad65a14458845c86f30de4afa8cd486f3333c2b2873f1d662eec27289d919a20de404e94990af605ec81e437d86b2336439f8c7501965ecc4d8893516761ffc7598bbb048203c404e837c873b) (ReplayFast.packedGroup 6 0x222c902889311a21ffc447887511ca0f440ec97cf146228bc6b380cd20ba3a8c4c29327288a3a6c02e8059083a187c30d862b099204d403893a9089a5a446b6837b288205846879699103111361af856902ce0b1ca2595531031077675980ad06760c640ee835f09d635ec751841d2d4d010e2f68042836717b40d941a18bda06820e3c5ed038d076e2f681da805317b4014444b8bda1b1a223c5ed100d10a62f68428880717b420141ed8bda07b212fc5ed04bd09862f68260888717b429941d58bda075203cc5ed00f10e4e2f68392816317b405844418bda1242219c5ed09010b862f682e085df17b417744318bda200a212c5ed1771107e2f687f0883317b43f744178bda2c0a208c5ed185910362f687da880f17b43ec43f98bda1f4a1fbc5ed0fa10fd62f696de87e317b4b2943ed8bda190a1eac5ed1b350ee62f694c4876f17b434743a78bda59521d0c5ed2cb90e662f6965e85a717b416943958bda1d9a1c8c5ed17810e262f68cc686fb17b437243798bda2f6a1b8c5ed16c50dbe2f68c7e86cf17b459943618bda33c21acc5ed17190d4e2f68cb486a317b465c43418bda34c219bc5ed09e90c562f684e6861f17b425342fd8bda2f9a179c5ed16890b362f68cf4859317b45c842c58bda2d4a159c5ed160d0ac62f68494854f17b423f42898bda11e2143c5ed1a2909c62f68d2e84d717b464a42278bda33ea112c5ed1769088e2f68c04843717b45e642158bda2e4a108c5ed1911082e2f68b7083f717b460441f98bda302a0f7c5ed0831079e2f68cb083cb17b467441e18bda2e520efc5ed1aa907762f68d82839b17b469a41bd8bda32fa0dac5ed19f106c62f68cbc833f4b1495a418b8dc60cb20bac24f27f505ce512834482e31364402416d821244e20b4d7130791053e89782a124a103060a780c082ab002c22c804682a7078c3a682d0829b0624256411fa9fe13ba05dc2550175043e25a877c80a702cc05b81f903fe014c7a9823a81e70d7c123976701e618c428140f386be091cbb38893104e223c47283e12f9e03cc6b3808517da0e8404d810f043208740f4812902620d9c22086e31aae017c2f485392d8e3582087d7cf01e6359c0428bed0f62426a079c10f2f9e288450f87b121362fb412780f2821f0e8c32a835f048e5d9c44689290f62087407f88730e12279c073932e81e70e8c32a835f048e5d9c4488931111a24a444987ff0f620f4407f80f12eb2514c439861f0c3602640498673026a1b4c38486a302c620ba06ec24f1d661ea432a84f12db65d1c275878f01ba1e0c3c586770ce619d407993b1074609244e28e0528d20cec51a8a373076224c30f809901260d7c369870926de20bc09a81630d4503ce278974709d65b6c3c780dd0cee1e0c2bc85b31d6619540568b6b013e091407887fb0ff21ffc4728929126a62540798d4f0b4e4914384875481e73acc5b5818924de5b1c6a640dd9d661ea4aec8935126e234444a89c5015a0e1c1228b6b099e2ea4235934116dd033e0668677048a03c49b087f70ff2338c4658821099e11ac0678bf5074e04c404181e903761df46b840cf848a4d840678d2b01b30ec495240cf848a4dc4054c2c11959020e1228bf51a56026c1e981b9044201f60b3816500e735b4b378d0e806707341e4400f89ca3c1a005c00b1ed2003c0198f76801f002c7b480731e420a040238f75001e3dbc291808280230214a7f400f80e63c840058f69097a1e347a6862d0c0a01f47b583f71eea17bc0548281008e00fc085800f1ef25f0c7b9800d0ea60a7c2a9801080e7023c067400f8d62182c226853f00e6235c43482db001e1752067c00b1ed23dd40798f448153002c7b480dd1ee900de25194bc80173dcc0548f7900163ddc067952b097e3c84c1488a30fea12cc7b68071006e125c2fc816b1e9a00b4acf86b915e5033e0548f791ee6002c7bb84050e8e033c79082e33052227c48185b72e86079c01f95410019033e0058f77010a62a2054cf730152002c1668f7681533dd42f98f21293e227c48188a30fea1014171800b1eee49ec01f974303c61d1c0b58f4d005a2752036c3030795002e202800a802321ac7b6400b9e8a3dd4306825d1ed217dc1fa800b188e00f4c55886b1eda126c31584111132228c4328833101e1ab40368f790d661ac47ab8f6f024a0044006831b2a9a59bc17e401189361044451880f1132447c01f83150e12004402397ed0b022e82036cc47007e00f4be1956725aa00341818f5702123eac09d8f4d03b2568a005cf691eea3d1479080d904f2192cc37860d04ba17dc6d089411132226c93a9279223e219c0058f6b0cda1f8c9cc87a12a5a1bac33b86952752217c42e80710c565fb40a587290429002e7b48f211282228c3fa880f1132447c93c8f751e8a067c06c82790c9661bc306825d029a1a4c34a811f054e011c22987030e123de493d803f019e003415181e1309a043c054800b018e01b4122818b03f6578a067d27b007e180c20e8f691b42562c1948627002e00647ab96ff0212033c7b692770c8e396c1dc40cfa23e00dc2fb83f500e218aca8897ed042a033c39484c709a1053606c819f1e8a3dd4306889b10ce226488f8f211ed217dc325862508a6011c153811f898a1354a888f6c81b305347b48f211e9a0a84316811f1eea01bc2fb864b30de)) (q (ReplayFast.packedGroup 6 0x53fc4f781ef0eda1ccc39c87352ba24bd418e829505a60ef4016816f13f6252416c833b0f0e045429c812d31022d7ca0584dd16461dbca1983690136349c1b6411585b253fc9d192c9022a175c08b8b230ede0e646de8eaf2fb634920adc9ef03de1db43998735063a05240ad82d3077a058c0b7d38f0926348c4fd853882c753fc4fd894882b71db439a95d125ea53fc16080e102a6547c4a485c709c1054e11c841922be124a0a4c33b072e100c62a82c12f9e02b2092c7b5001e1db439989ef024a046cc678461082a5612092c01f03de27ec3da8085001e5754b6595d125ea27bc13281252b49003e0a9814912f60b4c00f85b3001d054e0a4897b05a6007c2bc800f83de003c9bf4149803e009c2b780271b26006c2758e9904ea1ed417f8e692a8628b4c4088e3313d04962e1847d0452647200fd4990f6a0214010805f09e2139400f81532e6a15bcb9a8563004a1f14685801b0cc2198c18681490a7204940b1832c82a7007c27284f100be0084a4c808502a6056c09685e90a7612fc33086630ac60c340b1c01b0c960e140b1802d05a6080c16787fd1e4d058e0f6850b07f2188ca978c4c82b702140a9949917c5054e00f87b5063a198c28a401f89ca13c402f802129321ed400f831d0ee25afc00d8739317e389c0ad8149061a111a00fc4f109ca017ca4c808502a6007c012843d17c617a20a9c4e509e2017c3da808502a614c429d81630a2615448ff8d0b0cc61d8c73341638f9a11241ff415389ca13c43da80850b8215bc3e68e93087a1ce40eb412d8f6a246cae885390d921432089c4e5015904465aa8d06821300fc00980d10e1a42ca062c31b04ca05e43628485316102fe03f801f05820a743cc81d0817717d40a940a9861e195420d408380ea026c041409d86be0fc2041cb090caa0aca03ac58b0caa0e5200bc0bf0011005600b801f148d00260378d4100120d6c1018ce2801301bc6a0857d049601d4aa78d6709ca00545bf800918e501d60378d410afa092c4df88930ffe223c43a88e50f6200545bf8eb317ea28c404180091abe475401f8b37013a53ac6b680312bf63a6c10e80c7019202ec03a8d0e810700545bf95f51ada020c2ad8d0e810701bc6a0801516fe3acc5fa857d049605bc15e84e51acd01f6064800707f901d6a2786f327f2183472389c702221512039c2af05a501be00a966b16fd005600a807300de4a941d7807480e700540c2987700fa4a941e582c100e632b203ec01500de1ef4be3807586ba338a037d875002b00542b195d500de35042be824b18ba01d45fa95ff0136534c7fb8d6709ca53fa03acc5d00de15f41258d41137e224449887b1002a158c122807d00ea359c06694451d36192c1518083015101d662e857d049635044df88930ffe00542728d5f2a560ee404f900701de064c623803e80df01bc2be824b1a8226fc44987ff002a158c122838518ba01d41da807d015203346b384e51abe54ac1dc809f200e03bcc53833c815334ac62e857d049626fc44587b107a207d40e08d71262a1e3c9a0935925b2023c016407597ea15f41258d41137e224c4138015048a317404d8075043207a4043c193001501d612587b1213615f2037c06f079a01bc2be8245002a002c0c9818f00ea00fc12781c904023174169802d05720a342b4823b298e35b2037c57d048a005400581850326063c03a803f1a8225ac0bd857d0496020c5fa82bd1ace01bc7fb95b72d8901be2be809d00dd020e8bf824f25b6092c041857c80eb05ec2be824b1a8226fc4498d2b28da05f45fa83c522fe01d4041c08f29a6359c27283b880eb15f412589bf11160f447fb93c101ce35c40e081f480df13946af4015801615f4125801500de350403a8d71010634ac952838513ae3172041c0751ae200540378d4100e6338c3de857d01960f5c12280470bc62fd409881bb0ade0b940b38d6c80eb00540378d4100e6338c3de80751a56011c2f18bf50262640c01f4075802a15f412282af0afa092c62e8063005a023c9b840738afa032c9528c5d075e0eec041406f802a15f402c8a31145e092c3d889bf111e23944a3806f060601cc6b682c70612059c03a944b2f921ac415e897480e7092c00a857d137e222c447894710ea1ec406583d700ba09140c4966f1ae2343c23881652d12277c35181f50be206ec168406f849615f400a9419048a19e4bbf862d137e222c902861112e618342f780cb11261ffc078806f19c6223444787b100b201745188a2f13ea183c68795151ada20fc1f481891c5e1f3c0b188351ae20b5409681bf0a0e044a00ac57d049602a46a089bf1126223c3d88cad00b201741228a31145e54bc30d82a517ea093c62e845d00e6338c4b589f51a1e021c74d80c5043a22bc351812d0029021e6718c5d049e092c3d883d10afa091404f813508a6489c070808726fd031612587b10afa3a6ca6980c51ace10b49bf8309010f021c6b640738afa092c0548d41137e223c43a88e50f62016402e8a31145e0c0c03e86a31b9204240859689289601ca22ec093018e3a6a152c24b0afa02a46a089bf111a213c656807d057a359c34680e103b215f415f8c5d06e609e404d82a483d32fd41b981e882fb209c0dc869702f90fae12383eb111e20547d6945288a7091c1af83eb08a618c42be4453848e0d7c1f588911262) (q (ReplayFast.packedGroup 6 0x270c4b98ea32efe11dc44788931116017402c861f0c36193447288d1267e01c4226947705b613ec1d988348237029c00d801d07c25f3c08d8b4112de5eec9658b430ade1be208dc01d021a006c3118e05014e57d4208410d814e006c00e800f001233ccbe797bb168e57d467b40a780360f8400780a700125f3c5a38eb306fe003c053801d0012188c00d801d049203fc007810d09ca5b72086c00f1861029e00e80a7021a188c00d801d049203fc00784e50849043600e801b021a3acc08d8bbc821b006c00e810d02374dcc2728cdc821b0434053800f08660f84b88800f02f60f148bf410d977a093c59e83e12e2227a44f5801d0f62006c05397b1111a24a4427889304920f440078363021a31dc070942d184e10cc0af8e0508ba5e1c439861f0c3619cc369870910620fac40c8135023504363d897b1112224c4445920511261ffca399237120e4d741a4929e814f0e8c613801b07c2003cbe780a71d660dfa00ec3e10036092c08682f300c20074092814108850496179856b003601841f083f5024a0e441278141088216ec0af888f111a205445989292e9a04a40a186d10c8217a420e840508b5050e0078227031213940da867f03c905060078227074607b200ec24b021a0bcc00d806107c20fd400e412585e60f841fa800f044e0e94b368441112615bc0c48165116e06d41c4975509fe22ea086c24b0ab63acc1c883e107120754092801b001e089c3d5810c824b003c1138eb30722006c12483a51f52224c413888f10ea239409282af02820b342b29363289e4d947239672828315ec00782271d660e441d2825528b2062409489ab0369049600782271d660e4400d8249074a3ea444988d106de0504c79844f024905064688eb30722003c113801b08a204969b485cf06c213940f2410d924a07b200ec01b001e089cb1583608037003c3a0801b003a1cac7598255096e16ac2d682cb097215ec961878f27ee28ca00ec01b062a003c3a087a9030a007401395d5036e1e141e8810d024a12dc3dd89d10b56223c44582cb128e062439d85690dd65f24a1c840f23c5049600e95d5036e003c3a0812507461c3a092c01d2baa06dc2dd801d030a57543c281b7024a0c52086c185003a57543c281b7062a0e142dd812500360074aea81b7070a16ec44788e5001e1d0425b83c70b56050c165401d8036003c3a083150af21cf400e92a5021a12dc2d684b90ade139439d97bb09d104360868314803b0c542bc873d0c46158ca9781b68037006c0a08315001e1d0416086450cf21c3cb35801d1b9a57643958725125e0b2c472814383125bd439d4141803604b61c292a480370c540078741036e1c3c32a83a3084e091c00d41258c621cf4759872b048e003c3a0831509d613c427485730971048e1608c7c8237212c08bc28b055104561608b20821b28641d88741003a0b043224107858231ea06fc2c1190102be39381b907a602bc19c833503ee5b3a057c72707a6048c02f888706665142056d5eb06950196876893480bf09042004025801e032c33c82af084a0b4c3de84070f5a5cec9f6892b240a4ff401085e301a6616c57b4021967226c4665401d8e864bbc387401b820e0924759872a802b00540a04011aa36012cad7400fa932003c371801b0af2509400892cb004200747af4021a932006ca12800f0dc6004496592ff0452043423a401180364bfc11e9425023613c400786e30da25264042801105b202b419d8e23111e21c4163825119cd0046007801b0dc604342bc80470016008429784610a4600fc24c801100ca0be47ff4011803613c40084021803613c404294ff05c5007e22a918a8037003c36f86db0dc61ed4042801f00421394169801b147e00942e0856f0a3e017c0a381c30ec200741c18231057d017e00786e309ca006c01082d3147e017c36f94990f6a021415c80af0ec20f0cb58828f28aa08ec923896109861edc3e28182815f003c37184e50036017c0574025801e1b8c272801b00420b4c51f805f29321ed404292e9045208ac15f8025015f037c9cf87351b29009636f86e30e8e0e143b083c3051e5e8cc688dd52596294c1f3804723064aecc428b4d083e050c125987b02620af42ae401f803e5754169800f0db61b7c0f786890dc6009c3da85c304560afc114808529fe526401280df27724e7c0e18a27069605dc21c8437259600646918c830b3d00963da85c30456575400786db0dbe1a2404294ff0dc652643b0801d07863d7c14792cb31a237540238a5309c216742938523007e0b8c04498da803f003c36f801f0ed63bcc95282e105a5007e2e0808529fe07bc00786e329321ed400f8489058234b4012833b080600b41ae81a103ca31e44d884b8804b1ed424481ef0b8234b4a4c800f010a1b8c296856f0a5253fc4a482e3091e009412587c70086068432b835d02723fb2012d4ff06d1007e00786db0dbe07bc344801f015e1b9c28f85290ac60214a7f86e30da252641e182d328aa0384012894912c20afa012c29b1cda39c4056401fa932003c04286e30a5a15bc29494ff0da21ed49528209055a4044044833b19a20b1c673400f803e04942bc81ef0ade17043da800f0eda1cd4ae892f513de0c740429499022a0b040a9951f21521dd401285c717c604b208ac0850f6a526400f800f024a17042bc856f02b6) (ReplayFast.packedGroup 6 0xde012802f013e195c00e8021010a001c5b980dd09d603345b5400786c60b4c15787ad004a00dc44889310d3a1a6c3398623000d00debd889c5137e0e1408889fd04fd001e1248893111a1ffc42780ef01e2001c06380c900d21f8443281168043003c017801d004a027c05e803700422d5c4048e050c4613ac5ac4021805e007424b952b017a00dc3938657004a027c010805d00e207bc03a80250af203748f18213019a1c34c1d8b6a80eb0094017809f0cae007424b80bd006e01c40f783c500ea10340ac8791015901d600e8497314e10342bc87910f263d7c20c831f315e14ea038c2d326fe13ac13c80b90556188c427892d31290176017801d05a602f401b87270cae009402e868d09d601d45b381510c724ec202ec49700ba07ba010c02f003a0b4c05e80370cae009404f802100e201d43d68657004a027c5b380f5306101d6012862308ce625407c8b6d311624ba038d2cb016a188c0729894804300bc32b801d017a0f4c01b8727004201c427583de80e311140178657003a02f41e980370e4e0084275807080431eb401286771366008419240718e4e1eb4012809f16d626844d18b5104924ec4beb845d0eba1bb480f82dd00f90176222802f003a125ca9580bd0f5a195c012809f03b245fc803800b078a13acc538303007e646c064804d271662745b540378cae00945b982491f6203fc5c7862309d6002200ec7ad005e195c0128037001e03645b2801d00b351cc35a93fc806f00bc32b8025013e00dc009c4970e8e54ac12692a501b20eec00d86d70a2e0efc95a9049237a028cc4d8305002500de01b84970f7a103201bc02f006e1ef41608b3125de178c5b040378f5a00bc32b8025013e169c39282c1025a265494e84af12ba256c33c87ff126203bc34d845709d62ca2017c00f163e194c017803700364a940078b1f16260e7c02c4037805e003c58f8653004a4a94589859700b202f402e8573263e00dc58c405d93fa377202cc059004900be0078b1f0ca600941c2802f00360eec02ccb130b2e142c07f8037882e13ac58a402f801e2c7c32983030dae00bc58996a104ad00be1c2800f163e194c3d482c107622c2c58885c5246d009eba5801a804b00dc37a800f0b1601d41ca87a9004e127c1d6802f04a616aca06895b12620092017c395005e13942cc84f10aba5eec0a64037872a00bc27285990cee009c24f86f5001e162c1d6807508c60a6cbc3402f8dea003c03a858b004e127c19d94ff2a560284277402592aa0092013c0270036003c2c580370dae1ef401783952db6157431198930de900de017800f0b16009c00d839508c60e7c3c290a32a92194c448833b126213c42ae83e309ca1662017c00f0b160e54393867b01b200bc19d8653004e1e1400d81a508c500be007858b0e3e1c9412993390b320e54af78058804f00dc01785990d3e009c1ca877f2cde016625697bb09e2157201bc395005e166433b869f08c61bd42a1858b074601d409e402f89ca009e01392a5004e003ca95858b072a0cec37a865708c60e8c0ac984123d2169c1294027801e162c1da867b0e4e0eec23183d10dea0b4c1c283950f520cec32b80270b4e094c0c484ad0dd60c9433886770b3213ac070855d0c461a6c07f82bf1256083c99d4027801e162c3938395142237344ad867712621664c4a84eb0c461572012c2c1098100863768b4a803b0b0459a401b806e0084179801b003a4a940db401b80360084013836109d6092c030802503ca003c1c281ed084a027c67f4027804a00740db84c52e8e07ba012c021003a06dc3de801b09ca13c4961836104960bccaea856f12960b32010c021003a5d1c0db4021803a06dc01295d50ade1ef496184e5004e006c16084070caa00bc59e8c7719be091497793610042023c9d38276805f00bc5a097bb168500be00e81b7003626c403081071112048a012c01d036e006c0178a4d006e0092017c01d036e006c01b8025005e0b04013801b18ee101c3118061312a027ca504037803a59ac0db402f8036009400e8115036d009e0078227003a06dc3de801b004e3accb6d8b47001226c406f4027803a06dc00782270f5a006c5e182411862026c1608027190201bc9ce84f12db9009e00d8241003a06dc00782c11862320404d97b320be4e6a00ec01d0af2009c01783e109e200da017c01d09d63acc00e800f005e2d1c0388cf2805f0174759801d088a006c124802f06c227c45a085bb111a24a402c8ce50ca62654bdb80ff19de1e0c33a86730c3e30ac0c4899f01ba33b436980c91f3a0c22017c7ab00ba076400e8445003609241e880cd012219dc4d994d32f6219543298893111622443ff88d11262417499f95d70dc200bc0268f3d1c5a182c3f69275085e1bac20782c68123007404884f103c9024602e87ab003603349c581ec80bb003c02e8cf3074630aa02eceb3003a003c02e8b4700e301c42788cea80e3003c113925300350176759801b074601640f68c2924a62c3202cc4f1003900de007837f079a109406994ff2029007600d801d04920f8400780a7021a046c4f48cdf0cee033402c81851d662ef41d5934326e64c8c4d984311126025c04887ff116e234482e933f09a252cc3f0911f0ba616ac01b40598036029c08d8cdf019a007433b89e913d604343d8824907a20f84b888b3d137e)))) (q (q (ReplayFast.packedGroup 6 0x364728984102ea62fc06a40b9803655e405c810700720ea41cd832116e6077c1ae838e820f006c31182610026002c0308457066e0e6c8b940b9806602e44b5801722fd03fe007974b06e503e63368fa7060e04fa048c0910cd903de0c88061165e106a078c03331ad03b601987232e420a8c072c3171f6901ee185807a81c30ca4ae840df93fa044206ec15900350366169937f09ca1e3206ac74505cd034e0598c47307e58e4a418157038a3aea067c43b010a558a064c03d2cde051c03f84d702e501c620e98bf07aa04443bf807107bd030ead5801a81470b4c00782590186093c1e4405d86360ca405140598636006a019c033001e54ac272805d06220324bde87ad0c961a7402c82d3254a0e1432580e48193016402e82d3254a0e14325862301ca1a6a02cc05d0f5a0b4c952800f02f60ebc32580590136032433c80cf01a6188c34c892b240a035435b976b0bb9035602e87ad019219e432582d300b2033c06986230d3224ac43e809b254a003c0bd83af2baa513430a97bb0ade1aba069c09b001e0c440bd87bd2f8e4a941d78009052647cc28140cf801e1394a9540c980b2026c169800f062205ec3de97c72a561fac06484e50b49032616992a5001e05ec1d7875907a618d4393805d0c461eb433b97bb056e137c376966f0c910166047805d0f5a0b4c952800f062205ec1d79395070a1ef4be3952b0c9601645db8bad0fd61c9c1e98623312a24b4272802d12522ecc383875680b3003ca9584e500ba0b4c007831102f61ef4be392a5075e575402c8bd3094a2f5c4d897bb15f615d45ec405980ba1eb4169800f02f61ef4be3864b0192016420d40c9a5de017616992a5001e05ec1d79395070a1ef4be3952b0c96017404781b307a6032411281f90f4e1c9c27282232ed619f442c885d005a24a40a587010ead0326169800f02f61ef4be392a5075e0174a95809b019d017616992a5001e05ec3de97c7075e54ac064805d019f139421440c985a64a941c2800f02f61ef4be383af2a56192c112837904f635f405ac4e504450176007952b00ba032c06684e506a50176120831104960b4c952800f02f60ebcaea952b00ba09ac27282710cfa03c43fd87f711ca232c4fb856f06810176188824b05a64a941c2800f02f61ef4be395d52a56192c05a81bd0f4e43240d884e506a662a4961856f00ba03b41a840b584f60aac027884c80670b04019800f049e05ec121816b157e0514106403380660324c548311001e647c17d817b048617fc0e38377016a00b2064c00f02d500ce007803302f502de2788006815b053c82340a78efe0f7c1ea93610221025e27183de805702dc059802a81033fac6fb407b865a006a03ac00f2a55001e003833a80a701d41f7803d04d20b04be180372dce522c50c824d03b2006c1408c47011e5efc03d85391d6601f424b84f109ca15bc25a8053076e14142c080811f1e1dbc04881f32e6e033c1d04091a3fa3ce2040c66d007e002c018827308162264451889f223e203c4818081106e44f4b8c85b48103445471a91a080fb1f242a580f680f709341408c471c5e05cc1a3807b01021e5c3ce934116be14e203ac24d0036311c01b95cf0f221e3c01e82692ace0b042ed830b28c238e4090807b149101c63d48655313900de623803680d346e486d8435231900de9528037076201a414092a5075e00dc1d887c529fe00f413485db021e1432034d4ff097a14ea01bd7c3254900be3858038802707b4003833b004a00bc272818906b20b24066803704165d1caea824b0ac61bac1d3805d011e004a02ec4e503125d1c12583a705921bacaea8563004a0d64066805d0566026c009d2a325e2004a02ed5d504b6003c0e580d90a321284994937b0a42006c46281d30b42276c1c94037804a001c19d802f09ca0d6406681890592003c0f081ed07c209243d597d707460b4c44788e509e2426c9ac824b0566023c12781cb060208ec0af97a0805f0094003833b03da085401782b3006e097c00781e104165f5c44987ff111e251c278824b049e13941ac905d00ba10741d3844f08a219044ef8181058901760f680070676003c0f08215005e0acc012803704be082c3d383a309ca0d64066935900ba0b4c04783012fae222c43e889311a2093c26684d10ce2161c99e815f285a03541b8405d811e5f5c4468929111621f41d1872527222944150801b269a085c1b84037801e07843d384f10496085439287bd09ca068c1ac82c9074e1bac160836707ae19f42639368805f003c0f0802501360eb42d581bb09ca04641ac401385820d9a003c025000e07b404f8497001e54ac0f086590026047c1594013800e07b400781e10cb2009404f8497005e004c10a85a70f7a003ca95840d09d6068c98a904304960a0462387bf0fbe081c726402f800e07b400781e10cb2009404f82d304be082cbeb83a3112622343ff884f278e0aac31d835880431ea42d683ad003b173c49a895d2665001e007802f00420f8424b801d29fe00940f5952b0ebe40541e4800714e24dcc58f402f8ca6195c0078b1e80430084012801d03d6125ca7f800f2a565d1c8218be90c464112010c497003a53fc01281eb15fa003ca9584ef16e50076012802f013e195c00e8021010a093c0038b73006e2d9c3119895125e251c07c8b6d14461b5c00d815913b9) (q (ReplayFast.packedGroup 6 0x644189801121d5008e01185790009008e6238005035e008c017c00b008e00fc0c980b68047311c0178035058206bc01984bd004653fa01ac02f2af2181400296af14720a743cd402f807a00bc96a86032ace00d405581732d5e1aea01ac00508d210741608c47035e023c1ea877f006a1e7c14d937f25a20f7a01ac77f07aa00cc0428045022242d43d48007313a025a011c007008a42d2010c31b00f500160108795000a008c01097c3005f311c29d4021804600140108033005e002c023845508b2462c80288d9190a0a1468b8056805f0b04011802f063655e4067804c805f0b040118005004200cc017832704ca0ca40d7807b0c52066402287f2805f006cabc835b1d2e1c8cc5d926906ca4df49104023804600141608021005e012c31180351d2e00f462392d5035e62ec00983d50ad6011a025c02105820014011802f006600f462392d5035e00d474b80e5317621ac49d801f008a1e7c3d987b726fe10fc058909e803f002c00f8046808b0f540428655022100d601082c1000a008ca31802f806603b4297802f0072011496a9579026e06bc0c5974b054603c48dc402f8a5e188cabc8155035e5d2c38890b103b5008e002802100664794314829f05460664011800b008e115422c9111315e462a011c00523ca00cc31482a30332311c08482c1004201dc00d80230f2a21e2011cc47035e0a7c386874f0e1644ac7d9879f0322021406f80bc800b00bc0258eb3006a012c0ff800507820b0418d826500f600f43b98329188e0a04010805100462c1402e82b90f46348202ec03526fe051c7a98547024d008e0198f5100463e9c336874d0221014601e80db016601fc14e83f700fa61f2025c035007a001401987b3079e038405f4005806a0a04010801b005e311c95997c30122175cb2380050b8221143d9403580420b0402882b9057600d4017804b00360ca402e8327001e10ec132807b0ade14e42df85c101462d7c30b84a11e4e1ff4336405d801e3acc12a826302d1012e181803500a20aec15c802f0582008400785bf0b8255941ba83cd078a0b5ca1695cb0aae14b407c403580a200bc16080212af2345c29585290a3a0c0c0258137006a46ec7e0805d0a920f6c88040358066015c01a90bf20aa42b485c906d0e9a17d49f24035806600d4035916d22c223048b4406b80d643ec1ed8fb880d700d401981e3017616f419890fe80af00fc1a691b3227e02ec8dc404baaf2181468b807b0606011415d82b90ac60abc311861d0c420344038870b0e0a002c03590a900960204af583b5118e0a6402b85e50b7e0b9a040c21b05fa0c3ca148c730025012e00580312af20c0cac08e6507f6042c3588e8304ba546c025883f07d2271c46e8835012a229c2398ffc80d700c4157806b01160a34741825d2a36012c41f883d101a249c04081d92b020f243a3970e810304ec3a4816c80f705e43628291316101c6abc8303050a0174038807b07aa48240ed407ba57e4be406c407180e20f6c87e81e31fc501c67de81e31e610146017804d2af20114302852b0a52147418d91a50f3a1e64367404d805a008401997db028e4dfc160800f2bea01c2017c2c1004200cc05c937f005e0134bf7800f2dd201c4afa8146809b008416080b9005e0134311937f0066020403d805112e20294c5f81472bea0f52040c021017200bc026862326fe0b0401080332cae3d4401e98bf07aa075478f86a7018101ee14f8021009a188c01780b926fe0b042f385bf317e051c1ce800f01a60f54005404d805e02e49bf82c1004200e4026829f0bce44442df8147073a01ea026c0b900720134017937f0582008401991b9188e3d440a3854f0b8206a403dc00f00e101360198080805f02e4160803305025fbcabc85292df609bc03d802e80430b040108651001e0dcc0d5838d00120e14019824f13ba49ec5974021801e0024328804d01aa024c04c80f5049603cc4ad804701ee1f0c5ef93610042044c69c40f79d662d9c004824b006615a469d81891a7a1c944cf975f02b2510a079c0d50126026412587ad10a224c4a228d3926fe139413c86a11a6d024e049800f0011024e06a824b0ca20134049409981aa0134328824b069e003c0048093874605444468929006621cc3688628809b03dc2b1865104960abc00785c1002e002402680ff074603cc09e404d801e002400b824b0f5a0d3c5048d3901ea033433b989d288a4d849f6892f126a1f0c0498099102a23944a387ff1d6641745b3804d020e04340b3944b23ea1d240ce410d8132024c019969106f638dc0b081350339041e01990ff2c2e5a4207fc24b2c6254bcafb89bf004a3acc24e40f78ca200cc007801701ee46e2079c24b0cee19442bd80f70496112c0798d3881ef00cc86d82af26fe13943c689fb0016401cb08918c81b30bf41aa821a81ab003c00b40a5807245fc22b80a4817315ec05c40d38026018419b83a3056102e6019800f058202e40698203002e45fc07f8373305e311cc1f40d3858200cc0698039001a188c22b801300c20cdc1af917f014b45cc29582810149034e00782c101720354078974b0f1a034c06c807081e32c9c4fe89b480f7003c29582810a525d2c03d8b2705d226d206ac00f058202e415d80330016035429582810a525d2c01f82f101ee1d7a06ac00f0cda03c42df8c470f3e) (ReplayFast.packedGroup 6 0x3c0ac864e810b07b40c294c1039e0bba022c4eb0089020e03082b0810315e4026407f8016116400f407d804a004cc658b1280e31eb433c961480cb3c740d7800680ab0b04004404f81360904065939b0093013c3fb401da53e4f9c9cb400980125d1c169400985a615dc169800900e200241698065003a59ac024401d85a6003cb358b3480130b4c00e95ab0036003c03e80550dae002202ac2d3003a003c03e807f00aa002203fc08105a6007403e84e500ca57542b7807f054e13f426f82b50b4901fe169801d00fa56ac00d807f026208941c78bae80ab0614169801d2b56006c01b93a700aa022403f862e80ab0b4c00e95ab003602041d4807d001e01540f88225175e188c2d7408185a6007403e81ed0cb60e3c60a4009837a00241c7863480ff0914169801d001e0154a5a807d296e01fc654966f190d01fe169801d00fa0e3c108966f06a101f61ae80c280af021c023401d803a015c038d66b1615015e0078065003a575402b857b1669015e2bd8049804a0d9c0038af5006a026c9b084e516590076024800f0c6a06f400e8057191500760078049003a307c31a87bd00e25f1c5db809b03724a941c28033048a278c0de83d32cde32ec0b395d50af232b43118061137a0f641108ba7196e108c21080c7025e04ac27289c7196653fc32b8fe080e3003c0248c1f00fa322cb3792a519760f2c2b4803100e101f631a81bd00af0fccba38008809300743de8049054e09143d381ed00ae079c04f8659269e01fc112405789ca015a032c7bd00fd015e1a987a703da0a9c12287bd00ae079c20681eb0cb24d3c1124057854e13c412595d5129615bc1a840498092194c32a8c170cb613c42728c152baa30642b789bd18350126aea87a9003a04b43de81850ac615e42b7804900ca0204122807d182a2ebc3f5865d26c2015a03ec2450f521c9c31180610d3624bc49a892b125a205445987ff10fa24a422f8b7901de519410c807d12120daa040c4df0cbe196c27e97bb006a1694272862f014209f2032c56f0af2158c3d4812d0e4e1d5c0328959128e020426f8a2309f902063d4812d0e4e1d5c4ad893101021974a22805780ae3292024c0310cb6012460a8c1b0c46018441c97c706ba006a040c95b126225644a386230e250196538812d133e15e44ad8baf1262188cc4a401d803a2eb403287bd182201fe018931480cb00745d68eb3164a09ac3ac8c8d2f9e323c0328c9124a613ac6494065803a2eb47598b250eb23234be784f1191d00761698065191e003c64b826b0eb204b4278801d1921019603f800f192e09ac3ac8623182204b404d8065312901fe0078c9704d61d642d68c9109ca324c33b80cd27de304203ec21d01ce066a03bc01b02620d7402e40718776172c00d406b8776006a02ec047005200fa02bc4e5194d01563d687a70379012632d8245048217245854043832e0cf201dc02531e63d54162402d801e05ea014c57b003315e42958019009a003c296817b2d420b4c014800b00062cbc62383c5079a07f417181c902922c1423d84c309ca5e5c2df8bab0aaa2294aae40298ac60064026852d2d4204a4336804d001e07b41a196a118922c54bf186a3233239cc86e401984b64a9402093a302ba175c00c803b01c500669d185d9254a0b04abc8041001e14b40bd825b188e006c01480192592348caa28af928160a5c07c8171005a25242618048805355e4007852d02f6006c0f6856f00861394014810118b2153458a800913962734bf18c572f7a3a24099402983da188c014866c808705246d78042805307b4014846b0f5a0d7401286d91631014e376967d2f0a277c3d381de80a30cac00d404d800a0b4a022c1ed0e3a314c9298c6a803b1ea432985ad0039005604e8006801b00cc01c800d002a405201ac241047e0092018d2a500330eec1d8801905825d5a00cc2c100320eec00d83b10062003c01995790af200b41ae80352fb64afc00380130c4602b418986810c66225a01ac0330012005c36b8eb3027244c200cc3bb07de00c4ac580192af2006c0078033256a2f7495f86bf12ca130c0d6800680631a7c0294021ae2e186200ac0333225004602280350062008401a80310096011400a80f1007200441ee404b82f20b0c1488104802300340118005088a0abc01984090322004402590e8806300140228015088a0abc00d83cd27461ba40184035808a00549658045002a008c019803506521fcc1ea81110caa63a201ac045002a008c01a404b81063f6a01ac0330fe60f5408880f10caa405200ac035000a4c2c2bf825524f654fc9d180150aaa2c9c8f24045800a111415785d70c06099c132860500360f34018804500aa4b2a022c2eb2a8a348c0b940358576008c01980350c0a55e451c96e1005a00d4302957905761a1c167868d000a5bdc025403585761a343cc879d0046001401980352ba20114026826f00a20e0459380fb201600e400693d7218d0146117834b0856012a026c2bb0d1a1e643ce96f9203a074497395f900970a6c3f980a6808b0aec011802c806b0aec343868b00460014222803324f6180c11b8a390d8600d441686dd13924b9c965802c806b1b0493d8033008a4af45939011006a5fba022c329079900d6019900b007200341ee93d70be605fc0c890e51fb6078c4bf403180ee00e400683dd0062))) (q (ReplayFast.packedGroup 6 0x81c78c8c3f0ade1c9c0748c5880170184005401186ba003600095d50af60004006857900aa003c008806f002e006404180128033000400780c300de006413d92a500d60e1433c87ad0c46005442a865700b23abc03383192cde0d141a380c5067e238cbdd85dc80332d9403086b6802f0004007800d0af20044037803300aa4a9403587bd04b6030c00b862301660164045800b1f7e3d2c7b18f3f1f820cc41028fb8802f0ac40e681f90196012407540158cf2106c58480cb1e310046000800d0af20154952806b0f7a096c061800f002202cc02c8015002e000406186550036188c00c401ba5de19e49118682803300cc8dc90ff217e0f6c8b64015802a4bbc125801300c20c3a00bc24b0026018405f837d05ee13941444015894a2bec0308bd2802300040068055254a01ac3de825b0186004405980590116002c2bc8033001e15bc00a80170caa19640098357003227ec14394ff31760da200cc00f09ca02fc0278341129609c200ac0331f7e1c2c7e14011800200342bc803300aa4a9403587bd04b6030c059808b0016004412580130cca196416c830f0ade07ec4a580b4802300cc32a92ef0cca2bea006c57b0af2000495280590f7a01ec047800f001a01d417d84bf048608b4046971c801b000402a8003254a022c12d87bd016601ac061800d0022000406192a500d6096c3de80b30116003402a800300b207b401f80150a9a188c04c401583da000c3d4867914e2158c1eb80cb002a264c58a8b110c461c6402d8727003a5eb42e6913f0daa0a0a00ac1ed0f5229c40308187187e017c2b783e4802307b433c83d70022009436681910e4e1c1c0604011800207b43d4806b14e200d433c83d7070a032c0088b1516225ecc3118727015e06e42e6892b161e1b9c10f4011800207b43d4806b14e201840c68191187e0304380805e801b00045388055001600344fd814929fe18fa006c00303da00342a680250cca188cc338fc0801b00d40f68679019600347758b14801b00d40f680030f5219e42b784e5015a26c43fb8c3f2d9a3162001c00103da003c38e8b1f136201ba000c00d00023acc00798c100060bd40d78c47001a55ec000956b007201043888064801b000c0678000800715ec000c0730022006417a957b000600540008023001a006c007860324f655ec050401b8042011a006c0bb003619541d4800c8003004417a809f00020c74adf927b034d0006008809f008e55ec00582f5000256fc93d8043003d0006008809f008e55ec00182f509d613c4003805711ee311c2ec80272782123492c987f03ba4f240004027813e011c17a8a712ad65f540254003809a027c023800b00fe003c0018c49162a022443b94310326142200fcb1301460e7c58f401b801e02f4b0340198af200440408563001e006c00c80952e121af41a3401b813e002c00780030036312461b808910ee1c8200dc09f05de034c042839f007500660408011013e002c0078003005a55ec0f6801900e60cbc034865302922cbc06898c1071600f4064802b013a290a008c011003e006c03985790b66005401780230af2011c2d98021a22e0662008c01f003601cc2bc85b3001e005401180270021007e00d85790b66005400f8021005f49ec01740218af2011c2d9800f0042037453884f1000e012c597804480973194c3f875b0001008602b960d000d007e00d80731bba025c0258021011e01ec00f809108c263da00fc0ab016205ca00dc04d001e023c03d80931bba01e43f2800b003e153458a8c370b2e014c023804300a201f400d91e480a7013437681ed189215344df888f128e059443a943f11ca2054445800f00e6158c2b780531ce2031c62c840f070a5a144d988ac803f01346ee800f00f2034c052801f2fe20262052c04d1bba034c0078079014a026604c91b8814b003ca95956d097616fc11a866c813346cc3a687532376022c01c409380f6023c007804d00e6025c04c80b7014e05ac01098bf3176024c96c84e513f605243c68948804301ec04c809d011e025c05b8a43019a029401080b081a7021420b40a3a2fe166c8b997d51879021e051809480ef0c0c0cf401b810e006a004c30300ed0016002800880230044004402380460022025c0090096006a016c30300590066181801880530c0c014405d86060172064c0c900110316062801a81a30c0c30040cfadaa006a031c2af00c50336081801a818f1c6c00d40c18a92006a05fc2af085102f6181827e81770c0c13040b9855e0c0c16f40b794720022059c0d7003502c635d8008815b0abca9c40a79bfe0022052c2910011028e15783ec81430c0cb78409f86065a8204eca03001102660bc801a812f5abc00d409586064ad2049c2e900350246191801a811f099400d408b8652006a03ec327003501ee131801a80cb403c8e2819523c501067fb803922fe06548b94015801e15e403283032af211a41e6937d078a072416984f1049e2c1400a80412a7e01ec2eb82b9051a1e8c4054015800e015c85a8015023901ee1e680412a7e176c98a878f0f2603f4af940658af2006c19483270a76006c19381af05a60c6c132807b04c60e1403e806480af015c01f407d811e008c6ee800b008e00fc0c9800709c601f2032c01b06520c9c209800700ca022c4cd84610ddd022e176805702110226181896a810f) (q (ReplayFast.packedGroup 3 0xc00280cb2f66005449a80350b19001e2bd800d000e092c009835d0015001e000800d00061b5c0078031254a01b401b8563000a00cc32a8011000e005c57f94c301362dec82480b90002000c018800d00da0014119806300ed005e00680030dae001431180710f02624a008c001000619540028679001a1b5c3d387bd001e00c42b180cb006609141ae8009070e46f416c84e5010d000e00095d50af20004006800f00061c7436b856303da15342bd802500aa0d74a1d40038af2000402a857b0006158c0f6800d00222c5436b943b12723e3cb378b1a8023000406581ed0cf20f5c00680290ac6004402e813114e2) (ReplayFast.packedGroup 2 0x12e8e00040028003001a002c0038563006215ec18780090049002e00380010006001400685630062003c95283850af600941ae8009083602a424e86d70c4609b2002c0012e8e0014003d5d5000100162bd8001000e003c00180310ac6003400281f900120782002c00100de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36848 : (runProg 6 (evenMask 217) (s36848,get4 s36848 0) p36848).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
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
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 27] [30] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6329 := (m.poolC false [20, 43] [30] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6401 := (m.poolC false [24, 27] [30] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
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
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h48 h60 h82 h84 h86 h88 h104 h106 h110 h112
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u68 := (R u88 (R u84 (R u82 Z1008 82) 84) 88)
  have u116 := (R u88 (R u84 (R u82 Z1009 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36848 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,(R Z6977 u92 92),(R u1 Z3 1)⟩,⟨Z714,Z4476,(R Z7745 u116 116),Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5166,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),Z6119,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3593,(R Z7116 u92 92),(R u65 Z227 65)⟩,⟨Z1032,Z4765,Z1032,Z1032⟩,⟨Z1905,Z5430,Z1905,Z1905⟩,⟨(R u127 Z2834 127),(R (R Z6479 u92 92) u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3745,(R (R Z7396 u83 83) u116 116),(R u104 (R u88 Z399 88) 104)⟩,⟨(R Z1287 u81 81),Z4912,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2095,Z5599,Z2095,Z2095⟩,⟨(R u60 Z3075 60),Z6682,(R u60 Z3075 60),(R u60 Z3075 60)⟩⟩,⟨⟨(R u79 Z557 79),Z4028,(R Z7642 u92 92),(R u79 Z557 79)⟩,⟨Z1497,Z5021,Z1497,Z1497⟩,⟨Z2295,Z5806,Z2295,Z2295⟩,⟨(R u63 Z3237 63),(R Z6833 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3452,(R Z6998 u116 116),(R u65 Z25 65)⟩,⟨(R u15 Z738 15),Z4559,(R Z7788 u116 116),(R u15 Z738 15)⟩,⟨Z1773,(R Z5327 u86 86),Z1773,Z1773⟩,⟨(R u60 Z2661 60),Z6163,(R u60 Z2661 60),(R u60 Z2661 60)⟩⟩,⟨⟨Z267,Z3639,Z7143,Z267⟩,⟨Z1086,Z4805,Z1086,Z1086⟩,⟨Z1933,Z5461,Z1933,Z1933⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6523 u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3814,Z7448,(R u65 Z449 65)⟩,⟨(R u82 Z1322 82),Z4952,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u106 Z2166 106),Z5660,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u63 Z3125 63),(R (R Z6719 u68 68) u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z590,Z4089,(R Z7666 u92 92),Z590⟩,⟨Z1514,(R Z5078 u86 86),Z1514,Z1514⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z5981 u68 68) u92 92),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u127 Z3261 127),(R (R Z6852 u68 68) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3506,(R (R Z7031 u110 110) u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z760 15),Z4628,(R Z7840 u116 116),(R u15 Z760 15)⟩,⟨Z1815,(R Z5354 u86 86),Z1815,Z1815⟩,⟨(R u113 Z2739 113),Z6310,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3668,(R Z7171 u116 116),(R Z298 u86 86)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4837,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z1969,Z5510,Z1969,Z1969⟩,⟨(R u113 Z2946 113),Z6566,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z488,Z3854,(R Z7576 u92 92),Z488⟩,⟨Z1366,Z4971,Z1366,Z1366⟩,⟨Z2212,Z5716,Z2212,Z2212⟩,⟨(R u127 Z3165 127),(R Z6746 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4168,Z7689,(R u15 Z634 15)⟩,⟨Z1545,Z5112,Z1545,Z1545⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z6022 u68 68),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3318,(R (R Z6882 u68 68) u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z159,Z3543,(R Z7079 u116 116),Z159⟩,⟨(R u49 (R u1 Z831 1) 49),Z4740,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1845 104),(R Z5384 u86 86),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2787,(R Z6438 u116 116),Z2787,Z2787⟩⟩,⟨⟨(R u79 Z346 79),Z3716,(R Z7347 u83 83),(R u79 Z346 79)⟩,⟨Z1256,Z4873,Z1256,Z1256⟩,⟨(R Z2029 u111 111),Z5548,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3009,Z6623,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z513 15),Z3880,(R Z7620 u116 116),(R u15 Z513 15)⟩,⟨(R Z1415 u20 20),Z4997,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R Z2241 u111 111),Z5762,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3210,(R (R Z6814 u68 68) u110 110),Z3210,Z3210⟩⟩,⟨⟨Z688,Z4360,(R Z7724 u116 116),Z688⟩,⟨Z1606,Z5139,Z1606,Z1606⟩,⟨(R u113 Z2531 113),Z6067,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,(R Z6930 u83 83),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3415,(R Z6981 u92 92),(R u1 Z7 1)⟩,⟨(R Z721 u110 110),Z4513,(R Z7760 u116 116),(R Z721 u110 110)⟩,⟨(R Z1733 u42 42),Z5180,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2595 49),Z6126,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3613,Z7122,(R u65 Z238 65)⟩,⟨Z1048,(R Z4787 u86 86),Z1048,Z1048⟩,⟨Z1912,Z5440,Z1912,Z1912⟩,⟨(R u127 Z2849 127),(R Z6489 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3763,(R Z7424 u92 92),(R u1 Z414 1)⟩,⟨Z1294,Z4920,Z1294,Z1294⟩,⟨(R Z2104 u42 42),Z5608,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u60 Z3085 60),(R (R Z6690 u110 110) u116 116),(R u60 Z3085 60),(R u60 Z3085 60)⟩⟩,⟨⟨Z568,Z4047,(R (R Z7648 u92 92) u110 110),Z568⟩,⟨Z1502,Z5028,Z1502,Z1502⟩,⟨Z2312,Z5827,Z2312,Z2312⟩,⟨(R u63 Z3244 63),(R Z6837 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R Z7005 u110 110),(R u65 Z32 65)⟩,⟨(R u79 Z743 79),Z4577,(R Z7794 u116 116),(R u79 Z743 79)⟩,⟨Z1786,(R Z5331 u86 86),Z1786,Z1786⟩,⟨(R u49 Z2701 49),(R Z6242 u83 83),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z271,Z3645,Z7150,Z271⟩,⟨(R (R Z1099 u18 18) u24 24),Z4813,(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z1943,Z5467,Z1943,Z1943⟩,⟨(R u88 Z2900 88),Z6531,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z459,Z3823,(R Z7458 u116 116),Z459⟩,⟨(R u82 Z1332 82),Z4956,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u106 Z2176 106),Z5669,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u63 Z3136 63),(R Z6726 u68 68),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4104,(R Z7677 u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1518,(R Z5085 u86 86),Z1518,Z1518⟩,⟨Z2357,(R Z5987 u68 68),Z2357,Z2357⟩,⟨(R u63 Z3266 63),(R (R Z6859 u68 68) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3524,Z7036,(R u1 Z89 1)⟩,⟨(R u15 Z766 15),Z4676,(R Z7847 u116 116),(R u15 Z766 15)⟩,⟨Z1821,(R Z5363 u86 86),Z1821,Z1821⟩,⟨Z2750,Z6331,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z305 15),Z3677,(R Z7297 u83 83),(R u15 Z305 15)⟩,⟨(R u88 Z1217 88),Z4846,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1990,Z5521,Z1990,Z1990⟩,⟨(R u113 Z2955 113),(R Z6587 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 Z495 106),Z3861,(R Z7585 u116 116),(R u106 Z495 106)⟩,⟨(R Z1390 u92 92),Z4979,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2218,Z5722,Z2218,Z2218⟩,⟨Z3182,(R (R Z6774 u68 68) u83 83),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z647 79),(R Z4272 u86 86),(R Z7694 u116 116),(R u79 Z647 79)⟩,⟨(R Z1550 u86 86),Z5117,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2511 49),Z6030,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3322,Z6890,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3559,Z7097,(R Z165 u20 20)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z4745,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5394 u86 86),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R Z2802 u86 86),Z6447,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z364,Z3722,(R Z7351 u83 83),Z364⟩,⟨Z1262,Z4882,Z1262,Z1262⟩,⟨(R u104 Z2060 104),Z5556,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u63 (R u60 Z3019 60) 63),(R Z6659 u110 110),(R u63 (R u60 Z3019 60) 63),(R u63 (R u60 Z3019 60) 63)⟩⟩,⟨⟨(R u15 Z524 15),Z3884,(R (R Z7627 u110 110) u116 116),(R u15 Z524 15)⟩,⟨Z1467,Z5003,Z1467,Z1467⟩,⟨(R u60 Z2252 60),Z5774,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3218,(R (R Z6819 u68 68) u92 92),Z3218,Z3218⟩⟩,⟨⟨Z692,Z4381,(R Z7728 u110 110),Z692⟩,⟨(R Z1630 u24 24),Z5147,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2537 113),Z6082,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3357,Z6937,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3432,(R Z6988 u110 110),(R u1 Z12 1)⟩,⟨(R u15 Z727 15),Z4520,(R Z7764 u110 110),(R u15 Z727 15)⟩,⟨(R Z1737 u42 42),(R Z5315 u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2609 49),Z6139,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z249,Z3617,Z7126,Z249⟩,⟨Z1065,(R Z4791 u86 86),Z1065,Z1065⟩,⟨Z1920,Z5445,Z1920,Z1920⟩,⟨Z2859,Z6495,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z426 1),Z3771,(R (R Z7431 u92 92) u116 116),(R u1 Z426 1)⟩,⟨Z1301,(R Z4940 u86 86),Z1301,Z1301⟩,⟨(R u106 Z2110 106),Z5619,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u60 Z3091 60),(R Z6702 u116 116),(R u60 Z3091 60),(R u60 Z3091 60)⟩⟩,⟨⟨Z579,Z4052,(R Z7655 u92 92),Z579⟩,⟨Z1506,Z5044,Z1506,Z1506⟩,⟨Z2316,Z5856,Z2316,Z2316⟩,⟨(R u127 Z3249 127),(R Z6843 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R Z7013 u116 116),(R u1 Z37 1)⟩,⟨(R u79 Z748 79),Z4587,Z7810,(R u79 Z748 79)⟩,⟨Z1791,(R Z5339 u86 86),Z1791,Z1791⟩,⟨(R u49 Z2717 49),(R Z6255 u83 83),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z277,Z3652,(R Z7163 u110 110),Z277⟩,⟨Z1141,Z4817,Z1141,Z1141⟩,⟨(R u104 Z1951 104),Z5478,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u49 Z2920 49),Z6539,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z471,Z3829,Z7488,Z471⟩,⟨Z1343,Z4961,Z1343,Z1343⟩,⟨(R (R u106 Z2183 106) u110 110),Z5695,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u63 Z3140 63),(R Z6730 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R Z4127 u86 86),(R Z7681 u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨Z1529,Z5093,Z1529,Z1529⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z5995 u68 68),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u63 Z3273 63),(R (R Z6871 u68 68) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3531,(R Z7058 u83 83),(R u1 Z104 1)⟩,⟨(R u79 Z789 79),Z4708,(R Z7852 u116 116),(R u79 Z789 79)⟩,⟨Z1828,(R Z5370 u86 86),Z1828,Z1828⟩,⟨Z2766,Z6342,Z2766,Z2766⟩⟩,⟨⟨(R u15 Z318 15),Z3686,(R (R Z7333 u83 83) u92 92),(R u15 Z318 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4856,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2002 u40 40),Z5533,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2965,Z6607,Z2965,Z2965⟩⟩,⟨⟨Z499,Z3866,(R Z7594 u116 116),Z499⟩,⟨(R u60 Z1398 60),Z4983,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2229,Z5738,Z2229,Z2229⟩,⟨Z3196,(R Z6783 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z658 79),(R Z4280 u86 86),Z7703,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5127,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2521 49),Z6051,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3326,Z6896,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3566,(R Z7107 u92 92),(R u1 Z201 1)⟩,⟨Z937,(R Z4752 u86 86),Z937,Z937⟩,⟨Z1880,(R Z5416 u86 86),Z1880,Z1880⟩,⟨Z2806,(R Z6458 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3729,(R (R Z7359 u83 83) u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨Z1268,Z4902,Z1268,Z1268⟩,⟨(R u112 (R u104 Z2067 104) 112),Z5563,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u63 Z3031 63),Z6670,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z539 79),Z3942,Z7632,(R u79 Z539 79)⟩,⟨Z1479,Z5009,Z1479,Z1479⟩,⟨(R u106 Z2270 106),Z5782,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3226 u110 110),(R (R Z6824 u68 68) u92 92),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z696,Z4389,Z7732,Z696⟩,⟨(R Z1655 u92 92),Z5152,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2543 49),(R Z6090 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3376,(R Z6959 u92 92),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,Z6992,(R u65 Z20 65)⟩,⟨(R u15 Z732 15),Z4544,Z7768,(R u15 Z732 15)⟩,⟨(R u106 Z1755 106),(R Z5319 u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2645 u83 83) u116 116),Z6151,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩⟩,⟨⟨Z259,Z3632,(R Z7134 u116 116),Z259⟩,⟨(R (R Z1074 u81 81) u86 86),Z4800,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1929,Z5454,Z1929,Z1929⟩,⟨(R Z2881 u24 24),Z6514,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z440 65),Z3794,(R Z7441 u116 116),(R u65 Z440 65)⟩,⟨(R Z1314 u18 18),(R Z4944 u86 86),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u106 Z2116 106),Z5653,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u60 Z3095 60),Z6710,(R u60 Z3095 60),(R u60 Z3095 60)⟩⟩,⟨⟨Z586,Z4076,(R Z7659 u92 92),Z586⟩,⟨Z1510,(R Z5074 u86 86),Z1510,Z1510⟩,⟨Z2339,(R Z5959 u68 68),Z2339,Z2339⟩,⟨(R u127 Z3254 127),(R Z6847 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R Z7027 u110 110),(R u1 Z44 1)⟩,⟨(R u79 Z754 79),Z4592,(R Z7816 u116 116),(R u79 Z754 79)⟩,⟨Z1810,(R Z5349 u86 86),Z1810,Z1810⟩,⟨(R u113 Z2731 113),(R Z6286 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3661,(R (R Z7167 u110 110) u116 116),(R Z294 u86 86)⟩,⟨(R u88 Z1158 88),Z4823,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1960,Z5496,Z1960,Z1960⟩,⟨(R u49 Z2932 49),(R Z6555 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z483 u42 42),Z3837,(R Z7572 u92 92),(R Z483 u42 42)⟩,⟨Z1351,Z4967,Z1351,Z1351⟩,⟨(R (R u106 Z2187 106) u110 110),Z5709,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3154 127),(R Z6738 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4153,(R (R Z7685 u92 92) u116 116),(R u15 Z621 15)⟩,⟨Z1536,Z5103,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6011 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R (R Z6878 u68 68) u110 110) u116 116),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨Z146,Z3538,(R Z7067 u83 83),Z146⟩,⟨(R u112 (R u79 Z793 79) 112),Z4736,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1838,(R Z5376 u86 86),Z1838,Z1838⟩,⟨Z2773,(R Z6402 u92 92),Z2773,Z2773⟩⟩,⟨⟨(R u79 Z335 79),Z3701,(R (R (R Z7339 u83 83) u92 92) u110 110),(R u79 Z335 79)⟩,⟨Z1238,Z4862,Z1238,Z1238⟩,⟨(R u104 Z2007 104),Z5539,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2990 u42 42),(R Z6615 u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u106 Z504 106),Z3876,Z7604,(R u106 Z504 106)⟩,⟨Z1406,Z4992,Z1406,Z1406⟩,⟨(R Z2236 u111 111),Z5755,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3200,(R Z6807 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z671,Z4324,(R Z7720 u116 116),Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5132,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),Z6058,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3333,(R (R Z6920 u83 83) u92 92),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3579,(R Z7112 u92 92),(R u1 Z213 1)⟩,⟨Z1023,Z4757,Z1023,Z1023⟩,⟨Z1894,Z5422,Z1894,Z1894⟩,⟨(R u63 Z2815 63),(R Z6473 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u104 Z383 104),Z3738,(R Z7368 u83 83),(R u104 Z383 104)⟩,⟨(R Z1282 u81 81),Z4908,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u112 (R u104 Z2074 104) 112),Z5578,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨(R u127 Z3061 127),(R Z6675 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4008,(R Z7638 u92 92),(R u79 Z550 79)⟩,⟨Z1491,Z5015,Z1491,Z1491⟩,⟨(R u112 (R u106 Z2279 106) 112),Z5793,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u63 Z3232 63),(R (R Z6828 u68 68) u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z705,Z4412,(R Z7738 u116 116),Z705⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5159,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),Z6099,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3393,(R Z6972 u92 92),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3403,(R (R Z6978 u92 92) u110 110),(R u1 Z4 1)⟩,⟨Z718,Z4480,Z7746,Z718⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5167,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6121 u92 92),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3594,(R Z7117 u92 92),(R u65 Z232 65)⟩,⟨Z1038,Z4767,Z1038,Z1038⟩,⟨Z1906,Z5431,Z1906,Z1906⟩,⟨(R u127 Z2837 127),(R (R Z6482 u92 92) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,Z3746,(R Z7411 u92 92),Z406⟩,⟨Z1288,Z4913,Z1288,Z1288⟩,⟨Z2096,Z5600,Z2096,Z2096⟩,⟨(R u60 Z3079 60),Z6683,(R u60 Z3079 60),(R u60 Z3079 60)⟩⟩,⟨⟨Z562,Z4032,(R Z7643 u92 92),Z562⟩,⟨Z1499,Z5023,Z1499,Z1499⟩,⟨Z2300,Z5815,Z2300,Z2300⟩,⟨(R u63 Z3238 63),(R Z6834 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3454,Z6999,(R u65 Z27 65)⟩,⟨(R u15 Z739 15),Z4560,Z7789,(R u15 Z739 15)⟩,⟨Z1774,(R Z5328 u86 86),Z1774,Z1774⟩,⟨(R u60 Z2664 60),Z6166,(R u60 Z2664 60),(R u60 Z2664 60)⟩⟩,⟨⟨Z268,Z3641,Z7147,Z268⟩,⟨Z1096,Z4807,Z1096,Z1096⟩,⟨Z1934,Z5463,Z1934,Z1934⟩,⟨(R u88 Z2889 88),Z6526,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3816,(R Z7450 u116 116),(R u65 Z450 65)⟩,⟨(R u82 Z1323 82),Z4953,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u106 Z2170 106),Z5662,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3126 63),(R Z6720 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z591,Z4091,(R Z7673 u92 92),Z591⟩,⟨Z1515,(R Z5079 u86 86),Z1515,Z1515⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z5982 u68 68) u92 92),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z6853 u68 68) u116 116),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,(R Z7032 u110 110),(R u65 Z70 65)⟩,⟨(R u15 Z761 15),Z4632,(R (R Z7843 u110 110) u116 116),(R u15 Z761 15)⟩,⟨Z1817,(R Z5355 u86 86),Z1817,Z1817⟩,⟨(R u113 Z2743 113),Z6311,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3670,Z7172,(R Z299 u86 86)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4839,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z1975 u110 110),Z5511,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2947 113),Z6567,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3858,(R Z7577 u92 92),(R u106 Z489 106)⟩,⟨Z1383,Z4973,Z1383,Z1383⟩,⟨Z2214,Z5717,Z2214,Z2214⟩,⟨(R u127 Z3166 127),(R Z6747 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z643,Z4180,Z7691,Z643⟩,⟨(R Z1547 u86 86),Z5114,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R Z6023 u68 68),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,⟨Z3319,(R Z6883 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3553,Z7081,(R Z162 u20 20)⟩,⟨(R u84 (R u82 Z904 82) 84),Z4741,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1846,(R Z5387 u86 86),Z1846,Z1846⟩,⟨Z2796,Z6442,Z2796,Z2796⟩⟩,⟨⟨Z349,Z3718,(R Z7348 u83 83),Z349⟩,⟨Z1257,Z4875,Z1257,Z1257⟩,⟨(R u104 Z2057 104),Z5550,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u106 Z3010 106),Z6627,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z517 15),Z3881,Z7622,(R u15 Z517 15)⟩,⟨Z1447,Z4999,Z1447,Z1447⟩,⟨Z2242,Z5763,Z2242,Z2242⟩,⟨Z3212,(R (R Z6815 u68 68) u116 116),Z3212,Z3212⟩⟩,⟨⟨Z689,Z4367,Z7725,Z689⟩,⟨(R Z1627 u24 24),Z5140,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2532 113),Z6071,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,(R Z6931 u83 83),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,Z6982,(R u1 Z8 1)⟩,⟨(R Z722 u110 110),Z4516,Z7761,(R Z722 u110 110)⟩,⟨(R Z1734 u42 42),Z5191,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2597 49),Z6130,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3614,Z7123,(R u65 Z239 65)⟩,⟨Z1049,(R Z4788 u86 86),Z1049,Z1049⟩,⟨Z1917,Z5442,Z1917,Z1917⟩,⟨(R u127 Z2850 127),(R Z6490 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3765,(R Z7426 u92 92),(R u1 Z415 1)⟩,⟨Z1295,(R Z4937 u86 86),Z1295,Z1295⟩,⟨(R Z2105 u42 42),Z5611,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u60 Z3086 60),(R (R Z6691 u110 110) u116 116),(R u60 Z3086 60),(R u60 Z3086 60)⟩⟩,⟨⟨Z569,Z4048,(R (R Z7649 u92 92) u116 116),Z569⟩,⟨Z1503,Z5031,Z1503,Z1503⟩,⟨Z2313,Z5829,Z2313,Z2313⟩,⟨(R u63 Z3245 63),(R Z6838 u68 68),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3460,(R Z7006 u116 116),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z744 79),Z4579,(R Z7795 u116 116),(R u79 Z744 79)⟩,⟨Z1787,(R Z5332 u86 86),Z1787,Z1787⟩,⟨(R u49 Z2706 49),(R (R Z6246 u83 83) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z272,Z3647,Z7151,Z272⟩,⟨(R Z1100 u24 24),Z4814,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1944,Z5470,Z1944,Z1944⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6534,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z460,Z3826,(R Z7480 u116 116),Z460⟩,⟨(R u82 Z1334 82),Z4957,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u106 Z2177 106),Z5671,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u63 Z3137 63),(R (R Z6727 u68 68) u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z613 u68 68),Z4112,(R (R Z7678 u92 92) u110 110),(R Z613 u68 68)⟩,⟨Z1519,(R Z5087 u86 86),Z1519,Z1519⟩,⟨Z2358,(R Z5990 u68 68),Z2358,Z2358⟩,⟨(R u63 Z3268 63),(R (R Z6860 u68 68) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3525,(R Z7055 u83 83),(R u1 Z91 1)⟩,⟨(R u79 Z785 79),Z4684,Z7848,(R u79 Z785 79)⟩,⟨Z1822,(R Z5364 u86 86),Z1822,Z1822⟩,⟨Z2753,(R Z6335 u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z308 15),Z3680,(R (R Z7320 u83 83) u92 92),(R u15 Z308 15)⟩,⟨(R u88 Z1218 88),Z4848,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z1998 u40 40),Z5522,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2956 113),(R Z6591 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z496,Z3862,Z7587,Z496⟩,⟨(R (R Z1392 u83 83) u92 92),Z4980,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2219,Z5724,Z2219,Z2219⟩,⟨Z3188,(R (R (R Z6776 u68 68) u83 83) u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z648 79),(R Z4273 u86 86),Z7695,(R u79 Z648 79)⟩,⟨(R Z1551 u86 86),Z5118,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2514 49),Z6031,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,Z6891,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z194,Z3560,(R Z7103 u110 110),Z194⟩,⟨Z934,Z4746,Z934,Z934⟩,⟨Z1871,(R Z5396 u86 86),Z1871,Z1871⟩,⟨(R Z2803 u86 86),(R Z6450 u92 92),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R Z374 u24 24),Z3724,(R Z7352 u83 83),(R Z374 u24 24)⟩,⟨Z1264,Z4889,Z1264,Z1264⟩,⟨(R u112 (R u104 Z2061 104) 112),Z5558,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u63 (R u60 Z3024 60) 63),(R Z6662 u116 116),(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩⟩,⟨⟨(R u15 Z525 15),Z3885,(R Z7629 u110 110),(R u15 Z525 15)⟩,⟨Z1470,Z5004,Z1470,Z1470⟩,⟨(R u60 Z2262 60),Z5776,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3221,(R (R Z6820 u68 68) u92 92),Z3221,Z3221⟩⟩,⟨⟨Z693,Z4383,(R Z7729 u110 110),Z693⟩,⟨(R Z1631 u24 24),Z5148,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6083,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3359,(R Z6943 u116 116),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3433,(R Z6989 u116 116),(R u1 Z15 1)⟩,⟨(R u15 Z728 15),Z4524,(R Z7765 u110 110),(R u15 Z728 15)⟩,⟨(R u106 Z1749 106),(R Z5316 u86 86),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2610 49),Z6146,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z250,Z3618,Z7127,Z250⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z4796 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1922,Z5446,Z1922,Z1922⟩,⟨Z2860,Z6502,Z2860,Z2860⟩⟩,⟨⟨Z429,Z3773,(R Z7432 u92 92),Z429⟩,⟨Z1304,(R Z4941 u86 86),Z1304,Z1304⟩,⟨(R u106 Z2112 106),Z5620,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u60 Z3092 60),(R Z6703 u116 116),(R u60 Z3092 60),(R u60 Z3092 60)⟩⟩,⟨⟨Z580,(R Z4059 u86 86),(R (R Z7656 u92 92) u110 110),Z580⟩,⟨Z1507,Z5048,Z1507,Z1507⟩,⟨Z2318,Z5935,Z2318,Z2318⟩,⟨(R u127 Z3250 127),(R (R Z6844 u68 68) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,Z7014,(R u1 Z39 1)⟩,⟨(R u79 Z749 79),Z4588,(R (R Z7812 u110 110) u116 116),(R u79 Z749 79)⟩,⟨Z1796,(R Z5340 u86 86),Z1796,Z1796⟩,⟨(R u49 Z2718 49),(R Z6259 u83 83),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z282,Z3654,(R Z7164 u116 116),Z282⟩,⟨Z1148,Z4818,Z1148,Z1148⟩,⟨(R u104 Z1953 104),Z5480,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u49 Z2921 49),Z6546,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z473,Z3830,(R Z7567 u92 92),Z473⟩,⟨Z1344,Z4963,Z1344,Z1344⟩,⟨(R (R u106 Z2184 106) u110 110),Z5699,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u127 Z3151 127),(R Z6735 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),Z4136,(R (R (R Z7682 u92 92) u110 110) u116 116),(R (R Z617 u68 68) u92 92)⟩,⟨Z1530,Z5094,Z1530,Z1530⟩,⟨(R Z2372 u48 48),(R Z5999 u68 68),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u127 Z3292 127),(R (R Z6875 u68 68) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3533,(R Z7063 u83 83),(R u65 Z127 65)⟩,⟨(R u79 Z790 79),Z4728,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1832,(R Z5372 u86 86),Z1832,Z1832⟩,⟨Z2767,Z6343,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z320 15),Z3688,(R (R Z7335 u83 83) u92 92),(R u15 Z320 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4858,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2003,Z5534,Z2003,Z2003⟩,⟨(R u60 Z2966 60),Z6609,(R u60 Z2966 60),(R u60 Z2966 60)⟩⟩,⟨⟨(R u106 Z500 106),Z3868,Z7596,(R u106 Z500 106)⟩,⟨Z1400,Z4988,Z1400,Z1400⟩,⟨Z2230,Z5746,Z2230,Z2230⟩,⟨Z3197,(R Z6784 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z659 79),(R Z4284 u86 86),(R Z7709 u116 116),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5128,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2522 49),(R Z6053 u92 92),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3327,(R Z6898 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3572,(R Z7108 u92 92),(R u1 Z206 1)⟩,⟨(R Z938 u20 20),Z4753,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1891,Z5418,Z1891,Z1891⟩,⟨(R u63 Z2808 63),(R Z6462 u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3733,(R Z7360 u83 83),(R (R Z378 u24 24) u40 40)⟩,⟨Z1273,(R Z4905 u86 86),Z1273,Z1273⟩,⟨(R u112 (R u104 Z2070 104) 112),Z5565,(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u63 Z3037 63),Z6671,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z543 79),Z3976,(R Z7633 u92 92),(R u79 Z543 79)⟩,⟨Z1481,Z5011,Z1481,Z1481⟩,⟨(R u112 Z2273 112),Z5787,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3227 u110 110),(R (R (R Z6825 u68 68) u92 92) u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z697,Z4392,Z7733,Z697⟩,⟨Z1659,Z5154,Z1659,Z1659⟩,⟨(R u49 Z2544 49),(R Z6091 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,(R Z6968 u116 116),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,Z6993,(R u65 Z21 65)⟩,⟨(R u15 Z734 15),Z4552,(R Z7772 u110 110),(R u15 Z734 15)⟩,⟨Z1761,(R Z5321 u86 86),Z1761,Z1761⟩,⟨(R u60 Z2652 60),(R Z6155 u110 110),(R u60 Z2652 60),(R u60 Z2652 60)⟩⟩,⟨⟨Z261,Z3633,Z7135,Z261⟩,⟨(R Z1075 u81 81),Z4801,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1930,Z5455,Z1930,Z1930⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6518 u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3799,Z7443,(R u65 Z441 65)⟩,⟨(R u82 Z1319 82),(R Z4946 u86 86),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2135,Z5654,Z2135,Z2135⟩,⟨(R u60 Z3096 60),Z6711,(R u60 Z3096 60),(R u60 Z3096 60)⟩⟩,⟨⟨Z587,Z4080,(R Z7662 u92 92),Z587⟩,⟨Z1511,(R Z5075 u86 86),Z1511,Z1511⟩,⟨Z2341,(R (R Z5966 u68 68) u83 83),Z2341,Z2341⟩,⟨(R u127 Z3256 127),(R Z6848 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R Z7028 u116 116),(R u65 Z66 65)⟩,⟨(R (R u79 Z757 79) u111 111),Z4600,(R Z7834 u116 116),(R (R u79 Z757 79) u111 111)⟩,⟨Z1812,(R Z5351 u86 86),Z1812,Z1812⟩,⟨(R u113 Z2732 113),(R Z6290 u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z295,Z3663,(R Z7168 u110 110),Z295⟩,⟨(R u88 Z1159 88),Z4825,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z1962 104),Z5498,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2935,(R Z6558 u116 116),Z2935,Z2935⟩⟩,⟨⟨(R Z484 u42 42),Z3842,(R Z7573 u92 92),(R Z484 u42 42)⟩,⟨Z1355,Z4968,Z1355,Z1355⟩,⟨(R (R u106 Z2188 106) u110 110),Z5711,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u127 Z3162 127),(R Z6739 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4155,(R (R Z7686 u92 92) u116 116),(R u15 Z622 15)⟩,⟨Z1538,Z5104,Z1538,Z1538⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6015 u68 68) u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3299 127),(R (R Z6879 u68 68) u110 110),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z148,Z3539,(R Z7070 u92 92),Z148⟩,⟨(R u112 (R u79 Z794 79) 112),Z4737,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R Z1840 u40 40),(R Z5379 u86 86),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2774,Z6410,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z340 79),Z3703,(R (R Z7341 u83 83) u92 92),(R u79 Z340 79)⟩,⟨Z1242,Z4865,Z1242,Z1242⟩,⟨(R u104 Z2009 104),Z5541,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u106 Z2997 106),(R Z6618 u116 116),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u106 Z505 106),Z3877,(R Z7608 u110 110),(R u106 Z505 106)⟩,⟨(R u60 Z1407 60),Z4993,(R u60 Z1407 60),(R u60 Z1407 60)⟩,⟨(R Z2237 u111 111),Z5756,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3201,(R Z6808 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z676,Z4332,Z7721,Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5135,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6059,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3335,(R Z6921 u83 83),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3581,(R Z7113 u92 92),(R u65 Z221 65)⟩,⟨Z1025,Z4758,Z1025,Z1025⟩,⟨Z1896,Z5423,Z1896,Z1896⟩,⟨(R u63 Z2820 63),(R Z6474 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3739,(R (R (R Z7392 u83 83) u110 110) u116 116),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1283 u81 81),Z4909,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z5585,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u127 Z3062 127),(R Z6678 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4012,(R (R Z7639 u92 92) u110 110),(R u79 Z551 79)⟩,⟨Z1494,Z5016,Z1494,Z1494⟩,⟨(R u112 (R u106 Z2281 106) 112),Z5795,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u63 Z3233 63),(R Z6829 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z708,Z4423,Z7739,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5160,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6106 u83 83),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3394,(R Z6973 u92 92),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R (R Z6979 u92 92) u116 116),(R u1 Z5 1)⟩,⟨(R Z719 u110 110),Z4496,Z7747,(R Z719 u110 110)⟩,⟨Z1712,Z5169,Z1712,Z1712⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6122 u92 92),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3595,Z7118,(R u65 Z233 65)⟩,⟨Z1044,(R Z4784 u86 86),Z1044,Z1044⟩,⟨Z1907,Z5432,Z1907,Z1907⟩,⟨(R u127 Z2846 127),(R Z6486 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3749,Z7422,(R u1 Z408 1)⟩,⟨Z1291,Z4915,Z1291,Z1291⟩,⟨Z2099,Z5605,Z2099,Z2099⟩,⟨(R u60 Z3082 60),Z6686,(R u60 Z3082 60),(R u60 Z3082 60)⟩⟩,⟨⟨Z565,Z4040,(R Z7644 u92 92),Z565⟩,⟨Z1500,Z5024,Z1500,Z1500⟩,⟨Z2303,Z5823,Z2303,Z2303⟩,⟨(R u63 Z3239 63),(R (R Z6835 u68 68) u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3455,Z7000,(R u65 Z28 65)⟩,⟨(R u15 Z741 15),Z4568,(R (R Z7791 u110 110) u116 116),(R u15 Z741 15)⟩,⟨Z1782,(R Z5329 u86 86),Z1782,Z1782⟩,⟨(R Z2670 u20 20),Z6167,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z269,Z3642,(R Z7148 u110 110),Z269⟩,⟨(R (R Z1097 u18 18) u24 24),Z4810,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z1941,Z5464,Z1941,Z1941⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6527,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3817,Z7451,(R u65 Z452 65)⟩,⟨Z1324,Z4954,Z1324,Z1324⟩,⟨(R u106 Z2171 106),Z5663,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3127 63),(R Z6721 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z595,Z4092,(R (R Z7674 u92 92) u110 110),Z595⟩,⟨Z1516,(R Z5080 u86 86),Z1516,Z1516⟩,⟨(R Z2347 u111 111),(R (R Z5983 u68 68) u92 92),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3264,(R Z6854 u68 68),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3519,(R Z7034 u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z763 15),Z4640,(R Z7844 u110 110),(R u15 Z763 15)⟩,⟨Z1818,(R Z5360 u86 86),Z1818,Z1818⟩,⟨(R u113 Z2744 113),Z6329,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z300,Z3672,(R (R Z7295 u83 83) u92 92),Z300⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4841,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z1977,Z5512,Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z6579,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z491,Z3859,Z7578,Z491⟩,⟨(R (R Z1388 u83 83) u92 92),Z4976,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2215,Z5719,Z2215,Z2215⟩,⟨Z3175,(R (R (R Z6767 u68 68) u83 83) u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),Z4188,Z7692,(R u79 Z645 79)⟩,⟨(R Z1548 u86 86),Z5115,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 Z2509 49),(R Z6026 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3320,(R Z6885 u83 83),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z163,Z3555,(R Z7095 u92 92),Z163⟩,⟨(R u84 (R u82 Z905 82) 84),Z4742,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R u104 Z1849 104),(R Z5389 u86 86),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2800,Z6445,Z2800,Z2800⟩⟩,⟨⟨Z353,Z3719,(R (R Z7349 u83 83) u110 110),Z353⟩,⟨Z1259,Z4878,Z1259,Z1259⟩,⟨(R u112 (R u104 Z2058 104) 112),Z5551,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R Z3013 u124 124),Z6654,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u15 Z518 15),Z3882,(R Z7623 u110 110),(R u15 Z518 15)⟩,⟨Z1452,Z5001,Z1452,Z1452⟩,⟨(R u60 Z2250 60),Z5765,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3214,(R Z6817 u68 68),Z3214,Z3214⟩⟩,⟨⟨Z690,Z4368,Z7726,Z690⟩,⟨(R Z1628 u24 24),Z5143,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2534 113),Z6079,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,(R Z6934 u92 92),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,Z6984,(R u1 Z9 1)⟩,⟨(R Z723 u110 110),Z4517,Z7762,(R Z723 u110 110)⟩,⟨Z1735,(R Z5313 u86 86),Z1735,Z1735⟩,⟨(R u49 Z2598 49),Z6131,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z244,Z3615,(R Z7124 u110 110),Z244⟩,⟨Z1063,(R Z4789 u86 86),Z1063,Z1063⟩,⟨Z1918,Z5443,Z1918,Z1918⟩,⟨(R u127 Z2852 127),(R Z6491 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3767,(R Z7429 u92 92),(R u1 Z423 1)⟩,⟨Z1298,(R Z4938 u86 86),Z1298,Z1298⟩,⟨(R Z2107 u42 42),Z5614,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u60 Z3087 60),(R Z6695 u110 110),(R u60 Z3087 60),(R u60 Z3087 60)⟩⟩,⟨⟨Z573,Z4049,(R Z7650 u92 92),Z573⟩,⟨Z1504,Z5033,Z1504,Z1504⟩,⟨Z2314,Z5831,Z2314,Z2314⟩,⟨(R u63 Z3247 63),(R Z6839 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z35,Z3462,Z7011,Z35⟩,⟨(R u79 Z745 79),Z4580,(R Z7805 u116 116),(R u79 Z745 79)⟩,⟨Z1788,(R Z5334 u86 86),Z1788,Z1788⟩,⟨(R u49 Z2707 49),(R Z6250 u83 83),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z273,Z3649,(R Z7160 u116 116),Z273⟩,⟨(R (R Z1102 u18 18) u24 24),Z4815,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z1947 u40 40),Z5472,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2912,Z6535,Z2912,Z2912⟩⟩,⟨⟨Z462,Z3827,(R Z7486 u116 116),Z462⟩,⟨(R Z1337 u92 92),Z4958,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u106 Z2178 106),Z5679,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 Z3138 63),(R (R Z6728 u68 68) u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z614 u92 92),Z4120,(R (R Z7679 u92 92) u116 116),(R Z614 u92 92)⟩,⟨Z1520,Z5090,Z1520,Z1520⟩,⟨Z2368,(R Z5991 u68 68),Z2368,Z2368⟩,⟨(R u63 (R u60 Z3269 60) 63),(R Z6861 u68 68),(R u63 (R u60 Z3269 60) 63),(R u63 (R u60 Z3269 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3527,(R (R Z7056 u83 83) u92 92),(R u1 Z92 1)⟩,⟨(R u79 Z787 79),Z4692,(R (R Z7849 u110 110) u116 116),(R u79 Z787 79)⟩,⟨Z1826,(R Z5365 u86 86),Z1826,Z1826⟩,⟨Z2755,(R Z6338 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z309 15),Z3683,(R Z7331 u83 83),(R u15 Z309 15)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4849,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z1999 u40 40),Z5531,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2958 113),Z6595,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z497,Z3863,Z7588,Z497⟩,⟨Z1395,Z4981,Z1395,Z1395⟩,⟨Z2223,Z5726,Z2223,Z2223⟩,⟨Z3194,(R (R Z6781 u68 68) u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),(R Z4275 u86 86),Z7696,(R u79 Z656 79)⟩,⟨(R Z1552 u86 86),Z5124,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2515 49),(R Z6038 u83 83),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z6892,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3561,(R Z7104 u116 116),(R u1 Z199 1)⟩,⟨Z935,Z4748,Z935,Z935⟩,⟨Z1873,(R Z5405 u86 86),Z1873,Z1873⟩,⟨(R Z2804 u86 86),(R Z6454 u92 92),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R Z375 u40 40),Z3725,(R Z7354 u83 83),(R Z375 u40 40)⟩,⟨Z1265,Z4893,Z1265,Z1265⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5560,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u63 (R u60 Z3025 60) 63),(R Z6663 u116 116),(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩⟩,⟨⟨(R u15 Z529 15),Z3886,(R Z7630 u116 116),(R u15 Z529 15)⟩,⟨Z1471,Z5006,Z1471,Z1471⟩,⟨(R (R Z2264 u42 42) u48 48),Z5778,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3224 u110 110),(R (R Z6821 u68 68) u92 92),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z694,Z4384,(R Z7730 u116 116),Z694⟩,⟨(R u88 Z1646 88),Z5149,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2541,(R Z6086 u110 110),Z2541,Z2541⟩,⟨Z3372,Z6944,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,Z6990,(R u1 Z18 1)⟩,⟨(R u15 Z730 15),Z4532,(R Z7766 u116 116),(R u15 Z730 15)⟩,⟨(R u106 Z1752 106),(R Z5317 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2632 113),Z6147,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z255,Z3619,Z7128,Z255⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z4798 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1923,Z5451,Z1923,Z1923⟩,⟨Z2870,Z6503,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z434 65),Z3774,(R Z7433 u92 92),(R u65 Z434 65)⟩,⟨Z1307,(R Z4942 u86 86),Z1307,Z1307⟩,⟨(R u106 Z2113 106),Z5622,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u60 Z3093 60),(R Z6706 u116 116),(R u60 Z3093 60),(R u60 Z3093 60)⟩⟩,⟨⟨Z581,(R Z4060 u86 86),(R (R Z7657 u92 92) u116 116),Z581⟩,⟨Z1508,Z5055,Z1508,Z1508⟩,⟨Z2319,(R Z5954 u68 68),Z2319,Z2319⟩,⟨(R u127 Z3252 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,Z7015,(R u1 Z40 1)⟩,⟨(R u79 Z751 79),Z4589,(R Z7813 u110 110),(R u79 Z751 79)⟩,⟨Z1799,(R Z5341 u86 86),Z1799,Z1799⟩,⟨(R u49 Z2719 49),(R (R Z6282 u83 83) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z288,Z3656,Z7165,Z288⟩,⟨(R Z1153 u24 24),Z4820,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z1954 104),Z5485,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u49 Z2927 49),Z6547,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z481 u42 42),Z3831,(R Z7568 u92 92),(R Z481 u42 42)⟩,⟨Z1345,Z4965,Z1345,Z1345⟩,⟨(R (R u106 Z2185 106) u110 110),Z5706,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u127 Z3152 127),(R (R Z6736 u68 68) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,Z4148,(R (R Z7683 u92 92) u110 110),Z618⟩,⟨Z1532,Z5099,Z1532,Z1532⟩,⟨(R Z2373 u42 42),(R Z6007 u68 68),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z6876 u68 68),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3534,(R (R Z7065 u83 83) u116 116),(R u65 Z129 65)⟩,⟨(R u112 (R u79 Z791 79) 112),Z4733,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1833,(R Z5373 u86 86),Z1833,Z1833⟩,⟨Z2768,Z6347,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z328 79),Z3697,(R (R Z7337 u83 83) u92 92),(R u79 Z328 79)⟩,⟨Z1235,Z4859,Z1235,Z1235⟩,⟨(R u104 Z2004 104),Z5536,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u60 Z2976 60),Z6610,(R u60 Z2976 60),(R u60 Z2976 60)⟩⟩,⟨⟨(R u106 Z501 106),Z3874,(R Z7601 u110 110),(R u106 Z501 106)⟩,⟨(R u60 Z1401 60),Z4990,(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨Z2231,Z5751,Z2231,Z2231⟩,⟨Z3198,(R (R Z6790 u68 68) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z660 79),(R Z4304 u86 86),Z7710,(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5129,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),(R Z6054 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,Z6899,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3575,(R Z7109 u92 92),(R u1 Z211 1)⟩,⟨(R Z940 u20 20),Z4754,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1892,Z5420,Z1892,Z1892⟩,⟨(R u63 Z2811 63),(R Z6463 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3735,(R Z7361 u83 83),(R (R Z379 u24 24) u40 40)⟩,⟨Z1274,Z4906,Z1274,Z1274⟩,⟨(R u112 (R u104 Z2071 104) 112),Z5574,(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u127 Z3056 127),(R Z6673 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z544 79),Z3980,(R Z7635 u92 92),(R u79 Z544 79)⟩,⟨Z1482,Z5012,Z1482,Z1482⟩,⟨(R u112 Z2275 112),Z5790,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3228 u110 110),(R (R (R Z6826 u68 68) u92 92) u116 116),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z702,Z4400,Z7736,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5156,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z6095,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,Z6970,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,Z6996,(R u65 Z23 65)⟩,⟨(R u15 Z735 15),Z4556,(R Z7773 u116 116),(R u15 Z735 15)⟩,⟨Z1765,(R Z5324 u86 86),Z1765,Z1765⟩,⟨(R u60 Z2655 60),(R Z6158 u116 116),(R u60 Z2655 60),(R u60 Z2655 60)⟩⟩,⟨⟨Z262,Z3635,Z7136,Z262⟩,⟨Z1084,Z4803,Z1084,Z1084⟩,⟨Z1931,Z5456,Z1931,Z1931⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6521 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3810,Z7444,(R u65 Z446 65)⟩,⟨Z1320,(R Z4949 u86 86),Z1320,Z1320⟩,⟨(R u106 Z2164 106),Z5655,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u60 Z3097 60),(R Z6713 u68 68),(R u60 Z3097 60),(R u60 Z3097 60)⟩⟩,⟨⟨Z588,Z4084,(R (R Z7663 u92 92) u110 110),Z588⟩,⟨Z1512,(R Z5076 u86 86),Z1512,Z1512⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5970 u68 68),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u127 Z3257 127),(R Z6850 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3503,Z7029,(R u82 (R u65 Z67 65) 82)⟩,⟨Z758,Z4612,(R (R Z7837 u110 110) u116 116),Z758⟩,⟨Z1813,(R Z5352 u86 86),Z1813,Z1813⟩,⟨(R u113 Z2733 113),(R Z6301 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3665,(R Z7169 u110 110),(R Z296 u86 86)⟩,⟨(R u88 Z1165 88),Z4827,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u104 Z1963 104),Z5500,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2940 113),(R Z6559 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z485 u42 42),Z3847,(R (R Z7574 u92 92) u110 110),(R Z485 u42 42)⟩,⟨Z1356,Z4969,Z1356,Z1356⟩,⟨Z2189,Z5712,Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R (R Z6744 u68 68) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4156,(R Z7687 u92 92),(R u15 Z630 15)⟩,⟨Z1539,Z5105,Z1539,Z1539⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6018 u68 68) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z6880 u68 68) u110 110),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩⟩,⟨⟨⟨Z152,Z3540,Z7072,Z152⟩,⟨(R u49 (R u1 Z827 1) 49),Z4738,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1843 u40 40),(R Z5381 u86 86),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2776,Z6411,Z2776,Z2776⟩⟩,⟨⟨(R u79 Z341 79),Z3704,(R (R Z7342 u83 83) u92 92),(R u79 Z341 79)⟩,⟨Z1247,Z4867,Z1247,Z1247⟩,⟨(R u104 Z2010 104),Z5542,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2998,(R Z6619 u116 116),Z2998,Z2998⟩⟩,⟨⟨Z506,Z3878,Z7611,Z506⟩,⟨(R u60 Z1410 60),Z4994,(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨(R Z2238 u111 111),Z5758,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3203,(R Z6809 u68 68),Z3203,Z3203⟩⟩,⟨⟨Z682,Z4336,Z7722,Z682⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5137,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6062,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3337,(R Z6922 u83 83),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3589,(R (R Z7114 u92 92) u110 110),(R u65 Z225 65)⟩,⟨Z1026,Z4759,Z1026,Z1026⟩,⟨Z1897,Z5425,Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R Z6475 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3741,(R (R Z7394 u83 83) u110 110),(R u88 Z393 88)⟩,⟨(R Z1285 u81 81),Z4910,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u104 Z2079 104),Z5597,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u127 Z3063 127),(R Z6679 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4016,(R (R Z7640 u92 92) u116 116),(R u79 Z555 79)⟩,⟨Z1495,Z5018,Z1495,Z1495⟩,⟨(R u106 Z2283 106),Z5802,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R u63 Z3234 63),(R Z6830 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z709,Z4432,Z7740,Z709⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5162,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2573 113),(R Z6107 u83 83),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3395,(R Z6974 u92 92),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,(R Z6980 u92 92),(R u1 Z6 1)⟩,⟨(R Z720 u110 110),Z4504,(R Z7759 u110 110),(R Z720 u110 110)⟩,⟨Z1724,Z5178,Z1724,Z1724⟩,⟨Z2594,(R Z6123 u92 92),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z237 65),Z3596,Z7120,(R u65 Z237 65)⟩,⟨Z1046,(R Z4785 u86 86),Z1046,Z1046⟩,⟨Z1911,Z5433,Z1911,Z1911⟩,⟨(R u127 Z2847 127),(R Z6487 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3756,(R Z7423 u92 92),(R u1 Z411 1)⟩,⟨Z1292,Z4918,Z1292,Z1292⟩,⟨Z2102,Z5607,Z2102,Z2102⟩,⟨(R u60 Z3084 60),Z6687,(R u60 Z3084 60),(R u60 Z3084 60)⟩⟩,⟨⟨Z567,Z4045,(R Z7647 u92 92),Z567⟩,⟨Z1501,Z5026,Z1501,Z1501⟩,⟨Z2304,Z5825,Z2304,Z2304⟩,⟨(R u63 Z3241 63),(R (R Z6836 u68 68) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,Z7001,(R u65 Z30 65)⟩,⟨(R u79 Z742 79),Z4572,(R Z7792 u110 110),(R u79 Z742 79)⟩,⟨Z1783,(R Z5330 u86 86),Z1783,Z1783⟩,⟨Z2700,(R Z6234 u83 83),Z2700,Z2700⟩⟩,⟨⟨Z270,Z3644,(R Z7149 u116 116),Z270⟩,⟨(R (R Z1098 u18 18) u24 24),Z4812,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z1942,Z5465,Z1942,Z1942⟩,⟨(R u104 Z2899 104),Z6530,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z455,Z3820,Z7452,Z455⟩,⟨(R u82 Z1331 82),Z4955,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨(R u106 Z2172 106),Z5667,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3128 63),(R Z6722 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z604,Z4100,(R Z7676 u92 92),Z604⟩,⟨Z1517,(R Z5082 u86 86),Z1517,Z1517⟩,⟨Z2356,(R Z5986 u68 68),Z2356,Z2356⟩,⟨(R u63 (R u60 Z3265 60) 63),(R Z6855 u68 68),(R u63 (R u60 Z3265 60) 63),(R u63 (R u60 Z3265 60) 63)⟩⟩⟩,⟨⟨⟨Z88,Z3521,(R Z7035 u116 116),Z88⟩,⟨(R u15 Z764 15),Z4648,(R Z7846 u116 116),(R u15 Z764 15)⟩,⟨Z1820,(R Z5362 u86 86),Z1820,Z1820⟩,⟨(R u113 Z2745 113),Z6330,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3675,(R Z7296 u83 83),(R u15 Z302 15)⟩,⟨(R u88 Z1216 88),Z4843,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1989,Z5518,Z1989,Z1989⟩,⟨(R u113 Z2953 113),Z6583,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3860,Z7582,(R u106 Z492 106)⟩,⟨(R (R Z1389 u83 83) u92 92),Z4978,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2217,Z5720,Z2217,Z2217⟩,⟨Z3177,(R (R Z6768 u68 68) u83 83),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),(R Z4263 u86 86),(R Z7693 u110 110),(R u79 Z646 79)⟩,⟨Z1549,Z5116,Z1549,Z1549⟩,⟨(R u49 Z2510 49),(R Z6027 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3321,(R Z6889 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3557,Z7096,(R Z164 u20 20)⟩,⟨(R u84 (R u82 Z906 82) 84),Z4743,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u104 Z1855 104),(R Z5392 u86 86),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z2801 u86 86),Z6446,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z354,Z3721,(R (R Z7350 u83 83) u116 116),Z354⟩,⟨Z1260,Z4880,Z1260,Z1260⟩,⟨(R u104 Z2059 104),Z5553,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3018,Z6655,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),Z3883,Z7626,(R u15 Z519 15)⟩,⟨Z1465,Z5002,Z1465,Z1465⟩,⟨Z2251,Z5767,Z2251,Z2251⟩,⟨Z3216,(R (R Z6818 u68 68) u92 92),Z3216,Z3216⟩⟩,⟨⟨Z691,Z4380,(R (R Z7727 u110 110) u116 116),Z691⟩,⟨Z1629,Z5145,Z1629,Z1629⟩,⟨(R u113 Z2535 113),Z6081,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3355,Z6936,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3420,Z6987,(R u1 Z10 1)⟩,⟨(R u15 Z726 15),Z4519,(R (R Z7763 u110 110) u116 116),(R u15 Z726 15)⟩,⟨(R Z1736 u42 42),(R Z5314 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2607 49),Z6135,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z247,Z3616,(R Z7125 u116 116),Z247⟩,⟨Z1064,(R Z4790 u86 86),Z1064,Z1064⟩,⟨Z1919,Z5444,Z1919,Z1919⟩,⟨Z2855,Z6494,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z424 1),Z3769,(R (R Z7430 u92 92) u110 110),(R u1 Z424 1)⟩,⟨Z1300,(R Z4939 u86 86),Z1300,Z1300⟩,⟨(R Z2108 u42 42),Z5616,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u60 Z3090 60),(R Z6699 u110 110),(R u60 Z3090 60),(R u60 Z3090 60)⟩⟩,⟨⟨Z574,Z4051,(R Z7651 u92 92),Z574⟩,⟨Z1505,Z5035,Z1505,Z1505⟩,⟨Z2315,Z5854,Z2315,Z2315⟩,⟨(R u127 Z3248 127),(R Z6840 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R Z7012 u110 110),(R u1 Z36 1)⟩,⟨(R u79 Z747 79),Z4585,(R Z7809 u116 116),(R u79 Z747 79)⟩,⟨Z1789,(R Z5337 u86 86),Z1789,Z1789⟩,⟨(R u49 Z2713 49),(R Z6254 u83 83),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z275,Z3651,Z7162,Z275⟩,⟨Z1129,Z4816,Z1129,Z1129⟩,⟨(R Z1950 u40 40),Z5475,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2914 49),Z6538,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z470,Z3828,(R Z7487 u116 116),Z470⟩,⟨Z1341,Z4960,Z1341,Z1341⟩,⟨(R u106 Z2182 106),Z5684,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3139 63),(R Z6729 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R Z4125 u86 86),(R Z7680 u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨Z1527,Z5092,Z1527,Z1527⟩,⟨(R (R Z2369 u42 42) u48 48),(R Z5994 u68 68),(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u63 (R u60 Z3271 60) 63),(R (R Z6870 u68 68) u110 110),(R u63 (R u60 Z3271 60) 63),(R u63 (R u60 Z3271 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3528,(R Z7057 u83 83),(R u1 Z100 1)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4700,(R (R Z7850 u110 110) u116 116),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1827,(R Z5367 u86 86),Z1827,Z1827⟩,⟨Z2757,(R Z6339 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u15 Z315 15),Z3684,(R (R Z7332 u83 83) u92 92),(R u15 Z315 15)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4850,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2001 u40 40),Z5532,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2961,Z6599,Z2961,Z2961⟩⟩,⟨⟨(R u106 Z498 106),Z3864,(R Z7593 u110 110),(R u106 Z498 106)⟩,⟨Z1397,Z4982,Z1397,Z1397⟩,⟨Z2224,Z5727,Z2224,Z2224⟩,⟨Z3195,(R Z6782 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z657 79),(R Z4276 u86 86),(R Z7702 u116 116),(R u79 Z657 79)⟩,⟨Z1553,Z5126,Z1553,Z1553⟩,⟨(R u49 Z2518 49),Z6043,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,Z6893,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3563,Z7106,(R u1 Z200 1)⟩,⟨Z936,Z4750,Z936,Z936⟩,⟨Z1879,(R Z5409 u86 86),Z1879,Z1879⟩,⟨(R Z2805 u86 86),(R Z6455 u92 92),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3726,(R (R Z7358 u83 83) u110 110),(R (R Z376 u24 24) u40 40)⟩,⟨Z1267,Z4897,Z1267,Z1267⟩,⟨(R u112 (R u104 Z2065 104) 112),Z5561,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u63 Z3030 63),Z6667,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3934,(R Z7631 u116 116),(R u15 Z531 15)⟩,⟨Z1478,Z5007,Z1478,Z1478⟩,⟨(R u112 (R u106 Z2269 106) 112),Z5780,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨Z3225,(R (R Z6823 u68 68) u92 92),Z3225,Z3225⟩⟩,⟨⟨Z695,Z4388,(R Z7731 u116 116),Z695⟩,⟨(R u88 Z1647 88),Z5151,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2542 49),(R Z6087 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,Z6945,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3436,Z6991,(R u65 Z19 65)⟩,⟨(R u15 Z731 15),Z4536,(R Z7767 u116 116),(R u15 Z731 15)⟩,⟨(R u106 Z1753 106),(R Z5318 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2634 113),Z6150,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z258,Z3620,Z7129,Z258⟩,⟨(R (R Z1072 u81 81) u86 86),Z4799,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1924,Z5453,Z1924,Z1924⟩,⟨(R Z2880 u40 40),Z6510,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z437 65),Z3793,Z7434,(R u65 Z437 65)⟩,⟨(R Z1310 u18 18),(R Z4943 u86 86),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u106 Z2115 106),Z5624,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u60 Z3094 60),(R Z6707 u116 116),(R u60 Z3094 60),(R u60 Z3094 60)⟩⟩,⟨⟨Z585,Z4068,(R Z7658 u92 92),Z585⟩,⟨Z1509,(R Z5073 u86 86),Z1509,Z1509⟩,⟨Z2321,(R Z5955 u68 68),Z2321,Z2321⟩,⟨(R u127 Z3253 127),(R Z6846 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R Z7024 u116 116),(R u1 Z42 1)⟩,⟨(R u79 Z752 79),Z4591,(R Z7815 u116 116),(R u79 Z752 79)⟩,⟨Z1808,(R Z5342 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2727 113),(R Z6285 u83 83),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z291,Z3658,Z7166,Z291⟩,⟨(R Z1154 u24 24),Z4821,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1956,Z5487,Z1956,Z1956⟩,⟨(R u49 Z2930 49),Z6551,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z482 u42 42),Z3832,(R Z7570 u92 92),(R Z482 u42 42)⟩,⟨Z1349,Z4966,Z1349,Z1349⟩,⟨(R u106 Z2186 106),Z5708,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 Z3153 127),(R Z6737 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4152,(R (R Z7684 u92 92) u110 110),(R u15 Z619 15)⟩,⟨Z1533,Z5101,Z1533,Z1533⟩,⟨(R (R Z2374 u42 42) u48 48),(R Z6010 u68 68),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u127 Z3294 127),(R Z6877 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3536,(R Z7066 u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u79 Z792 79),(R Z4735 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1834,(R Z5374 u86 86),Z1834,Z1834⟩,⟨Z2769,(R Z6401 u92 92),Z2769,Z2769⟩⟩,⟨⟨(R u79 Z331 79),Z3699,(R (R Z7338 u83 83) u92 92),(R u79 Z331 79)⟩,⟨Z1236,Z4860,Z1236,Z1236⟩,⟨(R u104 Z2006 104),Z5537,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u60 Z2978 60),Z6611,(R u60 Z2978 60),(R u60 Z2978 60)⟩⟩,⟨⟨(R u106 Z503 106),Z3875,(R Z7602 u116 116),(R u106 Z503 106)⟩,⟨(R u60 Z1404 60),Z4991,(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2235,Z5753,Z2235,Z2235⟩,⟨Z3199,(R (R Z6806 u68 68) u92 92),Z3199,Z3199⟩⟩,⟨⟨Z669,Z4316,Z7711,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5130,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6055 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3331,Z6900,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3578,(R Z7110 u92 92),(R u1 Z212 1)⟩,⟨(R Z941 u20 20),Z4756,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1893,Z5421,Z1893,Z1893⟩,⟨(R u63 Z2814 63),(R Z6470 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 Z382 88),Z3737,(R Z7365 u83 83),(R u88 Z382 88)⟩,⟨Z1280,Z4907,Z1280,Z1280⟩,⟨(R u112 (R u104 Z2073 104) 112),Z5576,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u127 Z3057 127),(R Z6674 u110 110),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z545 79),Z3996,(R Z7637 u92 92),(R u79 Z545 79)⟩,⟨Z1490,Z5013,Z1490,Z1490⟩,⟨Z2277,Z5791,Z2277,Z2277⟩,⟨(R Z3229 u110 110),(R (R Z6827 u68 68) u92 92),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z703,Z4404,(R Z7737 u110 110),Z703⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5157,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z6098,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,(R Z6971 u92 92),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,(R Z6997 u110 110),(R u65 Z24 65)⟩,⟨(R u15 Z737 15),Z4557,(R Z7784 u116 116),(R u15 Z737 15)⟩,⟨Z1770,(R Z5326 u86 86),Z1770,Z1770⟩,⟨(R u60 Z2658 60),(R Z6159 u116 116),(R u60 Z2658 60),(R u60 Z2658 60)⟩⟩,⟨⟨Z263,Z3637,(R Z7142 u116 116),Z263⟩,⟨Z1085,Z4804,Z1085,Z1085⟩,⟨Z1932,Z5458,Z1932,Z1932⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6522 u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3813,Z7445,(R u65 Z447 65)⟩,⟨Z1321,(R Z4951 u86 86),Z1321,Z1321⟩,⟨(R u106 Z2165 106),Z5657,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3124,(R Z6716 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z589,Z4088,(R Z7665 u92 92),Z589⟩,⟨Z1513,(R Z5077 u86 86),Z1513,Z1513⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z5979 u68 68),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u127 Z3259 127),(R Z6851 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,Z7030,(R u65 Z68 65)⟩,⟨(R u15 Z759 15),Z4620,(R Z7838 u110 110),(R u15 Z759 15)⟩,⟨Z1814,(R Z5353 u86 86),Z1814,Z1814⟩,⟨(R u113 Z2738 113),(R Z6302 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3666,(R Z7170 u116 116),(R Z297 u86 86)⟩,⟨(R Z1181 u83 83),Z4828,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u104 Z1966 104),Z5507,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2943 113),Z6563,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z486,Z3848,(R (R Z7575 u92 92) u116 116),Z486⟩,⟨Z1364,Z4970,Z1364,Z1364⟩,⟨Z2191,Z5714,Z2191,Z2191⟩,⟨(R u127 Z3164 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4160,Z7688,(R u15 Z631 15)⟩,⟨Z1542,Z5106,Z1542,Z1542⟩,⟨(R u112 (R u104 Z2497 104) 112),(R (R Z6019 u68 68) u116 116),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,⟨Z3317,(R (R Z6881 u68 68) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z154,Z3542,Z7073,Z154⟩,⟨(R u49 (R u1 Z830 1) 49),Z4739,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1844 u40 40),(R Z5382 u86 86),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2778,Z6430,Z2778,Z2778⟩⟩,⟨⟨(R u79 Z343 79),Z3706,(R Z7343 u83 83),(R u79 Z343 79)⟩,⟨Z1248,Z4871,Z1248,Z1248⟩,⟨Z2015,Z5543,Z2015,Z2015⟩,⟨(R u106 Z3008 106),Z6622,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z512,Z3879,(R Z7619 u110 110),Z512⟩,⟨(R u60 Z1413 60),Z4996,(R u60 Z1413 60),(R u60 Z1413 60)⟩,⟨(R Z2240 u111 111),Z5760,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3208,(R Z6813 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z686,Z4340,(R Z7723 u110 110),Z686⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5138,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),Z6063,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3341,(R (R Z6929 u83 83) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3591,(R (R Z7115 u92 92) u116 116),(R u65 Z226 65)⟩,⟨Z1027,Z4760,Z1027,Z1027⟩,⟨Z1899,Z5428,Z1899,Z1899⟩,⟨Z2829,(R (R Z6478 u92 92) u110 110),Z2829,Z2829⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3742,(R (R Z7395 u83 83) u116 116),(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1286 u81 81),Z4911,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2083,Z5598,Z2083,Z2083⟩,⟨(R Z3068 u124 124),Z6681,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z556 79),Z4020,(R Z7641 u92 92),(R u79 Z556 79)⟩,⟨Z1496,Z5020,Z1496,Z1496⟩,⟨(R u112 Z2286 112),Z5804,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u63 Z3235 63),(R Z6831 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z711,Z4452,(R Z7744 u110 110),Z711⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5164,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6110,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3397,(R Z6976 u92 92),Z3397,Z3397⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36848 ok36848)
