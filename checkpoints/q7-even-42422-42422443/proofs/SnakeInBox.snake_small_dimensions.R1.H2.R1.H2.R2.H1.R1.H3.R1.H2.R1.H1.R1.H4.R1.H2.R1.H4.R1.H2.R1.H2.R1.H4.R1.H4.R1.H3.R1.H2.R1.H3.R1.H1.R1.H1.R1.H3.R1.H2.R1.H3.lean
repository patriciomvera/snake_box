import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s27046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 79169132494864) (lf 93465736773674) (lf 57349)) (node (lf 100617059360903) (lf 819750793317302316) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813212455051) (lf 122604673597448) (lf 113813212455051) (lf 113813212455051)) (node (lf 141303956054201) (lf 846751500763168776) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 9814001136677396004875) (lf 117653515862040) (lf 111056043720772) (lf 9814001136677396004875)) (node (lf 102266662445202) (lf 1117012562409111596) (lf 102266662445202) (lf 102266662445202)) (node (lf 12470404365078690807826) (lf 105015708942372) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17249050873) (lf 909801898767892488) (lf 17249050873) (lf 17249050873))) (node (node (lf 29139004497941) (lf 16107044888) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638497305) (lf 112162400469046) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003542139035) (lf 93466273767466) (lf 138003542139035) (lf 138003542139035)) (node (lf 3162419) (lf 81371108868116) (lf 3162419) (lf 3162419))) (node (node (lf 12684894365) (lf 4295327784) (lf 12684894365) (lf 12684894365)) (node (lf 138551150149788) (lf 136352864600136) (lf 138551150149788) (lf 138551150149788)) (node (lf 16644964552) (lf 909835982755938374) (lf 16644964552) (lf 16644964552)) (node (lf 3277149) (lf 120952453726244) (lf 3277149) (lf 3277149)))) (node (node (node (lf 2483101701) (lf 7379508356586416799760) (lf 97863783284786) (lf 2483101701)) (node (lf 58827831877675) (lf 1080962874132037676) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928820162629) (lf 945860934235734024) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727329366077) (lf 747672312182259720) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85771571773572) (lf 138546786959384) (lf 111057922818122) (lf 85771571773572)) (node (lf 31339638464533) (lf 123156980039726) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415315) (lf 115455096930340) (lf 135804250415315) (lf 135804250415315)) (node (lf 3211529) (lf 81368424153108) (lf 3211529) (lf 3211529))) (node (node (lf 5838675991) (lf 900805692213264412) (lf 5838675991) (lf 5838675991)) (node (lf 67624059232299) (lf 131953878499386) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718491165) (lf 122607492759602) (lf 68725718491165) (lf 68725718491165)) (node (lf 3350935) (lf 91267250044964) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 12080021544) (lf 1319067) (lf 1319067)) (node (lf 581699) (lf 136353133035596) (lf 581699) (lf 581699)) (node (lf 7584211047) (lf 1004421477716131914) (lf 7584211047) (lf 7584211047)) (node (lf 3195245) (lf 801732000385220646) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11208302727) (lf 7600959357463881646096) (lf 990893079265837112) (lf 11208302727)) (node (lf 1351139265865949220) (lf 117653516058668) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 100949364644899552838074382) (lf 1004393986301149204) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1056879) (lf 801715507710803976) (lf 1056879) (lf 1056879))) (node (node (lf 13892706439) (lf 1008906378532012056) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 7527172400960118521908) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 860288695038050342) (lf 53332287348761) (lf 53332287348761)) (node (lf 3375389) (lf 765693308298412052) (lf 3375389) (lf 3375389))) (node (node (lf 48932092846089) (lf 7379535384781250838556) (lf 48932092846089) (lf 48932092846089)) (node (lf 9224227824150620029082) (lf 1080976068271767616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266232406172) (lf 122608163520572) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3227975) (lf 101159633616932) (lf 3227975) (lf 3227975))) (node (node (lf 2214830097) (lf 131948912050216) (lf 2214830097) (lf 2214830097)) (node (lf 118210990497927) (lf 123159664394326) (lf 118210990497927) (lf 118210990497927)) (node (lf 2105585) (lf 972892974609006674) (lf 2105585) (lf 2105585)) (node (lf 3424633) (lf 972868784883269670) (lf 3424633) (lf 3424633)))) (node (node (node (lf 79791760533807327459983364) (lf 136349106503696) (lf 891816085010546748) (lf 79791760533807327459983364)) (node (lf 1966224) (lf 1008918473160097836) (lf 1966224) (lf 1966224)) (node (lf 62127843418185) (lf 1004418175557320724) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023663) (lf 7969840191345168711688) (lf 2023663) (lf 2023663))) (node (node (lf 1543675923) (lf 1080973869248479256) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 123157382692916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354476007638) (lf 105014501474342) (lf 136354476007638) (lf 136354476007638)) (node (lf 3326245) (lf 7305757411287486660628) (lf 3326245) (lf 3326245))) (node (node (lf 12550627467) (lf 112160655638556) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311917) (lf 7600977402648716738632) (lf 68723839311917) (lf 68723839311917)) (node (lf 123709890961569) (lf 5369266239) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227987) (lf 103361878130724) (lf 3227987) (lf 3227987))) (node (node (lf 417827) (lf 1135019264605519912) (lf 417827) (lf 417827)) (node (lf 48933166948361) (lf 9150666047623862812768) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147479) (lf 122610311397468) (lf 8121147479) (lf 8121147479)) (node (lf 11677491246) (lf 828755795293700138) (lf 11677491246) (lf 11677491246))))) (node (node (node (node (lf 155655) (lf 837748699420786704) (lf 828760192534904882) (lf 155655)) (node (lf 100067236438150) (lf 11677319212) (lf 100067236438150) (lf 100067236438150)) (node (lf 981897982156300426) (lf 1004400582565707784) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8389615731) (lf 74772159692808) (lf 8389615731) (lf 8389615731))) (node (node (lf 1663115) (lf 138546786926616) (lf 120952453726276) (lf 1663115)) (node (lf 31339638579237) (lf 1135030259721961516) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410953375891) (lf 12818350116) (lf 120410953375891) (lf 120410953375891)) (node (lf 17249018081) (lf 74774039101448) (lf 17249018081) (lf 17249018081))) (node (node (lf 10182836931262867980292) (lf 1117010363385823256) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023593) (lf 900822184887844922) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029609626) (lf 105015306387506) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424565) (lf 81371645968404) (lf 3424565) (lf 3424565))) (node (node (lf 121508719730837) (lf 117653515894824) (lf 121508719730837) (lf 121508719730837)) (node (lf 516151) (lf 9150548940839411433544) (lf 516151) (lf 516151)) (node (lf 62129722712109) (lf 972886377539240006) (lf 62129722712109) (lf 62129722712109)) (node (lf 3375457) (lf 118755041148964) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630814725) (lf 8264952072126085890064) (lf 97864320385074) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 918834384642424876) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12249124504285601153092) (lf 1004421473286946824) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 114852675792889672121417788) (lf 765686708007419912) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 112160656146564) (lf 900818886352863256) (lf 118755041149008) (lf 112160656146564)) (node (lf 64325524299813) (lf 6863008549512073887796) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804116164807) (lf 122610042732580) (lf 135804116164807) (lf 135804116164807)) (node (lf 3375377) (lf 81371645378580) (lf 3375377) (lf 3375377))) (node (node (lf 12282159239) (lf 981870486713892892) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 9298167921729048674362) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218715) (lf 105015709040696) (lf 139103322218715) (lf 139103322218715)) (node (lf 3473729) (lf 891806189405683748) (lf 3473729) (lf 3473729))) (node (node (lf 1826977) (lf 837769590141796392) (lf 1826977) (lf 1826977)) (node (lf 11953832472922519257092) (lf 8855446073854818779212) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175194319) (lf 122609103437898) (lf 16175194319) (lf 16175194319)) (node (lf 3408241) (lf 7453313359374526644262) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11208417415) (lf 8265042144118633463824) (lf 891813888537444408) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 138546787123244) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998018190) (lf 1004400583371014164) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 974959) (lf 7453313342881852227592) (lf 974959) (lf 974959))) (node (node (lf 44532435656713) (lf 112155286831128) (lf 44532435656713) (lf 44532435656713)) (node (lf 93696104730989123407855638) (lf 8855337974269622157364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769417) (lf 91265841004582) (lf 66526963769417) (lf 66526963769417)) (node (lf 3490077) (lf 801722102901522452) (lf 3490077) (lf 3490077))) (node (node (lf 84628054252200188107194376) (lf 900805692213428252) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35738222026805) (lf 1008919572671742016) (lf 35738222026805) (lf 35738222026805)) (node (lf 778327) (lf 122608163618876) (lf 778327) (lf 778327)) (node (lf 3195211) (lf 945857082320945188) (lf 3195211) (lf 3195211))) (node (node (lf 4362346521) (lf 927851479636181032) (lf 4362346521) (lf 4362346521)) (node (lf 113263121064070) (lf 123159932829786) (lf 113263121064070) (lf 113263121064070)) (node (lf 7852679219) (lf 122609640243282) (lf 7852679219) (lf 7852679219)) (node (lf 3539321) (lf 972868784883367974) (lf 3539321) (lf 3539321)))) (node (node (node (lf 79791760605869320014209028) (lf 85764591550488) (lf 891816085681651772) (lf 79791760605869320014209028)) (node (lf 63225878470707) (lf 13825065004) (lf 63225878470707) (lf 63225878470707)) (node (lf 62127843418129) (lf 105013293449236) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958079) (lf 891787497708224520) (lf 1958079) (lf 1958079))) (node (node (lf 3422740499) (lf 13690830872) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558581) (lf 8265123228703135580212) (lf 35737953558581) (lf 35737953558581)) (node (lf 1794139) (lf 1004400584847409194) (lf 1794139) (lf 1794139)) (node (lf 3375401) (lf 7969840197942238478356) (lf 3375401) (lf 3375401))) (node (node (lf 1286173) (lf 8855364982673246896156) (lf 1286173) (lf 1286173)) (node (lf 68723570810909) (lf 8855355999663247949896) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564941984) (lf 115455096930372) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359063) (lf 118753161936932) (lf 3359063) (lf 3359063))) (node (node (lf 10773132748219717271556) (lf 14362001448) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14564270279) (lf 12818571300) (lf 14564270279) (lf 14564270279)) (node (lf 16712130743) (lf 666607514057605128) (lf 16712130743) (lf 16712130743)) (node (lf 15033172035) (lf 846770193803214890) (lf 15033172035) (lf 15033172035))))) (node (node (node (node (lf 1138821) (lf 927820693310373904) (lf 846774593728774194) (lf 1138821)) (node (lf 31338833158153) (lf 98960341893164) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 1004406080123928584) (lf 1679437) (lf 1679437)) (node (lf 16980599003) (lf 74774038741000) (lf 16980599003) (lf 16980599003))) (node (node (lf 13624369291) (lf 109955994976280) (lf 118754504278084) (lf 13624369291)) (node (lf 33538661834773) (lf 100067235512366) (lf 33538661834773) (lf 33538661834773)) (node (lf 14631461010) (lf 108858027065380) (lf 14631461010) (lf 14631461010)) (node (lf 3187075) (lf 972852294088065032) (lf 3187075) (lf 3187075))) (node (node (lf 810733704834072708) (lf 1135039055815114776) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136901614297269) (lf 109963645616186) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725987057755) (lf 1004413779524010034) (lf 68725987057755) (lf 68725987057755)) (node (lf 3277113) (lf 91264028819492) (lf 3277113) (lf 3277113))) (node (node (lf 270359) (lf 138546786959400) (lf 270359) (lf 270359)) (node (lf 1564847) (lf 9150593976835685220424) (lf 1564847) (lf 1564847)) (node (lf 68726792233005) (lf 108858899685446) (lf 68726792233005) (lf 68726792233005)) (node (lf 3490145) (lf 6936741474914936373286) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 9297996761853464100880) (lf 7969840217733447778360) (lf 1105927)) (node (lf 11678343306) (lf 900822184887795756) (lf 11678343306) (lf 11678343306)) (node (lf 44535523139655) (lf 74774039224328) (lf 44535523139655) (lf 44535523139655)) (node (lf 140754468946140) (lf 7969759126551875895304) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 5301985295) (lf 1008905279020367896) (lf 118755041312856) (lf 5301985295)) (node (lf 103916265447603) (lf 102266661453876) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061571270) (lf 12818677796) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178773) (lf 7748380189865518874644) (lf 3178773) (lf 3178773))) (node (node (lf 31337759301653) (lf 7379481341585722294300) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001394393259) (lf 963880277192015936) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218701) (lf 1004418177973239864) (lf 139103322218701) (lf 139103322218701)) (node (lf 3178821) (lf 93465736462372) (lf 3178821) (lf 3178821))) (node (node (lf 1826971) (lf 12214255656) (lf 1826971) (lf 1826971)) (node (lf 1630279) (lf 119860592590926) (lf 1630279) (lf 1630279)) (node (lf 62129856946257) (lf 122610042732624) (lf 62129856946257) (lf 62129856946257)) (node (lf 3506545) (lf 828753598149492774) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1122313) (lf 112159850332176) (lf 972878680488017976) (lf 1122313)) (node (lf 11745419407) (lf 981894675969933356) (lf 11745419407) (lf 11745419407)) (node (lf 44535523155985) (lf 105013293121556) (lf 44535523155985) (lf 44535523155985)) (node (lf 2105591) (lf 8117396129536604045320) (lf 2105591) (lf 2105591))) (node (node (lf 1225023081257508878) (lf 131948912050200) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 135802102669491) (lf 7896125296833490157620) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691900407449987498056) (lf 105014501179430) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3473695) (lf 7305739396888977145876) (lf 3473695) (lf 3473695))) (node (node (lf 6107144219) (lf 1134992876326354972) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 16107044928) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827031) (lf 1004423675799896124) (lf 1827031) (lf 1827031)) (node (lf 3490125) (lf 101162854842404) (lf 3490125) (lf 3490125))) (node (node (lf 6510092321) (lf 1080973869248479272) (lf 6510092321) (lf 6510092321)) (node (lf 44535120453701) (lf 131956428636256) (lf 44535120453701) (lf 44535120453701)) (node (lf 68727597867061) (lf 118754504335448) (lf 68727597867061) (lf 68727597867061)) (node (lf 3416479) (lf 972868786225610790) (lf 3416479) (lf 3416479)))) (node (node (node (lf 109960357789828) (lf 1008892084880637976) (lf 990895278289190972) (lf 109960357789828)) (node (lf 92487031319405306755432466) (lf 14630469676) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62128917192721) (lf 122605479559188) (lf 62128917192721) (lf 62128917192721)) (node (lf 8658067553) (lf 74774039003144) (lf 8658067553) (lf 8658067553))) (node (node (lf 12013707411) (lf 1117004865827602456) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 900819985864589366) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626072694859) (lf 105014769614890) (lf 67626072694859) (lf 67626072694859)) (node (lf 3162411) (lf 81369229721620) (lf 3162411) (lf 3162411))) (node (node (lf 85837127663781805736280084) (lf 131951865233436) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399665309) (lf 8043708267617806041160) (lf 103916399665309) (lf 103916399665309)) (node (lf 942187) (lf 120952655151172) (lf 942187) (lf 942187)) (node (lf 3211609) (lf 108857020432420) (lf 3211609) (lf 3211609))) (node (node (lf 30239321546759) (lf 16643981352) (lf 30239321546759) (lf 30239321546759)) (node (lf 118760746303624) (lf 122608834625599) (lf 118760746303624) (lf 118760746303624)) (node (lf 13872496543863466033208) (lf 666607516205088776) (lf 13872496543863466033208) (lf 13872496543863466033208)) (node (lf 79169132363792) (lf 93463857627178) (lf 79169132363792) (lf 79169132363792))))) (node (node (node (node (lf 1204363) (lf 1080943082922672144) (lf 97864320057394) (lf 1204363)) (node (lf 1400875) (lf 12080021548) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 891787499385962504) (lf 51132458688581) (lf 51132458688581)) (node (lf 2072701) (lf 747672310303211528) (lf 2072701) (lf 2072701))) (node (node (lf 13758603403) (lf 117653515894808) (lf 108858899562566) (lf 13758603403)) (node (lf 64324987412501) (lf 7527172397661583638574) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426780905495) (lf 12818448420) (lf 65426780905495) (lf 65426780905495)) (node (lf 3318163) (lf 765693303332306964) (lf 3318163) (lf 3318163))) (node (node (lf 810733704834072708) (lf 1134992876326158364) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16644513974) (lf 9298077849736501100602) (lf 16644513974) (lf 16644513974)) (node (lf 68725718605853) (lf 1004418177570586674) (lf 68725718605853) (lf 68725718605853)) (node (lf 3506491) (lf 945847186716147748) (lf 3506491) (lf 3506491))) (node (node (lf 221199) (lf 837768490630152232) (lf 221199) (lf 221199)) (node (lf 96718788228421268288241696) (lf 117661435084876) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429788191944845393964) (lf 111057050402890) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3195235) (lf 765703201487142950) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2617368583) (lf 9664200720) (lf 909828284765208632) (lf 2617368583)) (node (lf 59927477723179) (lf 109955995140140) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028197556295) (lf 105013292859412) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104999932092) (lf 6789203534629336137736) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 13892722831) (lf 900819985864507416) (lf 13892722831) (lf 13892722831)) (node (lf 103366442524850) (lf 963869282075672628) (lf 103366442524850) (lf 103366442524850)) (node (lf 9076798001593970114710) (lf 7785406500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3375385) (lf 6936741465019331723284) (lf 3375385) (lf 3375385))) (node (node (lf 31337759285257) (lf 8043591149838238384156) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109979) (lf 1135017065582231616) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232520908) (lf 101162855161912) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3293509) (lf 97861903990820) (lf 3293509) (lf 3293509))) (node (node (lf 1826959) (lf 109955995140136) (lf 1826959) (lf 1826959)) (node (lf 98531217785703672605851654) (lf 138552290541646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13577380161132323242064) (lf 7248535632) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3309941) (lf 846767996659007526) (lf 3309941) (lf 3309941)))) (node (node (node (lf 40133852274697) (lf 8043708236831480463376) (lf 972878681830260792) (lf 40133852274697)) (node (lf 1425552) (lf 1135017065582231596) (lf 1425552) (lf 1425552)) (node (lf 62128917192783) (lf 1004413777510744084) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056439) (lf 7305757404690416893960) (lf 2056439) (lf 2056439))) (node (node (lf 10805715081) (lf 927851479636181016) (lf 10805715081) (lf 10805715081)) (node (lf 100617327796375) (lf 8265069185507607035956) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762043081) (lf 990896932522786854) (lf 136903762043081) (lf 136903762043081)) (node (lf 3195173) (lf 8117396136133673811988) (lf 3195173) (lf 3195173))) (node (node (lf 10537361547) (lf 8265042150715703230492) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977645) (lf 1080987063388209216) (lf 35738221977645) (lf 35738221977645)) (node (lf 106390194929471084095537184) (lf 108858027065412) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3211601) (lf 103359462211620) (lf 3211601) (lf 3211601))) (node (node (lf 123156108116112) (lf 13690830888) (lf 123156108116112) (lf 123156108116112)) (node (lf 44535120453641) (lf 138554572243056) (lf 44535120453641) (lf 44535120453641)) (node (lf 1675407239156768820) (lf 122610042962008) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3408255) (lf 801734199945347114) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2885804043) (lf 4295295000) (lf 972880881390387260) (lf 2885804043)) (node (lf 102816619585683) (lf 16912449580) (lf 102816619585683) (lf 102816619585683)) (node (lf 101553901350691461298454544) (lf 105014769303588) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8658034753) (lf 7969885227341442498568) (lf 8658034753) (lf 8658034753))) (node (node (lf 12013756563) (lf 1080977167783411736) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 1116992771199598646) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139091) (lf 1004423674591936554) (lf 138003542139091) (lf 138003542139091)) (node (lf 3457325) (lf 891794095449096212) (lf 3457325) (lf 3457325))) (node (node (lf 10537361557) (lf 9298275991627431346204) (lf 10537361557) (lf 10537361557)) (node (lf 103916332548252) (lf 117661166649416) (lf 103916332548252) (lf 103916332548252)) (node (lf 2040049) (lf 14966161476) (lf 2040049) (lf 2040049)) (node (lf 3490139) (lf 111056043720740) (lf 3490139) (lf 3490139))) (node (node (lf 88858040197222780681601030) (lf 1080987063388209192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 860268901815189512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130745) (lf 666607519426314248) (lf 16712130745) (lf 16712130745)) (node (lf 7379400270195359711248) (lf 891806190077001770) (lf 7379400270195359711248) (lf 7379400270195359711248)))))) (node (node (node (node (node (lf 90117) (lf 9664004112) (lf 93466273644586) (lf 90117)) (node (lf 12215238823) (lf 837765192095219756) (lf 12215238823) (lf 12215238823)) (node (lf 120410282221707) (lf 860278797419986952) (lf 120410282221707) (lf 120410282221707)) (node (lf 16711884985) (lf 74771354386440) (lf 16711884985) (lf 16711884985))) (node (node (lf 1171595) (lf 119852807553048) (lf 111057922768964) (lf 1171595)) (node (lf 102266796662930) (lf 1135026961187029036) (lf 102266796662930) (lf 102266796662930)) (node (lf 12470512451469747699730) (lf 122607894986788) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17249050865) (lf 945830694042075144) (lf 17249050865) (lf 17249050865))) (node (node (lf 83417800140907063963435012) (lf 16643981336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279119913) (lf 117659958689846) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003407855819) (lf 1004403883919212594) (lf 138003407855819) (lf 138003407855819)) (node (lf 3227955) (lf 81371645739028) (lf 3227955) (lf 3227955))) (node (node (lf 14832378013) (lf 109955994976296) (lf 14832378013) (lf 14832378013)) (node (lf 1564735) (lf 138551887888456) (lf 1564735) (lf 1564735)) (node (lf 7315742795) (lf 122608834707526) (lf 7315742795) (lf 7315742795)) (node (lf 3293533) (lf 7248412708) (lf 3293533) (lf 3293533)))) (node (node (node (lf 4630585349) (lf 7527082309176361648144) (lf 97864320155698) (lf 4630585349)) (node (lf 32438747488267) (lf 1135006070465789996) (lf 32438747488267) (lf 32438747488267)) (node (lf 59929625501773) (lf 945830694914506760) (lf 59929625501773) (lf 59929625501773)) (node (lf 68727329235005) (lf 747672312719130632) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 918820095555354756) (lf 11677319192) (lf 972892974139195472) (lf 918820095555354756)) (node (lf 64325255864357) (lf 131953073193006) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748119) (lf 122609640030244) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293449) (lf 81369229459476) (lf 3293449) (lf 3293449))) (node (node (lf 5838921751) (lf 918820090991181852) (lf 5838921751) (lf 5838921751)) (node (lf 32439015923739) (lf 136351925076026) (lf 32439015923739) (lf 32439015923739)) (node (lf 12839492374438441861196) (lf 105015306780722) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3375425) (lf 828755793682972708) (lf 3375425) (lf 3375425))) (node (node (lf 1319063) (lf 1008905279020367912) (lf 1319063) (lf 1319063)) (node (lf 614467) (lf 138552156323916) (lf 614467) (lf 614467)) (node (lf 7584211023) (lf 1004423676739420234) (lf 7584211023) (lf 7584211023)) (node (lf 3244397) (lf 801732000922091558) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355786375) (lf 109960827043856) (lf 101162318069816) (lf 13355786375)) (node (lf 1433647) (lf 123151745286188) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 860280997248581652) (lf 113813078204559) (lf 113813078204559)) (node (lf 1056863) (lf 801715508247674888) (lf 1056863) (lf 1056863))) (node (node (lf 13892968591) (lf 1116992771199516696) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 7600959377255090946100) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882121) (lf 860290894061338662) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391773) (lf 6789203541226405904404) (lf 3391773) (lf 3391773))) (node (node (lf 84628054252200188107210772) (lf 7527109337371195686940) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150619963546) (lf 1117004865827602496) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 1004413780195098684) (lf 1826911) (lf 1826911)) (node (lf 3260743) (lf 891813885987192868) (lf 3260743) (lf 3260743))) (node (node (lf 4362346525) (lf 136347495432232) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151111) (lf 131955757547606) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986913395) (lf 1004421478253002834) (lf 7986913395) (lf 7986913395)) (node (lf 3449251) (lf 91266713419814) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760605864921497911300) (lf 138548129792016) (lf 103359462277180) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 1080976068271767596) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 972882532805312532) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023647) (lf 8117414143935113560072) (lf 2023647) (lf 2023647))) (node (node (lf 1812111379) (lf 1117002666804314136) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 131953475846196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354006221000) (lf 91267250511910) (lf 136354006221000) (lf 136354006221000)) (node (lf 3162407) (lf 7453331363877431509012) (lf 3162407) (lf 3162407))) (node (node (lf 14698111115) (lf 8855355975473992138780) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 112163608428616) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564942040) (lf 6375997508) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277139) (lf 108856349327396) (lf 3277139) (lf 3277139))) (node (node (lf 29140078370853) (lf 13825065000) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852041) (lf 9298240000213807661152) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147447) (lf 12818743404) (lf 8121147447) (lf 8121147447)) (node (lf 13825065027) (lf 7969822195638356869162) (lf 13825065027) (lf 13825065027))))) (node (node (node (node (lf 155659) (lf 79169132527632) (lf 7969822200036403380274) (lf 155659)) (node (lf 31338833174565) (lf 1008901980485435436) (lf 31338833174565) (lf 31338833174565)) (node (lf 113263389532298) (lf 860288693024784392) (lf 113263389532298) (lf 113263389532298)) (node (lf 8389615707) (lf 945830694041714696) (lf 8389615707) (lf 8389615707))) (node (node (lf 11476787339) (lf 98959536521240) (lf 7248412740) (lf 11476787339)) (node (lf 31339638579221) (lf 1135043453861691436) (lf 31339638579221) (lf 31339638579221)) (node (lf 14631485651) (lf 6375899172) (lf 14631485651) (lf 14631485651)) (node (lf 17248952545) (lf 74774575972360) (lf 17248952545) (lf 17248952545))) (node (node (lf 10182836931263069331460) (lf 1080987063388209176) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 66524816023577) (lf 918836583665762362) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956382669815962) (lf 97862910771250) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3359031) (lf 765703198936973348) (lf 3359031) (lf 3359031))) (node (node (lf 14832607389) (lf 123151745122344) (lf 14832607389) (lf 14832607389)) (node (lf 516143) (lf 8265123239698251857992) (lf 516143) (lf 516143)) (node (lf 68727060930637) (lf 1004421477447696454) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408225) (lf 120953527566372) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122437) (lf 100065222246416) (lf 846777889579302968) (lf 1122437)) (node (lf 102816082649227) (lf 12214255660) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832738507) (lf 990866691188293640) (lf 14832738507) (lf 14832738507)) (node (lf 114852675792886373586534460) (lf 7305676339897124077576) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 112160656195716) (lf 918833285130780696) (lf 120953527566416) (lf 112160656195716)) (node (lf 64325524299797) (lf 819754092523339828) (lf 64325524299797) (lf 64325524299797)) (node (lf 118211661586583) (lf 120959097602084) (lf 118211661586583) (lf 118211661586583)) (node (lf 3408145) (lf 6789149498030877360148) (lf 3408145) (lf 3408145))) (node (node (lf 14429642887) (lf 1008892084880769052) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 918844280247222336) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890977949) (lf 122607895085112) (lf 123709890977949) (lf 123709890977949)) (node (lf 3506497) (lf 909820588183601188) (lf 3506497) (lf 3506497))) (node (node (lf 1269911) (lf 100059853537320) (lf 1269911) (lf 1269911)) (node (lf 11953832472922519257092) (lf 9150593979034708475980) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175194287) (lf 115455096930384) (lf 16175194287) (lf 16175194287)) (node (lf 3441009) (lf 828753596270444582) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13355901063) (lf 8855337954478412857360) (lf 909828285167910968) (lf 13355901063)) (node (lf 11745452199) (lf 918844280247222316) (lf 11745452199) (lf 11745452199)) (node (lf 44535523156041) (lf 1004403881905946644) (lf 44535523156041) (lf 44535523156041)) (node (lf 909407) (lf 828737103596027912) (lf 909407) (lf 909407))) (node (node (lf 1224996691971784712) (lf 524312) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93696104730989123407757334) (lf 9298059832039456702516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287234073) (lf 122606687125542) (lf 53332287234073) (lf 53332287234073)) (node (lf 3522845) (lf 801722105317441556) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 918820090991345692) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 14362001472) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 1004418178241675324) (lf 778319) (lf 778319)) (node (lf 3244363) (lf 972878680487821348) (lf 3244363) (lf 3244363))) (node (node (lf 6509830169) (lf 13422362664) (lf 6509830169) (lf 6509830169)) (node (lf 117661167575174) (lf 131956025983066) (lf 117661167575174) (lf 117661167575174)) (node (lf 8255332403) (lf 115456506323026) (lf 8255332403) (lf 8255332403)) (node (lf 3187075) (lf 990883183661285414) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79174032212100) (lf 85764859985944) (lf 891816087560699964) (lf 79174032212100)) (node (lf 92484965266054652776169490) (lf 1008919572671741996) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62128917192777) (lf 122605479493652) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445859000902036996286) (lf 909801896486141960) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5570453523) (lf 963882476215304216) (lf 5570453523) (lf 5570453523)) (node (lf 31339772813353) (lf 8855446060660679245876) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398278219) (lf 105014769516586) (lf 51133398278219) (lf 51133398278219)) (node (lf 3424553) (lf 8117414150532183326740) (lf 3424553) (lf 3424553))) (node (node (lf 51129237069845) (lf 117658213859356) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570745373) (lf 9150503904843137646664) (lf 68723570745373) (lf 68723570745373)) (node (lf 1153045214564909216) (lf 122609640030276) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3424599) (lf 120952453627940) (lf 3424599) (lf 3424599))) (node (node (lf 10773132750418740527108) (lf 14630469672) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119310502125705) (lf 105015709261880) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577650871) (lf 6272559592575707807752) (lf 16577650871) (lf 16577650871)) (node (lf 702640708586242064) (lf 7969840210036866383914) (lf 702640708586242064) (lf 702640708586242064))))) (node (node (node (node (lf 1204357) (lf 9664036880) (lf 846774594265645106) (lf 1204357)) (node (lf 1333096278779019300) (lf 900818886352863276) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 44535388921925) (lf 105012487815176) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980598971) (lf 74774575611912) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624500363) (lf 112155286667288) (lf 118755041148996) (lf 13624500363)) (node (lf 64325524299827) (lf 102266258800686) (lf 64325524299827) (lf 64325524299827)) (node (lf 119861130453138) (lf 122608834625572) (lf 119861130453138) (lf 119861130453138)) (node (lf 3219847) (lf 990866692060708872) (lf 3219847) (lf 3219847))) (node (node (lf 85771907383428) (lf 85766202261532) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416630964) (lf 8043681238323460374586) (lf 12416630964) (lf 12416630964)) (node (lf 53332555816989) (lf 105015306485810) (lf 53332555816989) (lf 53332555816989)) (node (lf 3359035) (lf 891803990382395428) (lf 3359035) (lf 3359035))) (node (node (lf 270351) (lf 900815587817930792) (lf 270351) (lf 270351)) (node (lf 35738222010401) (lf 113263388508236) (lf 35738222010401) (lf 35738222010401)) (node (lf 13429788193594314408012) (lf 122608834936902) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3514795) (lf 765703200681836582) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 900799095143661584) (lf 8117414170323392626744) (lf 1006706695)) (node (lf 12483649674) (lf 918836583665713196) (lf 12483649674) (lf 12483649674)) (node (lf 44535523139599) (lf 105012488208392) (lf 44535523139599) (lf 44535523139599)) (node (lf 140754468946108) (lf 8117333079141820743688) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 9731956875) (lf 1080962874132037656) (lf 9731956875) (lf 9731956875)) (node (lf 101716973740181) (lf 900818886352961588) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 7248535588) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3277077) (lf 747678909252026388) (lf 3277077) (lf 3277077))) (node (node (lf 48929945346069) (lf 810733699129049116) (lf 48929945346069) (lf 48929945346069)) (node (lf 138001394393243) (lf 1008916274136809536) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890863261) (lf 972882535221231672) (lf 123709890863261) (lf 123709890863261)) (node (lf 3195205) (lf 828760191729549348) (lf 3195205) (lf 3195205))) (node (node (lf 1237135) (lf 1116992771199516712) (lf 1237135) (lf 1237135)) (node (lf 47834058006599) (lf 123159127523406) (lf 47834058006599) (lf 47834058006599)) (node (lf 70926084186193) (lf 120952655151184) (lf 70926084186193) (lf 70926084186193)) (node (lf 3539313) (lf 828753598686363686) (lf 3539313) (lf 3539313)))) (node (node (node (lf 40133852209159) (lf 8265060158517142978576) (lf 990893079265935416) (lf 40133852209159)) (node (lf 16040452263) (lf 1008916274136809516) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412361) (lf 81370236354580) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105583) (lf 828737105475076104) (lf 2105583) (lf 2105583))) (node (node (lf 10035389081661512728584) (lf 136347495432216) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 101717107859607) (lf 8265060178308352278580) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438467608) (lf 122606687223846) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3490079) (lf 7453313349478921994260) (lf 3490079) (lf 3490079))) (node (node (lf 3959644171) (lf 7527172387765978988572) (lf 3959644171) (lf 3959644171)) (node (lf 33539064438813) (lf 16643981376) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827023) (lf 105015977803836) (lf 1827023) (lf 1827023)) (node (lf 3359055) (lf 103358656905252) (lf 3359055) (lf 3359055))) (node (node (lf 10805813393) (lf 1117002666804314152) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964805) (lf 136354475212896) (lf 48933166964805) (lf 48933166964805)) (node (lf 13724936103172250681396) (lf 122610042896472) (lf 13724936103172250681396) (lf 13724936103172250681396)) (node (lf 3539325) (lf 91267250618406) (lf 3539325) (lf 3539325)))) (node (node (node (lf 109960827576454) (lf 2953117720) (lf 103361341423676) (lf 109960827576454)) (node (lf 102816619602099) (lf 15033172012) (lf 102816619602099) (lf 102816619602099)) (node (lf 101553901350691461298487368) (lf 105014500835364) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8658067521) (lf 74774575874056) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161191059) (lf 1135019264605519896) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023607) (lf 918834384642506806) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 1004418177033715754) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244331) (lf 972858889278619668) (lf 3244331) (lf 3244331))) (node (node (lf 10478164998020239958042) (lf 136349911810076) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 139100906021045) (lf 8265069196502723313736) (lf 139100906021045) (lf 139100906021045)) (node (lf 13060808272824844697634) (lf 122610311200836) (lf 13060808272824844697634) (lf 13060808272824844697634)) (node (lf 3277145) (lf 972886377069330468) (lf 3277145) (lf 3277145))) (node (node (lf 56628540153895) (lf 16912449576) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 118760074371160) (lf 1663051) (lf 1663051)) (node (lf 13872528070710259286072) (lf 7453151213295266594824) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 9663873040) (lf 972870983906525226) (lf 9663873040) (lf 9663873040))))) (node (node (node (node (lf 80273610948740) (lf 1134986279256424464) (lf 891810590539431986) (lf 80273610948740)) (node (lf 32438747504683) (lf 963869282075574316) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551710789) (lf 1004411577682149384) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727732084845) (lf 7748380183268449107976) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537279621) (lf 123151745122328) (lf 990900776921169990) (lf 10537279621)) (node (lf 33538930286629) (lf 109962840309806) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 6375997476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326211) (lf 801722100888141844) (lf 3326211) (lf 3326211))) (node (node (lf 98966516703364) (lf 810733698323677212) (lf 98966516703364) (lf 98966516703364)) (node (lf 16644513972) (lf 113262180548666) (lf 16644513972) (lf 16644513972)) (node (lf 68725987057741) (lf 972882534818578482) (lf 68725987057741) (lf 68725987057741)) (node (lf 3522875) (lf 972868784883023908) (lf 3522875) (lf 3522875))) (node (node (lf 188431) (lf 98960341893160) (lf 188431) (lf 188431)) (node (lf 11806492703664705601568) (lf 119860458373196) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13429788193594314162220) (lf 122609103142986) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3260771) (lf 765703203366191142) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4765048839) (lf 1008885487811166224) (lf 101160439021624) (lf 4765048839)) (node (lf 59927477723173) (lf 112155286831148) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929465414) (lf 81370236092436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140754468700348) (lf 6936777487219280986120) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 11745222795) (lf 918834384642424856) (lf 11745222795) (lf 11745222795)) (node (lf 101167217918100) (lf 1008905279020466228) (lf 101167217918100) (lf 101167217918100)) (node (lf 1777753) (lf 14966226980) (lf 1777753) (lf 1777753)) (node (lf 3408153) (lf 765693305077186580) (lf 3408153) (lf 3408153))) (node (node (lf 48929945329673) (lf 8264952078723155656732) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001260044443) (lf 927853678659469376) (lf 138001260044443) (lf 138001260044443)) (node (lf 1008927827197264028) (lf 122607895478328) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3342661) (lf 972875381952888868) (lf 3342661) (lf 3342661))) (node (node (lf 8191210140627507527822) (lf 112155286831144) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821732469624815622) (lf 8265123242996786741326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1657395039200723024) (lf 7785406544) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3342709) (lf 909818389160558630) (lf 3342709) (lf 3342709)))) (node (node (node (lf 40134926016521) (lf 8265069165716397735952) (lf 972878682367131704) (lf 40134926016521)) (node (lf 1966254) (lf 927853678659469356) (lf 1966254) (lf 1966254)) (node (lf 53331750412305) (lf 105013293219860) (lf 53331750412305) (lf 53331750412305)) (node (lf 2056431) (lf 7453331357280361742344) (lf 2056431) (lf 2056431))) (node (node (lf 1187977) (lf 13422362648) (lf 1187977) (lf 1187977)) (node (lf 135801968418983) (lf 8855364995867386429492) (lf 135801968418983) (lf 135801968418983)) (node (lf 136904298930377) (lf 1004423674323501094) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227941) (lf 828743702544842772) (lf 3227941) (lf 3227941))) (node (node (lf 12550643867) (lf 8855337961075482624028) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977629) (lf 1117015860944044096) (lf 35738221977629) (lf 35738221977629)) (node (lf 106390194929471084095471648) (lf 122608834625604) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3244369) (lf 972880879511109668) (lf 3244369) (lf 3244369))) (node (node (lf 303139) (lf 1008918473160097832) (lf 303139) (lf 303139)) (node (lf 48933166964745) (lf 138555109113976) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023543) (lf 120953527591004) (lf 2023543) (lf 2023543)) (node (lf 3441023) (lf 6936804527508742930474) (lf 3441023) (lf 3441023)))) (node (node (node (lf 5033287691) (lf 109955994943512) (lf 108857020432452) (lf 5033287691)) (node (lf 837769598330101906) (lf 981902372551442476) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 101553901350691461164236816) (lf 122606955348004) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8657969249) (lf 891787500258377736) (lf 8657969249) (lf 8657969249))) (node (node (lf 14161240211) (lf 14362001432) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542185) (lf 7527172402059630149686) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733439131) (lf 105014769844266) (lf 121510733439131) (lf 121510733439131)) (node (lf 3359023) (lf 891794097865015316) (lf 3359023) (lf 3359023))) (node (node (lf 12684861595) (lf 98959536521256) (lf 12684861595) (lf 12684861595)) (node (lf 138551150198964) (lf 119860189937736) (lf 138551150198964) (lf 138551150198964)) (node (lf 1974473) (lf 12818743364) (lf 1974473) (lf 1974473)) (node (lf 3539291) (lf 111057922768932) (lf 3539291) (lf 3539291))) (node (node (lf 88859811084653856798556166) (lf 1117015860944044072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 1004384089891045384) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905775325369) (lf 747672307484622856) (lf 136905775325369) (lf 136905775325369)) (node (lf 85771570872336) (lf 891806191956049962) (lf 85771570872336) (lf 85771570872336)))))) (node (node (node (node (node (lf 155653) (lf 1008885487810969616) (lf 972870985248866346) (lf 155653)) (node (lf 11678310534) (lf 900815587817930796) (lf 11678310534) (lf 11678310534)) (node (lf 120410416439435) (lf 860280996443275272) (lf 120410416439435) (lf 120410416439435)) (node (lf 1153058410315055288) (lf 891787497707962376) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1269899) (lf 123151745089560) (lf 115454224498756) (lf 1269899)) (node (lf 1482805) (lf 1080987063388209196) (lf 1482805) (lf 1482805)) (node (lf 12470512453668770955282) (lf 105015977410596) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17249050849) (lf 972852292208951304) (lf 17249050849) (lf 17249050849))) (node (node (lf 10182836931263069331474) (lf 16912449560) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524279119897) (lf 123157516910646) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003407790235) (lf 860290894866645042) (lf 138003407790235) (lf 138003407790235)) (node (lf 3309875) (lf 972858890620960788) (lf 3309875) (lf 3309875))) (node (node (lf 12684861589) (lf 113254932512808) (lf 12684861589) (lf 12684861589)) (node (lf 532543) (lf 8265105225299742343240) (lf 532543) (lf 532543)) (node (lf 7315742763) (lf 945864779774967878) (lf 7315742763) (lf 7315742763)) (node (lf 3342685) (lf 7785283620) (lf 3342685) (lf 3342685)))) (node (node (node (lf 2483200005) (lf 7600869285471334072336) (lf 972875383832248370) (lf 2483200005)) (node (lf 90068884532267570048622626) (lf 837769590141796396) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 59929625468997) (lf 1004418174752014344) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792364093) (lf 6789167505832317108232) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 112159850840196) (lf 819754091852234776) (lf 990910671452045392) (lf 112159850840196)) (node (lf 64325255864341) (lf 136351119769646) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415303) (lf 118760074313764) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326217) (lf 972858889278357524) (lf 3326217) (lf 3326217))) (node (node (lf 12282159251) (lf 927827290380140572) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 138550948364346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105181121531399715726917660) (lf 122607492825138) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 3408193) (lf 846770192460890148) (lf 3408193) (lf 3408193))) (node (node (lf 1319055) (lf 1080962874132037672) (lf 1319055) (lf 1319055)) (node (lf 680003) (lf 8265105227498765598796) (lf 680003) (lf 680003)) (node (lf 7584210991) (lf 111057922941002) (lf 7584210991) (lf 7584210991)) (node (lf 3285391) (lf 6936804525309719674918) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 7896107262643771342864) (lf 101162854940728) (lf 11208351879)) (node (lf 25841409253391) (lf 131948912050220) (lf 25841409253391) (lf 25841409253391)) (node (lf 999912930287337614) (lf 1004396185324437524) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1007735) (lf 6936804508817045258248) (lf 1007735) (lf 1007735))) (node (node (lf 1187857) (lf 12482723864) (lf 1187857) (lf 1187857)) (node (lf 65424767508531) (lf 109963242962996) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106505241) (lf 1004406082137194534) (lf 48934106505241) (lf 48934106505241)) (node (lf 3440925) (lf 6936777493816350752788) (lf 3440925) (lf 3440925))) (node (node (lf 84628054252196339615170568) (lf 102265050841116) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227823600260169882) (lf 1135019264605519936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 105015977574460) (lf 794719) (lf 794719)) (node (lf 3424585) (lf 909828284765110308) (lf 3424585) (lf 3424585))) (node (node (lf 6509830173) (lf 138546787123240) (lf 6509830173) (lf 6509830173)) (node (lf 117661570236615) (lf 136353804124246) (lf 117661570236615) (lf 117661570236615)) (node (lf 8255348851) (lf 1004423677276291154) (lf 8255348851) (lf 8255348851)) (node (lf 3473785) (lf 91267250290726) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760605869319544422404) (lf 8265123208911926280208) (lf 972880879511175228) (lf 79791760605869319544422404)) (node (lf 32439284441139) (lf 1117004865827602476) (lf 32439284441139) (lf 32439284441139)) (node (lf 62128917192781) (lf 1004421474092253204) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023615) (lf 846751503984590856) (lf 2023615) (lf 2023615))) (node (node (lf 3422724115) (lf 1135017065582231576) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 136351522422836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570696) (lf 122606687518758) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3211559) (lf 846758099175309332) (lf 3211559) (lf 3211559))) (node (node (lf 14698373275) (lf 9298077833243826683932) (lf 14698373275) (lf 14698373275)) (node (lf 33538661785629) (lf 7896125307828606435400) (lf 33538661785629) (lf 33538661785629)) (node (lf 1013431976714764448) (lf 14965932100) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293523) (lf 111055641018404) (lf 3293523) (lf 3293523))) (node (node (lf 10773132750418941878306) (lf 1008919572671741992) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 12101460469257547055112) (lf 105012488036360) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986667575) (lf 7785513055) (lf 7986667575) (lf 7986667575)) (node (lf 14362001443) (lf 828755797172748330) (lf 14362001443) (lf 14362001443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 900799095143497744) (lf 828760195219259442) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 819754091852234796) (lf 22542605918217) (lf 22542605918217)) (node (lf 119860459298954) (lf 1004403881100640264) (lf 119860459298954) (lf 119860459298954)) (node (lf 8389615675) (lf 972852292208590856) (lf 8389615675) (lf 8389615675))) (node (node (lf 13624270987) (lf 100059182366744) (lf 7785283652) (lf 13624270987)) (node (lf 64325255864371) (lf 6715425586424339398702) (lf 64325255864371) (lf 64325255864371)) (node (lf 119861130453138) (lf 14965833764) (lf 119861130453138) (lf 119861130453138)) (node (lf 1157563659344281824) (lf 8117513223126915891208) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 99516339626131) (lf 1117015860944044056) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279021593) (lf 12482773050) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810525) (lf 122607492431922) (lf 1810525) (lf 1810525)) (node (lf 3408183) (lf 828753594659684388) (lf 3408183) (lf 3408183))) (node (node (lf 8117414157133615939732) (lf 131948911886376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564859) (lf 8855419050058031251528) (lf 1564859) (lf 1564859)) (node (lf 68727060930605) (lf 990900776048754758) (lf 68727060930605) (lf 68727060930605)) (node (lf 3440993) (lf 6567806593440074252326) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000343173) (lf 837748699823554576) (lf 7453331383668640809016) (lf 10000343173)) (node (lf 102266259726474) (lf 1008906378532012076) (lf 102266259726474) (lf 102266259726474)) (node (lf 14765629642) (lf 1004423672310235144) (lf 14765629642) (lf 14765629642)) (node (lf 139105067049149) (lf 7453250292487068925960) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1171471) (lf 12080021528) (lf 120954064437328) (lf 1171471)) (node (lf 64324987297813) (lf 100067638165556) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164759) (lf 120952655151140) (lf 135804116164759) (lf 135804116164759)) (node (lf 3457297) (lf 6936723450620822208532) (lf 3457297) (lf 3457297))) (node (node (lf 14429905047) (lf 1116978477548273692) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 927851479636181056) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766861) (lf 1004411580903374904) (lf 139103053766861) (lf 139103053766861)) (node (lf 3522881) (lf 93463857414180) (lf 3522881) (lf 3522881))) (node (node (lf 1269903) (lf 900819985864507432) (lf 1269903) (lf 1269903)) (node (lf 1459205866317692932) (lf 9298167931624653324364) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16040714415) (lf 122609640030288) (lf 16040714415) (lf 16040714415)) (node (lf 3457393) (lf 7969822193439333613606) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13356032135) (lf 9298059812248247402512) (lf 909828287046959160) (lf 13356032135)) (node (lf 11745452175) (lf 927851479636181036) (lf 11745452175) (lf 11745452175)) (node (lf 53331750412365) (lf 860290892853379092) (lf 53331750412365) (lf 53331750412365)) (node (lf 115457138689183988937637950) (lf 7748461248061741924360) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10035389081661512728584) (lf 117653516058648) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 101717107957927) (lf 7600977391653600460852) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769369) (lf 891817740720455718) (lf 66526963769369) (lf 66526963769369)) (node (lf 3359007) (lf 6936804515414115024916) (lf 3359007) (lf 3359007))) (node (node (lf 1946378251) (lf 10469507100) (lf 1946378251) (lf 1946378251)) (node (lf 35738222026781) (lf 14630469696) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 972880879981101116) (lf 1843423) (lf 1843423)) (node (lf 3260747) (lf 990893079265738788) (lf 3260747) (lf 3260747))) (node (node (lf 4362346513) (lf 963880277192015912) (lf 4362346513) (lf 4362346513)) (node (lf 117661570228358) (lf 136354072559706) (lf 117661570228358) (lf 117661570228358)) (node (lf 7718199347) (lf 122609640308818) (lf 7718199347) (lf 7718199347)) (node (lf 3219847) (lf 91266713518118) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900799099506311300) (lf 85766202163224) (lf 909830486070214716) (lf 900799099506311300)) (node (lf 92487031319406406334308386) (lf 1135020364117164076) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750363153) (lf 105013293514772) (lf 53331750363153) (lf 53331750363153)) (node (lf 8658067577) (lf 74772159954952) (lf 8658067577) (lf 8658067577))) (node (node (lf 10134659219) (lf 1008918473160097816) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 9298167918430513791028) (lf 31339772813337) (lf 31339772813337)) (node (lf 67626206978123) (lf 93464864260138) (lf 67626206978123) (lf 67626206978123)) (node (lf 3457321) (lf 846758101054357524) (lf 3457321) (lf 3457321))) (node (node (lf 51131384569877) (lf 119857237147676) (lf 51131384569877) (lf 51131384569877)) (node (lf 95509714830349899919687724) (lf 113263120072776) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 876647) (lf 118753631862852) (lf 876647) (lf 876647)) (node (lf 3490135) (lf 7248314404) (lf 3490135) (lf 3490135))) (node (node (lf 1368103) (lf 15033172008) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 14965833791) (lf 13490512009) (lf 13490512009)) (node (lf 2039929) (lf 6789068426640514777096) (lf 2039929) (lf 2039929)) (node (lf 79167790186512) (lf 846770195682263082) (lf 79167790186512) (lf 79167790186512))))) (node (node (node (node (lf 1138823) (lf 981863889644126224) (lf 97861904138290) (lf 1138823)) (node (lf 1333096278779019272) (lf 918833285130780716) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 51132727140427) (lf 74773166587912) (lf 51132727140427) (lf 51132727140427)) (node (lf 16846119099) (lf 6272640657369000624136) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537279627) (lf 113254932512792) (lf 7785513028) (lf 10537279627)) (node (lf 29140480991253) (lf 900815587818078254) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 111057050353700) (lf 1761367) (lf 1761367)) (node (lf 3285391) (lf 990866692597579784) (lf 3285391) (lf 3285391))) (node (node (lf 98966516703378) (lf 900805692213231644) (lf 98966516703378) (lf 98966516703378)) (node (lf 136351858475188) (lf 8265042167208377647162) (lf 136351858475188) (lf 136351858475188)) (node (lf 68725718605901) (lf 97862910869554) (lf 68725718605901) (lf 68725718605901)) (node (lf 3391803) (lf 909818389160312868) (lf 3391803) (lf 3391803))) (node (node (lf 778273) (lf 11677319208) (lf 778273) (lf 778273)) (node (lf 11806208975238779568160) (lf 8265069198701746569292) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13429788193594314407980) (lf 108859436556358) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3539297) (lf 7305676356389798494246) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617319431) (lf 918813493921579024) (lf 846777892263657528) (lf 2617319431)) (node (lf 33538124898341) (lf 12482723884) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028331806791) (lf 74774576095240) (lf 61028331806791) (lf 61028331806791)) (node (lf 1153060609606779068) (lf 765686710691774472) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 9731956871) (lf 1135006070465789976) (lf 9731956871) (lf 9731956871)) (node (lf 103915996995733) (lf 918833285130879028) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002144061571222) (lf 14966161444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293461) (lf 747678909788897300) (lf 3293461) (lf 3293461))) (node (node (lf 31337759301641) (lf 7527082315773431414812) (lf 31337759301641) (lf 31337759301641)) (node (lf 102816351084699) (lf 1080973869248479296) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218653) (lf 1004421476508172344) (lf 139103322218653) (lf 139103322218653)) (node (lf 3227973) (lf 846774590507466788) (lf 3227973) (lf 3227973))) (node (node (lf 1564823) (lf 900822184887795752) (lf 1564823) (lf 1564823)) (node (lf 56630687948871) (lf 131955220676686) (lf 56630687948871) (lf 56630687948871)) (node (lf 1657395039200723052) (lf 122610311200848) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3178869) (lf 846767994779959334) (lf 3178869) (lf 3178869)))) (node (node (node (lf 22541666164741) (lf 8855355968876922372112) (lf 101162318168120) (lf 22541666164741)) (node (lf 8781505959233624260750) (lf 1080973869248479276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434569) (lf 122605479165972) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105567) (lf 828737106011947016) (lf 2105567) (lf 2105567))) (node (node (lf 1225023081257508872) (lf 138546787123224) (lf 1225023081257508872) (lf 1225023081257508872)) (node (lf 135802102669479) (lf 9298077846437966217268) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509769) (lf 945860936248999974) (lf 123709622509769) (lf 123709622509769)) (node (lf 3522847) (lf 828743700665794580) (lf 3522847) (lf 3522847))) (node (node (lf 6107389979) (lf 7600959364060951412764) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 16912449600) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 103361878417468) (lf 1843297) (lf 1843297)) (node (lf 3490127) (lf 891816085010481188) (lf 3490127) (lf 3490127))) (node (node (lf 15100813469) (lf 1135017065582231592) (lf 15100813469) (lf 15100813469)) (node (lf 40136939708425) (lf 138553498501216) (lf 40136939708425) (lf 40136939708425)) (node (lf 1675405039932162100) (lf 118760074543192) (lf 1675405039932162100) (lf 1675405039932162100)) (node (lf 3359103) (lf 6936777505910978658346) (lf 3359103) (lf 3359103)))) (node (node (node (lf 109960827576452) (lf 98959536488472) (lf 103361878294588) (lf 109960827576452)) (node (lf 100617462112403) (lf 16107044908) (lf 100617462112403) (lf 100617462112403)) (node (lf 101553310987325458780586000) (lf 122606686879780) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8658034801) (lf 891787498379329544) (lf 8658034801) (lf 8658034801))) (node (node (lf 12013723795) (lf 13825064984) (lf 12013723795) (lf 12013723795)) (node (lf 31339772715033) (lf 12214337590) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357895706) (lf 972882534281707562) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326251) (lf 81371108769812) (lf 3326251) (lf 3326251))) (node (node (lf 10478164998020038606868) (lf 138548935098396) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 139100906021021) (lf 8855365006862502707272) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449927719) (lf 12818677828) (lf 7449927719) (lf 7449927719)) (node (lf 3391835) (lf 108858899480612) (lf 3391835) (lf 3391835))) (node (node (lf 56627600613383) (lf 1008923970718318632) (lf 56627600613383) (lf 56627600613383)) (node (lf 50033081294923) (lf 122610311200831) (lf 50033081294923) (lf 50033081294923)) (node (lf 13872528070710125068344) (lf 666607517010395144) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 6862891436130552741904) (lf 93465736675370) (lf 6862891436130552741904) (lf 6862891436130552741904))))) (node (node (node (node (lf 1089541) (lf 6715425569931664982032) (lf 909824989048946738) (lf 1089541)) (node (lf 25841543503883) (lf 981883680853491756) (lf 25841543503883) (lf 25841543503883)) (node (lf 59929625469003) (lf 909801897895477256) (lf 59929625469003) (lf 59929625469003)) (node (lf 70926889558125) (lf 7969741112153366380552) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13758505093) (lf 131948911886360) (lf 972888576092667978) (lf 13758505093)) (node (lf 33538930286613) (lf 112161863598126) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215052822) (lf 14965932068) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3350935) (lf 828743699055018004) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 819740897712635932) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 117660227125306) (lf 1531963) (lf 1531963)) (node (lf 53332555702301) (lf 1004421476105519154) (lf 53332555702301) (lf 53332555702301)) (node (lf 3178813) (lf 990883183660941348) (lf 3178813) (lf 3178813))) (node (node (lf 778255) (lf 900818886352863272) (lf 778255) (lf 778255)) (node (lf 11806492703664705568800) (lf 123158993305676) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1957999) (lf 1004418179181199434) (lf 1957999) (lf 1957999)) (node (lf 3309923) (lf 765703203903062054) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9597689991) (lf 1134986279256588304) (lf 945857082321043512) (lf 9597689991)) (node (lf 1351112876580225060) (lf 113254932676652) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 100949364644900102929465358) (lf 122605478903828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1056891) (lf 801715505831755784) (lf 1056891) (lf 1056891))) (node (node (lf 13892706443) (lf 12214255640) (lf 13892706443) (lf 13892706443)) (node (lf 103366241173652) (lf 1080962874132135988) (lf 103366241173652) (lf 103366241173652)) (node (lf 53332287348809) (lf 860280998456541222) (lf 53332287348809) (lf 53332287348809)) (node (lf 3424537) (lf 765693305882492948) (lf 3424537) (lf 3424537))) (node (node (lf 48932092846101) (lf 9297969746852769595420) (lf 48932092846101) (lf 48932092846101)) (node (lf 7010609527555859234970) (lf 13690830912) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135030266232520860) (lf 105015977476156) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3162439) (lf 97864319909924) (lf 3162439) (lf 3162439))) (node (node (lf 1318945) (lf 524328) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 8855446074954330406990) (lf 118211393167559) (lf 118211393167559)) (node (lf 1657395039200706640) (lf 14966227024) (lf 1657395039200706640) (lf 1657395039200706640)) (node (lf 3252619) (lf 91264834371622) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134926082057) (lf 119856431841296) (lf 990893080339775544) (lf 40134926082057)) (node (lf 16107552912) (lf 13690830892) (lf 16107552912) (lf 16107552912)) (node (lf 62127843434513) (lf 81370236452884) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056415) (lf 846751502105542664) (lf 2056415) (lf 2056415))) (node (node (lf 1319057) (lf 963880277192015896) (lf 1319057) (lf 1319057)) (node (lf 7010591510958326464662) (lf 117659824472116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454570696) (lf 105014501408806) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3260709) (lf 828743703081713684) (lf 3260709) (lf 3260709))) (node (node (lf 14698127515) (lf 9298059818845317169180) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311925) (lf 1135030259721961536) (lf 68723839311925) (lf 68723839311925)) (node (lf 106390194929471083827036192) (lf 111057050353732) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3162451) (lf 990895278289027108) (lf 3162451) (lf 3162451))) (node (node (lf 319523) (lf 1080976068271767592) (lf 319523) (lf 319523)) (node (lf 48933703852101) (lf 8265123247394833252438) (lf 48933703852101) (lf 48933703852101)) (node (lf 8121147507) (lf 122610311331932) (lf 8121147507) (lf 8121147507)) (node (lf 3539327) (lf 828755794488393770) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2885902347) (lf 112155286634520) (lf 972886377069330500) (lf 2885902347)) (node (lf 102266796671155) (lf 1008923970718318636) (lf 102266796671155) (lf 102266796671155)) (node (lf 1728595) (lf 105015306240036) (lf 1728595) (lf 1728595)) (node (lf 8657969217) (lf 909801896888844296) (lf 8657969217) (lf 8657969217))) (node (node (lf 14161436819) (lf 14630469656) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542169) (lf 109963377180726) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003542139083) (lf 93465736896554) (lf 138003542139083) (lf 138003542139083)) (node (lf 3506479) (lf 909808496374530068) (lf 3506479) (lf 3506479))) (node (node (lf 14832345243) (lf 100059182366760) (lf 14832345243) (lf 14832345243)) (node (lf 138551150198940) (lf 123158724870216) (lf 138551150198940) (lf 138551150198940)) (node (lf 2040009) (lf 7785406532) (lf 2040009) (lf 2040009)) (node (lf 3195229) (lf 115454224498724) (lf 3195229) (lf 3195229))) (node (node (lf 88859811120682653817520134) (lf 1135030259721961512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233316286277107722) (lf 105012487553032) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 17249018073) (lf 765686706262540296) (lf 17249018073) (lf 17249018073)) (node (lf 9297861653864642740240) (lf 909820590465564714) (lf 9297861653864642740240) (lf 9297861653864642740240)))))) (node (node (node (node (node (lf 90119) (lf 810727101253910544) (lf 6936804531906789441586) (lf 90119)) (node (lf 12215181446) (lf 918829986595848236) (lf 12215181446) (lf 12215181446)) (node (lf 119860593524939) (lf 860285394489851912) (lf 119860593524939) (lf 119860593524939)) (node (lf 2056315) (lf 909801896485879816) (lf 2056315) (lf 2056315))) (node (node (lf 1400971) (lf 136347495235608) (lf 118753162035268) (lf 1400971)) (node (lf 33538930286643) (lf 1117015860944044076) (lf 33538930286643) (lf 33538930286643)) (node (lf 102158438020456222074355730) (lf 122608163455012) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17249018097) (lf 990866690986868744) (lf 17249018097) (lf 17249018097))) (node (node (lf 10182836929063844724740) (lf 1008923970718318616) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953443865) (lf 131953610063926) (lf 35737953443865) (lf 35737953443865)) (node (lf 9224371956933029675162) (lf 1004406082942500914) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326259) (lf 972858891157831700) (lf 3326259) (lf 3326259))) (node (node (lf 14832345237) (lf 360488) (lf 14832345237) (lf 14832345237)) (node (lf 516155) (lf 8855401035659521736776) (lf 516155) (lf 516155)) (node (lf 7181262891) (lf 1004418178912763974) (lf 7181262891) (lf 7181262891)) (node (lf 3318163) (lf 118754504278052) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 98965710602256) (lf 990889782341763122) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 100059853537324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12249124504285802504266) (lf 972852292678778888) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 114852675792889672658288700) (lf 6936741458422261956616) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 112160656195722) (lf 98960341893144) (lf 118754504278096) (lf 112160656195722)) (node (lf 33538661720085) (lf 138550143057966) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 118753631862820) (lf 119311441649815) (lf 119311441649815)) (node (lf 3457291) (lf 81371108507668) (lf 3457291) (lf 3457291))) (node (node (lf 14429642899) (lf 10469343260) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 8855419042361449857082) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890977997) (lf 1004406083345154104) (lf 123709890977997) (lf 123709890977997)) (node (lf 3440961) (lf 93463052107812) (lf 3440961) (lf 3440961))) (node (node (lf 1564833) (lf 1135006070465789992) (lf 1564833) (lf 1564833)) (node (lf 1459208065542299714) (lf 9150548943038434689100) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 7449731119) (lf 111058459811914) (lf 7449731119) (lf 7449731119)) (node (lf 3375473) (lf 828753595465138214) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13355835527) (lf 8043681215233716191248) (lf 891813886658396216) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 136347495432236) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998050958) (lf 860285395295158292) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1007727) (lf 828737102790721544) (lf 1007727) (lf 1007727))) (node (node (lf 44531361898505) (lf 109955995140120) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424633258023) (lf 8265042163909842763828) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426882073) (lf 105014501081126) (lf 66526426882073) (lf 66526426882073)) (node (lf 3473693) (lf 801722102096216084) (lf 3473693) (lf 3473693))) (node (node (lf 84628054252200188107210760) (lf 8264979100320919928860) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548349) (lf 13825065024) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 103360469008444) (lf 778331) (lf 778331)) (node (lf 3162443) (lf 101160438923300) (lf 3162443) (lf 3162443))) (node (node (lf 2214797329) (lf 918844280247222312) (lf 2214797329) (lf 2214797329)) (node (lf 963883583378350214) (lf 138552827412566) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7852679251) (lf 115455969452114) (lf 7852679251) (lf 7852679251)) (node (lf 3506553) (lf 891803992932794406) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79791760605869320014209030) (lf 8855446040869469945872) (lf 103361341325372) (lf 79791760605869320014209030)) (node (lf 32439284424723) (lf 1135019264605519916) (lf 32439284424723) (lf 32439284424723)) (node (lf 53331750395921) (lf 1004423673115541524) (lf 53331750395921) (lf 53331750395921)) (node (lf 1958111) (lf 846751504521461768) (lf 1958111) (lf 1958111))) (node (node (lf 5570207763) (lf 927853678659469336) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 138550545711156) (lf 1515577) (lf 1515577)) (node (lf 136354476007624) (lf 860285396771553322) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326247) (lf 7748479269057321205780) (lf 3326247) (lf 3326247))) (node (node (lf 8043618171440365453450) (lf 113260167282716) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810925) (lf 8265060189303468556360) (lf 68723570810925) (lf 68723570810925)) (node (lf 9445746397716005191840) (lf 115461539381316) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3342675) (lf 5369266212) (lf 3342675) (lf 3342675))) (node (node (lf 10773096719422698307588) (lf 1080977167783411752) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12101460473106039095304) (lf 122605479125012) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16712130775) (lf 14966227052) (lf 16712130775) (lf 16712130775)) (node (lf 14362001475) (lf 846770192997908522) (lf 14362001475) (lf 14362001475))))) (node (node (node (node (lf 1106053) (lf 918813493921415184) (lf 828760195756130354) (lf 1106053)) (node (lf 31338833174537) (lf 837768490630152236) (lf 31338833174537) (lf 31338833174537)) (node (lf 119860593516682) (lf 846751500964691976) (lf 119860593516682) (lf 119860593516682)) (node (lf 8255135803) (lf 990866690986508296) (lf 8255135803) (lf 8255135803))) (node (node (lf 11476885643) (lf 4295327768) (lf 990910671452045380) (lf 11476885643)) (node (lf 33538661834789) (lf 6862999539014284247086) (lf 33538661834789) (lf 33538661834789)) (node (lf 14363025554) (lf 108864469516324) (lf 14363025554) (lf 14363025554)) (node (lf 3162371) (lf 972852293551194120) (lf 3162371) (lf 3162371))) (node (node (lf 99516339626117) (lf 1117024657037197336) (lf 99516339626117) (lf 99516339626117)) (node (lf 94300641405253634983526424) (lf 1008908577555349562) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332555817037) (lf 1004411580500721714) (lf 53332555817037) (lf 53332555817037)) (node (lf 3424567) (lf 846767993437601828) (lf 3424567) (lf 3424567))) (node (node (lf 270363) (lf 136347495268392) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 8855446071655795523656) (lf 1564855) (lf 1564855)) (node (lf 62129722466349) (lf 1004423676470984774) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473761) (lf 6789167522324991524902) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1220741) (lf 102264245534736) (lf 846777890384609336) (lf 1220741)) (node (lf 12483674283) (lf 1135007169977434156) (lf 12483674283) (lf 12483674283)) (node (lf 1695823) (lf 105012488142856) (lf 1695823) (lf 1695823)) (node (lf 141304224522429) (lf 765686708812726280) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5301739535) (lf 963869282075574296) (lf 7785513040) (lf 5301739535)) (node (lf 93089501971846011145191444) (lf 7896026217641687826484) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116066455) (lf 122610311200804) (lf 135804116066455) (lf 135804116066455)) (node (lf 3490065) (lf 747678907372978196) (lf 3490065) (lf 3490065))) (node (node (lf 963870385950048390) (lf 1134992876326191132) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399583387) (lf 13422362688) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 945860937456959544) (lf 139103053766813) (lf 139103053766813)) (node (lf 3547567) (lf 972870983906312228) (lf 3547567) (lf 3547567))) (node (node (lf 1564827) (lf 918834384642424872) (lf 1564827) (lf 1564827)) (node (lf 1459208065340948484) (lf 117661569302606) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1974385) (lf 118760074313808) (lf 1974385) (lf 1974385)) (node (lf 3482023) (lf 8117396146029278461990) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 7600977371862391160848) (lf 945857082321141816) (lf 7305658333200028598407)) (node (lf 16040452267) (lf 13422362668) (lf 16040452267) (lf 16040452267)) (node (lf 62127843434573) (lf 1004406080929234964) (lf 62127843434573) (lf 62127843434573)) (node (lf 2105595) (lf 7969822176946659196936) (lf 2105595) (lf 2105595))) (node (node (lf 1225023080250851336) (lf 123151745286168) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 101717107957911) (lf 112162266251316) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426767385) (lf 909832139229970470) (lf 66526426767385) (lf 66526426767385)) (node (lf 3408159) (lf 828743699860488212) (lf 3408159) (lf 3408159))) (node (node (lf 3959660571) (lf 1008892084880932892) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 15033172032) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 1004421476776607804) (lf 1827035) (lf 1827035)) (node (lf 3342667) (lf 101162317971492) (lf 3342667) (lf 3342667))) (node (node (lf 6509830161) (lf 1008916274136809512) (lf 6509830161) (lf 6509830161)) (node (lf 1646665) (lf 138553095848026) (lf 1646665) (lf 1646665)) (node (lf 68727597867123) (lf 118760074477656) (lf 68727597867123) (lf 68727597867123)) (node (lf 3391869) (lf 91267250389030) (lf 3391869) (lf 3391869)))) (node (node (node (lf 900799099506311300) (lf 10469212184) (lf 972880879511273532) (lf 900799099506311300)) (node (lf 92487031301390908245950482) (lf 14362001452) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843385361) (lf 81371645861908) (lf 62127843385361) (lf 62127843385361)) (node (lf 8658067569) (lf 972852292208853000) (lf 8658067569) (lf 8658067569))) (node (node (lf 10403094675) (lf 1080976068271767576) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 102266795671606) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398212635) (lf 122606955561002) (lf 51133398212635) (lf 51133398212635)) (node (lf 3506473) (lf 846758101591228436) (lf 3506473) (lf 3506473))) (node (node (lf 10478020867438799962132) (lf 123155772080156) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 95509714816837451367415836) (lf 7896134315027861192776) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 942183) (lf 122610042732612) (lf 942183) (lf 942183)) (node (lf 3539287) (lf 7785185316) (lf 3539287) (lf 3539287))) (node (node (lf 30239724216359) (lf 16107044904) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270217) (lf 12818571332) (lf 14564270217) (lf 14564270217)) (node (lf 66528305946681) (lf 6936642379230459625480) (lf 66528305946681) (lf 66528305946681)) (node (lf 810727101253746704) (lf 891806189405896746) (lf 810727101253746704) (lf 810727101253746704))))) (node (node (node (node (lf 1204359) (lf 1008885487811002384) (lf 972875381953036338) (lf 1204359)) (node (lf 1333096278779002888) (lf 927840484519739436) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 59928820162635) (lf 122604673859592) (lf 59928820162635) (lf 59928820162635)) (node (lf 138555311210682) (lf 6936723444023752441864) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 13758505099) (lf 360472) (lf 972886377069412422) (lf 13758505099)) (node (lf 64324987412517) (lf 11677466670) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587207) (lf 122609103093796) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293443) (lf 74774576201736) (lf 3293443) (lf 3293443))) (node (node (lf 98966046916740) (lf 10469310492) (lf 98966046916740) (lf 98966046916740)) (node (lf 136351858475188) (lf 9298059835337991585850) (lf 136351858475188) (lf 136351858475188)) (node (lf 51133398229021) (lf 122607492530226) (lf 51133398229021) (lf 51133398229021)) (node (lf 3440955) (lf 91264834125860) (lf 3440955) (lf 3440955))) (node (node (lf 221207) (lf 819754091852234792) (lf 221207) (lf 221207)) (node (lf 11806492703664705601592) (lf 8855365009061525962828) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13429734148749316948012) (lf 122608835002438) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3162467) (lf 7453250308979743342630) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764803079) (lf 927820693310537744) (lf 846777892800528440) (lf 4764803079)) (node (lf 59926403964965) (lf 1008908577555300396) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523106831) (lf 122604674252808) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153060609606779068) (lf 765686711228645384) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 11745239183) (lf 100059853537304) (lf 11745239183) (lf 11745239183)) (node (lf 103916265447573) (lf 12080119860) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 12818743332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326229) (lf 6789167512429386874900) (lf 3326229) (lf 3326229))) (node (node (lf 31338296188949) (lf 98966515908636) (lf 31338296188949) (lf 31338296188949)) (node (lf 138001260109995) (lf 1117002666804314176) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053652125) (lf 105015709433912) (lf 139103053652125) (lf 139103053652125)) (node (lf 3260741) (lf 97861098684452) (lf 3260741) (lf 3260741))) (node (node (lf 1826967) (lf 12482723880) (lf 1826967) (lf 1826967)) (node (lf 98530627489893313900199942) (lf 136353267253326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1657386792662171728) (lf 12818677840) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3277173) (lf 7969840207837843128358) (lf 3277173) (lf 3277173)))) (node (node (node (lf 22541666230281) (lf 113259361976336) (lf 101162855039032) (lf 22541666230281)) (node (lf 16174669969) (lf 1117002666804314156) (lf 16174669969) (lf 16174669969)) (node (lf 44535523123217) (lf 1004411578487455764) (lf 44535523123217) (lf 44535523123217)) (node (lf 2105535) (lf 846751501300236296) (lf 2105535) (lf 2105535))) (node (node (lf 1187983) (lf 918844280247222296) (lf 1187983) (lf 1187983)) (node (lf 135802102669463) (lf 113261777895476) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930391) (lf 1004421475300212774) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178789) (lf 7969822183543728963604) (lf 3178789) (lf 3178789))) (node (node (lf 10537361555) (lf 109961632350236) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 1008926169741606976) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555800657) (lf 122608163913788) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178833) (lf 909830483788398628) (lf 3178833) (lf 3178833))) (node (node (lf 15100813457) (lf 927853678659469352) (lf 15100813457) (lf 15100813457)) (node (lf 48933703852103) (lf 136355548954736) (lf 48933703852103) (lf 48933703852103)) (node (lf 1675407238955417652) (lf 118755041206360) (lf 1675407238955417652) (lf 1675407238955417652)) (node (lf 3383707) (lf 801734197529428010) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 100059182333976) (lf 972880880853516348) (lf 1138699)) (node (lf 102816485367955) (lf 16643981356) (lf 102816485367955) (lf 102816485367955)) (node (lf 101553901283135817486237712) (lf 93462716563492) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8658034785) (lf 7748524298456525225992) (lf 8658034785) (lf 8658034785))) (node (node (lf 14161207443) (lf 1008919572671741976) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 1008906378532094006) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439179) (lf 1004421475568648234) (lf 121510733439179) (lf 121510733439179)) (node (lf 3391789) (lf 81371645640724) (lf 3391789) (lf 3391789))) (node (node (lf 10478164998020239958036) (lf 9298167905236374257692) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 139100905971869) (lf 9150512912042392404040) (lf 139100905971869) (lf 139100905971869)) (node (lf 6912794663) (lf 7248535620) (lf 6912794663) (lf 6912794663)) (node (lf 3440987) (lf 108859436351524) (lf 3440987) (lf 3440987))) (node (node (lf 30239724199943) (lf 1117010363385823272) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233317385855918146) (lf 12818677855) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712130777) (lf 666607518889443336) (lf 16712130777) (lf 16712130777)) (node (lf 702640711002193936) (lf 93466273546282) (lf 702640711002193936) (lf 702640711002193936))))) (node (node (node (node (lf 1409359877) (lf 810727102059282448) (lf 972875381953134642) (lf 1409359877)) (node (lf 32438613270539) (lf 1008905279020367916) (lf 32438613270539) (lf 32438613270539)) (node (lf 51132727140421) (lf 122604673957896) (lf 51132727140421) (lf 51132727140421)) (node (lf 68727329366109) (lf 8117315064743311228936) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13758603409) (lf 136347495268376) (lf 990902974870585418) (lf 13758603409)) (node (lf 64325524332597) (lf 113261375242286) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311441748167) (lf 115461539381284) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178761) (lf 846758097832935444) (lf 3178761) (lf 3178761))) (node (node (lf 3691192343) (lf 85766202294300) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 123157785346106) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057693) (lf 1004423675128807474) (lf 68725987057693) (lf 68725987057693)) (node (lf 3277117) (lf 91266713174052) (lf 3277117) (lf 3277117))) (node (node (lf 86441664369572614215221262) (lf 918833285130780712) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 131955086458956) (lf 565315) (lf 565315)) (node (lf 7584211051) (lf 972888576562495562) (lf 7584211051) (lf 7584211051)) (node (lf 3178861) (lf 801731998506172454) (lf 3178861) (lf 3178861)))) (node (node (node (lf 10134560903) (lf 7527172381168909221904) (lf 972878680487919672) (lf 10134560903)) (node (lf 1351139265865949226) (lf 524332) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 100949364644900102929432590) (lf 860278798225293332) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1056887) (lf 8117369107938839773192) (lf 1056887) (lf 1056887))) (node (node (lf 11745222791) (lf 963870381587218456) (lf 11745222791) (lf 11745222791)) (node (lf 103366442524820) (lf 1135006070465888308) (lf 103366442524820) (lf 103366442524820)) (node (lf 66526963769431) (lf 860285396503117862) (lf 66526963769431) (lf 66526963769431)) (node (lf 3490073) (lf 765693307761541140) (lf 3490073) (lf 3490073))) (node (node (lf 31338296188937) (lf 100066027552796) (lf 31338296188937) (lf 31338296188937)) (node (lf 9224227824150620029098) (lf 1008918473160097856) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135028616763637916) (lf 103360468910140) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3211591) (lf 846777889042399268) (lf 3211591) (lf 3211591))) (node (node (lf 2214830105) (lf 123151745286184) (lf 2214830105) (lf 2214830105)) (node (lf 113812943986823) (lf 119861129461846) (lf 113812943986823) (lf 113812943986823)) (node (lf 1974511) (lf 972892981051457618) (lf 1974511) (lf 1974511)) (node (lf 3375481) (lf 945847186716393510) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79790579942186610048679940) (lf 123154966773776) (lf 101162855268408) (lf 79790579942186610048679940)) (node (lf 16107552912) (lf 963882476215304236) (lf 16107552912) (lf 16107552912)) (node (lf 53331750395977) (lf 122605479264276) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056383) (lf 7748479262460251439112) (lf 2056383) (lf 2056383))) (node (node (lf 1204243) (lf 1008916274136809496) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 119858847760436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687688) (lf 91266713640998) (lf 123159866687688) (lf 123159866687688)) (node (lf 3309861) (lf 846758098370002964) (lf 3309861) (lf 3309861))) (node (node (lf 14698111123) (lf 7600977378459460927516) (lf 14698111123) (lf 14698111123)) (node (lf 35738221912093) (lf 1135039055815114816) (lf 35738221912093) (lf 35738221912093)) (node (lf 141302345474265) (lf 122609103093828) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195219) (lf 103361341259812) (lf 3195219) (lf 3195219))) (node (node (lf 352291) (lf 1117004865827602472) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 9150593984532266614870) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121147495) (lf 120954064461916) (lf 8121147495) (lf 8121147495)) (node (lf 109955994943523) (lf 7453313361573549899818) (lf 109955994943523) (lf 109955994943523)))) (node (node (node (lf 5033517067) (lf 327704) (lf 108858899480644) (lf 5033517067)) (node (lf 100067639189650) (lf 1117010363385823276) (lf 100067639189650) (lf 100067639189650)) (node (lf 12470512453668972421186) (lf 122607492284452) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8657838145) (lf 7748542312855034740744) (lf 8657838145) (lf 8657838145))) (node (node (lf 1220629) (lf 15033171992) (lf 1220629) (lf 1220629)) (node (lf 66524816023605) (lf 9150485880549023481910) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733373595) (lf 105014769909802) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522863) (lf 972858889278717972) (lf 3522863) (lf 3522863))) (node (node (lf 10805813397) (lf 102258474057768) (lf 10805813397) (lf 10805813397)) (node (lf 1135011022429913244) (lf 131954818023496) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16712081609) (lf 14966227012) (lf 16712081609) (lf 16712081609)) (node (lf 3244381) (lf 118753162035236) (lf 3244381) (lf 3244381))) (node (node (lf 88859811120685952352403462) (lf 1135039055815114792) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 74773166325768) (lf 120410416455883) (lf 120410416455883)) (node (lf 17249018041) (lf 828737101985251336) (lf 17249018041) (lf 17249018041)) (node (lf 79167790317584) (lf 972870983906623530) (lf 79167790317584) (lf 79167790317584)))))))
set_option maxRecDepth 524288 in
private def p27046 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x154c22244498aa6112216fc38f05bd0b8e1c782e285cb0e3c1724345871a0d1219fc38d067d0cf61c6833c8973154425c44b78aa212da25ac55109690b761c782dc85c30e3c17044b18aa212c2259c5510965159e2a68566a38f16a4863450b8a9e142a283c54f0a0d14262a785088acb15342b245638a9a158a2b4c54d0ad143ee2a890faa2170e3c88551c5831204528e1c1430f1a1af63e186bca383163472946cf8d9e067a8dfc027075946f68bb83ac8dd71f0c375476d8f261db2387c7c30e1d46ee2ea91b9875a1ce43dc51b781ca26ca8dac6b50f7146ce02683cca363184c14140bb817e02ec00d43ad873e0eb28d7c5450cfe15628c6d1af231a21ec17889aca31b0c1c8c651af918e2bc417a89b8a35b07143ca91ab82e21b2e39786caa33707448cd455d8a8a15728d4c78d0f831f0c3e051a7a34e46a443c82f310ed46a618582f91355469e18682f7061222da8d2c02d00d5468e12985bf04b546863808730a33f194432c863093670e7c013810722ee0eb2461c9b31185467607e848ea337151433f85592272431257cc02f00e90d061c683408deb1c8437a49b395f20c1c17889b295f3270c17a8af89187230c44382ef11a546660798490a32f15442a684e082c30a0c00d822b02c20d0a8cac041040d464e2a78551091509be0f0826ea32303cc247518f8c260d028c6c8b905de231a351c7870d45462e0168070a3130fa41e44343871a0d0a8c3c093046546160ee803503fd15ae345856a970b133c5c25183898e13042628b90a303389475b813b1fc545fe0ef807f04511ce63c38738a2fb039c01282ad21fa43e408346b58f0e1ad28bdc5c10b7e19aa8bcc30d0ba945de39d86b78e421ada223c54d0172111a8bac78f22e71ebc3d685baa2e319bc305858b0a2a18a42dc87cf0fa21ea21cdc671070a07441b0839aa2df19cc1cc516d8a8a19ec238855a87570e7c21083aaa2d7008488651698c4216628b3c7630dad45962fc85ff0cd5458e09d8106811b095404680c30815458603f82268e031f2c3804bada2c216342c78baca2c329842c58a88a2bf457c108820f1e21457e7d3820d1e81124e07e849285930e24164515d80460eac030915b8d421cca8acc4c111d144de1c29136a2af008c1d55155808e030c1e65153859a43228a8c4c11209453e8438425214910260448408a29b1544867801b02ae06ea8a5c7230df71f5c37d51498f161b0e3e886c28157133487840a7814e004405551478112102a8a2c20d1f05450e7368e89083639f20ccc19901a14506308852f0c6d44fe0a884f48c77154c061863aa27b0224206513b8a8a074489b855b22731cac3c8c7930f2144de0e8839ca26b00bc86e801aa267183c0aa8324a23b153c1c686150cd5446607e827ea21f0a64072810895e70c1c17a8af2a20f15dc01d83baa1c3018c76bc6d90d431f3435046999e9640fc0ed80290d32438476b81eaa1c33d2c82c905b207e00a434c910d2062443c6998d35046e441c870911d1fc63eb41068e4f00564464898c0db00d544360ed82a9047607aa34cd03f20b2443436f86990e7240fc7a5900b80520eba76bcf4b20b60a1415682a9052e3b5c818900b225f03c4897510fa07e3d2c01481db20b641640f381e9046e441c88750e1846e441c8708fe2a25f00bc0c28110a25b184c335512b8d0618c2894c7a30db5449e3488730a24b187c2eb511d846e4472891c5830b2d448601580db0149447e0ed82a9046a07aa1d7c39f075d44761198fe2a23702840bc817f0375446601f803d001e444c19781baa22f0eac2cc91158e6a1e8e3de87a2a227060406c80a0a21f08ec14b910f1fc5444615491098c42175a378d1090de1443e11990310652402a886c42120a11a5634a87b70bad442e2f5812d05c11d1e3a391098f961cc2883c237010e3f8a882c015002201ba881c1870225440601383aea1ff039c08450fd855a07aa87dc5eb025a12d287cc6dd0d671e9435950f78242178487ac1470be61afc3c987c6a1e70fbc03950f18712047c2f182cb0be61c2c3eb87be8237184428341158236004c08a4075810e0282039c075001e01ca877c54d0ad517f62fb85fd0cd543b616990eb8092081a874d0dd0221439e2c1841d0b314396049840aa1c7021c870c24b0461437e088801921ba037405050dd81de03b40dd463b8b5a111a31cc6390c9e18ea86dc04b00351b9e2a984468d3b1a7437350d98496097286ad0d50de1435e32685bb0faa1f5c3d3473d8f961d1a348c6910e793cae2c285831e551d8e3e586f08d271a4c3a4473f8d2a1d8a349c6930e7d43563e5879e8dcb1f3437250d381e20462381cea11e820adc7a946e38f961b8a379c7030f7a1bca868c78f0d5b1ebc35650cf824e04ac00d50cd8252049400d50cb8c22057428350c9809a081a863c54f07fe111a862c3850735430615980f104fd2eae2128e86974f23c45d584c1174d42fe0ac815d0819079e0ed81e6a00f42fc80390c11ec20a2480950bfa17e0a7c143829b1e79430e32b864f02b60d02860c28d05463cd2803d007217f42fc14982a91e6542fe7a8828f201d401e79f9007052e40da85ecb6708e220fa85dc46b08aa2e52425cb8f08ce212a42dc45f08c6112c42d50b988c211942278b72a16f011402481baa16b00bc08c43a9873e0ea2859c1d10731) (q (ReplayFast.packedGroup 6 0x126e09085e109351c660a783570e32486293fc0fb003549f6866801b04ea0b8289ac08722692f7e729813b1db52eb65ef8bad150949ee28c8bd4a4f311ac2298968a3cb11644ad5183838a054428991e50ab12f8e17c811f0bc60b2a5efcbad17c616445d44b85898e2f02483cb85121a237c2618906970b460c5c28bdea4e32a1c52984cf11352426938890291bb242446e527792522a0c289892e9253144428f89289213132c484462b8b1a18aa93ac12d09712e260e5814691bb49d45c484cd11b949d625f84c111c5242626484bd121145668ac8b9881f703ec07b81ba9223163c488527389962e02938c4c911b549be28d851d12e949b60e4835d0ce60bf41cc526b871a056c0dd526982b60d0a933c67b0b1a182c2888628a4cb16b406184488e2b1c543925201a296091a8f3c1d123cd183e307920090831134233845f1081498e201816504620d0a38cc71902e506660e086af0d920662868d0d101a1498601580a0a4bf00d40fe525d80b2051a92dc60b0c5109ee078827aa4b304b425b525782b60632201c40302c61422929c3ff24a51aee35d816ea4ab057c0dd52538c9e194c28481ad0dcd1c663648718a2db1634238916ca4a300bc050524f8dd60852926c6470c51492e0ea9216a493010c8c55207a40e0e2a923d0dd022d49160169243a23601aa8abd1570ab1490635e8727071547d630891f4a47f1b0c0b9523d805a045a91dc76b0f1948e611b8fe8a46f16342db52358a6215a2919c1d50a66485a918d0c5245f05cc916c6c90e5548ae05780d0a39748241d6514d8d0a472a13cc20104f2006a0acc09b2299055e0ab8159003548a608f8146a44f06ec16c8254887b1d4c21e52258b4e10f2911c5a7048d488639587910ab9487e0a7834d02e547e61b191f8a43b147c90dc67107f548660a7860d064d485e3458568a42b19cc86292138c5248463d28724a41f073490151e383a2478a906d1cd0b711f4e33e87d2a4171a1429891cea4131b8439d5207a392051a902d0cd05c5179630a850a82471794091849c814700bc0515203a18a47a406847d3a3e2474c2dc46cb8d961f4a900c15509e947fe0208204833306640b951fda3d243128fdc121028d47e633990c4a3ef054428c860b09e947d61ff8508a3e744a42cc51eb87fe18ea8b6c66f23d645b22dec3bd088916de2de86410b6d47c60e191eea3d71e2c3c787a50f5a47aa8f7c67d218947b62958568a3d718a432385b8a3d31abc39551cb8a6a472a8f3c67f218947968a48172a3c719fc86291e1a2720fea8efc0b9238d477633d85a323b747342dd51d9829e05ca8ebc089015147563088508a3a71cb43d951d18d1e1cc28e7c1d70ad11aee36186baa39b45bc2ae51cb83aa15a28e4c6bf0e55469e88d806ea2fb168c2dd516f8f221ec28b1c5a70491458639f8736a2bb182c27951578f4a1e2a89fc1d521dd44ee02b80d4a23700f401f81ba8d2f1a5c36851178b521122889c02b0142443e00a806a8ae71e742b950fd877a12da87bc0af01a543c628f8558a1bf03f414050b3801e005c08c48c3805e437a3eec02f22351f6e1cf91168fb30e7c8ae47d7898e43da3eac01f22c51f4617c90f08f9f0e1489d40ab85f202aa3e6c1c101951f2e8d388c28f870e148b747bd83b645f23dbc39f22ad1ebe2c391608f27151c89f4787804a43f22adc02b22250e76013910e84d70784135438b870a0e72123c38b048d08960ef82248453077c114422783be089a1fdc5450ab50eee1d083ba85970e2416541fd83ba07f20fdc1dd03f507e60ee81f883ff07740ff4249871609221d1c3a307f507a60ed81e883cb076c0f241eb83b607aa138c1e104e109b60f0826c8ef30e148594399870a0e621cbc385072d0e561c283948e5f009c1d443a7873e0e9a241c3a509050ede1d083b687730e841dc447f874a11fa243c3a5090d12061d2848089eb151c27a443d8a9610f2353c72f0d4d1cb6397872c8e371cbc38d46ff8e5e1bfa0cfc793033d1b263c986c88ea31e4c3a847558f261d52390c7930ef11abe3c986ae8d7f1e4c35f400d8e420032370c7210dc11a9639086a48e0f1c8438346978f0e1a5a3c1c7870f051d963c3876481031ebc04047ad8f5e1eb237cc7af0df11bb63d786ec8e131f0c384476b8f861daa3a2c7c30e891e963e887ce8eeb1f443ba47158fa21c5237bc7d10ded1e5e3eb87968d371f5c34d47698fae1da23a9c7d70ea51c4e3eb87128e171f5c385479d8f4a1eda3c0c7a50f011dce3d287728e3f1e9438f47118f4a1c423bfc7bd0efd1d6e3de875a8e971ef43a547718f9a1dc23acc7cd0eb11b4e3e586d28d1f1f2c347475d8f961d72326c7dd0c991e6e3ec864c8f331f6c32647978faa19322b9c79b0ae51b563cc85728da71e5c2b946d18f3a15ca0cfc6d3033d1b36368819e8d4f1b540cf469b8d9a067a040c6a70101003634d800c8d2f1a5c006468f8d1e0032192c38706490c9e1c3832689e7151c279449b8a92126a24ec549093911062a584408877152c21d443f8a9610fa85dc46121750fe61d183f887fb0e8c1fe43f787460fda242c3a5090915662a28558a35f07448d7411b8a9e046a2b5c54d0ad5463e1c6918ea2db073c8b651378cfe44da8bfc58722fd44061cf9100a2670e1c89951078742441a865c52f219509561c88254888b) (ReplayFast.packedGroup 6 0x7ac27a825885170e341a48c47051e2ac418f828a86930e341538ab1156e0d2c50c428ba54a310a132c72d0f9100e60cf8039190a31f41c7828b105609941a48af4905732141c68b0d06b228d2145c38d007232140cf8c7d05164a9463c831f071e2aa45068391151e07bc4cc428b98fa0a2c61c8c13196e00bc1428c850cbe0e3432b831f1056037c4bf8113030e18d4592497f871a188c6558187128a0d8c586482b863e172413887010f6a175c3108cb0851703fc15e4287885633520a9c6790715020650181ef12fd00e60cf8c890102320463e929f071a0a1415b8c39196e039401385c900721ee435a810902d2054c1be4039804e0e342eb861906fa05a40c5810919561acc39b8039075d054e65b85c9004e03941428347073e2fa450683830c32175c95287b50f721eec63c87010d6a1ce413782710212041c1d7811f064606fc006869b0d8205cc01cc41f193100360ee80790072003209bc02f026303cc089408198fa2834161838f010230e40988af5061631f409b838f141a0b0c556802f05ce32dc15c85c90baa06143da81130e02037c1374137871a0a1414392ad190904c650682c3071e22f2040cc7d141a0b0c072802705162fe4040810713661acc39b83af19320e3c231882a81030a2c01380e5141a0b0c5f48137027a04c409c8ca517fa00ac0a98c3319320fac647803b0101054e5f480310086323c64c8081941a15dc1cf81dd07060f441d687310d221b8c380868f077207fc1358153086210dc11180810d991a7634e873a97f3327c64c419f833e2fe465b4c9f941a031406d8bfd07be00d410792b8986704e40368bfc98430d5c5864c13a54a31e2601c73922012fe60cf92bf25320a1464492a118720e341c782830026037c00c8c9f0b8e2fe487385d497f3009c3dc86b50e7204248808169082202a25f5c6e303f5067e0cf8c0297cb004c00c80a4874b16142cb41b5802a02920d3c3af222a165a0cfc3a5254228340cf820b17f228340cf820b018a0e9401482a103d21b7c36e86b50d461e7496981a7141a00a4062820b054207a436f86a325a6304a0d3d2bf01b6308407385c7020e17541c782f906162bd20cfc3a525422f945fc8029257e069c5f58d2f033e34da0d3d2bf005206d432b81a70cca30cc25a90ef18b637545f98dbf033f0ab40cf81e898b727a44f684c110fd30ce1c7860306312fe60628a0d01b62fe462d803507be4ae25f2ca0d041a2f9406d8bf897cb28341068c13055a2f92609c0db18652f96506820d00524afc27a81eb01b62f940cf8c2089eb4a94506820d01b6301411b8c2e874b4a8495f8a0d17de359c628802525a2300c6bd92d5033e07a41068c12833f171c07383a5141a07741c186d70dbe1b743ae86b50f3a120c24290ff020e17542eb84c70bc20484305851902a206fc33685f30fae1f1c01a8721033e1a3c03d84f4a5ab03140128a0d041607a436f86a325a6304e06d8c12a5a700d409c805ea5a30ab46bd51098b8e4422881c02f220544a689485968d271a4c1d150e78bda439a967c0e7020d4b360f4920907514b260c280a8a573008c1d6915b00c54a861c6838f01e20a0a873c38f0f960c646404ce18f3a17524cbd2a1132d336601b806499a3009409c82111dad333e8e581e8999b00dc09c806498e71ce41d64a0d98e62832663c587074532fe34786d703d12e9e24a8ba7097e131c4764cbd899a2f72420c84110b62dcc228884898e70e3c1c88202941b28346634c3f83d644a48734c0387220962506ca0d19b2333420f8cd0941b32fc61f8c73141a0a1465e8cd1198e00a40f586df0e72333c6014cdd808601c2667ccc719ba334465f8c3f0826333c017818723ad33766638411199b334465e8cbf187e31cc5068285005207ac36f873918070ea41e783d107be33349248c0299ab13dc89e4cc380860f2a660c07f0b0e0ff265fccd518e60094506828525921b5c36f86dd0e021ad43ce8109020e338466e81c3141a0a1495c85d70baa0d8c339830b19860e64660872705621c3c65f8be304dd4b2e1a6836316494b2665e8c73004a2834963c28503d532f665e8c72a5670e4495952bb82d24aea962c6dd0f3a174a66ecc73147e32f69528cbd046e337295cc5c9257232fa66ac0e701ca335495f8cbea58717b418c52c18cda1f4295fc38d071e4af607e8282a57718641be52b9871a0e3c2e3828301fa335295bc7a30b314ad63d18594a567036c12c52a5871a0e4495252b18b920394958826f0e0a1c0435a87b522f345e408352b185ea0bdc08392afa36a1752956c18506f14aae0c390b4a55317340758482a54f03cc08b4a0d941a4a6465f529d83d64a6e2ea8a8d8f3a1b72506cc73071e4a6c1c78391253a2a341c68aa9141a086c65e92a5810e08b294ec38f06264a72951c5c90ba94a7694e8cc125434a8417782f5114d4a8643a82f113354a7e1c78312a53b4a6465f838f18e64a6e144831319814a661c6838f04f9126e263849a870f0e1c3068796a52f1c2c3915295a412079a949c60d0c514a4676a9057055a3d1a947c68b239d4a360eb856aa44b02c4912528b804208441518ed780ca3b5c0f450db837603ec86d528982ca185428340b3816602d400d52878d12159a91ac68524694a168f4838a8acf07542b3528383ae43ba915c1cf08b648aa940c51f02e5))) (q (q (ReplayFast.packedGroup 6 0x33461508cd08c5719bc3155281838a4a02931c61524c502361c8808ca61f071498752e581b64982655c02525c92fa61c68be8993332ac64c527b8a2649ea939c4cd24e502ae33b80aaa63b0d7c8f851ed83aa47b28fcc1c323f148760e2921ca3eb14b48fa47af83be1eba3c3c1db0f0d1de633f8778a22f02e488b50cb8a9e432a98dc02907514c661bd838102b60d1292cc3e1075941f602183eb231539e62f592589777178c1644b8b8a56492a42cc8591716211c22d8b70972b0574283486583aa159242cc85908da115c5dd485990ca114c42c486785420a94709485b90b60f7c1ec907c90b739e41e88e6e90ab19a43308551025612dc429c0470375213e42d884f10a6115c5ca484f88da114c427446f88de11b4235845f10a911be237886708c2214a237c46f08c62ea25a4cb4908ae2cca98bcbd51706132c482531583a602d40dd4a8f951e0a541569022951f2a3c78153138aa602e40dd53118392050a987c5130ab11fae0e181cd03921faa5d3c5ed174e2e9426688eaa61b1dfc3b05253929a2adc08088ca8a13149c1ff92530ad206840d285090cb61b9a3e7c67f0f9d4c2e04884ff0819359e0148d66a613021c11953078ca6196c31852558a9e4952982c61304e60dcc1a081ab05b94c0e4c3805710254c060e28170a43f070c90f52ff8f2a1cb489b52fd804a0ab467352fb8b9209ba97cc2ad053231fa97bc4091b414bd622c8a4ca5e7039c0728d18a5e3039414a89b2a5df27a425f89eca5db061457c52eb8a9a154c974c9e313da11644f74c13982625ba973c7690f7d4b9615081e8a5c719dc8c152e183b61e1c8b387ae93cb113c4f24ccd803e333296fc18524a12e165c28902961b1c045868270a5bb00ac06d806e951b2a340f452db804a041a67dc2b319f54b66371869ea5af0acc07892d5805e045a667c029199d4b460438230a57f347c8978d50a35306148d44aa988322aa276bc0351dad4aee02092b3805644c2950c2cd04f94a7e2a785532533022420752798496096293ac143246347241cc52238032004408952198a32480e28f8bc8a403171c2ea51e5850a04528e8c285022d46d6075827086a310c46f1422386a2088a29ec1690a7946a615b8380a31f116c64e517583a219fc1c59139235d45ce5e68bd30a2625ca8b7c54d0aa2137a65bc5510aa632da896c6e303f9439e2a8855319ae46cc6c54ec9a2de16e23ccc7c10f312e16764854d0aa22e145e24ec98a9a154438d49b1937a0bc44d84de3807615dc1dc4ce78b8e339c87f4b8589822f4a3e3c1cb0eef19dc2ac876da35217ca21cc5e10be61f1c3df876d0f2e10e424e471b899a2e12306c189070100362e486b7073e0a641ce80e50bae17540df81510c1a09c4137851909e60d5c08f87770ef61c3c38d86a717c6003490c4cbd8a9a15442a784c719791a5634a87369b7f090c06282589acf0ebc90483489407280c39d4d538a9a153c4ba8bcf0a262f526a2c54f0aa634de049840e8a7b186429e4d2f802a0282689c54d0aa623fc47a8459120134162a8854f092533fe0149295075d33ee078811699cf46d42eb4cd588b6073c0579202997f02c49114cb787d630e2658d17507f532ae2a8854f193f14445df4c998aa22f1a647c0b10b4e4802642c03523a131f6639838a98f319f41cb4c73a2e61ca2634c2cd062531462a8854f01e61232626c5ed09c1311e35b810898870ab40f44c3980860f1a619c7270f8217ca609c97512db14444b643438c2a05941a141a78b06069a306c5cb0c1a09c2603c04d0795300e1b9918e97f349e48f2895497d31a0c8964b258d12473a586c31d04651d9635a8765020e131c2414aef807607ea558c329230d1c163b28704955b0ca41194aa989d62e6a549c8e9099a2e72548c24b04092a3e14b8ec894570b341034a038d6e041a4ccc6590ca218ca3f0c5eb24e90d2601481ea843f087c0f54119805e0464163c01901510a2e0f481fd0dca1b62134c4f72331088e1ab85d683e30a2c11181f118a108862e481e904de087e38086d683e300e40cf8d0901ca0a540f889990b9235ea0f8c19f1a120d249528ceb01ca0a541c68391152609a46bd83910fc20e345498025141a28241638221043e07c24ccc349141a07bc6bd82c7804a0b1c0f44349a54a0d246754223851600e40cf822283e307740f881f30d2d1b160e18679246113d615d837884cf070c9184223a54a088c62192a519ce039414a8029141a077467f85c9058e099c3c342c7871a1b7c36e86b50f3a042495d85d684cf4a94014839119e2096427a8cfb03d2108460186de844700a45068223188e348c15692b3180e08340f486df18e64acc60383df1a25088e1338a03068e0b1c5018223046e378a163c0e500520e7c50681dd071a0e442e482c70f0e07a41a481f103e607bc549821f04421a5a163c5c901ca1b5c36f86dd0e021ad439c879d04de09c41ce8107075a0ebc2eb85d505860b1c19181bf099e148433681730be61f0436242679406088c11b8c6884470d24506838d072228d4504826704462662501c297052a31b24ccc029073e07740f781f7197d0d261c6838f07222bbc548821b14550a2e01c819f0516341469e8c4d00520a541a486df0e72354c1d784211a890a2e01c819f051525fe9528cea85170af4145482b801609c21a4c39103d2) (ReplayFast.packedGroup 6 0x251c1a5892aa84b19f42da542382763b325e2cbc50982240aa10c89f0996295aa0fc3ff0889507633e85b523a647ba9f8c35f069a28da38dc71b27e223fa9a2c097013a4332594d271099a4d12438d4030392070c438497792ee0d3c1b1894692ef2ca41a68976a7334e64141541b8fea20f2a0cc1bb002e059a936c5d104ca49b2412c82508a62082a0bc45b1659099613285f0a79f4f3c15d50f1807607f2416c66d099a43c23fac7f50fee0d5c41652938b164a4a0bbc10102ed1fd61a783630fe950561538f02a82707240df87f6a82307442ae476da732006a25fc6770bc212fc3b653fd830207629f6c0fd092120fe420884f107d4e3e13993ed06812d269c790ee90772d2441d5273921249cc2678b7ca7cb3a149fe9050a36b17248da48f789c64a32285c65b0cc2142a46fc8f727ca237a47bc46b08aa23daa07c12d09c5455e28f9156a73319a433380f5273150362738698a81719e41cc5409929e2c3c1ab8b5ca80f0d3c4a054058cee19e45ac53678cf24d9a9b4c67926d1500e0e881c5039621b2a00c4c716f14df69be84c5099e2f129bed37d1205425e42d8e85210e0f5484b53ff8a262dea9fec1391dfd4fee73c88dca7c319ec3c540b5816a04a40274907914e21b41b488d491bb2374483522d919e06fc4a7417786b64f849168176a45f070c1ad922f27c14fe6042808303754fde02383c8a7eb14744ec49f793f612f44fb50b1a1620a8c7c353f382f202a29f8c4bf11f54fbe1398c0327db06ac17053eb801e00540545273a4e62f4a9f4c02f015200640895281899a2d3a3e1c30b0f85452628f914925014f9e2c6858f15a94f9622c88d8a7c711b431353e183860d6c1cc53df8a6a30ce1bb8636828704041ad81428f87178426781c90cf20d8c61987c2828706fc0a18398a7bb29a452e83f514e1050e393872b0d7a1b240a153db85fa2b929ecc34f14494e0e9c182e4a7374e6c53953d789b64a0a9c1c1ab06891e2e0df85590f1a1e2c35e86c302874e0c0a153d58cb6194c1bb8632a7a70bc451753d18a66473a9e7c6690cce4f3686e8112a4eb0bf493a53cb86d2247a9e4c16506f94f1e53b8897099e293a93ac1c924e9470e08f81cb05da470a93ac10106b649d29e2c02f022512c625a84b102560f229cdd39b112d4f0e007801502fa02a29e0c2f326614efe02582e48beb132c53944b7a19e12da2f8c5f50c7e17c2365c5d113e5189e40884531019142e28581ab0971182e30581510c4e1b2c0b85157a2ae4a4a9dcd3b9277e29ac2258a60a77f117c2298a5aa77b4ef418582ff11154ef6447830514214eee1b1892aa773294c526844d14954ede26a856aa76b09cc88553b3825a0b929d8c97102022b8a9d7c927020228628d6d1ad07f545268a48558951f2a3c7c28ea305323ce235dc1210d754eb65eb84cf16fd4c4e0e99312a757147c1b1933ca753135473c4bbb823e2eea8ecc1c506a647628f0c67f23c21de235dc1010d754e9e2f0849ca74b19ec2ae46bb837e1aec0a145738ae6175a908c7c32422496a9d1c10102e94cee229933aa74313045e15099a1323a229cfc5e305f217ca9cec67b24194e6e2668a76a4630724080835b246205129ccc0f9037543d62f1811f21e94e5e24a84e4a72b04b41715393805207a25f5cbeb0dad4a560149294a72300840148e28a56b4ad436d5099a1160f5484c4aef8aee2bba9c7c1a3096d411e81d8e4b07aa411a9c6cff11ff20f54717538b899e1f429add35b14fd4d8e07c9362a713070c1b187c2a70f1dd43925295a52a4c6a9c2c4591315277622689dc8323180c2c0418f86520aea0bac175031e05da0a4c65b0ca618ca0a2c149032205129c1c19702e14e061568d66a6ff062c1c0534f88264d3a8c1c67b23054df626188faa6f702149ab5379973e16345d153338cee4cca9bbc52d0c614dce9b99375a6ea0f8c1ee8e02a6eb3d9c1f08e08a6e738347bf83df1ed14dc670883df1f054d969b28bd6a6df05941a2536d809a08124f0c58d0b1e27829b5c03526594a5e33c81c9252d4da60e4936798660e629a6ce09269a3d9a9b2c901099a2f42253c04b094e0f2a9b1c32b050124269398908a5c7133497153618cee072c266855c9a5f003c697535f85fa26029a4cf41269237fa44cc89b097e22629aec32926114d6e26684c714f929fe44f8a87098229fa9acc00f26a14d5e0bd80a0a6ab106c3db5339805e4ce29a9d115075d3dce7b993531c060f4c702535387b60f847b151fb898e47ea99dc1d126754d46042817b01514d3e8a38f7a9ee738347b483d51ee54d361ea8f70a6970ad4885529797c64a5c1cc534987aa3d0a251c4a303751efe398869107751c2e00f8e0285971efc3e4870b0e5a0b2c0c88398a68f0cbc1195345899222429a1ca230b1628528e1c101238615729a0c3b309394cfe0c580a6a67b46bc89c8778a67719fc9108778a673061408893378032028299ad32b1e994cce264876d8eda1572998c5e30be54cb6011932ca65f0fb402183c8a65b018c8ad87b6a65710ac8a347998f3217ca994c7c10f554c9e04380a48233061c08c49ff931a27742c889fea64b17240728270922727141b58912a647160c3ed532181ca4bea98fc2cd1456005c14152b1854a4ac289dc1c122754b4e10792d2a2130aac8844221852e08820d3c41b034d)) (q (ReplayFast.packedGroup 6 0xd3451a4cb1842208347d94c85841e3c82381cb9f173a11645c94669869200a48e546678e060c620a4c1490cd2196c333866122f5277e43e89df061626ea5fcc035006e3c4a4d9c0e713652e3e1a49209263525a615f942f0571250615f8703859a0af234bd14308261084740450b9f06106c7bc44a3804646ea0a4c6530cb618c412d85ad26560374a2480d702920dcc984834727aa128c1e78619018a19a433386610afa142c1f88697079a2e3c07f802f056e0ad486e801b272a01dc3e581370d321c0c7248dff1c4a394c7258e470b06104c11b80290fb51c0e14289410e063c8c7a48f331e1a0e7c011925903be03ac642494193ea00847d58fb11f523e9c7ce842126451a5e3348667002a005c02593eb037614b40b3450b81ba035c9ea86690cce142c01793cc8a17096c2d6824301ba512406b84a307d215f4329865b0c624cac0a4837326120f3c30c8285018a1984735920b0a5225a428582c117f225047088e031c1638146f48dfb1bfa381c7098f2b073e171c07385770076009c0ee807f0d2d25064a08df71bd63eb46f94941804a25041d687310e761cdc34886e10f3a07ac65885d70b8e39dc7418e1b06a239fa658ce37046e3a5a5fcc3e90afa0f3c1428bf91962008c1d687310e6e1b8c3ce8eb1006a3c640ff450b8632142a78cc56f0aee175c7bb4eb19e3227dc7904bf9850a27d40108fbb075a1cc439d87370e021b843ce81eb17f23ad44fb8eb097f3008414289f517f204e47ce82b106320b047c64f9d9f6208dc7c74f8d9f7e08dc7c693211f393efe7e98b351f413eee7e18fbb1f263eb611b93dc9cd7128c0a483730afa2e3c27049419ce239cc71489411cd532c67b68f651ec63d9c20b943097f327d45fc83ad13661cec00486a500c12fe67df8fc31f263f1411b87bc971f198459382bb272a4e6259ac5c90bad2c56210932c96272d445a78459168d0b1e00982c693ef171c2eb47478e8e0e8a4fac20d288d25a6294848b164e4df23b6c9c9089a273a251c6690cb6199c330917b094512c67278f4b041a3eb2251c0dd0946512404e8097013e482c06b865b0ca619844b484b10b020524318834706e61434296876d0c0a0b9c4388b7d165e478433f8b1317f112c64b484a3013a025c04f920b01ba035c32d865302920dcc12d824f04a61604318852d0eda12c484b89f513ee42624fac5f5112d1db630189f50eda013c09584de8edb1db49e749f58cd2199c8c484a7283125a62d6825a89471984251865b0cd2199c8bd4963869a50fa46cd0b916cd128e46c865b0ca6167433084a304b6093c2d685810c0a4f54319863105ce50f49f583470a1a0f2443889f512c625a49dc83950e561b2458a8bf923b22c424b1cb3512c619ec658496392b2258c5994b35966a1f3c5c749f5a12e27d44fbc3e307ba0f5c73449f5a13229d44fa84cb23c6232a4facb4f12c624aa4e8c9f7098613244fa44a391b2096c2d69147094527069c691ae92bf27e48cd89c08947037406b865b0ca64f5431893c30945236606e86532506257c12d859d0976194c2b4850d0b5a274412985810c062dfc970938d11b2113c595cb2b060e235a46ccb2d060e23629c6d38d289638229c6c20f04223c5a970d1af16c6113c5b651af9f563d1c1068e4a93a3271c4e889830b1e46ba593c31905624eca4afc65301ba15a4294850d25064f7c06b825b0486093c2d68253227a4f0c0a4834706e6160430193e928064b844af8b2708c2115459d830711cd2c9e5a8830711de112c47c495f92be2c9c230845517252c9e5a881c3072a1cac3648173243e2c9a970d34d271a426497082112897082c70c52e1a0ae3b54970904aa807500c84c8986a80727bc230845513ad2dd62268b7490ab215426484cb110d215644284cf13f512c61e283c90962500c27d8854a893094c12d51af937227444e489c71306113ca1987b10f661e4439691af263a273c8a68914a78719a433384a707924f0c0dd5447806a4382a22c4c111e9510e75281391e95438601090e103d151067b6942b9fea08d48335077846a41daa01c3c90962500600b84909f8f00dc01a8fc6a6fb46649f682baa45b009c8dd4df1804a37c261fc025187d253ea20894e98e7389411b8dfe96833f7411b8f40928308dc970450ba7320aea251c6690cce198426f853b2806128c28543539282252451c835316112cfe9be940090e321c49164969968225a459f846b165525a623284611665258ea15867d18e647c24afc96308c211544af496392c6112c4b45099a71a426411b934ca8832c3c1a98a429463144c5cd494192820d7c1a68a30928324841a58940a87f053c133543d8cb6194c1b983430a7618daa01c1ab09be14ec27d84b8964f05445934b1384ce05440a78b12a41b19ec906522da80648b2a1dc34d06be28ca132c67904ca0e2a585c353161550e62f09366a41b11942c7920ca803236ca008b80a7bf196c32993de8963198425883c4a17342e45c74b1592b2487c58a530182a2144c9804909921249cc47f54378cfa0e2aa1ac45916c108860728220a86719f42dc543188622e4a910d221226d50be0788112a85b0a1c25c542ba17642e45b354299fce389c1ef8fe8a84f49cc48488cea5032d4c94088ca96832d0459a845f16b14ca699485b4a7e3074489cc67f0aba44e48f34947a7e2) (ReplayFast.packedGroup 6 0x35b41f18c1500862fcc8c58c5297e701b41e78c8b1aee338c6b683e3182a010c5f98bf7002633725f9c06d1aee151c2a286df17e61e0c2918d7097ef1e1c11b802b19da021c00d4bf380da35dc36b873d18de0a1c6ae406d879e0f7c1ee83d100da2fdc60c8c271b12329c997802901b237041d780430e621cec39e86e118de44346cf8d4d08862fcc2a1802b0112156c93f4c1999222ffc60c802901b2308c671c49f0796005c24740d98a8e152406c4c918a8e15246718c910052340406c8d849a0300a42a38545075e1cc439b873d0f0231bc6c082871b1a148e30f852299c7010c96e4bf78a8e15246c88cb3186237446618029093e371c06cc5c7075e458423f406d8822107c21084131bb62fdc6c88c311ba2369499584430056010c253913d0112006c92a80d900d930d661a93231af930d661a8d7c9973020c04486e698df152c2a3858307ed30d66e58d5518de152c2a485451972375c39787310e6e1ccc34887730eb2134c23a813b186a4f5c062802b00d532e66718dcb0a9615241f483ef1b2a30d401b83b70d221cc498d8cb899c7355463780271b96152c2a293cf1bae0ea439d87330dc21d6423985af1bca32e40c88d391956082c150821119c60d2461a8041152208dc68053cf9b963554637854b0a92151439787370e661dcc3ac84d308ea04ec06280731869372e6aa8c6f079e35f401383df07ba0f4461a8dd71b2a330c24f8dcb09021cfc39b83ae8903151c2a480e7090135566aa8d7c9bbf1a2c2b14d558a9615246ef8c35279e35546ca8037076e1a4439893230f6d369e2a5854527a935569918cb91bbe30d46aa8ce3009a4f3c2a5854726361cc439e875d005e4f7400d807701120fe46d353dd8a8e152406f80f30902372a6efcddf264600b465c854b0a8a4c6c39887330d221d6423a80c500d64f5e2a585490062010c1db8d94a7ab4c6c3ad8474a64710846f2507d8a9615149914ddf87ba0f446eb907d1b2935569e7820d27aa03146aa8ddf252935569e78ddf1f560a146aa4ddf8822107c6ef80a69aab008c2a3854507521cdc3c093391aaa0d9411a83671a02149457c8ddf830e377a9ead3cf041a00d44fa932d050a104420f81191bbd4f3e1ef8d7ca79b173413743fd8b060ff291dd3a524761272420c67b07f516563108594907f20fc4208b6708b62d829e1c38f0bd219aa9d3c4cf273d4e86049840ca73301341e450b786ee18e279bc68b0b5215a40d28448841342dc1044ec79e6e0ab414b8ec691cb213402b88e4a72b017402d87eea70b0cc41194f379d420a6479b537d97062b142e88b80a6b72e8c56785d117414c8e98d84730eb71d6c39a52f58c260d12970c3612189458e086810f017534d605891629a6734d469981baa5a719fc0e8838b0e4e1f042f085f282e305c436187250729488633e81d108d64882966c38b03361c9c35e925c97130c1c5c440d3839a034a942c5e1098e17ca8e4c67b22f943f61de90fd03661122069d28501a52e2602b8b89239244da934c121098e4e9a92ec1c724b949668e494368c7f18fc1c5465f8d0218c231bc3bd24c912ae32485ba84830c2c89b40678af602e42d486e7222e154c0e9809f00ce154c2d484ab0d060902033c665217e44f40dd8067219512ae341866b0c2244f2120c65f03e2061c0c2863680d3078c12040678956012c1e5400180d20004033523186e249a2913c2fd2461489636589f0a3fb14cc43251e1839a43128edd23304b943e694280d0820700940f490f9020547660e69366a3af475c55983611595475e1ac83671671472e8fe80d4808f0f141e580470dcd01be021806e84cb0c2413251af8b4611542dd4cbf8cea11ac8ed46fd8636442a085ccbf244a1d5437e41058d1243ba002c10b000a04124bbc97728112d7e33d867116bd466600f92d2826f061c09b5145838e504a85dc67528092eee17c8bba9fbf008c92c4f778d124f5a5a1c5eb27291d96073876495ff0e449134af19eee2bfc17b830915e127464e889ca95ff2bfc1778b3694ff0c1c1848902913329fc9ad889893bf277c85d8fdf168542ee184830d119142e62c99115074d1e862c987590f4140e620b90389fbf0c1c47840718026005c0384bc58e362f145e94fc580563efa2fac8970bea293a7dfc42b23ad2ea610a86eb0e4d2e5e51d943b1245112e5d490bb0896114c5cb4fbb88b22edc26688f49f6f072473b4fb3877a39e27d3cfa717a12ef65a7894d0a262d32297d1990a5e04c25d4d0bb1752112e85d845f08962ef23bfc5230efe1cd27d6c5170a3a2f227d5c0292599275e4eb898c9f532cf41af896093cb009c0148ea293b7009c8dc85d8929f276c4a7846513c9052606d814890ab21544e5490d8612243273bce77286d3e9e9d089009f1b3edc730820d1eb53dde4dc89d305e626b278cc9b913a60c2c43d4df39be650da764c67b1d920fea758c87f13e213344f64e7f8b0616147ef4a5594aa4bd452949bb94721f3c52949af90fa26ec17889ae93f32604439830b131d279e4fc8f4f13ce38424fcc9f913ce082c71049f99ca608347d849e78422083c78f49dd9f9a451474449db93ce27744fc49d7a70a26124a7c9db08b2275a4a3c947129d39de8e994249cd737cc8f74e1b80ba051a470c8df11c1382ea1a8b689be7474ca194cc780fe331a6f5ca3f124e)))) (q (q (q (ReplayFast.packedGroup 6 0x28341c687471a7a067c0c28d0906f20b0c15b8d288e9b07c41c7838d144a1d1c69e8c89141a1d3415b8d29041626a23a6c38f071a28943a3874ba55a34f23a3cc89047635d22ccc7270f820c2c33b92848a8716142cc44f192c22e8c28f8b9c845b32bc6b9822d0e8e36d2116c4f1185a150c11687b70e761b841a482851bc20ab41548297257e319a3a3c54f0aa6104420984091b4513c6278929f1b4513c62788db50aa64cbc3a38d8e8e9310c45664747882610c498d87310d221cf46f18cdb00820814663824b19f1150e1e785510aa60f541e28d8e89e3154c6da83d107be363c9978c2c845b08b467c82371bb912162098747263510e606d8260845b021c6f0874f055a00943a4874d068e35146d1874b17ea15342a185531ae61d7c68f8d05065237141168ddd08360ebc12587310e761cdc66d875d0d6e1b843ce8483090a43fc96d81e90bae175409084c709e24b8c105866d08722eca3afc74f1bc20ab401287490e9a35146d1874b0cba19546ee863108360ebc398873b0e021adc138839d063a05a41be4757951a27da3a7c74d18ce3514043802f030a10b4054474d9aa208ec6ee474981ce03943a4474b8b92171c3a4cd1f1a0a37123a0c46510811c1e07385c709091bd65f581e68c9707542b54643a6da030c9cc41638a5621920afc16302bd17960eb85648a93059430a834082ef0bf40bb45258ca6194487e415f82be006a1ccd2130731134e0b285e4890f16a437344818c460aa44fb44798172112223ac24b26d90fe63448562876f1a14941419d8d0a158a0cac017022501b622193f680d730d42a5854500da01ac0ca819d082235dc20b8d5d050e35a424387670ebe1d7437087590f6a1d2c64583b708f2163c3c38c53005e3efa0cec19500d630d4036854b0a8a35dc0ce86d70eae1e7c23a8473018a16bc64583f90856357463785830e9e1c1c1fb8d3f0316120411b8ced26122be418e832918a6342c7639324890331bc3a786f50f0e314c57c8ced1a021eba1fcc0c5033a1ed43cf83b71aba160c99f8d3f07ef08ec8b443b7818a0a1c6b4874b014d067639e875d18de357414384871ad106560358c3500da35dc6b884230c3e152c2a38545032a35742168c6f0e9a1d243c087590a4a11d40b480c5014d0656044806b186a35c46bb84231916065460a80db005635c46bb861f17de151c2a1854522420edc93093570ab605a40c2911b0a4a314c00d8785004a0ab406f8c46832b01ac61a8d711aee108c3b08d690c3e322c0368021033a0edc0ca823719da461c87183291992342c106829703d21b7c3c18522832b02246bb854b0a8a06542078a6d14d6140c3428630832b151c2a483ff032a29441de8a7a876f35dc2a585470a8a18e469f823b151229b42848a82833b022461a806b1ae2451c6bb84230ec235a430f8c8b00da152c2a48545032a06746b685230efa1d643b8847509a6031409d80a5005e314a0cec3e919c506562a585491ab2499401b92d1076e33b43a08585046e4ada038c089014901ae61a806d00d6120439880710e7a06546188bff084231bc01480d9183a0a1c61141958a1a1ccc3ac87310e7a1b8c2a585450046309c0ce8421032a11d2123c18724a10676325854b0a8e06743218cb3192241f460c85b507f20fdc3d3800700fe15b437d8cfd048e438c66f820d03f5120624080230f6e309c1d58c90890330c45ff8029075501c639b878100e230c461584210a4501c639987590a961514240842100e206560ca84728903008c6138cb31922369c83e8195818a329a035cc3500da0654210854b0a9201ac0188043074e1cc439b86910e7a1d743c083b718de11fc2918d851b0236341348c3a80d706542408c950e620eac00e806a992b1d7423f8481234a30ee0ca84210e7a31bc66e8c95194230ec88087370f02148c1438cac9a03090c12e4cdd832a1084240907d194f16bc130419580a2192c0ca819d0c8632cc0148c271922369c83e85b50f621abc0654c91883e104c60c4481818a01c420f84210826120460c8c27875a458423f4c199bb636941438dc688ff151c2a485c708fd12060148cb280e3152c2a284750eb60e9a036c06d1aee120421184171ae235741438d69090e1d743da80710e97061c0c58c53221234fa038c2871ad2121c3b386e10d6e35dc64583cf00e21d2c7df8c15003a00bc60c805d1886314a038c78718a604540388285182a00840f54c19803a00bc62982ad259d121e2e385470a92121c06f80e72206314a240c06d090235641eb83d91ada30545fbc0db21e52fce0208a908ec3151c2a485c70a464c3423f40718056061c03881128a47151c2a285228e9700ac5f78543046e08ec6768d3f010e4c242ad80db25ca056c8d3448180da35dc6458bf31ad2171c5fb8c53055a039c24080250ece1d843ae86b70dc21d2c3da90ff020e07a4637912502d201746ae8d711f8a30525fbc06d17e635a46bb8c8b079e492460a802117ee0134664820d18321b5c8b581e703d234fc11b829719da4d746854c198b8e151c2a4875d08fd2fde01085c7005e2fdc36b916b1a7e061460c801b010e33b411b92c7216930662e385470a92037c07884871a161d9c3b082970e0e1d2c0f5827118de08dc18e8d5d230e33b25fbc5470a921cf43ae8c6f090e357406f808900352fce03683cf19c6) (ReplayFast.packedGroup 6 0xa0c13f82b106852ba6215933e927724ec28c8ae88ad712ec2b54ec3855a3b0a735c61126ed16ee33d85ba90a7162c6f946418096214a21ec51b0e8103460688641087a1aa23cac5a30b1e39aa120c7950e5a090279acfd51e6a08dc80850f39ec20a6479a50f18182006a86ac6730b220d84908477b82a20d8c8ae90d50ef604f48d550d582a245749c39388a1a34db431d9398a13f3a3c84883df214d34567e48e1d07be3f02165c6791a2a0bcc2f182caa0fb02149f944d3a5124cac2694c198cde162c92d41c5838a306221fc0af02420164066c43f019941e6152879d0d6645e2825c029069248241d54fe387fe1b9a685cbff063106be0d78d0a965317b45944f43838a3d0a680c1c51a01346e1848dae909f0d8468d463d8a2618f2148c34705211e0e0e58782898719d4261483f909e20fa7e5c02903cd338e1888ce29f8b19fca08419381f2064a0cfc54d033d2d7e33f8b5e9e8b021c9c24c5d80d631726b1c06b1ac536ce0358db2993701ac64d4db980d636e26ccc06b1b3136ae0358daa9b7701ac6dd400d8a8e00327a1c67122ad182e28c860a91b3112c46c4177839205da763c30b26d13b161e793e282870bf40a1482d837e20b26a3c2f1252d345633c93c08ea708dc71846e781721b9a2a5c06b1a2912668f3914b049111060358d46870f152c3a983870d36126422040ab83de02aa74dc20f1e3539d606282609cd33a1c7c0820d1f95379697a83789bc702bc0694de1813e0df263cd42523a631e263ec1c9060e31f26eecbff09c5376e34485689baf168c22c94329bab07447354dd188ca14748f14dcf82922fd221fc3b30ea61da421f86492681372e04d81569b8f19dc9984dc583fa15bc1364dc187be27d224fc49f180d36d601392b09b5f074422c8da78b4631f26d2d28525ce49a26d1c4cf278134f62608d3c9b3f092c12d4d959166163445a4d8f830e0224051447188e211944074d8da12e363c6c683dd07a639d24b2c35d12c9364628f87ce9b1f363473483d71cd936361ed83e307c241ea314c51f0c5124de49b835d06b625d249bcae706c624da6c4c4e71cf136163f5839498fb19f463e4d81839249649884d7d9e863d142188f469af73d2c82c82371fc535de35687290729353633f8d4c9aeb31cc7294d7383a211ac89c4d718b8e4a726b6c5e905c51b0634d86c102dd35a60f6897e9abb1f049cf4d5982a2145c1af82669aab0724a1b4d5182024c026a6d2ff282134fe1b293a29a7b04849884d3986020c3457240cd8d520332694c37124ad24761b1891c81d717340754d1f8ce6034a31ec7910e4218f268dc673072d342e0d8866a8de717a416f40eb81d60c7c13886f322fd30b6616903e9a13008489481e69a0319c48a4497f84e60b7c16e865912fd33f632c864f0c0933e63408604984715dc878463d8f2618f46114beb839e03421fdc1cf21a20fea58ccbeb163133d616a820699db106c84f4cbf8b464e72264c4c9197d33ae35780ce99c709cc0744b8989822e220c7c18f057d337e82b8f85053641d2148c29105522c62148c2911d520a4c74d429185220aac79e4cdd9116132c50945038cd6140c2484cdb99b6133c26488b099b72b1c26688a88eb71d6c23b4915a7562452664c273063532ce0e28513235932be28d89f2995b114c5754ca783ae04124d5c2fd05da26aa652c30513353286151829b20f132561af87fc992325c45a88bd127562f62645c18710c9311e093855101f6311c8774c8981fa43ea633c41b2095318e344913e98a7049c6184c478ca212d261dc5e70bd60c5a61ad1b90bad1c363ba870c9863179c25a4c2da0a2108482c41338d0a14c42b140e18266038496d482b863e20ac1144c2ba1920952613c0b9090d308e0e2851307f530767ac82111cb930662c784650a3a3b22406c46b274a1e343a2880c982b1a2426b9282901b11ac1f34005a37a00123f6c80d182a1ffc02e87ec982b016c02c8872901b260c406805711212ffe2f593b297eb0ef423c4bef89fa1032049c09304612fae14b82a9055a3b1258ccb19052a0a9c8094b199dde0a3c7654acd839a0d7c8e54a8da3d2033a261c5e1098617ca53dc34d23e128ce86a917e944b0bc49144a018476288a13dc0811b9e375413d92a519e909ee13d84211b5d09ee652838d071e08dc6b38285055a0a5c631827b1a3526a6128820483270cac14140d58b1e50ca067c0cf03260352255c6750e4e1ca43e087ad095617ca353c389023e1a9a4bfc1ab0681247633981510a32099a420c20f0be51e9e33792928f0b30f497c8cba8f07132c2ae477d89aa16023b8c1ef27151d869f687e08ebf0acc18d474f828a0724920474d8bd6138a3a5c0eb27991d1e3a38a67069e28ca3a3c36106962c62242c4b5037603cc05943839d8e406414a8ef68647163c2c88bd885c323a45cc84c717410916218848483e339e49b68b42833f0e4434585ab0cd503a62f482e0810309140748081071a067c0f892a51a1233ac18f874a848b32249528ceb046e35d2074c285010232245f78a0d07060e3c1c8819f1a121d1c5008a2703e24a9407f8ceb063e0c8c1228d3d056e06146948d7b123a082c2e481c303ca05bc36b86c10e021a6c074826e8e8f067c6848a0d058634a43a38d3d056e07c23a3c081063e25fa040c1f10e9a28341c683910102)) (q (ReplayFast.packedGroup 6 0xaa41558c1f17d630f45f684bb001e00b45018c931ee61ee260fc28d0a9a154424c8ca897db0aa41558c3d051e31fc07891d097d72f9c6518dcd0552352a5f3c47d18a21de23c2cd051a490a361468d3b0f0a349c1548c828f0b0a3469d8c83055a2aa46254293803208ca147c78505260a3c65d478584c61e146248aa9800a08b40c491e48f0b1e14643428d97ce0a340788285000a4aac116428d851a2aa46924be797ce32ec1528c3c97cf0a841518c70976303c49554b358a9a15445e2493b856a44ba49cc299236d105649d851f0a2224e217cd1010e621c04072841485ef0be417b8cd8882b17249909101082a1cdc17c8ce0963708dc2a14adf8e2615342a8813909ca0fbc60d4a038aa2154c1e6472f804e280c3974aa9854631fa146c28d051232ea518ca3106020bec4634a3190f60bf44dc4387837206dc0d481b1070d25b61eb8c2907b236c24aec4931b0d044601681108f0b1e146ab828f1a490f5e1ed83d7183d20be2a885530789209e662820d1821204e620820d17f51ee624b91068f0b0a5c1548d068e2b0fbc38a47798a9e154462484931ad6318238ac54d0aa2180c27247138aa2154c1f483c48d670a5c59a46b18b8e1724275c4eb194519762c18585192e351463d45a78aa2153c68884931b3913be9728c1a89db15442a78d2109263722275cd0518fd12368ab895c882b44040138a02870f34cc614813918c90dd69c9920920150dc627083f0864b04ec09e8c0c82ab15342a892ef13e103262188da0818f344468b84311a1d001632a865d0a1a18c40028d53000a15342a780c712da25ba063c54d0a9e4862002c4150a9a154c04f800501924a7c0638ae115ae209c22d8d9a818f032494f8da9018e0ab464b40c98aa2153c245815501920fcc20a809f0a9e154c3c28bb1231e21720aac0c7000a15342a78ae1179213ac8c98d6a8193105404f8a310a9a153c0aa80c9179105560aa80c7000a105404f8813146215342a984ed09de0c941b88ab703c626f21b8c3470cfe0dc456b8cd5104d0dc61a382a1052a1de439587230d5e1c4c89983712456218c1ba882e86e32ee41ba8b1a864b0d1c42f8ae117aa0a8414a8375163e2d3c19281cd0e2a0e520aac005102615340aa85a715c1055600288130a9e144456f81e313d503261a3854f0aa62ec442e80af08b62d3433f920e818f2fac63884150a1a027c32e86550a9a31ac3188c5f0c3e2aa45ea40058a9a154435884df17d600145f386b114620dc41bb8415013e0d1c2a685510a9e154c1f783e917f6317c62b8aa910be2d3c58f8bb317922f045ea80c7019219cc0aa91e0800b0014013801f070e305a002c7b90d6228c40b4841508221acc1e782850aa2153c880873b000a1adc08490ff01be346424682b11a620fbc09c8c248d671acc6b28a3106ee105404f854d15522f5430f8d78870f2fb43588a3106e20ddc20a809f068e15342a8854f0aa632dc6b28d5b1552217c5a78b1f17662f245e08bd50ce607348f080af02ab10c421a8155070e1c8a3dcd16f0d611ace358854d0aa21ee435987371866137c20a8411079e0ea46bf47b98f720a140b481091867009c6bf47b98aa2153c06f80e7091a3732358c285186628c415886b1082a2fac20885ed1a8630f46388c990baa1ee439c900b18a9350e2f68169082a104468c8d431976009408486b30e6e0ebc6bf4d439a3205a464c92af0212009c0128c8c9a3315442a780df091a4bca64cc5c70b92464c68c46b1946230cc158828517d605a42a68551178a37646328ca91a3a009407281090d621c0418c82c125f530ce5f581690caa15342a886630c0a2f146ec8c65050a15442a782bb1952124c0128dc319ce187c6e94beb830a28c25abc605178929c60088019022d169e0f189ec8933180c27040b18162169c24c48138a9a28c45398347082a154c5348a3f0cfe027c66a88129463153c5188b5717d629e42888a7097d71054518918b16ae32646a4809f186614444318553177202bc8a88b551f8a1e3c3568bea9867153c5e7836116992d5e8c58c3316ae3522619c54d14e52d5e51891ab186619742a6836706c20d545ab84eb1a862b8458f8d4524612d5e2a6854f16ad46ae8c5850d035206c40c68c511b59462e518850d035206c40c68c51082a027c2a68aa92316352c53991ab17a9462e5188415013e2aa461980990a9a153c5e484eb2316350e2a68a731a8646ae1b08b4ea317153c2a9840e986715345ea4aa98aa62aa42888bb908b6218a554c54f0aa6217422d8bb09463143432e86550c691e1664b84eb194510565188415186646aa20ac54f082a2b3c2a9918b0f0a1024554478598a234143c2518ba31629728d5c4150a9a153c7d68b9c9553153c6518c8d1552325a8c5c1e313b130ce286865d0caa30ca7d6cba30a222e6a6b5cdcd055a328a624cd6b18e230f414b8c489ad74be46928295197528c620a854f1f5a28c44b04415a31635ac20a84191ac935ae6af841f1b3506d600781b49a1b171c2e48d6b1a0a34328c5c54f0aa610227d6c54d12de15342a78fad173910fe0e3843e8a6714cc9434305860a49b28bcc50f0e8114a629491cea2bb1984329860498f30c2463c5157a80e2522314c66f06d6163431451498056490a89cd36d1cf143f60738482a02300a461a4695884a187c34a83ae9fab) (ReplayFast.packedGroup 6 0x17b42a68eb11951010e064804314050e1e1238c92851f2fc408187370f3a1cec35b87310e020be401381111b160a3c6c38d051a1e172449c800d197a48b217cc103004e06e406481110aa2153c2a983cf07a20f741c38c391b161c546968d9722020be439d87371a1e1adc3ce84931b0e039c2e381070baa17b456f4247820604449c986df0e72091c88083878aa6154406483cf187206e408183d10842364a123c111199e040a0dcc1b9048e36c2146c73b0e6e1adc3ce828e848f091c146428f8206009c0888005045a15342a790ff0a7a27da146c1b922de36c20dcc28d0372125c6d6828d0372040c1e9811118a234146de8d1718be172449c84c724590a360648553265e360a0dcc28d03724a7c6cd428d8aa2154c5d741b98a9a15445e2828d02060f4c25d80c90caa198c0dc8605062246540818cd3220e449c1d3428d87ea15442a78bbe814b00ac06d910f0149040e064810317ee35ba123c3ef0191040e6b2855301924cbc6ad828f1afe3434088854d0aa2040c2188d5f1a8a33bc6bc81df0b0a091c5e2871b03720c442ea91950f6a332c2bb86d2848f12ec6bf86550cc634ac30285ef1709040e2a685510aa62ebca228bb28193032408188131851040e8cb85ed020603240888c37182e091c6288d0517f632649164247819230dc0818c250b8e1cfa081c3cf22de03241eb8c28819303241e7916f02050326123810301921ddc108828d070e15342a88553232e137c2bf894f1b790e1e08880c90eee08442a7854d048e001411685390c32040c2a88553105e465c26f857f129e464c6d6428d8a9e15341238005045a14e430c810301921ddc1088021022215446bf8d0d03d21b743ce8c4d0ba5091e0648777042204442088fab004235fc0f486db0f461b7c3518103000a08b46bc929f1abe160c38983f71ab6350401b8ccd0316438462a9223018a091a081c0c90eee084408881030822204c1468fab1add040e33180c905ce1954302877704220444002822d0a9a15442a78bc50a7214ec6ec828d02d225b41c38c6525160024081496d8c3204446288dc31ade20be2e390108eef1ddc654881381920b9c5ab4777a32e17b460081110e26324c65d8c8d0d620f5425141a994224cf450f40c983522fac0644743886211da0d8c1cb0bc21dda064c1b1019235bc6d8828d185232a408883f10762439c10687791f5503266548c290e861b7c0648d6f02224e4c1a4820d19ae374c11b927919ed03263a186df1b6232a4614828d105e362c0108005045a15342a78553018a35bc6ec877907521ccc3ac80c9013e10ac6e98da122d610c45b88b7312aa460c23b40c98a9e154c20480c916c11de62a785530822104c97b4743995230a414680210e720eb46b7428d879e20bc4b68d8a836306c461b854d0aa21c6c1eb873f0b92171c14643d7879e0f5a39fcc01182e00a439f43d7905e0f5c60d448b82a232ca0d8c1b10afa2cd21edcd4b1a0a341a0dcc1110a9a15445708add09821d0a0d8c1b103710c9659884c1118d06e62a68551036f2df45bc84c111b506c61e783db07c620bc6c141a9837206dc0d481b1181a0c941e7916f1a660f6c4178d2c864b06a40db8779022206e42a881b10a9e204c1928d331a5634ec8cb85ed0915204e4098d2a96af19542a685510cc62d5a409c111136634c46828d3b1272340a3bccc83181a06e40db854d0aa206a40d887791a66204c2704aa9802a091a413c021041a3b5a409cc4b18a234c401081110bda1c4c69d8d2d1a56171c1ea91ba8ef319542a685510cc612ec5ab438782820e1a245d22d0b8e122c6984743822222b239fc111182e46ec61b44839a0a33a2147c39f0742356a146c5510a9e30242498c248223307c0888bb1051a2aa41478c93180230f409d854d0aa220bc64e8c711a250a3e554828d176204442a685510aa60a3c39f91b3105e120c5e2857f1a264bac09d88128e7f315c1568d96851b209c1428005045a0a348e28778851f30dc1568bfa851b209c1428005045a47145d88111051a0a3c6bf82ad18a9120e6278c5e851f125c1d8855107a60fc45bc428d97622f9c4138285000a08b465d86b11946125c14687430e7e120c07391c518790a365d8811118020f6c5f38ca3051e31fc14682850f7231a463a4bb1851e0a14002822d1a3a31845d88c648f7f008461983ac8223209c1478285000a08b464387bf1a3a3194078818902211efe65b8c87051a154c5548c49187a4cbc6088c57188200ec2bb8c5518d600a43df83ac95532aa44134cb7904e0a14002822d238a321c63285530ef2125c9978c56990f2f9c2a98d6b18c24cbc64384971b2e0ab46494c878a9a15442a98baf178231ac5bc8c4f08b22f0c638c57f178931ae2a8854d1782132c47d4c619bb20ab46544c4f9b7a0ab464e4c33a2b62fb2413c28f050a00141168827197634946ab82a7176231c260fc28d17d7180c8cb4827851a15342a88beb104e12646a7482797d60a3c6838c87055a313c0788285247a209a608c0411455209e5f58d4117d6321c60883e11fbe1cc4371828f1a0e0a3460f82c1059a3314413803503f236fc95c4c1f851a0a141894bed804200d4106806497d70aa464682ab187a0a3c63f828d183e30cc398869117d631d4515800f17d930ce1478c7f050a00141168fdf180200b40c390d297d7))) (q (q (ReplayFast.packedGroup 6 0x8be198822e888712bc22180c897f700141e54bf38cb20cb4172462f8c5a18ba5f8cf511e660a6474e49d5813625724e8c2e305ca0ac418d491593a226e44ea8915139d2fae2c789fe97d31a041e94be789764fea5eec2d50205207e5a68b3d0a1e2d3a213c521084d207640f87ef05e220725d8c8cb169613045a7413d955237dc09e8e8e970b03ec247462f8c5e040a5b9c56103b124462c8891096e3499469b432f865e05ec1be4b618e0a46d25abc019025d0c961928b328bf717ec3008102905320a45ab8e5907a2395a5abc3d907be418259ad04307be4152598c13d1bdd2bfe1ef906e95bf40bc72283df205512be02584ae95b738947f083df1fb92ae60ea84e6955f2df49ff895692334c848d083ac8fef24643fb4aa9828204e47824a039cc204e477449db9c8a508c81849b3997246ca4b6c6810c6525761038157219a03224a7c42112571d6c3db48379076114c41b4183830605f4064483d907a0d841af897492330d8464a483d96aa0dac4a64223810e088c92847f78fee0dac41e49138fae3a8a269c087230e134c20746678cce0c6a461c91306be0d8448c4223810e088c0bf8049051d20ce1568cce905f40dc1568ecc8eff1dfc83a4829a0d239741ea9062904b3d5c2188f54854b0a947b0481381ba035c0644197832e13ca406c7bb116212f445447d187b6006a313c7d10c4d1f7e66d8ae482bf057c28347dd85420a947c447d785420a947c246238c4a188c85747d18fae1f4452647d79d8a115c53546278c4e205a3e8c45b14a51f0e0128c428f772ae445782f1155d195e33286570c091e1641288288a3f1e1428f845312491e16521892b150e226c3e18a7c8eff0ab477247798eee0ed238ac7150ef2115465647798e2a2b6c2358ad881d7428c80f8fff20de03ac84e47778a0a103a3b6d053205e189482a474397520e2a39fd41710651c6619980c88e2b2b245618459158d12be25783ca8e2740ec09e8ef08d630ee49f5466d89824832335c46b1f89198e1a593f0848309049b0465d83a60be232ac1cb00ba2032320cb1921e63a7a2fec3df22bd174e05d82548b4f092c049455380920114064426f804a0eb439b879d0e621c0407285c925e21acc960826e8aa3171c87e4335866a03222a7cb432339153614c9320873b46f41ce453d82f2032229dc08f019114e615686688a070a5401292a325621eec3708caa89db13b4277c4ef028204ec74e44ef9bfe04f46f444eda8863832002c0050c8113ae0029242892f00148a44493800a140a242c005248d120e00285fc87eb001424243db800a4fe2104c00504110f5e00291a687a700149e143b9800a4c521dac00522f50e260028be8870f001486d42f9800a49aa147c005226903ee00280fa851b00149224271800a2bfa116c0052235088e00287dc837700148b241b9800a43a20aac00521b9044600288c28207001433540c9800a06ea063cf3b05863c6a021c0050c820f22006c41f0aae1dfc1d34005a53e010c00680c90056001411680db155244c2006c103001a06e4064855318b24cbc2098c5720160f4421887310d221cf41a88cc718822fcc62240438372040c0648553265e010c1e88c928087154c064932f253e06e4081804300820f4c6498c97074e10c4398873d198e2a4463d40438aa603249978c7519264a7c0dc810307a6325c1d3912706a1003694f8103001a154c064932f05f206e46d48d97082610c40218dd907de2db2021c1030086009c17c83a90e621d7439e86910372125c218815521f9010e94f8103004e0be40dc811107561cc400680431b5237340638784822300346f340c781ca06e4006855301924cbc6cb843105f2044434887010e7a0d440aa8ce5018e09ba0aac5710ade0ee2063c2c12329010e0dc81030842379a006c1b90206031c021842108264a7c00685a6818f040c17c8027051a0eb2021c0c709da003608182f9004e0eb439b879d0e761adc39887010086032402881110a9a15442a785c9127203946da92fb073a09c491685d70712088c0df866d001a1f5c65e8f4317b9031e08182f9004e0eb4398873d0aa60324997838702aa077c2c2828f253e06e42a8854f0b4e331c063843112b90a3e08182f9004e0eb439b879d0e621c0439d8043073e04442e4893901ca4bec91685d70da60e2433681f3001a32f43e8415582060be401383ad0e6e1e7439d86b70e621c04088800502aa172449c80e5073a09c42eb81bf0e3105561c3810305f2009c1d687350f461cdc3ce87310e7a1a442a980c9265e06e408881551a8a169c2c183b50b26276c2eb85af0bda15bc2c083ef051e10c41dcc3a3000e0ee21dac38702060be401383ad000a08b431083db0316055439987590e761b84081811109d60d242c6855301924cbc17c81b900a235142d3802b010e01d427780c50e850e1e08182f9004e0eb439b879d0e761adc398875d00860324028811101ce171c87f89f7136641e487e922d037e18743eb4155890633ca021c04305f2040c01383a9037203242a685530822253c1da83ef0afe05541c343d38372040c2108cb4876b06e42a685530ed90e1e08187790371091e18592d28087010c1238cba8087091c0218387196a197412386b102061cc417c839f019215442a983d307de27244e687df076a1b4a1e9c11105f2040c12386b1245a) (ReplayFast.packedGroup 6 0x4db41028a0d1ce2399488b8e7b001e0054024804501ba03241dc935108224c6c399875908ee10c42e78e808517312c0858129046a088406d8e711cca00a4443828a92334fac2158c26851708846258129046a39941458e97185e394c4f382a313a63eac2f78411139e3a3a145c0291cf60a2c443c31905820c6c74b828505620adc72089191bed0a2e71085770076394c4f38af113a626e416082ff051504a606d8e348217312c12b8221018a08dc11d80db2722042c44381ed04064db41028a0d0252445c0078031002a01142df8813180a3f9c7fb8c431fba0b541da87771681310e10882a321c1301644381ed141a312c12b8205040604a42d7822100c208dc06d823b2722042c9b69117001e005402288130b7e00c4062842107562c5439982110eb211ec2aa8be713a20b541da87771682139c7f54b4183da28341dc8b4126a127465f3940c910f08dc11d85af0442312c03080db2722042c06289d101ae037444380811f263f9c7fb89f5050a0ab475d8b6b805e06140dc4887818a253c1d58887085e1cec7c883c90d4a00c4031821104da3e3a4e8c237047616bc1108c4b04ae018406d93910216031488b80d701ba27447c989f5041a274c4dc8993139219e417f8c8f072d274611b80c5129e221c5068f9513a210c47cb91470112103c18c809d268a495405a801a910f00d444349d1846e3e547ce803704222c52443c20d1629042e0308c4b04ae08842d780c51c52301471380d701ba0eac21087310e661a443ac847b08ee10bc085820326da08140948e2b002a154c1dc84311c5a173e995840f0eee44ac9e4410b82160f140ef826d878a274418d83190562221a0efcc7316862bc2085ce150aaa38ac1a891071c5a12549958e330aae139471840619896095c11085af01b6035c06e810b007238247968f831ece077c2c282391eb2018410182050582003c00a81290aa63e141dc80a908221edc39887350e021e8c2c9861906fa0e0418e832b050a3ce42e4826c80c3036c70480c51e2e00d47c285cf00c210443ec932d13820c6c4e882b71efe04ec7514061818a036c7048f17006a008c4e7928d1efe3f7c39d86a524e601822e7cf170b5e031488b8f710aee382478b8035073e173c20887b7265a1cc44e086d3063617241588f388b9f0e7c8a38f7908364d545b587310e6a1b4c3d185cf0b25042e62580dd01ae036c12b8221021640048458e89046a41cc6218031006a08147e64c439d1236dc0628c4304060814160800f002a04a485783b90152104498d932d0e6208440f1870120aa0c6c16682b720424c847804c439d12277495c410b9896036c12b8221018a315411b8ff102164db47cc8c17806a083495c410b846e08ec7f48ff119e2036c62a80dd0b8216fc06b8257018a445c7fc8037021608441068fe11f3243b4101820505aa0f6c40983b927d6040c3bb8b41866610b4317837c821727244c9932d0836042a137c939027609ba110cc4b01b6095c626936d1682088460b8c431eda3fd4608823513a2419a621c25726da31441f18c4326e63c9c11c89d11ea5310e12b936d046e08ec7f389d11fe5305e1108b411896036c626825726da0f7c6218c17182238d411a89d11cc9310e1ee83df04ae4db462193731bfa08e44e88e009887095c9b68237047638c44e894288443312c62f8b411896036c626825726da088460b9001182208d44e890728443095c9b68c4f18aa008c1108f2d047227447ac49cf894e204c0bd80dd07b617042df89cf27d6309c1e5840d094a141408149d1894e0c643a689d0844308dc11d90031f3250a4106831906360b0415882b71fae088475e4b419896036c626825726da310c6308b4118b2095c9b68c5107c6319411b8c571fe5318662580db189a095c9b68c4307be35d462c83df04ae4db42108c6118cb315c9b94c61846e38dc70a82a304160dd2621cc4318bf3fc47b382372115310e6268c43166a316662b8c10988727040628c4f094e31546218f4718af1f2c5a184e2988708dc11d8adb20063e64a1482a327261b7c35191991d7a24ec6214c559c5e08dc7044c4fa6e608dc71783e11ffd313684c8c4d189e31441ec8f63046e3fba628ce29046e380a627ce7107b241fa5a0cb41166931361ef83d11cf6381411b8e2a9897095c9684b6596ce235e5b284c111ad312674782111f0d243648688ce95f73a241088f82939f0f249ac8042939b273c43d84c113992a6619b85fa938f0e3419481bb0575221e5ff93991cf10cd61c7833490eb21d443c82ff110d0cd60968335221502ae57d89c716ce2dac54c80ab11ad311609685eb04e60b92621c2dd0f9525464a88b3906aa2c22620c6830c6525461b0834b162d244e1ac836506ce2542122c07f0b0e09123ebc9130fae0a8c7814c3da4464b7a047c08f268d30e6194827c92bb133457043b983a605ec04d83b912b930de2a9895c986719d42f94c29805e41f2612c27306f9307e308837c966b2cd47294c1b9912442a60bd3711ed9304684f8c111ce20f747444c1187c20f8c8454705a36a1c149544c0987c20f8c81d4b61981230441ef90091d9e40f45b09044982337b471c8e4d1caa2d865b08550981b410c72983d52091302676a904f20ae40ec88091610aa1056604a8158980318549b74b5780564dec24b40a987b602a2198c01516ad)) (q (ReplayFast.packedGroup 6 0x6c644c8a431482291c0d8888e80d701ac463830911c511de11e8318841307b450680dd10264d141044431922624cc1b0893c831b372c0c6442f86960d7c4a14417812a026c20b433d84e60cf219cc33901f20a0a20bc38f219a006c06480f905c9103e47e88ff0a2224121d0d3f5122d0d4e33c89628657003c9a8800485ff081400793510aa50b8e69c82e305f60c0c46942e385c62b92179d23309cd0b8e1868309114d0b56434888910f2247444140b19c2202c471a428b9fb63cfc11b903484df07bc6a3426d95262e82122c37d070209cc1a2423d85c6332417242219b12139210ec21d1bfa08e4700421d846e08ec713421b82aa4f120fec17b06560df206fcb27063502c611a8e64800315e400040ab841a4daa040d0772009018e800823520e501863e18f0080873cb411c8f58800315ec0004039902600c686683188003095c11085af018a01840408039000247fc101936d040a445c01880150092010c7b68e111eea204c10d892b00c610c47a78f7b05aa1de2031d32d00d61f62021cc4b04ae0004102804500920054007936d222e020401c80610442010c7938f63102608e40a58f5326a20ee42e78f65085a10c42868b2d16ee1b144aa404380c21084625825700020814018820303da020411085af018a010c17382d500c6253c58a87b704261ccc37486ed0eb21bec394847b1a6a44dc54a406384ae08140228049002a003c9b6911723fe00e46fe85bf10260ed411c877716823802021c061084200046258257040a0114024801500624db488b820323fe020401c82210b5e0314021894f162a1f643db87330e6a1d643d1847b1026052c031824500d70c341838b3680c74db42aa8be7039607b41a383b900c616142c98d01126202c44a4406380d631dc79489d1047a10dc09a86f90d99010e2108e051bfa384c63985850216383c9958e0708622cb44e4830916ed0006040803900c208840008f6d01b6037403180ab01be0f14021826d03fa3d7a10dc411269d07f618c831b17fe09cc1a9895102fa42da06fc0db1c2203742df85af018a10bc65c8c271256104420f840d1f1613f4985828a8157279c78c8f4e80c702040008f6d01b6384401185c11e3e312c798806104ae088406291171eea15dc03180ab1ef6451c044932b081e077c04f926306a63d7a055c4130b0e037a031cf1f1c2200d44f38f4f13a626e403182f3225a1a7a000c0810072018462582210b5e031406d85bf01ba02ac7938c510b0a08e47a980011ede07f410d842f1972309c10e826f0822108c2068f6b09fe13f4145c443076909be3d08476843b186430f8f6b031610ac094840c843709b47a941fd9e82457c78c400181020884625806101563c9c11c8f530b0a3c4406d8c510b82031488b8f630aee00040ef8f65082e037a0efd1470112103c04f8e6b02530e041be82b11801000678880351e82457c57889d313720b0418581fd25b20002055c0dd0072095c2d780c5084204a40ef894f0f6e10bc39887330e6a0f241e280430e021cf43ac87a3002a11ec2aa80ab06320c6c5ff85eb056209cc1da87771e56164c30c89510c2e3c947ab84e900fe0ff2055cb4315e202ac7918f51013e161411c810b0b263cfc7a6861903260e041be82bb1e660a1418e8137236a3d220efc0db0b5e37f470985850472042c7008e0f0316086c0ef826d184e10ac5b1421b879624641e241298842036c2d780c5222e04a44a787b717f22c5439887330e6a1a4438087590f4611ec2aa821b06320c6c5f3821d0516161411c859317ce09bc4128f610c3e4cac7ae428b9e523cbc9cb910684df0a1416082b1056e2ffc2728f891d4a4c8479d421d843a3c6c1588bff09c9091679182391e7d087678582391e1d086e210821b041e3c8c7a88d7d0b0a042c99a421b88423c2c7908f131e1a1614085843116563c742158f14825310847028dfd1bf6161406f8e072656383c709810b8c3e42e206fc07f08621a4c1a8408180c2312c12b82210b5e03140858129010207b4101936d040a283488b800f0062005402480450b7e204c06f82d5076a1ddc5a0942b043608d47fd8ffd082610c43ad931a84373fb4835824520d9037e06280df2086310c84a40df84ae4db406280df257208440fbcfe5046a40d206fd11703da28342d780c507724d44208931b265a1ccc1088759209211dc21885cf20990206094810b00c2312c11080c501ae037406f81f701023fd47e19095046a27d41569067050a2dac77a41f79896088406281f7182e1a820fbc0c5044209ba06fc0df018a0884085812901ba01444f389d3137207dc7e1904305fe27d20fbc22104ae01444f38993018a086c61381f7071e2d0c1e58bfb00624cb420890bf27d507de57889ad1f6207dc95c421b879200c495c40df818a0884625810b025200840ed806104ae445c7e3828b0db241fc7fa8fc3074208344c980631392087410d869f08621a3c4da86e32106037c6118089081e0b047ea8c008db309bc350820d1b8226e499683590822104c8a3906c8d433e6c11a8fb884df0c6c14282b1056e37047d08eb31fa61724137922c85173f1c010805113ce274c03189b90d3e1a9435086e30e761b64145907f1f86410c1798c2285171edc9c9841108260bfc8a3904c8253042c0308c4b04ae08842d780c5025208d414581ed23fe) (ReplayFast.packedGroup 6 0x65e66e8a1e831b04ac0ac416d860e0bbc446400180021a4a033c92d06c62a2a01cc363123500060008a3f00724a3c0d483470002019c29a8c410c2637aa033c039251a12ec0d48347000215e418485fd00ce05b4272851f00ba07243a7838b01fe1c9c35e86eb0f82051c10a811d03da29dc9d78deb0be6176c23b82be82db15e401c80010612019c2fe928d09764a3c28685c1035205a48f6889703920e2c393872b0d7a1bac3e0872102da29645458a8300ba17c42f9874f028e085c32292fd032d05b60e4838b0e4e1af41a78a4f00ba051c08e8a35071a056c409406780024a3426a85fd112e07241c587270f8229dc9428a6e80731b640d48347000215ec01c818d00ce15e416e816d0a1a45d44a381ef8c2631020b6c3470c71019e01c80670b8206a41a391410af6000412b857905ba1bb41048a0b14a62a1c2c3805d0cf21dc451686390a6e362420393b914c24cbc8a140398af606a4000803909ca18b428f805d099619fc183874f22ea35340b684530e9a24bc491892523be24a201cc001007206362bc83088073074c2bd81a9068e000412b857905ba17f435d81c907161c9c37587c1031a282c52981ef15122a1c374805d274e0d741a78215145a287c51b80391ad1063600085790bfa06a42bd82dd0d7607241c587270d7a074c12b91750412353405c91170e9a4db43a3818d07860c642f584168e8f02e40e983cb013e012c17c87468e9b117c28d8a588df70c1c6a646ed9136224444a84531a9908263768d4c831b07240e981a9068e095c00080b9222e0f0c9b68b430df6051c988805d01fe08240c646fb823a047c17c93d9145d1bb604f93b88dd3294c544805d06ba19cc1a7874f143e28dc07f8d288d77226c8ba809f0d751b660008a3e8d77228428d88928c5b4eec544410f821a043c00d4039812a026c0be80388bfb19e43398a8a8b0f161c12b8001150e282c44d8a7d0bfa19e40e485e107161c9c391876b0f821bec9348841076234d488b8a6a8bfb2a1c44d8a7d0cf2072409092068a3f22841b1886a89cb29641b18920871f0d741ad892e83df0e3c50681ef145906a600081a9130d087e7008b8f1cad06a606d8579043e06a412b80010b5e0c2481a902f1c8a2b7c815802308420eac39a87a3074a448c7ed809320590bfe17f8211041e3c3a17fce010416385a10fc57b01b615e417381a904ae000417f81ed26da445c414821e85ff15e42bd82dd06320e3c06d81a91f1a1d341da8319071e0c6c27384e3251e075c5ff812d04ea09cc1ed88130a0205f40b342dd800212ec946851e84df37bc756820d1d3d087e52b8a39140a293433c8d3522960e5a104c50d09c9077e5088a232756246a0d4c1a90d2506c639387c1250906a606d85bf0af20bfc0d8800104ae0c24137821f05ba082404f814b07020de4905838902ca21c42ed85eb0b0e06a42fe936703be2a1a2feca41111e1aec48f42dda68a17f416e93631025087e13782ff0b7e15e412b8001013e0e041bc920b07124e6c2ed8309043e18b4286919e8d8b37941c045fd941a1ba4107820b17f90bfe349857900020c2417f45cf87b23d8a17fc26f0af215ec0d882ff0b9e4a3490586c509c5173e000851f28190bfe12b820301b609bc208857b036200042d782ff251e482c919837d149e0c7459a809d25a23efc4e085fd15b6392451983a485ff06c42bc857b01b6095c10184e700024a3428f84b084df15e40d882570002036c137838f05fe000412b81b10af2036c137830916861b344e089e70b0e10842e78a650bc2297a137c30904061b6413742ff81ba0bfa316c62d23361f1c44746e9941a302c1068c808db327044f384210d9b457c72346c5a76a3782349c001130d0c261848a47060e227a184c309061a223a316ca4723362a1a28fcb29284249c2137ca0714762994514826f1125137695a81ea85e3260443982f112f90b2e108820b1c3908be2f584dc843f290c505898b145a2a1c0f782ca83630cac10f8149045e0c641c781b10a3e17ac317857b251e139a28fc57b09c508be30181b08353287c50e891b0a2606a20efca47125a2a0433f8513245d06c628f928d10e2087c341861905ce000412b857906360c641428149056e0ac41c786930b0e06c432c857b0c5a08bc30886c5222e1b340ef842c8d9b4ee42038eff1efe429c8528c3f21391b169b693bf079506c631881030a1a176c0d8936722ea2a1a28fc21f09ff0ddc195c5790635087e2bd8257043e0cac1c084ff251e4a3429385790632138c2f58b2726da1f84a00820489ff15ec2bc84e7043e15e418c832b07020ac42bd82e704ae1a4c2c38001149e28fc53984ff1a9a4cec93b91df0a3e29b2272ca3922ea294a195c09f043f0cac2bc8319071e0c6c06d857b04ae087c27281d709c617ac17f8b268d43296451c8921123a2942272c57b01b615e419584e7043f0c64160831b05620adc142825700024a3434988dd043e095c6138093025244f2195c57906360ac415b82850632036c2bd832b09ca17ac593825703a60e3c17f432b84ae4a3434988dd251a0b04000832b043f4ee47bf90a91d0a3bfc80f93210042087a195c1d3071e095c05c8c27222e4db4195817b0886105a34fc88f00ba2602272c8f709c91a4e89c8bfe8b9f224c51d8ec714c9161e00084bb251a226227fd33d147d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6e445c8ac5032e2684000865719fa23ac6ca837a91d7132c02e8aeb23822bb245cc8b90be92306265805d151222fe72a8e510c3e394a45cc279115633f432f81e31ea23d347a7861f262d22ae4e584e590fe132c4f6427989ca09e243ec4cb15d921ee18082eb117222fc25e88c0905f00041a3882f0e9a21ec6248d95060e2afc2c68abc90f7268c4d28d73133520be41790b090ab3a6c706482f80020e04417830105f61dc42c688d0905f000404f894e9047132c1838aba86f70dec1c0815b03a600044f38553040e081405b81a905b2367c98c44e599fa197c27281b8903b1634406c1d10b465072272c259016e06a41c080950136433435d41b9904620340dc894909ca208c40689091039208e171880d83721eea3efcdff1c8a08ec72947bb8af2098231ace8f1cc208ec706427984f20cd6343826084f3457467e83d30d7506e600081b90b01077e6508f5b053e3e220dcc33519fa18d413c809d013e06e43b6819703bd1db6803838f21a610564178f3e83730cd404f809d04f2000467e86350cae037406b825903721eec3ef8415116a2bb44d386d9159510563b6841523d61c523efcf4d206608ec82e47bb903a244c3e38e4513b63cfc1f181e310f51a4e445897b00ba284a13cc00119fa18d432b83350e9e1d3404e809f012e09e434980dd01ae06e460893731b2a08ec50146938e9a268404f809d0e9e037406b81b900024dd4608821104762cc46ca4279a00e037406b82590f7603e413f85e904f2481219ac335101a1a4c4a4882309cb1f7c2724823903a2154a1381e306b23cfa40ecf4b20620aa482d480d866a0b8a3ddc0f905011a4e0008581066b1a4c3a7894900021d3c2118a3b1496298c530833524411d3e48588f70e9d1a4e8ae8cfd0d261eec5f282610d0e18141e985e704fe401c21188228f77108c19a84e59e9640c411d9058866b0cd44558ac109962b4a19ac657200e037406b80f9084609fc14084e5168639e419a90d1068644f2349d15d19fa21f4000868717ca18141e9827f0bce46343499007103a265c231805b1d0a1eec262880c90fb1d3443e862da6e6304411d862c90fb18e46088bad12a2132c4b288eb10f9259631c93731822078c5f54951975a132c6ca494f93c227fa441c883144113962728b6492931fb46ff8e451c9e39541548196926b50dc1c590bb17c1190649a8b7c87230e4412cc64104b113961e784e490ef3e2479d854d1d49103e20784c110ed251e0008580928b0e3c50c49438c262fa2497c92f125b036c039434f925a0d3c6108b54927b132c4564935a2ea2cba499cb2f17060d8c4ab488788423dfa411c887104524c615494148eff1dfc7ac492f8af610e2496d2cb069d20d6462860f11f9117641a845d167524ae8448b8f1f01047e08f8b029253113c5d944c796962d4c26388ca924b423414b901492472cf45d1835d159d24862bf826086b70d6c55a893506c62b52320c00104b50da607c816085230a44320435b86b62d141b4894a86b70d6c4b2482390462ad44558ad115a62e244cf491f907a29e451f8363124d246e5d8836112332f548a88bc6922b13045df490da74218ea43bcc9f178d1a6e0c0817b019103e607a80f8886f10dc34d42e990ee0ba443c48f9860226aa475c8eb11f1242e508888b060e25ea47cc8ab060e2ad247bc30105f6223a305d1450c1523b618082fb05d622da475c30105f62322471c489186123865cf846b16c5237e47088df11f2114c48541018202051244cc44b11311d3e9af88728e9b1d34518874f156521d656b8ae108b22b8a171c2e310ea238c18593da91c732944e1436b86d60d7c55f460b8202182a463c8c70125235e32392148c6b1a0431a48d597de040a178c5e924f905b60b682f08be3291444e83071319139627285f111d9234e47484cb1739231e93290e482db05b451382f5111d22ee15f8c25057511c6531847114c122667058b668d771aec32e8af505ea232a44ac36316111a4e34989ae869f25144ba834f129922364b7896b098221ba035c06b1e310d0613983411113196411e488795a204844554223a54a088a3cac44f0f29145628a90d4887f115c21f4883a7ce4d0a1c7c913071d19562658654873b009c1ce486b8a2a3062434c67d235d14a63428528904b10ac6c74171860e05c23ecc67522f9191633e8da2848f131c123451f8a3e19144b742a7854e0aa476e4309861227e23ebc7d70842319a3ebd04d08264152374cb9d1726116c428442388461ba23e3c7d725211e8615d8193057d1a4e57986928ee30bec18088d48e9f0c1c45447478ee21d3a211c747083e108c821477993e226f4185887e8eef20a448a4771921a1d6e183830d16b51d3e4df89fb061622123a6ca3113391d1e82a903b084a414a376d035205e108481546e9a0ba4104210905281f303e406446d98996017472746bb936221fa349c8c905de22ea32ec30705de22f2322c52117a90e6633983988c5b419457f8e608be313145d24587a19e12d229ac34d162d147e2aa926f09e1139646b84bd099623aa23bc51b1771105e9de889f27b6291a01cca2300722842182c89114ae296451c830514250e3e1c793cb1491077e0ef8a1e880f3ed47ac820d1cb90f0e01792c8871b154c10242dd8c423a2a12bc0950136006a104c51f111d06a61c0865d06f5) (ReplayFast.packedGroup 6 0x1d1e11c823b1e45058601180271bd9044e0898161057e065a319c8ef0b1a23ca089c161032e044c0c7930886f708c47a282db938e4c22089c2db0c66044c0a0819704c2197c0a4837a85b7468c0cb81610c660aec2c0811302821b6416d837ba6ca19ec48288cb03a20dea16dc391032e0dcc12c826104a2037407c83f10506013416d82d90c5e0f6c211927d26ca02743b888f08c6718cc8ae865f84b2098406b825484b7096c0c0817b04c2094404d8095186d18ce0b0811302820e440cb82bb19fa45740c9863304b606040bd826104a203e42a982568cb322ec103419397d2098487581931025153e2a792bc8c672414465890116be21c41bd44d1805e25a2251c391077105860a086d9072200bc1dc818702f205fc12c8261016e025461b816087734f1491180ef01da204c92841f783ee3d3a17ac96d0cb233e210dc185005e01d41c8821a83e30e440c44113832e128c0a084cd032e044c9b282f503e22f6a17ac67b039613341bd8b5283e30e440c4863902e30ae407891028227065c17a82b901e200bc0b881410db20e440cb81130fba2d7c12c826103e202ec0e9809502b205e486786b085eb065c36c8171030a00bc089c13102260bd462989e7123216347d34189830a00bc61e811301ae03740aa417181fe050426081cb0db2065c67c86810cb2179c8cf86330a1a06241a38373111a2d2c58e814f02e107c626081cb12323e9c1bd8b4a82c327042ab88811e99050647f81410db205845e2936517aa16343ad8391032e128c268934b13ce394c0f884b3040e43ac02b825101e6003c00a885f0772044a297c089085913464f390351e9e07c412582351fc9128e09e84ed09a208dc0c7918082c30504251858107e2065c15f802f032e0afc15c80f10c7214bc0b044a38282065c1bb83730e8e128c268c13d09da08dc984918089470e44130821b81ba035c10d4161832e0ae45e283c121f646c40b0825886ab4c2412a413d827a2f7a17ad2230226005c1788206828323fc32f86d9032e128c183814105ea0d52251c65f09464c5c36c8bd10b1a394c02e8b7c89471b642518307169d0d562688b5d16b22bdc2c6910b04e604f415a8b0f06aa3992268c3071761128e1e7865f0bda128c5ef8753092a13445e847539f4e16345ea44a3879e197c0cb84a3092a2f441e785ed09a32f54268858d0ee61cdc3a944a38bda3e9c14289191236163481a8e5320be410c15a84a30b9240323eec09f04c1197e0cb8cf90bce3e9c32c865f12da14341bb8373176219f44468963163d1d4e7298fdf20851b66758857d11550dee1b0837a8d0f1ca43d69236882f457423c41b9848609620cbc1b90af6065a181c2a9205d09e6445889f10e6105c45085d104f106e60dc8303082e1a640dc939b06070c0c4568687037234e434c81b90606257457243038d0e06e436c87531a720c0c48747538db206e49b286988db31b640dc82e28db31a1c0f186990db206e40cb875304b223fc7a3871b0c6e3eea3b8cba71192346c31b88e68ea71a6436c81b912051b6636c8687099a078c2768261022a027c7a7858f17391d3606b81108db31a1c0f184ef0d0e078c0dc811504c2027c7a7858f17411a1e0dc82e30d3206e47584643876248ea306c58d13e50ba647c82e889cb021c118c24f046112f67f09055046e3d1a1bdd1370e521eb439287a50b1a48dc73b855724990bbe476837b114e0bbc452437b860e0bd4555432584221d4a17ecf2f04723d6a175c88b00ae201a165c2cb10a909e672a81df99623d420dcc57d032d06a66d38bb2832f06a40cb874f0d3106a62fa8197832e0b8c3f78197835226840d484e5064a065c28682790372221430688788373139419281a904f206e402c82fd03be457467e88f910022fa4417427984f221fa0d4c4e5064a06a41758643116212f4000837a897b22cc25e846b0caf08447bf464380ba12f670682cb189208dc8718e3085d7208c43e41a98cae457467e84e5064a065c28681e30352077c3ee91c51d4906a618082fb05d61a1c46784bd0d021dc41b3830105f623440d4916d0fe10bae08183d310f506a618081e305d60bec46888b7119a2fa45a18e79025a1dc432183670b1a06a47af460d86b2466a302c4b3180d13963a68325864a1a6219ac00110410c9619a84e506490cd619281970a1a33f48ae86570c0a0cd40f188b1100a179c0818687114e1b6423587ce8c0b132c02e8dff03c62b82192c9cb158a236c0f18dff0cae33f40cb84ef00ae0c9400083b51092179c2608844864b078c1928b3306b2471479f432583c6130412c83250bce181434091d70c1a3cfa192cb87064a0d646d78f3f16de062493290b3079512ce87d90c921d612ca440ce51041a3eba43ec93d11611b6657586d9116521ee2f3887a900b12f426588ae84f30bf426589be832f065c13c87ef92121a620f8c1f104050cd619a8dfe86f71fbc9ca846d1d0909e60cb82e283733a441518e0c832f09e434c827919fa197c0cb880503720dec43e882111522b2c02b88be90fb4e5472a8e511ca6187c43e88b4900b1fb472a8e511ca6187c52c8991118222821bdccfd0cbe06e40f18f511bfe3d347a7861f11ca0cd61f18f46837306e419a89cc837333f432f81b9110a12f444083358bce0cd430241b9899620144fe8059117d065e67e865f04f2)) (q (ReplayFast.packedGroup 6 0x39541568dec832f1de453f88cb061a2d4a0b6c40900e904f643f89f1137a245c4d089eb13e619e436589370c1504463938057249d04164218b7d08b62db2074c2ef05d2265a063c62119cd023e95a81e680eb1f5c821903920750136029808f0d1207f40268053011e00040cb404d80a6023c34481fd011e014c2998259009a01d40008ddf0fda041409985270346031c0b680e91ada08049f684b30796363435040c79c9e392c72383dd149d023e02680750b0200043f68309278e393a026c053009a3ddc490404d80a601d418483f104b20e44063857b04c21a640eb9283076e179405b8653011e083c12a90c9009a044404a89d4822304f4614811104e20ae209ec2bf04b61bb4104838f110604f212dc89306b6276a107c075018e0984047864f04b202dc02981d706121a641c880871b3e4c24107809b02fa430c17c90cd000a0da2107c07506124fac14782bf04f204f44ed838f1105023e1c8805323fa023a0fed28304c1065e63180a680eb01d40298ca70f7506262568b8480eb01d4063c05303121604000868b0b7e377c89f90ef267e34bc0d2825902664dfc1be8c3d1176063c063418980a609641c881892506035c1db85e50ca64dfc0c5837d07e20ee445d818f185506262bd826081f3061c053407580ea014c12c80b703ae00041c892830ca2194c2b281891916026c04a817d186e0afc32f92050466430c07c827e831301d402980012506194c32786510722023c163818905c61f2c9c79309057e0ae432f802f041d0626029839100ea023c12c81d70002159494186850d3214fc9f482bf03120b1c043824b0466152413f8b43098e0b8449b86ec831307dc0fe828b12263652047c05304b202dc0eb856525061a143288097013a149c1dc896905c61db434c808f098e24dc4ed88ac811f311c248858680eb014c03a864b04c101d603a8053011e14c4053407587220ee403a408f9bbe098203ac07511861de44ed887e80eb096415f82e31a5e01d40478a91010101d63ef8c0900ea0a2c0fe890706be10c203ac7df00ea092c00e89e713821b341d5873b107a1a944ed8f3f17da3e92089c5a9000232e492840c7840e0952032c3c1009d014e06380650312044c0cb825b0b024574142827b20a23a1485390870fda008c20b86e7076242a47bf82110692260c4c58873131a1b6c02981cb27ca04d49d287a30f1e1eb42dd86490b42167c2d2923b0dea26247e484b30d3e09a49f8914f07ed09ee0c4825b018e019434c827b05960c1c51c85f108d6290a165c983131611ac4c6427b91362244235889c84b7031c032818900021fb472785790611044e13d806504b6000416590511d0a3dfc10889831b1a4e6408983c48597019452a89d710b601749cc83c50226393a13dc06504b6000443988df20a2195c742425b8fda189c74241898afa06220c9c81304c10626063806506121a620a0c4490183030410240c780ca031c2fa4113968605b2063c57d00ca4e6a047c2cb09610196089819700ca438c047825b04f602040c4819280cb065c089825b011e1a6413d814100ca4dcc0638e8f046e38c4984832905b5031e0cb825b011e044c0a0869900ca4dcc16582850042304411b81e9018e3fcc36b8fc125a24c24371803504860ca40fc82c3202d031e14282cb27261b7c35183df04f608dc13080c51a2a3ffc8cc80c7010e0f0c77f40c7813e025c1dc837a80cb0b2c14280651c1a3a3c73780c71f55019614280651ed242447e08237006a27d47f98cd1018a021c96f8ef280cb0b2c14280651f5610440638fd113ea209c0628aa905eb061405340c7868e163c212895e80cb3e1c4438f1b006a008c16587b7265a1cc439d80c50dc61a9412e8065048613b40fc82b5018d050634c83250c6a18b417a82cb050a0504208894f04c23f447c380c513e90c961aa8f6882830b2c1428fab1e3639d49b5408f84b61604089827b032e1a6427783f1011e02040a083250ef105060628581079e38347b48f871efe008c1d584210e621c040a082cb26d63c6a0a0c58107e2037406b827b219201348d182c10282277c43b809d04ea083a047c0dd01ae438c984818f0f960a3c4bf808f000913be12d8260864b0c94624435589de424217ec5ad0aad096e2bc857b06aa438c000811304f617042df8d7b0102096c12c806b040236341e590d10bd643ec60d849281030bf4040823b046e3faa17ec2fd1f0d155e061825486ab09642d5857b0002044c13d8197050a196403587cb06aa36345a1855727fa09540478bfa8cb330b432c435580d61f2c6c6897f0aae0d5232cce4f1e9612c481f8fab07be41422abcb4322a913be11d906489a3095412c42f1a53210b20fec13d230208dc277411383fa044c2bd890885b70aec0c482b884b7081c875820304a21a6c69741fd8af2044a0cac013266d0556007819482830ad40178155221626cc00d40f585761e841418013003203d440980a082271b64089814103f9083e3e5826104b2080416c80dd0fa107f653f92808283065c0fe811302821b6415f825b05b6061c10742db89a20afa12dc1fd04b2065c15c82bf005e044c1c8826101ba1aec10082d907b60bc20fec197072233f48ae81f103260b6c32f41938576457467e819304b619640248d2f03fa204a107d38d0aae083c707820b1c3d083e108820f1e39) (ReplayFast.packedGroup 6 0xa1481286030df90f661ec856381b614461f6802b00dd0f660488fa320363cf47659023125e390c10683d9203200941d687310dc606e4577419380824b72048c0912576390a048c25904963f6479e9029046e02440c9858120320f3c37e9023050a412a0c9c25920523cf4010824b1fb2161411b85af204609ec80c409184b2092c7ec8f3d205208dc04880010afe1fb2048c2590e7e43b469182532052064c3019025037617fc2fc8f3d0042092c7ec8585046e090c2be901907c2024480e87af0de24d52048c0910a0a10442158a510fb6158c813851114a5064e69181928e7f09641258fd92576390c8148f3d201e0844010823703ce1b7c39c8f3d0042408c80c83df07551c660c2874d26711bf618d82e3201d09ee21083df04f50f5e015937b220a156c1eb46f38aa6081a376d2fd1d151b661288c368da321442368b9c80e701cc009450b846a283a224c8db16fe360459743c38a160f0c5be4317862e1122335c4cb0cd51b3600080728d970c1c1c545358242131470d444989aa0ef4292853508911aee2d1844f10a511ce185847281a7071c02c84cf0cf20c2c96680d2819b02bc06646b187663be2350c67b08b247343ec4317877a194c33084d51691045e95390fb062e314c08b43b9830e0ee234fc8d316c50c569c2831481d303a4171441da116420420e90888d331094676466d80e60132332c42506e9159e295856684fb040c168827c8b9b17343a581f30da1197e14c932485070c6454c82828cb326044c788730482262a32bc2d30e3217c228fd36d0a3d194632493328c970d7c4ab404b809604ba319c0011222000431942db85b6040a316cbb5089a2f42285cb2f0f9e2df21e6cbff079906be2858f668123024431681ae8c831d84885433b835e0cec9844635a00608dc7c2462d8a0a1032305cb63149e163c5bf45f5955e19022f8c25317b90e3e4ad895908ca254a01cc38f00710dae2128cfe80730dac01c45cf91760e022ddcc0705fa0f12033c06706c20d7c4bc40a9872202a22d0d11d05a21522218c19b01950e6611b8fe686d70dac21840bd86c20e6200bc00f002e02f22cfc7eb10d9165e2cb885f08a22eca2cbc44d08ce215a2c9cfad0a1e146c5e744698d6206d2006c3dd0019112e28c846882db05b49a644178896105a21fc4c5087d157e33992e0824f049c47144d383a62752238c1cb0cd911a60e4877a8217109408544438cca110a20acb4716a232fc5a740bd877e02f218ac23102050c167a38b8f20750aae1828b9685270a4c08142a7921a0bf214fc471053e119c2328818854b1bf418a429f902e11a4542429d854e134c14e82a51d3d0a7614f829d1d510a9e20a82a71ea20aac74e43038606337c14f82a31eb10c0e66f83031e8d134e150829b05463bba1a6d41b0fea20c41a687fc818318ec9b680c088df11bc26940bd817a11222abc9251ecd14ee96281e48a6b069487745338d0a473a1e3c005078d0cfe1398889067d147e5ff83c489e3178425844d389a6212c2348465109113be3f5940a891b157c46a44458046009c6f443c387862e0a20bc8d9113211945ba40c181821112172ca71022e433407882e486af123420b8895063a0d5c24640bd817a43c2276ce8b041a3f3a269c46f217a2da2259cf671f7a083473644b18cea4ca461944ada58a07aa252cddd063111ce2558d54878f136c26b83c6885f2e0c4ab851916f5105e29a8b388813168c5dc43c38a222dea1bdc8db1396015c421436988c216da1adc51f09e10d5693290c905f90c963bf89311f0a0aac751427b84f6165a149c33705260a0a182c42f1616252a177c95908b62552104c5910bad069e9a9859a8117022c29d419f846e3af20b6c16d0b9e380a0b6c3d107be38120b0c3db24a104f6078828081eb25345a6851916a901d63fd885d0a32218a029c61f04b5004e2bc8012803b3b942108eec8027065c029801308221a2c00080a723da01d40b693a10b52155c12c4013802600040538053229a492c99f8187057e4d6c4919036802700742d480532466044c28480011972028400984911a5e013412c84bb0c76155c932918707d20f2c252831d071212540cf818f270a0cdc09e829116c100760299233003a0004697804d231212ec2df825901ea0584298912b0c260de431c4161870204f459a8adf269208ec4a2413da6fa0c1481b8f510476417a07ac05324660134345800109aa0bbc02983cf246604542aa80010b5e10ac2938531070204f436689e7138205841d387330eb211cc23d8d7d01ea078c1c781a7205903d61c08a19115a015c3ef401d80a648cc0008d2f009a462425d868b0b7e0e4412c857b09c62d0c00e842d0ad202240d280a104aa004c26984a1092500760299233077216fc14280010b5e10ac15f82bb01ea0d1c196818f04ee067c12a85db017600741928b3515b64d2473f823704110c96597884323b22e02177c42d0ad202240d280a104aa004c24784d285d348d405342e191424f4c52442db866e185a058c21d0161014e2bc805285971614104425b84b60eba163c18701450a3e2d48cb885171cfc59940538af6139c029427ba22a0ea2138c271138a0d644d3427994c2296c22d880e84e30d9c1b0899a81eb0ee407a425ba22a164a107c023005237fa0fbc1f70e8e0a2a074c6f301d1082689481ea83fb))) (q (q (ReplayFast.packedGroup 6 0xd1c2bc81971e8a093c0f681110a4a1fcc48188cb10fe13bc02d8ba88a4b065c29288611072200c277805d1751149602c84310dde1cac10a8d85137910c602c86bf0d5e10c492e411191b6210c59789cb02223612186c00112e225cc48b886f061a19d44a681c90c6a1c9c3e0928512d619044b785250be6192473b877d0d4f00044b883b70d4e25d2292c86f122e0c3400089710cea18d439387c1250a25ac0e484bb099e4a0c1db89570a4a25d44b385a31cee1a9e2c689268c8325cc4378917061a00044b88675129a18d439387c1250a25ac266846b08b211943538dc712ae259c4b0831b127e0ef405c941f0c811a9e437830b099a072c2aa800112e21a8491091750482259c4ab846517ea02e42de896102920ffc609459f967a2d542c58b508a17142c8a2859e8733010406d91a4847308e411d82351d7d08e675382391d3100ce1cc9440803f172400f8c35237e48b430e861b0e621cec35b80328cbf108472e439d85820c62193c027186900ce1ce8939037e1c0432f814f0a9a03940f08027073e1f5438b83270d4e00cc03c868e8e2f357438b474d89d212423a5d0c904b2093c1aa93f68e7f398474886211d1d047e090811e8e33424431090928d4f1a9c3e4939e83531f3c0d44715920223d44658daf11fd15260e181528127461c049854916e11bf63b187010b9220aa1ccc6fd04760e6237ecf2704723d4a365c45926c1018e0318f82833f3c040cf8ea284f709ec751801f1c111a766c681b68d33072c35046778f3a44422c8c7670eba1b843da81eb0b2227da104c2ad0b8e1c1c3b3875d0dc21ed410487868caf1b743ce86df004a0ab42e3876524010ee61c883b88c6b0724365453d88421a620c4c1a30311011602289a8814300bc050817f072214f21a0cce3068118b689b8934881f1554207415983a605620b0c39102c1014e2128052831306cc0c4445b88ce1194410800115910cd65638ac30e2a116c19a45f78c5a1194494450b837e07040e187f088a304b418c43a994d216345dc43318c6a42ba13dc021004a37d2118c2310cee19e45994231972219fc59b40dd869a25dc2368356806f3aa401b8f071e123bdc13d892f1bf20f8406e8231252a1cfc75a8261018a02aa118cef708a23c2201bc3311e063c2477b871907520eac398869104623bf413d8ea9046e3b0428583e91df60d4401b8eb5018a4362285cef71e061c64784892f1bf20cc475480dd046e3b0411d8eef08423eac13d81911dba142c98443a99dee008c37e43319e123bdc78184210e3224bc6fc83311d5108c67848ef71e06108438c827b04620fa40c886571d524a5476e8f091dee108438c8ea91f5608dc2fb42319e063bec754892f1bf23c2477b84210e32037494a823704623b041d485a71d690cc694a80dd841a084406e40379e123bdc2108719125e37e401b8ea901560cc406eceb501ba3b7232bc92f1bf2195c75443d587aa2bbc34e87b68caf09ec10881911db908c611b82311d81142e1448329012109ee7818ea9125e37e477b80231e121c641d5873b0dc2108413d81e70e7e1d2a13dc92f1bf209ec76e82111d5109ee4978df901ba3ad41068ea881bb24bc6fc82590496037476085af1e063c242c28ea900421cfc13d8ef681bb03744978df904963b047848ea900421d3478140dd9e1209644978df918da090c12582510a163b042c28ea9004208dc11287630dae07ac1428c690522098406e831b062617fc32b450b84963b0412890ed04864c7c75487531dde0af458c850a8ea724bc6fc8ea9004231b434d83791e120a142c2823703d6459c112474d846e1614876831d04b2094498f8091063e1d342108ef68e9b31b4777869b06f20df4142861923e607aa118c02118da08ec777808721c64e1412c82311d6a06ec121820d15de1b8c36b81e9050a0c6a3a5cdf91d6a004c10687479f560a14195473f846e438c760471987be1bf64978df88bef0a741448ec115620242228c4211e050ea676e802907521cc4371820b252a3eac6118237050a0a7414482c11d8230e40484071805601c21b6c78508ae11b456c433b830e18e219bc0f32555093e13082590b5609520c7c66f0cfa0db2084c027021245dc1d740e989d24fb2045c0e9000206444a38087254a1a242fb823102064c2419b90e305be022a074c0010b02135c2fb81910d12075c06d839108a24c241dc90e325a2021c0c7824f062a040c19d829d066e2fec074882902da303411d8a1888a300045928580811700042c08689239e00040c885810bee0e4434481d709ae022c18a82330772063c14e8ac4889b093412c427984f2114440b844d10211146228846714d50ce629087a68457096419c822b04e6198432d93828de318dc62d433184224cb2045c331011509fe168827e883f13348ba441380ba072433e8ba90d950fb64218b6308ce2df219cc019002208ac2e94203a1da204c16682030672094c0dd831887b30f84667411980420a8c10881e881230fb406290191e7a02447d19023125e390c1ef8035041a0f646e0932d050a104420f8119204d0fb60488fa3125e390c79e820d07b2408c691901907be104c7d59295050a1c64809823b205101be06d83ed00dd104e811841f0826409c412901c87b30f64721901901223e8c01a8f3d041a3b2c81183df0f7e3344667813b201e) (ReplayFast.packedGroup 6 0x2c8c4b9833917b502ae2c7836881170f9c54b808b147e2d4c171800116a2232c055810125022d3c0e5825d165e027c59e84650b1e11c431b8414820302ac5a982e300022d4455b914d16aa17442c6831b20bd02ae171800116a22adc465894d022a494c1b280ab07020de4080920b167a163c2948b4d0a2e34fc36386f900d226f2080c8cb129a06fc0008b5116a619d49408b4f0f1614745de8b3d02ca47d43508b46811702dc0008b51156e232c51f8301129a0454929836501560e041bc861301162d3c0808b2f038a2c4c23285ad0c6e2cf45f48bb1218e2bd45de82ed27c107160008b51169e19ec309868106ca232c2458b4d038a040c5f485e715ea2ec48e141c58d0200045a8859d038a39ac59e4101837e132c23593a50f1a1af408089bc811700045a88f7724162cbc59e8461011630545a38b2f16960f143584301947e00045a88ab703a60c045a78f770d124f448a68b2f167a2d542cf84610cde0d9c0458b470b4616e48b887b1169a1d540ae852b0ace135c1e38b4b076641fc84d841908750c0651f8ab70602027c59e848508e300045a8858f08ca232c0e5855516962ec40908471082a192427d448580022d4451f80b7013e2cf42c7846501b6232c0e5855503a6136431b804d168e0c4c2d1812d1d9203240ae881e860300045a8867b11962cbc23587830f1a1bac4de805d0602078c10b410180ba0c0408043e7890a2d4c54b84b1098e28fc7bb8b2f00022d443178b550b1a022c5a383e7182a2d2a1f3c00116a211541f3408b9eee1a2460a928324ca022c2dd462f9eee00045a8814924162cf42c7862f182a111c9328529274216ea317cf77165e00045a8920b167a11845a38c1516960f9e1d9800116a2232c2db87ab0e8a0f9c02e89bc898f12145a988cb152e12c40008b51169e072c2638b4716264772263c4c7169d13ee3219264898f16b40008b51119611e41d8857d165e19544de44b1919612c45a784cb0afa2cba258c4bb194d12162f68a97128e00045a886750bda232c24284c7169617840cb92851b4a1f141d887ad09f62d3c9328b470fb228fc2d1844f09622cf42c6920b16a913ee465800116a219d46d283b10aaa49943174485816e18dc31885ed063204b431781d70bf613549d4856501921a1424290fb07b60f040be84fb0036027429f462f80022d445a385ed0c5e232a318c5ed00022d4431b8b47119617fc317d2810d322d3a2ffc0db09aa0132185c9e9062e278a0d8cf77000225c4437894d12e60c2c33c85ff12ce0c5c4b581b11aa917fe4a6886f000225c42d18917061a31f22fdc4d5250517c6431885f107236443fd45a1922e27b44de8d9113e509f6194827c81232fc42d08037052a02422d0c2971d85070649381c30382202a09ac13502721b021c8c39126250f1e1c883c68aef0e4436c455387221bca18ac391062906361c8818c84fb0e4413e428387220a0a16dc39105b5150e1c885f0871b0e441c6448d872212320c1c391030506261c8818882b30e440ac453d87221a6a292c3910c5d14461c88bfa89df0e445ab44d38722134a275c3910bf513261c8855288d30e4423444c18722204a002c3910009125e1c884ea89270e4424b44858722311a241c3910925105e1c8848487eb0e4424143e187220fd21edc39107b50f5e1c89254876b0e441da438787220e1a07dc39101f50a361c8828c845b0e4411641bb872206ea081c391020503261c880c887ab0e445c2428b87aa20dc14543d5851611b441d43bb872205e4087817f00090eae5e58bd916a224744b843a5982649ec9018bce86a30a8c01b42938392289213fc417000220fa137c2b706360e4415b90e30bf217fc18a801105ca0c4a09ec39101e20acc13f875f0bfe13948718293037604f413782cf17e509be1c885ff056606ec09e861307220acc078827f218204f42d082da84bb132423586508407048433f84c124e906f62128d6682830e441eb41338a7a428420c90aa807716a49328140803b3b7c00e8def25763ab412e8ee10aee00ec1018e9f02661cc434883bb092a3b941a88ee3037a00745fb8dee837b3ba43dc8ee7233a06f4776823701263ae2099c02902663bb212ec01d1bde02ac2884203803a37bc1e7892c82670eac772401d9d3e00740558260803b007477483e10046014477685af1dca013421083ab0e6a1e8c12e8eb921c609bc3a3401d80460144776801d1dca0f7c1d587350f4604cc2d7820304de438c75c825d846e0e92101c01d1dda3eac94a82371d72021c14e8603006e48940f7823283230e2498441339dda007477283df00460eac398876302663bac1019295046e3ae47d5873b0d4a1b8c055825d21b2090c756803517da0f540fc8ee105da0fa40c88ecc840701440558eed042209bc12e8ecd0486092c0c88eb907d208dc3d7926526563b8a099ceed1dca0f7c01183ab0e6a1e8c00e8051015604cc137825d04963ae401b82370c3e150a099ceed1dca0f7c00e80ab252a08dc75c813307d23b8412e90d904860f547564133832204ca0dec2910cd102ae77680ab1dca108476f40ab9dca3b7c0de83911dda036c6f787b70e761b840628e9f01563ab487180371d72046411b8ecd171e080c14841bd9dbe0f7c06d8dee82673b7c74f829d06e904463459233000204cc2989235097606f40d286310c72)) (q (ReplayFast.packedGroup 6 0x35c12c8f77032e01a463c85e5009a167429f81290cce095207bc1970cfa23a45d092851cee2e642d18637172502762c7937880d312eca1c8068812f036c7bb8197012e027c0d8891f038647c439586c9013a12ec26a80f711f650e448140f7a3e21c9c3e081c301ee2f6c2c6891d179a142473b85a3176d03de33e928500d102760eb809d0bca0134286803102e6035c05ec14b019101a625d84d526ce2f1c324858d18f1019605581450002022c4808aa303920c1c0328f7702862f5c39386790f82047c0348b9f013e0eac29385e509aa4a145e140698002047c5ec836112020c1c0e481430e4a1bdc39586c90e4e1c3c05b81d71eee2f5c191851500d208fc5e58ae3043202f44b891ed012a026c0ae852b02c6193c32980c90a0e135412a90cd01ee132409740bd86c20724290817306a602f40a58b210c0e0d14131827317762c1a08fc0011eee2f5c33c920b229a14a45cf81b11ab22f2a032c0010116240418380ab17a2019408f8d4c80cb00045e88aa30116240418380ab028a01945ec81271f4e45d4648851b013e2e7a093c145011600040558aa300ca240418386370bee2e7c04f81c5192213640ad83c100022f6405584d901160004480809f12e2027404b85e70036161c093847d08962f2a0adc0db07e101960008bd100ca2c1c08f800112020c1c89b87270f821c3c35e867f052615f45eb8be30bc62102032c00100ca047e2be936480cb0004480830717a244dc39587910e4e1c243b5867f22ea047c5da85f7173e027c4b8835f261e2f2c032814910ea4ec410181e317860abc129826317fd019628686110806000405b809f12e2036c9a291370e4e1dac35e872312022fa45eb815b1786019404e801b0912057a032c20100c9056e2a281c9070a048469e926902d610da08fc001120218dc9328bc3076249a42be8bd68157000404580ab023e24045518bd116fe0c1c2658d4d22ea114c22f8bb5173e16b47f18bcb0a26027c4b8411f811602ac0a38145023e0b9c17d865d14fe0c1c45688ff11b611ac0ad89050d0e157a0adc5e919f24fbc25d86631189051e0e881c911fd047e0558145011650dc39587290f5a047c47f88a311b60bb423585ad0b6e163c4748fe30dce027c47e83f30c7a21ba08fc08b0156051408f8a9b16fa051c6d78b6c828f2df4a1b87250f4a1cac3c885ad028e2e0c0ad8b6308ca1d048bc8d4d0a1a14745bd84bb24e606dc4ab815d024e475408d85e70d02120a0adc5ad0e4219f47f186e716f6072c0ad809f0c95072e2d686e707e63f8c5bd835503962df48ba860f24e6250c58841cb9fc6027c557415b96fa1b243c891870c26027c4ab8d51261e2b14939837312d9051e1b0843d24ce2d8c7f18b7a823f000404594370e521eb439587910e4e1f0437586bd0156051402e84130cd621a429a821703da2a845d98bc103c62b840a38bd501b6047a0a3c2fd0c76461c622861306e6072c4b68bd2823f16344f385810c063042055c145011609640eb800101560b9c17d865d14fe0c1c45685e90d12240446d811f028e1cac39487210f5a0bb42d68447182a0f4c1f992650ad213f460385bb0a1a20d498282db05bd051e2af931d120a4534437411f80020c1c4808a7f0d120e4c0e1886f229a4f44482863311d211842db87a90f4a21ac8f688fc8157047c0a380ab0392070c176886f0f664534396884f120902ae33e8001286e1ca43d682ed02b602ac5b685a3047a482c5c1858d284902aea1b87290f5a21a412380ab1725091ea1b87290f5a21a417687270f8219f490583a9182a39dc5db8649048e17ca176c8db10d223d20add4370e521eb439386bd0cfa00040ad8b6d0b4608f49058b830b1a39da11ec5a30c162d8c22785b882b721a429a8bae828f00044808b7f0392050c39386bd05da14d45e14143872a157c1af8bd9229a25c208fc0010b5a111c93283b1023e24045bf81c900ba050c5e18c1517ae4eb433c90f507162c1c39385eb025a1bac10a81ed05fa08f48c341438392048429a84c50d721af43b487270c7e127208fd265076216b422383f30cfa0bb42dd8087230e056c0e48d550e4e1af43b589470d12047c0a193d123da10320a1c9570a6a25aa08fc1c903ae1a246538569097614340a1811f16f22b140908123093a2bf42ed8ce3268a123208fc05d0a6a051c56e811d19c6047a0adc3b103ae236c47d815b10de0d7c8f887270e561dac3e087210986240c3448ca70ad212ec2868123117a17a41e9911d0c0e1e4c47e415b82b61442176c001182a1602123c1d70976133c1db8565170614341b0858d11ae31e20a2c0010116282453a8987112e19f431a830703921c9c39587290d7a1d1437587910f5a091c52782ed10d2017429a866b14d2085c5378a73182a49949e38a77076211cc1f2814508c24e02123c00114ea19f444b89870c6a1ca43d6872b0d921c9c3e081c9060e02dc12381d71eee29dc9428a6f0c6e17ec26a85ff14d21a142b283190b461434096942503061304353891f029605ca123c897060e29cc44b8001060218dc537857d048e29da180ca7314ea36bc53442ed800229d433e88970c6a1cac3c887270d7a07241838a4f0a6a19ac5378a73182a4f1c1328a7684db163c136425d84ba0d641b08ae684bb29e41ae8a18839723fc5be8645160907169b28c908203) (ReplayFast.packedGroup 6 0x3de04b8798803f025c00f40df812e435a06cc0970d9d035e04b864c81ab025c3cd40bd812e1e5a05bc185067502ae2a18318813b0fb4368845f08c6217a04dc53d06f9025e6b1809d1b7636e42a38c9b005202ac6d580b7075e1cc439e80971b3210ac04d40b7815636ac20d82871b3102ae014854708fe0364104859118ba0a5c154854b1276110204ecdbb1b7236cc6b184250a461e0439b900b1935026e27b8b9a812f106c637408b85860a246e24069839a43e2032c243002d01561f78012802f022c0008145002e26544f7887f00aa27b403289f300d20d1c1af834b122e26dc309809f13b211944b6824113e101a64f6887f039200044f7867d23de1cac3c8866b139601a44ec84650f2a157437889e280d300044f7887f13da07248f7872b0f2219ac4e587290f5a19f403489e325d24722034c09f122e27b431b91eb18b64c3c4f5406593da21fc0e4800113de19f430c83610abe1634395880d0f22278c21e866b0136272a02ac08b002e21fc0e4800113de26540a28065139601a439587290e421d443d6809713e6027448b923708c227649e8868900a902762c68361013a278c31d83f323ee27ac28489d908c2109a04ec5a308aa1f4a04bc00113de19f4905914d13b2245c6ac852913d501a62af931d13e6453448b405590fe072400089ef0cfa27c40cb84cf286e12ac393872908c21f043d689d90be6482c324805480cb022c00b887f039200044f7867d028a3ddc4f88197286e1c9c39487c10f5a4a144f4830b0bf6168c34280558c1a509200bc145011602ac0328069012e005c55088ff17aa0c1c6aa858d0e521eb402a8bb30b46509202ac8ff060e355439286f70e4e1dac5ea858d06c202dc06d83cf0c6e499431d85ad17820ec41df83f324d201544b7809509a608fc10c825480ab23fc1838d550e4a1e9439587510e421b245ea858d06c2051c0b491f717923f8c1ad8b9d0a823a4c90a862b1a7e015430491bb0851005e04b808b028a02ac0328069028e19f406f801706be374404e825901371c943d2863724ca0efc04d891922b2499c8f5891511f902760458065002e051404b80df0e521eb439287a50e561e4404e921d120a2ee41838dae813b11641d48bb90c52191ca124017812e022c0a280ab00ca01a400b80d5017a027206acaa7153e0d8440e4017812e019405581450116096406f8069028e19f406a809d0c6e005c23280d70135037e33e86350736241204dd265076218ec31b80b70e4e1cac3b587910ab2037c1ad85931732074c12b84050246026c1eb90cd1601037e04f91eb0749035e446809f22b1027606b80d5028e027431b80df06c2478c9f8840f0a363f8c8ac40df920a246437d409d81be0d84204809c81bf478c406896708ee027c5c940d78002163c06b40d5828e00042ce85ad017a035404e8dd50f2a035e2c69379013e25d204ec00106c2247c482809f060e02746f940d587522ee41b08dd4817b000423284590e06027c4b34097812e15f405540978c32022c0a280ab00ca01a40a380db0002065c31687270e521f043d68097013e02f406b80d501be11942fb86371541037e0008a9d0c6e1c0a06ac7290f5a16dc13684aa817b00040a3862d0e521eb45e98ba108ca163c06a8d4d1bae16745e28bf5176d025e045819700020514055806500d2051c31687290f5a1cac36487270f821bac30c80db012e02f406b80f70976013418c831b1f6617ac38a84cd12de0d7c31c80df06e607b458f8215029e04ec0b740f7811600040a280ab01b601940348619032e051c31687270f821ca43d680bd01ae025c39587910dd619f413284ab18664cc418686490bba177c2da8589260e2fd438a80f70fd21b2c3f140f781ee1b5436986e50f6a175c0f19227230a084a07bc1db03ba084a06bc197028e19f438d84e104ca30cc02686490bc217742ef831b0b6a1f943f382850b1215ca05ec08b032e0514055806500d2036c5528bd312e60d7c6e88ba1017a13845e2804d22ea353418d917308b205247f18bb6817b2f4c31b8daf176d025e286808b032e00040a280ab00ca01a40a3862d0e4e1f0405e80970346069407b80d717ea0ef42de8661285903de2868197028e19f40008715035217dc381830d0a5a0d7c1338151083e2f2205ec67d12062f4c4b9817722ea1f3c5728bc51b9e3eea04bc50d0116065c00081450156019403481470c5a1c9c3e080db012e013418c80bd01af1c6c8ba8c330bc22f0205ec50d028e00047d990fb035217dc38180d70a5a03ec248409780ca022c0cb8001028a02ac03481470c5a1c9c3e0867d097613848ba9331154225bc58280b706be099c09680bc80d319f47bb819700d20edc8a685330a5213540d8850d06be47c4133872702a21f045e688fd250a2efa034cf77032e036c0eb8001012e035c12c809d00d2025404d80f70202135408f8127063200c4064815704020fa405a4127897641541f4842324ca41245cc8b93086a13c208fc1870316060c0189035057e0972080c865009a00c40c140f792062e845ed81c90d7614545db8bcd24ca47b40ae852b070e193c28340698002027412c8f770cfa06c448f81c323e21c9c39287c10dee1e9411f821901ee1e546ac806902022edc5e681650c2a0d0c122835480d3036c48f8001036247c439286f7013a08fc10c81c327d2)))) (q (q (q (ReplayFast.packedGroup 6 0xc4234408384c201fe05a802f0122045c05a8091012600040bc817f005e0c642f3855300fe0eec25b407f810601fa049c17f1cf204b41ed83ba812315e418d800102f205fc146802f19f602d40498c8b02f205fc0488bc50afe144434e4091816e0a140008c8b030a00bc04d80bb077602240438091232203aa05dc001212e02ea049c10d02f205fc0178cfb030a061c04c810f0776132404940bb87e229643f6873e812710b4049818104b102d60c380bb016a492c24c40b58c0609840bc817f012a036c18d810f07760c6426480b4817702fc05d80f38c06139a05dc0bb09b2114205dc17902fe0324017820901e602ec12c420982f205fc064820922c60962104c209187612e2104c0bf0c060fa427340bf805e135c67d82a5030e02fc04a8203a496098205fc17902fe00bc867810f0192130423480bf23b506062d585d2807f060401f804c81f703ec930420193320e220fec10b0ae21a520eec45f08b505760d1815c80c7036c88940118022018a0c6c57f1259050e014814282f707742e6415d8366063201fc0db09dd00f606d8140802b00f401f8015014105661c0837d065a0aea05cd05720764e047a3400583fa05ec2aa827f04020574101847903a600141e580b902b1080e2aa850d02f607f4100815d0cb62e540e9827f01720e440c683d4840307f400085550402147422f838e840307f400088e083fb05ec2aa850d08de07f4308912a83fb07f4236846716c507f6428851b08be21320ebccc3180e004a0bdc1d7000205ec22f846b173d075e0bd845f08da21420bdcb6308ce1194287884700022e32031c019010e174a021c063008608ec91c40d181b6029a04dd32705ea0202046cfbd184641ea036c001028217040008ae9011a377c1f983470b7e013412c80d100da467c04d406d80da0964044831504aa16ec3a582d3096a14f40ca848281a349946c68b6d020a210c0688b2e813701341738ae900da12bc29e809b1a5e0e0418e83c907960a1415883ff092a12a41d2817b03a2075c0f1cb83165e255c48e8b7a83af0f8c1ef908e83a33a3474a87051c7d05ee1d285f10b420f0c02d8e86811b00040448be5014e06d40bd81810b7e013412c81d119ea02342058443118d074612c83150906102c17e860524c9072e7238e53038b108472541c39ca6000472380131c96070c71284210b5e06546ff8d7500520b2c14290b5025d070e6978a908363165c374400f802a003c2ad80db26f608b200fc299003d055e5228001101501060209130824f0a8c2f7929b02310306060841105fe08440938e571cce0a8c6b340c184220bfc1738e67054603040228e6502ae16bc00081b1044602c20d8ce571cba1084014821f059620a423a8e2682af39940608e5702ae0f3c093865f043d055e2c081270bda39947338157057203c40e18e5f036206f473141c3805235c20d8c3490dae1cf413484911cb613a420d8cc121c6389a0abc5ed1cca399c014929d037a171c73183371cbd03067338e57003a0afc0608e651cae39742108d67158202c423a882881830f3c29c80b10b4e11d472d80c10d2e39643a48e5c824f438c058412585fa4fda066c4e70fdd024613c828f053d01260d881a909760124092820705b204b40d190ed0002055c04881ab023a2a4401d81c30576049c3f6888b100e286c5098a17038e0332093c001097a07dc09386c50316485a0e1c57b024906c6092800121da068c0d58493009904960248a9102ae024402490ed0356081c09282d9057628640fb826104ae1b120abc091009243b408e80ed152208141cc804d0352055c93284bb048603fc01783b90036108c04481b1085a2e7c47480171b0211720d8d047097a0c120abc049040e04b41cc90ed009a068c2e081b10afe0ee40ab41b189c20ee42b441a987d2129a048c049040e0b6487680910092081c092828525a903460e680af01a2483a0bbc029088905be01380250e1505ae06d8492818f0c947c28ea31f063d640638f7c82cb27640b1ccaf13d9035e11b82ca80cb019412c407f810e093a037d0730c3e41c201bc6ff01ad008e76a8ecf006e3a740118dec806f00dc2d78438806f3b6c01b8eb700fe108474e806f1bda0f7c94a820d21c63aaa037c0371d6e3a74210807f005601bc76883d102c62e3a03fc0371d6e021c76d8e9d04763b340118ded0056036c2ad937b092d00de74e8037046e3b6a01bce9d00523b6c21080370595008e0b581651d6e3b3c0118edb075a08dc39d86e1069201fc01b41659d9e008c8718eab041a05ac0b28eda82d73b3c1ef8ed482cb3b3c1d6873b0dc201fc74e8ecf1f963eac11b81631d6d01fe2108ed4806f00dc74e8ecf046e402c39a87a31636187c76c816500fe3b4a0b2c42b14b901fe74e8ecf02c63adc2c2823700fe402c39887630372089a0b1c29d26ba0242097c163025e07f20b1cdff10ce37a20afd0ab0c4242b2039c0010af601ca0adc579032d055e2b484de829f1a0c8a040d9a47e0362066c4570199052e8ce8b432231052629e819503b203241ed8333183e059a0a3c2b11a15051625f8a40828700846f84133804a04ca09ace8b0c3e3a22099c7c30dbe1ad436b875d055a1d5c383851921fd04be1508350825304cc20e412786da0cd2091d1151635047e17787f88203036c02640fb8a6e448204bc0970269) (ReplayFast.packedGroup 6 0x254310836f02d242d201bc29b045201e40058007044a20ac135808b058a172c01b8248812b40ec7b3829b068e008410881e70dba1c7c3ce908d0c420dbc0b48094823b3d9c01080410b0a08dc0489063023a0a1415981eb202a423437e86d6823b4234020809120c6012c0178f670042161488f82a90dae0474869901481230adc00c40459ece00840208585046e0114108903b211a3d9c04884dd025b0a1400c40918c3218848d49062808b3d9c0108041004a161411b81e7011e342436b84110ec608a403b8045000227ba022c2f5058e418c312908880833bc401285851ece08dc84687870dae1d8c0dc8224804b3d9c11b831d026a009481d80410122421486f92bd008a0844092c20b1cda4aec7de404585820afc7b3908d1de21e1c36e87110dae1b8c81d82a3024a0c3c38980450272421c06d814107d60232092c2bf211a40ec2f7908701be011443940df87de00f2048cf67211a3bc43c3812d20750106017802520763d9c0488211041639b40208fbc812b418c017908d1ece05c4098908909024212048cf67046e4234012903b0546079436d87a3026a161404a82b520c645a40488171211102567b38237211a009481d82a312f5009609a92d7211a04d418e8f67046e3bc415687870dba1e7401280df257a0c6404a908481bf1b5c3808125125e12ca012cef1211a04d418e8f67046e009484290df257a0c444f882c11ece08dc84687870db61e8c2c28135063a009484290df0562418c2ca867506421b5c38092bd024a3ef44978e6d0dc6358492f85750bbe037a012cf670f0e1b743ce86df0d6a0ab40129109026643fc900906306a60ac45084139a576011209acf67202a04d47788025046e0a540f586dd0f3a1b5c380831f20c60c7484685c9224a153484482c1031604e481d837d0c324b0c256413985ce13d209ac31f03e2418a096c6570f7a421c5fb8044824b0b04166854d2029025e09f8096823b08d437e411b8652153a08bc56f0ba900b601681552261045664281de821f0bac4bd410da5a2010a075c2390039034e0b78ea0817f019405340bb97563a22022ce6d02723bc2015c0eb00020f3c2bc8045005643b4875940f0cd900ae08680eb00020f3c0c980a7005618e4298842b21a2034a015c0eb0002043469782050d06029c10383cf0b7e438c0c980bf0c7602ec21581030056052205fce6b079e4e646c682f10a6202fa05dc09f007602ec1aa410d81d6011407d804982b6012207dc53d030618e2075c0eb079e03ec2df80010af20c6c086930901da093c0d2810f229a0ba2087c221063104361b9820081f703ac5fb801281d716fc0758579079e004c6c680fb13320c6403685eb008d03ee0c880ed80020964092824e81d70f3c0009105028203ec31c40d389ce363205fc22f0a4902ee2f58c06816f4c0c44b40b583b6078479c40a18c021a3204ec06504c100660258114802f0a049508019270a093a002cb3d14ba276412c8243002e21440e6809d016a23a400289611f5235dc89d4005814202d400288e9013a27645b182590486005c428805b04c229748a681d51746213c68f872703361af42b5925c816b02d44ec409d93b2027405ac30711d1027612c80a116c6090c00b885104c207344ec805b013a07b405a8742813b09640508b630486005c42884571726098404e82a71716029a05ac6790af22e82002cb9d0d3e35340029174814323a44ec8b3d04b20c1c121801710a2098402b80a1016a15fc5d040b58392054c393872b0d7a1abc8fd8b99276e0c5c0ea8b9312c202bc3e640a193b223a4121801710a2015c59e830703922e7489b872b0d5e02842bf8637174216645cc40a190a22e4c0d890f680eb04d4743402ba4ca301c0158581000201d492580a680eb4994603802b0b02377c24f84bb219217ac1da8001025a092c24a863b03da030c2848401246649840508197016a454c18d8667050a0d1c08880590a16185c18e81d1085e03d403a8d850e4e1cac375843100bb085416a405986f6016402e805b0fe50166401805910fd02d6919800103861fb4088815903ed00ae26b83f8801f00ac00791308167012c57c409fa6da00ea04dc273057900e61a7833d007102562f6920081273e0c5c7908a81230244049914d13da143c4f5914d13da01944018467219618444de867f04c2096434185ab029e040c1a38189241e02b429e40938122058c049850d0405024e20881650a1a02440e980931bb627c2049c0010bda27cc00b89ef10fe26f40cb85a50b163eda048c091122e14844f94091812227b42868685239e143448b85170126025440189cb08c626f44f7867d139621fc02c8acd130d02564de89eb1006272c231819d10fe272c30880d313e2135c4f4843f13c63cdc2d484eb03ad024e28b850d13d621fc3088685033a12ec26a84db13d227c40908569137a068433c92750236268423e919d0936300c895876f136e27bc3968a7a812310441d04083a3f24e1c8fb407f810e0c52037c06f20e9012e041807f016a05e40bf802f0bf2024c0bf817902d6020c03f80b5191600bc07f82e7012204740d980ed082e0c4402583f11b1a06dc2244091810617e4017817f02f201fc064809102fe05e4064802f021a458c059825e812709840ae83e081230c4c02282e481070c6c0bc802f021a020c04f809504ae)) (q (ReplayFast.packedGroup 6 0x67c010801f05620caa010c007079e03b484c401f803e46fa00bc00f012209ec2e085bf000211348718017000600841e783ad003f003c0488a8f016a09ec1a380010b5e1cc439d86e1004a009c0f4802d09da07f400f803515d23a1a01ac701073e007c71e8e191cfa17242a6858303e61b4a00fc20d003e3e7a013cf851c123a8c00f8f38804b3e0c85789dd00c10086000800f1e8a16fc0dd90e30042009402c8e84804b0c6c0a38b3e80433d142df800f037600042e0844d002e438c2524015804e3e02007c073000e438c0ad84bc800f0004034800f002a00dc01080250606001c40382bf030e018a012c021001e143401a800105ce1f3c4054021801e143401b8035039e486c3c786ad002a01a491580cf00a2016c00382e7001e143401a87cf0aaa09644dd8a3d0afe18dc0a28a46800f00940038621004100de00a800f0a1a015c01a80011036292433f87cf07f60b9c3a780af057e29b40c38112802b003c2868035068e478c02b80010b5e096452481570ce22ba41fd863b015e28f2007c001001e15ec3f6400f801e005417380370c72000c000881b019e1ab439482591492073489b83950af2019a01bc01505ce003c0008347006e206c52480cf039a35da01bc003006e00ac2bd803d1c123a2c29c8df4802b000c0078001002a00dc01f87c7014e01bc5338377142901be000812900e202ea00ac069001e000431c83031446292415f88a1060e392c00a92b2807f000c01b87c700021044216808900fa037c01f9260806f000496f852f05e9003e0008037001e02dc03a4037806e01ba034c001130201a42bf898300562644339815b0ffe26040e6838b0e561abc3f680ce80d3096400087ff130207344f8867906120e2c03487270e5602bc3b586af130a033c93283b10cb221cc3f69269062e262202bc57900ae00ac04690530af601aa046c057005600040468411267e03e4181857b057e284a046c057005618642d78003074e1cd43d1859b1f0642bc82a82a30125015e01580350aaa0b9c2bd89ba806b000401a808d005615e402b914d014e0c6c2088531050a24aa046c0350002015c8a680a70a6215e4184905280af00ac2bd8a52806b09640ad85c10b5e02344c081571486000c0478347006a015c04a403594920d1c4c085af02ae000402b91130069023e4c080030b5e055c2e085ab0002028c0538927082206643778057019e085c10a86ab03da1b0c008817524c24e04745405780ae223a046c001011a025c4c58817151219cc04780571135025e2e08001012e000c05180a7124e070420883950e561b240cc817502e6487c05c8151101224bc2bc88150c2a149c0558e6881470004919924b267e02dc04a40978b8200043ff8991039a19cc86280690e5602b40578199130a249c932924b227e06a40c1408d8af2000c0338001016d019e2fe83470b82000403380951512023401a856324c9019e49380670a920d8c3958ceb1035025600081692466492c0c3852b227e2f944f2849117ee3a0c0638df5006a1bb2047ca43102e2a341cb408d9486205c6f18a6a8117012c25140279f0a03fc013810b03fa16141928a8f26ba3cb203ecd671c1101de88680770dba15c433b40798942123a03bc23b0c42137202fc20b1c4501161678182808302cc02140378c46057a01ace8905ba397200bc2b10652005c13e402d9bea3a8c1068eae804b3074817402195f64152003cf851d16084482b400380063fc400380251ece422c010823b20c613947a283f5005a0404976402d805a40547b38007004a40ec2f6908d0a063bc2016c0031fe2422c0108f6704764d748314021a116009481d80031fe2001c0168d9f211a00842e485c7202a421401a86210236418a01ad3ed0a9e46740a5861506524ed44b682e0804342347b3802520760a8c00385ed006a12b429d8021024900d60018ff1010e1394012903b000e3d9c84686210c3e418c8448f4503160fd49729087024e39b2016c007004a06340168012804b001c0018ff1004a17b47b3908d21c63ef44978e6d0966008401a81e90dae1b74371879d04b2090c08b81fa804b42340018ff11ece0ab42ab813d1de1001e4978f671cda0084845908d00063fc400385af004a00b47de8013006a0964121803720c609bc77887c30dae1b8c1ce81f8806f08ec31086f50ada023a016c00321c63fc2012c0031fe2438c259400780063fc487184b31cda422c0038581079e261c0018ff121c63ef401a8f670476418c984826f04c20ca4062838321c1001e01282431cda000c7f890e31f7a00d47b3908d2076001c08c90870dae1b8c0fd856f024d009600192d11fe1001e736903b0b023d9c84681190dbe1a8c36b86e300420f3c1f489f120f60bdc0464003a1163d9c0128041000e39b401b906301b600b481d829b211a161411b8621008a1d8c114800300ee07ac36e86db0e3e1e8c1b783f702d2104405140458c421c743cf836f07ee05a420880d0805b001c7368041009600b201bc1f10081001e02080250b0a3d9c11b8d610042047481d821103ce1b5c36f87630d4608a4003807700f201f401b9063030a4b7c49380c5012e017a01bcf67046e0094010811d207608440f386d70ec601142c282250b4a1b7438f87010dc601046b0829b031e00dc80a80f120763d9c14d80210422079c36e871f211a) (ReplayFast.packedGroup 6 0x69400d80148033363400280190025005e0028013002e006603690d0802f004c001803b0069001600c8009002643b40018001004a007400f82bd052200149b98c11002e2802012c0190026000c000868b21de44fc0d0802b21c6001401c82068033004c001800100321a2c89f893300c5006600490ed21c6007400f82bd05220064509401f80120b342bc831880330af400c401d8096007c01b40198012020405880010032475c14880eb1e6a2b1c09d80e503ba1cbc01940138012004c003801d0d16377c877913f0a4e10ac0d181a5090e00560008015079236340f1401d8026007400d8d8d078a0f249fb812b0029008e1958008803b004c001803500370964036863a802f30440028621002e0f7c1ee873e802f1c641f18e72800b00141f183df20c9004e2bc800906360c64009822b04e60af4017805b0062011a009c00906360c6400980030002007415e8017005e012c02d81a1035606b404280ef02ce060400d80a9238e147c027401d850a0acc48480110b5e010c0318e8f1c1a01dc748401786360c641738bff057a2374025801f008214447c687768027000c00480010d16377c877913f0342068c2bc831906360d042df801317fe0af4012801d06ae018a009c2d1076a185c293802900c500262bc8023002e096402680130496094402f815b0092002429e8941053a07dc02c4017802e008c92581d502fa009a00bc7cb002d009e2a980128047000402684a30056008c004802704b2015412582070b9e07dc02b402784b2008c004802b09460004009824b040e173c45d81f7053a1a4a011c4a300021f2c45d82e2802f15ec06640099c8e394c0138e51084a37fc1078023000a08ec312836b002e06f40d38e25055216bc6cf8008804707c401140278046009c724841b030e37fc1078e5520161cc439d87630dc24434002821b1c4a35d400b917f1ace186418e828506fd009e012802380ce35d46ff823b000a021c0e580231c8e395409791010e62009c5568e3880cf37fc72a8e47004607149c04065a42e1602014c2ab0052118c1ab406380860012030c1c70861011e671833e803b011c6c640158a7a00aa006c5af1d26383c06b8e328017007400a800b0106003202fc08b17ee004c2518049005e05fc0bc83db0aee0e32016c543040d00460bb814301a5001e04e825900be15e418d82b1063200b405280bf0b82004412880c3028e001c1e683708023027412c85ab0a7a0b4c16b801080bf027405f818b2495004601f80110629003e032800e80b70194059405980ca043a02bc065016d014e0328b7280a301940a4404380ca0162020c06501b900fe032824e807b01940ca403780ca058201ac065020900b603281b480570194697402980ca0d32012c065104900860328d84803f01940ec401d80ca1fea00ac06510c50036032885c8017019441c40098012395402f8e12801332c408a40059c0239746078e5700523994210801f1c8a399c0028e63075e187c39b80170f3a389c3598e3b027a0074156912513ee17642b885c30b8a397c02980fd0b6616c407b874d001900162868e571cba3994210801f1c8a399c0148c0f000a10ac72d85830042087404384e5002a0ebc70b87310e761ce4380873d0eba1adc012801d055a009c71d80090016042408381bf005a04842a88e5f01fa4fb403c84f90a4e14b41da80a10205002e00580e707fa03a472f40099cae399c10e8087002a385c2108029075e1cc400e82ad0e761b843e180270d6e1cf437181db181e39841ee80e1005615bc2e385c30b8a096412180090212041c0df802d805a053403d80d8805b160c1fe83a302a210cc06c40098016002407183fd03fe13cc38682c8805710841d787330eb21cdc3ce873b0d6e1cc439e8583073e1b4c19385d503ea177c2ba858d0c3a186c05e80d50f121aa43ba802b0016038c07384f307f900ae1cf8109020e1a3c41681bf00f6032c23d402781ca17245864025873e006409e82851c7604dc1ba817b1cbd00862109381003a04b46b340059cae397473284210009007e73380c11cae0a8c1ba4015a1c60872000c57b003e000400a8003014e14b421585310a1a00ac12c863b0c4e0a2c08f885906be054413385790461007e3418015031645048a6853704b215ec003913d0c75005631c801f0002029c27f8015003e0004053825900260944024853c803f18e400f825905ce15ec015912b1e8a1a0c73582f1085a030c1aa82fd05a601b407d84bb0041007e2bd86390af200f401586831cd6013425d801f06ee01ac010c1110be9007e2bd912b0c72184c01e804d0d0639ac00982f10076027c06181a90a7a0de200bc123075d00562bd86cc801f08cc127400784fe000e00780070002005c020892f04f60c9402180870b7e438c2d78003003e0934119857903de00840128f851c123d647518621004e005419385710b8e096c7be8287035d009e1e7816d26e606a401388c300b61fda013cab905f10096001823b1cba41d4203801d10660f643328375105241bc83884110352060c05340218006010c7c190af13ba41cc780883304e2304415e827704e60a0a00fc007021a005e497800f000e024412c800104f6005c198819f003e43b412880030a7a34bc05382071456104416083af0e621c042a68fd7204208dc79c401f8006001c00780170122))) (q (q (ReplayFast.packedGroup 3 0x180c02f831b0632199c12c82bd05fa09cc98440078012001c002860305e6002401182b104b20014301800106fa002c0d681b3089a09441a28bf30631002e00485c1000a180c18c800b21da0b5c03f803e8017002400280010b7e1704006803d06fa0324029800b223a01e4944400d80560df412c832f066600b412a400b8012008c15880050c0612940008009000a017c2e082590056180c01e849103c60df40118285000e10441a3801109760b9c0f690e3040e150c199805109c603243f0856121a20fcc021800b001a03d401087270e561bac030805c800b002400990ed000a001c00c80170d16377c877913f0a4e) (ReplayFast.packedGroup 2 0x14301805f001a014c18d83190cce10b415e8273230e1342006c001000e001402f80090c060c6c18c82bd059e09cc13a82d107b603240b383b50a0214142164001800e0024002860300be00040d2800d00ca000c18d8319057a09cc16883b50c2e149c0318b8b0051003600480f30009002e0038009000a)) (q (ReplayFast.packedGroup 1 0x3413f8001000e001402f80090c06492c18c8667008a1292006c001000e0024002860300be003404c831b0632199c04d800e801b00042df80070012) (ReplayFast.packedGroup 0 0x4e892f0af6003405f800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27046 : (runProg 6 (evenMask 217) (s27046,get4 s27046 0) p27046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6173 := (m.poolC false [17, 20] [30] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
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
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h42 h70 h76 h84 h86 h88 h96 h104 h106 h114 h116
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u116 (R u114 (R u113 Z2568 113) 114) 116)
  have u122 := (R u116 (R u114 (R u113 Z2569 113) 114) 116)
  have u98 := (R u116 (R u114 (R u113 Z2570 113) 114) 116)
  have u82 := (R u116 (R u114 (R u113 Z2571 113) 114) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4773 u84 84) u96 96),(R (R Z7472 u104 104) u118 118),(R u1 Z3 1)⟩,⟨Z960,(R Z5314 u86 86),Z960,Z960⟩,⟨Z1901,(R Z5964 u82 82),Z1901,Z1901⟩,⟨Z3116,(R Z6753 u82 82),Z3116,Z3116⟩⟩,⟨⟨(R Z218 u6 6),(R (R Z4931 u76 76) u84 84),(R (R Z7741 u98 98) u104 104),(R Z218 u6 6)⟩,⟨(R (R Z1286 u81 81) u121 121),(R Z5410 u86 86),(R (R Z1286 u81 81) u121 121),(R (R Z1286 u81 81) u121 121)⟩,⟨(R Z2105 u42 42),(R Z6186 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3291 127),(R Z6861 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z471,(R (R (R Z5039 u42 42) u76 76) u106 106),Z471,Z471⟩,⟨Z1408,(R (R Z5618 u42 42) u106 106),Z1408,Z1408⟩,⟨Z2331,(R Z6347 u122 122),Z2331,Z2331⟩,⟨Z3553,(R (R Z7156 u104 104) u118 118),Z3553,Z3553⟩⟩,⟨⟨(R u70 Z711 70),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5772 u42 42) u106 106),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u116 (R (R Z2698 u84 84) u115 115) 116),Z6571,(R u116 (R (R Z2698 u84 84) u115 115) 116),(R u116 (R (R Z2698 u84 84) u115 115) 116)⟩,⟨Z3746,(R (R Z7274 u82 82) u104 104),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4816,(R (R Z7616 u104 104) u118 118),(R u1 Z38 1)⟩,⟨Z1032,(R Z5337 u86 86),Z1032,Z1032⟩,⟨Z1936,Z6006,Z1936,Z1936⟩,⟨Z3195,(R Z6777 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R (R Z4951 u76 76) u86 86),(R (R Z7801 u104 104) u118 118),(R (R u70 Z294 70) u86 86)⟩,⟨Z1302,(R (R Z5490 u42 42) u106 106),Z1302,Z1302⟩,⟨Z2218,(R Z6211 u82 82),Z2218,Z2218⟩,⟨Z3352,(R (R Z7043 u82 82) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z519 15),(R Z5078 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1456,(R (R Z5690 u42 42) u106 106),Z1456,Z1456⟩,⟨Z2368,(R Z6444 u118 118),Z2368,Z2368⟩,⟨Z3613,(R (R Z7187 u82 82) u122 122),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5228 u42 42) u84 84) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5800 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2811 63),Z6612,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3811,(R Z7330 u118 118),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4860,(R Z7648 u98 98),(R u65 Z117 65)⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z5367 u86 86) u96 96),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z2003,Z6108,Z2003,Z2003⟩,⟨(R u63 Z3234 63),(R Z6816 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4987 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,Z5542,Z1341,Z1341⟩,⟨Z2249,Z6246,Z2249,Z2249⟩,⟨Z3451,(R Z7081 u122 122),Z3451,Z3451⟩⟩,⟨⟨Z585,Z5128,Z585,Z585⟩,⟨Z1496,(R Z5722 u96 96),Z1496,Z1496⟩,⟨(R Z2400 u106 106),(R Z6496 u98 98),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3645,(R (R Z7228 u82 82) u98 98),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5265 u84 84) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1800,(R (R Z5839 u42 42) u106 106),Z1800,Z1800⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6655,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,⟨Z3860,(R Z7357 u98 98),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4887 u42 42) u106 106),(R Z7688 u98 98),Z163⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5386 u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2042,Z6148,Z2042,Z2042⟩,⟨(R u127 Z3257 127),Z6834,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z5018 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,(R (R Z5568 u42 42) u106 106),Z1390,Z1390⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6290 u122 122),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3496,Z7119,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5158 u42 42) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1515,Z5753,Z1515,Z1515⟩,⟨Z2493,(R (R Z6541 u98 98) u104 104),Z2493,Z2493⟩,⟨Z3701,(R (R Z7247 u82 82) u122 122),Z3701,Z3701⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5284 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1833,Z5869,Z1833,Z1833⟩,⟨(R u63 Z3024 63),(R Z6700 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R (R Z4343 u42 42) u106 106),(R Z7427 u104 104),(R (R Z4343 u42 42) u106 106),(R (R Z4343 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4787 u86 86),(R Z7568 u98 98),(R u1 Z9 1)⟩,⟨(R (R Z969 u81 81) u115 115),(R (R (R Z5320 u42 42) u86 86) u106 106),(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,⟨(R Z1919 u97 97),Z5980,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u63 Z3125 63),(R (R Z6757 u82 82) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4936 u76 76) u84 84),(R (R Z7750 u98 98) u104 104),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1290,(R Z5414 u86 86),Z1290,Z1290⟩,⟨Z2122,(R (R Z6194 u82 82) u98 98),Z2122,Z2122⟩,⟨(R u127 Z3296 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z5045 u76 76),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1412,(R Z5653 u96 96),Z1412,Z1412⟩,⟨Z2345,(R Z6410 u98 98),Z2345,Z2345⟩,⟨Z3566,(R (R Z7172 u118 118) u122 122),Z3566,Z3566⟩⟩,⟨⟨Z716,(R (R Z5202 u84 84) u86 86),Z716,Z716⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5777,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2757,Z6583,Z2757,Z2757⟩,⟨Z3758,(R (R Z7286 u82 82) u122 122),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4822,(R (R Z7632 u118 118) u122 122),(R u1 Z45 1)⟩,⟨Z1048,(R Z5343 u86 86),Z1048,Z1048⟩,⟨(R Z1949 u6 6),Z6012,(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨Z3201,(R Z6783 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R Z4969 u76 76),(R (R Z7826 u104 104) u122 122),(R (R u70 Z298 70) u86 86)⟩,⟨Z1306,Z5509,Z1306,Z1306⟩,⟨Z2229,(R Z6216 u82 82),Z2229,Z2229⟩,⟨Z3392,(R (R Z7052 u82 82) u122 122),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z555 79),(R Z5083 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,Z5704,Z1478,Z1478⟩,⟨Z2377,(R Z6454 u98 98),Z2377,Z2377⟩,⟨Z3617,(R Z7193 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z746 79),(R Z5235 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1734 u42 42),Z5811,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u127 Z2840 127),(R Z6628 u122 122),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3827,Z7335,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4864,(R Z7658 u118 118),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),(R (R Z5372 u86 86) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2028 u104 104),Z6120,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3241 63),Z6821,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z371,(R (R Z5003 u76 76) u96 96),Z371,Z371⟩,⟨Z1364,Z5548,Z1364,Z1364⟩,⟨Z2259,(R Z6255 u98 98),Z2259,Z2259⟩,⟨Z3456,(R Z7100 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z591,(R Z5138 u96 96),Z591,Z591⟩,⟨Z1501,(R Z5728 u96 96),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6508 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3663,(R Z7232 u82 82),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z764 15),(R Z5269 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z5843 u42 42) u106 106),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u49 Z2921 49),(R Z6668 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3864,(R Z7378 u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z167,(R (R Z4904 u76 76) u84 84),(R Z7698 u104 104),Z167⟩,⟨Z1248,(R (R (R Z5390 u42 42) u86 86) u106 106),Z1248,Z1248⟩,⟨Z2046,(R Z6162 u118 118),Z2046,Z2046⟩,⟨(R u127 Z3261 127),(R Z6839 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5022 u42 42) u76 76) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1395,Z5577,Z1395,Z1395⟩,⟨Z2295,Z6300,Z2295,Z2295⟩,⟨Z3508,Z7123,Z3508,Z3508⟩⟩,⟨⟨Z671,Z5169,Z671,Z671⟩,⟨Z1519,Z5758,Z1519,Z1519⟩,⟨(R Z2504 u104 104),(R Z6547 u98 98),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3716,(R (R Z7252 u82 82) u98 98),Z3716,Z3716⟩⟩,⟨⟨(R Z888 u50 50),(R (R (R Z5292 u42 42) u84 84) u106 106),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u116 Z1852 116),(R Z5887 u82 82),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u127 Z3051 127),(R Z6731 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R (R Z4659 u42 42) u106 106),(R Z7437 u104 104),(R (R Z4659 u42 42) u106 106),(R (R Z4659 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4791 u86 86),(R Z7586 u118 118),(R u65 Z20 65)⟩,⟨Z984,(R (R Z5329 u86 86) u96 96),Z984,Z984⟩,⟨Z1924,Z5988,Z1924,Z1924⟩,⟨(R u127 Z3153 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4942 u76 76) u86 86),(R (R Z7761 u98 98) u118 118),(R u65 Z238 65)⟩,⟨Z1294,(R (R Z5436 u42 42) u106 106),Z1294,Z1294⟩,⟨(R (R (R Z2134 u97 97) u106 106) u121 121),(R Z6199 u82 82),(R (R (R Z2134 u97 97) u106 106) u121 121),(R (R (R Z2134 u97 97) u106 106) u121 121)⟩,⟨Z3318,(R Z6877 u122 122),Z3318,Z3318⟩⟩,⟨⟨(R Z506 u76 76),(R Z5055 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1424,(R (R Z5665 u42 42) u106 106),Z1424,Z1424⟩,⟨Z2351,Z6420,Z2351,Z2351⟩,⟨Z3585,(R (R Z7178 u82 82) u98 98),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5207 u84 84) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5784,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2773,(R Z6595 u118 118),Z2773,Z2773⟩,⟨Z3762,Z7296,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,Z4848,Z7638,Z88⟩,⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R Z5353 u86 86),(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,⟨Z1978,(R Z6023 u118 118),Z1978,Z1978⟩,⟨(R (R Z3224 u118 118) u122 122),Z6788,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4975 u76 76),(R (R Z7848 u118 118) u122 122),(R u15 Z320 15)⟩,⟨Z1315,(R (R Z5525 u42 42) u106 106),Z1315,Z1315⟩,⟨Z2236,(R (R Z6226 u82 82) u118 118),Z2236,Z2236⟩,⟨Z3412,Z7062,Z3412,Z3412⟩⟩,⟨⟨Z568,Z5092,Z568,Z568⟩,⟨Z1482,(R Z5711 u96 96),Z1482,Z1482⟩,⟨Z2388,Z6472,Z2388,Z2388⟩,⟨Z3632,(R (R Z7200 u82 82) u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1765,(R (R Z5818 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2862,(R Z6636 u104 104),Z2862,Z2862⟩,⟨Z3831,(R Z7341 u118 118),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4869 u42 42) u106 106),(R Z7668 u104 104),Z141⟩,⟨(R u88 Z1161 88),(R Z5377 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2034,(R Z6130 u98 98),Z2034,Z2034⟩,⟨(R u127 Z3249 127),Z6825,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R (R Z5009 u76 76) u96 96),(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1371,Z5553,Z1371,Z1371⟩,⟨(R Z2263 u42 42),(R Z6266 u104 104),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3464,Z7109,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z622 15),(R Z5147 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,(R (R (R Z5735 u42 42) u96 96) u106 106),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6520,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3677,(R (R Z7237 u82 82) u122 122),Z3677,Z3677⟩⟩,⟨⟨(R u15 Z768 15),(R Z5274 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1819,(R (R Z5847 u42 42) u106 106),Z1819,Z1819⟩,⟨Z2978,(R Z6683 u118 118),Z2978,Z2978⟩,⟨Z3875,(R Z7390 u118 118),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4917 u76 76),(R Z7714 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨Z1260,(R (R (R Z5398 u42 42) u86 86) u106 106),Z1260,Z1260⟩,⟨Z2050,(R Z6168 u122 122),Z2050,Z2050⟩,⟨(R u63 Z3267 63),(R (R Z6846 u98 98) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5027 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R Z5598 u96 96),Z1400,Z1400⟩,⟨Z2312,(R Z6322 u104 104),Z2312,Z2312⟩,⟨Z3517,(R (R Z7130 u98 98) u104 104),Z3517,Z3517⟩⟩,⟨⟨Z694,(R (R Z5175 u42 42) u106 106),Z694,Z694⟩,⟨Z1532,Z5763,Z1532,Z1532⟩,⟨(R u49 Z2518 49),(R Z6555 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3726,(R (R Z7258 u82 82) u104 104),Z3726,Z3726⟩⟩,⟨⟨Z925,(R (R (R Z5296 u42 42) u84 84) u106 106),Z925,Z925⟩,⟨(R (R Z1866 u98 98) u104 104),Z5918,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R Z3095 u52 52),(R Z6738 u98 98),(R Z3095 u52 52),(R Z3095 u52 52)⟩,⟨(R (R Z4740 u76 76) u96 96),(R (R Z7446 u98 98) u104 104),(R (R Z4740 u76 76) u96 96),(R (R Z4740 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4796 u86 86),(R (R Z7596 u98 98) u122 122),(R u65 Z28 65)⟩,⟨Z1023,(R (R (R Z5333 u42 42) u86 86) u106 106),Z1023,Z1023⟩,⟨Z1929,Z5995,Z1929,Z1929⟩,⟨Z3177,(R Z6772 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u70 Z282 70),(R (R Z4946 u76 76) u86 86),(R (R Z7780 u104 104) u118 118),(R u70 Z282 70)⟩,⟨Z1298,Z5464,Z1298,Z1298⟩,⟨Z2209,(R (R Z6206 u82 82) u104 104),Z2209,Z2209⟩,⟨Z3326,(R Z7038 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R Z510 u106 106),(R Z5072 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5679,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2358,Z6428,Z2358,Z2358⟩,⟨Z3595,(R Z7182 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z732 15),(R Z5223 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1629,(R (R Z5796 u42 42) u106 106),Z1629,Z1629⟩,⟨(R Z2778 u50 50),(R Z6603 u104 104),(R Z2778 u50 50),(R Z2778 u50 50)⟩,⟨Z3767,(R Z7300 u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4852 u42 42) u96 96) u106 106),(R Z7644 u98 98),(R u1 Z100 1)⟩,⟨Z1085,(R (R Z5363 u86 86) u96 96),Z1085,Z1085⟩,⟨Z1989,(R Z6102 u82 82),Z1989,Z1989⟩,⟨(R (R Z3228 u118 118) u122 122),Z6806,(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4981 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1336 u82 82) u122 122),(R Z5536 u96 96),(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨Z2241,(R (R Z6231 u82 82) u122 122),Z2241,Z2241⟩,⟨Z3432,Z7071,Z3432,Z3432⟩⟩,⟨⟨Z579,Z5110,Z579,Z579⟩,⟨Z1492,(R Z5716 u96 96),Z1492,Z1492⟩,⟨(R Z2395 u106 106),(R Z6491 u122 122),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3639,(R (R Z7220 u82 82) u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5258 u84 84) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1788,(R (R Z5822 u42 42) u106 106),Z1788,Z1788⟩,⟨(R Z2883 u24 24),(R (R Z6647 u104 104) u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3848,(R Z7351 u118 118),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z159,Z4878,(R Z7680 u118 118),Z159⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5381 u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2038,Z6140,Z2038,Z2038⟩,⟨(R u127 Z3253 127),Z6830,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u70 Z390 70),(R Z5013 u76 76),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1381,Z5562,Z1381,Z1381⟩,⟨Z2276,Z6278,Z2276,Z2276⟩,⟨Z3489,Z7114,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z646 79),Z5153,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1511,(R Z5747 u96 96),Z1511,Z1511⟩,⟨Z2477,(R Z6535 u98 98),Z2477,Z2477⟩,⟨Z3690,(R (R Z7241 u82 82) u104 104),Z3690,Z3690⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R (R Z5278 u42 42) u84 84) u106 106),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1825,(R (R Z5851 u42 42) u106 106),Z1825,Z1825⟩,⟨(R (R Z2991 u42 42) u50 50),(R Z6688 u122 122),(R (R Z2991 u42 42) u50 50),(R (R Z2991 u42 42) u50 50)⟩,⟨Z3882,(R Z7422 u122 122),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z4926 u76 76) u84 84) u96 96),(R Z7726 u122 122),(R u1 Z206 1)⟩,⟨Z1273,(R (R (R Z5402 u42 42) u86 86) u106 106),Z1273,Z1273⟩,⟨Z2055,(R Z6174 u82 82),Z2055,Z2055⟩,⟨(R u63 Z3271 63),Z6851,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z5033 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,(R Z5606 u96 96),Z1404,Z1404⟩,⟨Z2327,Z6336,Z2327,Z2327⟩,⟨Z3531,(R Z7138 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u70 Z702 70),Z5192,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5768 u42 42) u106 106),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u116 (R u114 Z2684 114) 116),(R (R Z6564 u98 98) u118 118),(R u116 (R u114 Z2684 114) 116),(R u116 (R u114 Z2684 114) 116)⟩,⟨Z3739,(R (R Z7265 u82 82) u104 104),Z3739,Z3739⟩⟩,⟨⟨Z938,(R Z5307 u84 84),Z938,Z938⟩,⟨Z1893,Z5958,Z1893,Z1893⟩,⟨(R u116 Z3106 116),(R Z6747 u122 122),(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨Z4758,(R Z7454 u104 104),Z4758,Z4758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4777 u42 42) u84 84) u106 106),(R (R Z7473 u104 104) u122 122),(R u1 Z4 1)⟩,⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R Z5315 u86 86),(R (R (R Z965 u81 81) u84 84) u115 115),(R (R (R Z965 u81 81) u84 84) u115 115)⟩,⟨Z1906,Z5966,Z1906,Z1906⟩,⟨(R u116 Z3117 116),(R (R Z6754 u82 82) u98 98),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4932 u76 76) u84 84),(R (R Z7746 u98 98) u118 118),(R u70 (R u65 Z221 65) 70)⟩,⟨(R (R Z1287 u81 81) u121 121),(R Z5411 u86 86),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,⟨(R Z2107 u42 42),(R Z6188 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3292 127),(R Z6863 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z480,(R (R (R Z5040 u42 42) u76 76) u106 106),Z480,Z480⟩,⟨Z1409,(R (R Z5632 u42 42) u106 106),Z1409,Z1409⟩,⟨Z2338,Z6404,Z2338,Z2338⟩,⟨Z3557,(R (R Z7157 u104 104) u122 122),Z3557,Z3557⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z5198 u84 84) u86 86),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1553,(R (R Z5773 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u49 Z2706 49),(R Z6576 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3747,(R (R (R Z7276 u82 82) u104 104) u118 118),Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4817,(R (R Z7617 u104 104) u122 122),(R u1 Z39 1)⟩,⟨Z1037,(R Z5339 u86 86),Z1037,Z1037⟩,⟨Z1938,Z6007,Z1938,Z1938⟩,⟨Z3196,(R Z6778 u122 122),Z3196,Z3196⟩⟩,⟨⟨(R u70 Z295 70),(R (R (R Z4959 u42 42) u76 76) u106 106),(R Z7818 u104 104),(R u70 Z295 70)⟩,⟨Z1303,(R (R Z5491 u42 42) u106 106),Z1303,Z1303⟩,⟨Z2219,(R Z6212 u82 82),Z2219,Z2219⟩,⟨Z3357,(R (R Z7046 u82 82) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z531 15),(R Z5079 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1464,(R (R Z5691 u42 42) u106 106),Z1464,Z1464⟩,⟨(R Z2369 u42 42),(R Z6446 u122 122),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3614,(R Z7190 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z743 79),(R Z5231 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5801 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2814 63),Z6616,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3813,(R Z7331 u122 122),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4861 u42 42) u106 106),(R (R Z7650 u98 98) u118 118),(R u65 Z118 65)⟩,⟨Z1129,(R (R Z5369 u86 86) u96 96),Z1129,Z1129⟩,⟨Z2016,Z6110,Z2016,Z2016⟩,⟨(R u63 Z3235 63),(R Z6817 u122 122),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4989 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,Z5543,Z1343,Z1343⟩,⟨Z2250,Z6250,Z2250,Z2250⟩,⟨Z3452,Z7095,Z3452,Z3452⟩⟩,⟨⟨Z588,Z5129,Z588,Z588⟩,⟨Z1497,(R Z5723 u96 96),Z1497,Z1497⟩,⟨Z2401,Z6504,Z2401,Z2401⟩,⟨Z3647,(R Z7229 u82 82),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5266 u84 84) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1809,(R (R Z5840 u42 42) u106 106),Z1809,Z1809⟩,⟨(R u49 Z2914 49),Z6656,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3861,(R (R Z7360 u98 98) u118 118),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4888 u42 42) u106 106),(R (R Z7690 u98 98) u104 104),Z164⟩,⟨Z1235,(R Z5387 u86 86),Z1235,Z1235⟩,⟨Z2043,Z6150,Z2043,Z2043⟩,⟨(R u127 Z3258 127),Z6835,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z5019 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1392,(R (R Z5569 u42 42) u106 106),Z1392,Z1392⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6291 u122 122),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3498,Z7120,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z659 79),Z5162,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,(R (R Z5754 u42 42) u106 106),Z1516,Z1516⟩,⟨(R Z2501 u104 104),(R (R Z6543 u98 98) u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3703,(R (R Z7248 u82 82) u98 98),Z3703,Z3703⟩⟩,⟨⟨Z875,(R (R (R Z5285 u42 42) u84 84) u106 106),Z875,Z875⟩,⟨Z1836,Z5870,Z1836,Z1836⟩,⟨(R u63 Z3025 63),(R (R Z6710 u118 118) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R (R Z4623 u42 42) u106 106),Z7429,(R (R Z4623 u42 42) u106 106),(R (R Z4623 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4788 u86 86) u96 96),Z7573,(R u1 Z12 1)⟩,⟨Z972,(R Z5323 u86 86),Z972,Z972⟩,⟨(R (R Z1920 u97 97) u117 117),Z5982,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u63 Z3127 63),(R Z6758 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4938 u76 76) u86 86),(R (R (R Z7752 u98 98) u104 104) u118 118),(R u65 Z232 65)⟩,⟨Z1291,(R Z5417 u86 86),Z1291,Z1291⟩,⟨(R (R (R Z2130 u97 97) u106 106) u121 121),(R (R Z6195 u82 82) u98 98),(R (R (R Z2130 u97 97) u106 106) u121 121),(R (R (R Z2130 u97 97) u106 106) u121 121)⟩,⟨(R u127 Z3298 127),(R (R Z6868 u104 104) u122 122),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z5051 u76 76),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1413,(R Z5654 u96 96),Z1413,Z1413⟩,⟨Z2347,(R Z6411 u98 98),Z2347,Z2347⟩,⟨Z3572,(R Z7173 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u70 Z717 70),(R (R Z5204 u84 84) u86 86),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5779,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2767,Z6584,Z2767,Z2767⟩,⟨Z3759,(R (R Z7288 u82 82) u118 118),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4831 u42 42) u106 106),(R Z7633 u98 98),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1063,(R (R (R Z5345 u42 42) u86 86) u106 106),Z1063,Z1063⟩,⟨(R u70 Z1959 70),Z6015,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z3203,Z6784,Z3203,Z3203⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R Z4970 u76 76),(R (R Z7828 u104 104) u118 118),(R (R u70 Z299 70) u86 86)⟩,⟨Z1307,(R Z5510 u96 96),Z1307,Z1307⟩,⟨Z2230,(R Z6218 u82 82),Z2230,Z2230⟩,⟨Z3393,Z7056,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z556 79),(R Z5084 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,(R Z5708 u96 96),Z1479,Z1479⟩,⟨Z2378,(R Z6456 u98 98),Z2378,Z2378⟩,⟨Z3618,(R Z7194 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5236 u84 84) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1735 u50 50),Z5812,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u127 Z2841 127),(R Z6631 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3828,(R Z7336 u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4865,(R Z7660 u104 104),(R u65 Z129 65)⟩,⟨(R u88 Z1156 88),(R Z5373 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2031,Z6124,Z2031,Z2031⟩,⟨(R u63 Z3244 63),(R Z6822 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R (R (R (R Z5005 u42 42) u76 76) u96 96) u106 106),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1366,Z5550,Z1366,Z1366⟩,⟨Z2260,(R Z6256 u98 98),Z2260,Z2260⟩,⟨Z3458,(R Z7106 u122 122),Z3458,Z3458⟩⟩,⟨⟨Z618,(R Z5139 u96 96),Z618,Z618⟩,⟨Z1502,(R (R (R Z5732 u42 42) u96 96) u106 106),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6512,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3665,(R Z7233 u82 82),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5270 u42 42) u84 84) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z5844 u42 42) u106 106),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u49 Z2930 49),(R Z6671 u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3866,(R Z7379 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4905 u76 76) u86 86),(R Z7703 u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨Z1256,(R Z5393 u86 86),Z1256,Z1256⟩,⟨Z2047,(R Z6164 u118 118),Z2047,Z2047⟩,⟨(R u127 Z3263 127),(R Z6840 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5023 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1396,Z5581,Z1396,Z1396⟩,⟨Z2300,(R Z6310 u98 98),Z2300,Z2300⟩,⟨Z3510,Z7124,Z3510,Z3510⟩⟩,⟨⟨Z678,(R (R Z5172 u42 42) u106 106),Z678,Z678⟩,⟨Z1520,Z5759,Z1520,Z1520⟩,⟨(R Z2505 u104 104),(R Z6548 u98 98),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3719,(R (R Z7253 u82 82) u98 98),Z3719,Z3719⟩⟩,⟨⟨(R Z889 u50 50),(R (R (R Z5293 u42 42) u84 84) u106 106),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨Z1853,Z5907,Z1853,Z1853⟩,⟨(R u127 Z3063 127),Z6733,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4733 u76 76),Z7439,(R Z4733 u76 76),(R Z4733 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4792 u42 42) u86 86) u106 106),(R Z7587 u122 122),(R u65 Z21 65)⟩,⟨(R (R Z992 u24 24) u52 52),(R Z5330 u86 86),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1925,(R Z5990 u98 98),Z1925,Z1925⟩,⟨(R u127 Z3154 127),(R (R Z6763 u82 82) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4943 u76 76) u86 86),(R (R Z7762 u98 98) u122 122),(R u65 Z239 65)⟩,⟨Z1295,(R (R Z5447 u42 42) u106 106),Z1295,Z1295⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6200 u82 82),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3320,(R Z6879 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5062 u84 84) u96 96),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5667,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2352,(R Z6422 u104 104),Z2352,Z2352⟩,⟨Z3589,(R Z7179 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z728 15),(R Z5212 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1618,(R (R Z5789 u42 42) u106 106),Z1618,Z1618⟩,⟨(R Z2774 u50 50),(R Z6596 u118 118),(R Z2774 u50 50),(R Z2774 u50 50)⟩,⟨Z3763,(R Z7297 u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4849 u96 96),Z7639,(R u1 Z89 1)⟩,⟨(R (R (R Z1074 u81 81) u86 86) u117 117),(R Z5354 u86 86),(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,⟨Z1981,(R Z6026 u122 122),Z1981,Z1981⟩,⟨(R (R Z3225 u118 118) u122 122),Z6789,(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4976 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1317,(R Z5532 u96 96),Z1317,Z1317⟩,⟨Z2237,(R (R Z6227 u82 82) u118 118),Z2237,Z2237⟩,⟨Z3417,(R Z7066 u118 118),Z3417,Z3417⟩⟩,⟨⟨Z569,(R Z5104 u96 96),Z569,Z569⟩,⟨Z1483,(R Z5713 u96 96),Z1483,Z1483⟩,⟨Z2389,Z6474,Z2389,Z2389⟩,⟨Z3633,(R Z7215 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z751 79),(R Z5245 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1770,(R (R Z5819 u42 42) u106 106),Z1770,Z1770⟩,⟨Z2873,(R Z6639 u104 104),Z2873,Z2873⟩,⟨Z3832,(R Z7342 u122 122),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z150,Z4872,(R Z7669 u104 104),Z150⟩,⟨(R u88 Z1162 88),(R Z5378 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2035,(R Z6131 u98 98),Z2035,Z2035⟩,⟨(R u127 Z3250 127),(R Z6827 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z5010 u76 76) u96 96),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1375,Z5555,Z1375,Z1375⟩,⟨(R Z2264 u42 42),(R Z6268 u104 104),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3465,Z7110,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z632 15),Z5148,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1508,(R (R (R Z5736 u42 42) u96 96) u106 106),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6526 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3680,(R (R Z7238 u82 82) u98 98),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z786 79),(R Z5275 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1820,(R (R Z5848 u42 42) u106 106),Z1820,Z1820⟩,⟨(R Z2987 u50 50),(R Z6684 u118 118),(R Z2987 u50 50),(R Z2987 u50 50)⟩,⟨Z3879,(R (R Z7397 u118 118) u122 122),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4921 u76 76) u84 84) u86 86),(R (R Z7716 u104 104) u118 118),(R (R Z192 u76 76) u84 84)⟩,⟨Z1262,(R (R (R Z5399 u42 42) u86 86) u106 106),Z1262,Z1262⟩,⟨Z2051,(R Z6170 u82 82),Z2051,Z2051⟩,⟨(R u63 Z3268 63),(R (R Z6847 u98 98) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5028 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1401,(R Z5599 u96 96),Z1401,Z1401⟩,⟨Z2318,Z6328,Z2318,Z2318⟩,⟨Z3521,(R Z7132 u98 98),Z3521,Z3521⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z5176 u42 42) u106 106),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1533,Z5764,Z1533,Z1533⟩,⟨(R (R u49 Z2524 49) u50 50),(R Z6556 u98 98),(R (R u49 Z2524 49) u50 50),(R (R u49 Z2524 49) u50 50)⟩,⟨Z3729,(R Z7260 u82 82),Z3729,Z3729⟩⟩,⟨⟨Z926,(R (R (R Z5297 u42 42) u84 84) u106 106),Z926,Z926⟩,⟨Z1871,Z5935,Z1871,Z1871⟩,⟨(R Z3096 u52 52),Z6740,(R Z3096 u52 52),(R Z3096 u52 52)⟩,⟨(R (R (R Z4744 u42 42) u76 76) u106 106),(R Z7448 u98 98),(R (R (R Z4744 u42 42) u76 76) u106 106),(R (R (R Z4744 u42 42) u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z4798 u86 86),(R Z7604 u122 122),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1025,(R Z5334 u86 86),Z1025,Z1025⟩,⟨Z1930,Z5996,Z1930,Z1930⟩,⟨Z3182,Z6773,Z3182,Z3182⟩⟩,⟨⟨(R u70 Z284 70),(R (R Z4948 u76 76) u86 86),(R Z7792 u118 118),(R u70 Z284 70)⟩,⟨Z1299,(R (R Z5466 u42 42) u106 106),Z1299,Z1299⟩,⟨Z2212,(R (R Z6207 u82 82) u104 104),Z2212,Z2212⟩,⟨Z3327,(R Z7040 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5074 u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5680 u42 42) u106 106),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2362,Z6430,Z2362,Z2362⟩,⟨Z3596,(R Z7183 u82 82),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5224 u84 84) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1630 u24 24),(R (R Z5797 u42 42) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2779 u50 50),(R Z6604 u104 104),(R Z2779 u50 50),(R Z2779 u50 50)⟩,⟨Z3771,(R Z7305 u118 118),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4855 u96 96),(R (R Z7645 u98 98) u104 104),(R u1 Z104 1)⟩,⟨Z1094,(R (R Z5364 u86 86) u96 96),Z1094,Z1094⟩,⟨Z1998,(R Z6103 u82 82),Z1998,Z1998⟩,⟨(R (R Z3229 u118 118) u122 122),Z6807,(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4982 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1338 u82 82) u122 122),(R Z5538 u96 96),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨Z2242,(R (R Z6232 u82 82) u122 122),Z2242,Z2242⟩,⟨Z3433,(R Z7072 u98 98),Z3433,Z3433⟩⟩,⟨⟨Z580,Z5111,Z580,Z580⟩,⟨Z1493,(R Z5717 u96 96),Z1493,Z1493⟩,⟨(R Z2396 u106 106),(R Z6492 u122 122),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3641,(R Z7222 u82 82),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5259 u84 84) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1789,Z5828,Z1789,Z1789⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R Z6651 u104 104) u122 122),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,⟨Z3849,(R Z7354 u98 98),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z160,Z4879,(R Z7681 u122 122),Z160⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5382 u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2039,(R Z6142 u104 104),Z2039,Z2039⟩,⟨(R u127 Z3254 127),Z6831,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R (R (R Z5014 u42 42) u76 76) u106 106),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1382,Z5563,Z1382,Z1382⟩,⟨Z2285,Z6280,Z2285,Z2285⟩,⟨Z3491,(R Z7116 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z647 79),Z5154,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1512,(R Z5748 u96 96),Z1512,Z1512⟩,⟨Z2478,(R Z6536 u98 98),Z2478,Z2478⟩,⟨Z3691,(R Z7243 u82 82),Z3691,Z3691⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5281 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1827,(R (R Z5852 u42 42) u106 106),Z1827,Z1827⟩,⟨Z3018,(R Z6695 u118 118),Z3018,Z3018⟩,⟨Z3883,Z7423,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4927 u76 76) u84 84),(R (R Z7734 u98 98) u104 104),(R u1 Z207 1)⟩,⟨(R Z1282 u81 81),(R Z5403 u86 86),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2056,(R Z6176 u82 82),Z2056,Z2056⟩,⟨(R u63 Z3272 63),(R Z6854 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5036 u42 42) u76 76) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1405,Z5608,Z1405,Z1405⟩,⟨Z2328,(R Z6342 u118 118),Z2328,Z2328⟩,⟨Z3536,(R Z7144 u122 122),Z3536,Z3536⟩⟩,⟨⟨(R u70 Z705 70),(R (R Z5194 u84 84) u86 86),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5769 u42 42) u106 106),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u116 (R u114 Z2685 114) 116),(R (R Z6566 u98 98) u122 122),(R u116 (R u114 Z2685 114) 116),(R u116 (R u114 Z2685 114) 116)⟩,⟨Z3741,(R (R Z7270 u82 82) u118 118),Z3741,Z3741⟩⟩,⟨⟨Z940,(R Z5308 u84 84),Z940,Z940⟩,⟨Z1894,Z5960,Z1894,Z1894⟩,⟨Z3107,(R Z6748 u82 82),Z3107,Z3107⟩,⟨(R (R Z4761 u42 42) u106 106),(R Z7459 u118 118),(R (R Z4761 u42 42) u106 106),(R (R Z4761 u42 42) u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4780 u84 84),(R Z7481 u118 118),(R u1 Z5 1)⟩,⟨(R (R (R Z966 u81 81) u84 84) u115 115),(R Z5317 u86 86),(R (R (R Z966 u81 81) u84 84) u115 115),(R (R (R Z966 u81 81) u84 84) u115 115)⟩,⟨Z1912,Z5970,Z1912,Z1912⟩,⟨(R Z3120 u122 122),(R Z6755 u82 82),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4933 u76 76) u84 84),(R (R Z7748 u98 98) u104 104),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1288,(R Z5412 u86 86),Z1288,Z1288⟩,⟨(R Z2108 u42 42),(R Z6190 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3293 127),(R Z6864 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z482 u42 42),(R (R (R Z5041 u42 42) u76 76) u106 106),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1410,(R (R Z5634 u42 42) u106 106),Z1410,Z1410⟩,⟨Z2341,Z6406,Z2341,Z2341⟩,⟨Z3560,(R Z7165 u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u70 Z714 70),(R (R Z5200 u84 84) u86 86),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5775,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2707 49),Z6579,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3749,(R (R (R Z7277 u82 82) u104 104) u122 122),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4818,(R Z7626 u122 122),(R u1 Z43 1)⟩,⟨Z1045,(R Z5340 u86 86),Z1045,Z1045⟩,⟨Z1941,Z6008,Z1941,Z1941⟩,⟨Z3197,Z6781,Z3197,Z3197⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R Z4966 u76 76),(R Z7823 u104 104),(R (R u70 Z296 70) u86 86)⟩,⟨Z1304,(R (R Z5492 u42 42) u106 106),Z1304,Z1304⟩,⟨Z2223,(R Z6214 u82 82),Z2223,Z2223⟩,⟨Z3359,(R Z7048 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z550 79),(R Z5080 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,(R (R Z5692 u42 42) u106 106),Z1470,Z1470⟩,⟨Z2372,(R Z6448 u122 122),Z2372,Z2372⟩,⟨Z3615,(R Z7191 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z744 79),(R Z5232 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5803,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2815 63),(R Z6623 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3823,Z7332,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4862,(R (R Z7651 u98 98) u122 122),(R u65 Z126 65)⟩,⟨Z1141,(R (R Z5370 u86 86) u96 96),Z1141,Z1141⟩,⟨(R Z2025 u104 104),Z6112,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3237 63),Z6818,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z353,(R (R (R Z4995 u42 42) u76 76) u106 106),Z353,Z353⟩,⟨Z1345,(R (R Z5544 u42 42) u106 106),Z1345,Z1345⟩,⟨Z2251,Z6252,Z2251,Z2251⟩,⟨Z3454,Z7096,Z3454,Z3454⟩⟩,⟨⟨Z589,(R (R Z5131 u42 42) u106 106),Z589,Z589⟩,⟨Z1499,(R Z5724 u96 96),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6506 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3654,(R Z7230 u82 82),Z3654,Z3654⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5267 u84 84) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z5841 u42 42) u106 106),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u49 Z2917 49),Z6660,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3862,(R (R Z7361 u98 98) u122 122),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z165,Z4894,(R Z7692 u98 98),Z165⟩,⟨Z1236,(R Z5388 u86 86),Z1236,Z1236⟩,⟨Z2044,Z6152,Z2044,Z2044⟩,⟨(R u127 Z3259 127),(R Z6837 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5020 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,(R (R Z5570 u42 42) u106 106),Z1393,Z1393⟩,⟨(R Z2293 u76 76),(R Z6292 u122 122),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3500,(R Z7121 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z660 79),Z5164,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1517,Z5755,Z1517,Z1517⟩,⟨(R Z2502 u104 104),(R (R Z6544 u98 98) u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3704,(R (R Z7249 u82 82) u98 98),Z3704,Z3704⟩⟩,⟨⟨(R Z886 u50 50),(R Z5288 u84 84),(R Z886 u50 50),(R Z886 u50 50)⟩,⟨(R Z1842 u52 52),Z5875,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u63 Z3037 63),(R (R Z6711 u118 118) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R (R Z4649 u42 42) u106 106),(R Z7432 u118 118),(R (R Z4649 u42 42) u106 106),(R (R Z4649 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4789 u86 86),(R Z7576 u118 118),(R u1 Z18 1)⟩,⟨Z973,(R Z5327 u86 86),Z973,Z973⟩,⟨(R (R Z1922 u97 97) u117 117),Z5984,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u63 Z3128 63),(R Z6759 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4939 u76 76) u86 86),(R (R (R Z7753 u98 98) u104 104) u122 122),(R u65 Z233 65)⟩,⟨Z1292,Z5418,Z1292,Z1292⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R Z6196 u82 82) u98 98),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R Z3316 u96 96),Z6870,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z491,(R Z5052 u76 76),Z491,Z491⟩,⟨Z1414,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1414,Z1414⟩,⟨Z2348,(R Z6412 u98 98),Z2348,Z2348⟩,⟨Z3574,(R Z7176 u82 82),Z3574,Z3574⟩⟩,⟨⟨Z720,(R (R Z5205 u84 84) u86 86),Z720,Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5780,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2768,Z6587,Z2768,Z2768⟩,⟨Z3760,Z7294,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4838 u96 96),Z7635,(R u65 Z63 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5348 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),Z6016,(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨Z3213,Z6785,Z3213,Z3213⟩⟩,⟨⟨Z300,(R (R (R Z4972 u42 42) u76 76) u106 106),(R (R Z7829 u104 104) u122 122),Z300⟩,⟨Z1308,(R (R Z5514 u42 42) u106 106),Z1308,Z1308⟩,⟨Z2231,(R Z6219 u82 82),Z2231,Z2231⟩,⟨Z3395,Z7057,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z557 79),(R Z5086 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,(R Z5709 u96 96),Z1480,Z1480⟩,⟨Z2382,Z6460,Z2382,Z2382⟩,⟨Z3619,(R (R Z7195 u82 82) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z748 79),(R Z5237 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1736 u42 42) u50 50),Z5813,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R u127 Z2852 127),(R Z6632 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3829,Z7338,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4867,(R Z7665 u118 118),(R u65 Z130 65)⟩,⟨(R u88 Z1158 88),(R Z5374 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2032,Z6126,Z2032,Z2032⟩,⟨(R u63 Z3247 63),Z6823,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z375 u6 6),(R (R Z5006 u76 76) u96 96),(R Z375 u6 6),(R Z375 u6 6)⟩,⟨Z1369,Z5551,Z1369,Z1369⟩,⟨Z2261,Z6258,Z2261,Z2261⟩,⟨Z3460,Z7107,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1503,(R (R (R Z5733 u42 42) u96 96) u106 106),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6515,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3666,(R Z7234 u82 82),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z766 15),(R Z5271 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z5845 u42 42) u106 106),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u49 Z2932 49),(R Z6672 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3868,(R (R Z7381 u104 104) u118 118),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4910 u76 76) u96 96),(R Z7710 u118 118),(R Z189 u76 76)⟩,⟨Z1257,(R Z5396 u86 86),Z1257,Z1257⟩,⟨Z2048,(R Z6166 u122 122),Z2048,Z2048⟩,⟨(R u63 Z3265 63),(R (R Z6841 u98 98) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5025 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1397,Z5583,Z1397,Z1397⟩,⟨Z2303,(R Z6311 u98 98),Z2303,Z2303⟩,⟨Z3512,(R Z7126 u118 118),Z3512,Z3512⟩⟩,⟨⟨Z690,(R (R Z5173 u42 42) u106 106),Z690,Z690⟩,⟨Z1522,(R (R Z5761 u42 42) u106 106),Z1522,Z1522⟩,⟨(R u49 Z2514 49),(R Z6551 u98 98),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3722,(R (R (R Z7255 u82 82) u98 98) u118 118),Z3722,Z3722⟩⟩,⟨⟨Z917,(R (R (R Z5294 u42 42) u84 84) u106 106),Z917,Z917⟩,⟨(R u116 Z1854 116),(R Z5914 u98 98),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z3071,Z6736,Z3071,Z3071⟩,⟨(R (R Z4735 u76 76) u86 86),(R Z7442 u118 118),(R (R Z4735 u76 76) u86 86),(R (R Z4735 u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4794 u86 86),(R (R Z7590 u98 98) u104 104),(R u65 Z24 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z5331 u86 86),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z1926,(R Z5991 u98 98),Z1926,Z1926⟩,⟨(R u127 Z3166 127),Z6764,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u70 Z275 70),(R (R Z4944 u76 76) u86 86),(R (R (R Z7768 u98 98) u118 118) u122 122),(R u70 Z275 70)⟩,⟨Z1296,(R Z5454 u96 96),Z1296,Z1296⟩,⟨Z2189,(R Z6203 u82 82),Z2189,Z2189⟩,⟨Z3324,(R Z6880 u122 122),Z3324,Z3324⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5063 u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5668,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2356,(R Z6423 u104 104),Z2356,Z2356⟩,⟨Z3591,(R Z7180 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1627 u24 24),Z5792,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2775 u50 50),(R Z6599 u122 122),(R Z2775 u50 50),(R Z2775 u50 50)⟩,⟨Z3764,Z7298,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4850 u96 96),(R Z7641 u118 118),(R u1 Z91 1)⟩,⟨Z1081,(R (R (R Z5356 u42 42) u86 86) u106 106),Z1081,Z1081⟩,⟨Z1983,(R Z6027 u122 122),Z1983,Z1983⟩,⟨(R Z3226 u122 122),(R Z6791 u118 118),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4978 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1320,(R Z5533 u96 96),Z1320,Z1320⟩,⟨Z2238,(R (R Z6228 u82 82) u118 118),Z2238,Z2238⟩,⟨Z3418,(R Z7067 u122 122),Z3418,Z3418⟩⟩,⟨⟨Z573,Z5106,Z573,Z573⟩,⟨Z1490,(R Z5714 u96 96),Z1490,Z1490⟩,⟨Z2390,Z6476,Z2390,Z2390⟩,⟨Z3635,(R Z7216 u82 82),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z752 79),(R Z5248 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1782,(R (R Z5820 u42 42) u106 106),Z1782,Z1782⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6640 u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3842,(R Z7346 u104 104),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z155,Z4873,(R (R Z7671 u104 104) u118 118),Z155⟩,⟨Z1181,(R Z5379 u86 86),Z1181,Z1181⟩,⟨Z2036,(R Z6132 u98 98),Z2036,Z2036⟩,⟨(R u127 Z3251 127),(R Z6828 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),(R (R Z5011 u76 76) u96 96),(R (R Z379 u6 6) u24 24),(R (R Z379 u6 6) u24 24)⟩,⟨Z1376,Z5558,Z1376,Z1376⟩,⟨Z2273,Z6270,Z2273,Z2273⟩,⟨Z3467,(R Z7111 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z634 15),Z5149,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1509,(R (R (R Z5737 u42 42) u96 96) u106 106),Z1509,Z1509⟩,⟨Z2454,(R Z6531 u122 122),Z2454,Z2454⟩,⟨Z3686,(R Z7239 u82 82),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z788 79),(R Z5276 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1822,(R (R Z5849 u42 42) u106 106),Z1822,Z1822⟩,⟨(R (R Z2989 u42 42) u50 50),(R Z6686 u122 122),(R (R Z2989 u42 42) u50 50),(R (R Z2989 u42 42) u50 50)⟩,⟨Z3880,Z7412,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4923 u76 76) u84 84),(R (R Z7717 u104 104) u122 122),(R (R Z193 u76 76) u84 84)⟩,⟨Z1264,(R (R (R Z5400 u42 42) u86 86) u106 106),Z1264,Z1264⟩,⟨Z2052,(R Z6172 u82 82),Z2052,Z2052⟩,⟨(R u63 Z3269 63),(R Z6849 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5029 u42 42) u76 76) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1402,(R (R (R Z5601 u42 42) u96 96) u106 106),Z1402,Z1402⟩,⟨Z2319,Z6330,Z2319,Z2319⟩,⟨Z3525,(R (R Z7135 u98 98) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z5177 u42 42) u106 106),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1536,Z5765,Z1536,Z1536⟩,⟨(R u49 Z2607 49),(R (R Z6562 u98 98) u118 118),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3735,(R (R Z7263 u82 82) u118 118),Z3735,Z3735⟩⟩,⟨⟨Z927,(R Z5299 u84 84),Z927,Z927⟩,⟨Z1873,Z5938,Z1873,Z1873⟩,⟨(R Z3097 u52 52),(R Z6741 u104 104),(R Z3097 u52 52),(R Z3097 u52 52)⟩,⟨Z4756,(R (R Z7451 u98 98) u118 118),Z4756,Z4756⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z4813,(R Z7611 u122 122),Z35⟩,⟨Z1026,(R Z5335 u86 86),Z1026,Z1026⟩,⟨Z1932,Z5999,Z1932,Z1932⟩,⟨Z3188,Z6774,Z3188,Z3188⟩⟩,⟨⟨(R u70 Z286 70),(R (R Z4949 u76 76) u86 86),(R Z7798 u104 104),(R u70 Z286 70)⟩,⟨Z1300,(R (R Z5474 u42 42) u106 106),Z1300,Z1300⟩,⟨Z2214,(R (R Z6208 u82 82) u104 104),Z2214,Z2214⟩,⟨Z3328,(R Z7041 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z512,(R Z5075 u86 86),Z512,Z512⟩,⟨Z1447,(R (R Z5687 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2363,Z6432,Z2363,Z2363⟩,⟨Z3598,(R Z7184 u82 82),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z739 15),(R Z5225 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1631 u24 24),(R (R Z5798 u42 42) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2806,Z6608,Z2806,Z2806⟩,⟨Z3773,(R Z7306 u122 122),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4858 u96 96),(R Z7646 u98 98),(R u65 Z115 65)⟩,⟨(R (R Z1097 u6 6) u24 24),(R (R Z5365 u86 86) u96 96),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨Z2001,(R Z6104 u82 82),Z2001,Z2001⟩,⟨(R u63 Z3232 63),(R Z6811 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4984 u42 42) u76 76) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1339 u82 82) u122 122),(R Z5539 u96 96),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨Z2247,Z6234,Z2247,Z2247⟩,⟨Z3434,(R Z7075 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z581,Z5114,Z581,Z581⟩,⟨Z1494,(R (R (R Z5718 u42 42) u96 96) u106 106),Z1494,Z1494⟩,⟨(R Z2397 u106 106),(R Z6494 u98 98),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3642,(R (R Z7226 u82 82) u122 122),Z3642,Z3642⟩⟩,⟨⟨Z758,(R (R (R (R Z5261 u42 42) u84 84) u96 96) u106 106),Z758,Z758⟩,⟨Z1796,Z5832,Z1796,Z1796⟩,⟨(R (R Z2885 u24 24) u52 52),(R (R Z6652 u104 104) u122 122),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,⟨Z3854,(R (R Z7355 u98 98) u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4884 u42 42) u106 106),(R Z7683 u118 118),Z161⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5383 u42 42) u86 86) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2040,(R Z6143 u104 104),Z2040,Z2040⟩,⟨(R u127 Z3255 127),(R Z6832 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z5015 u76 76),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1388,(R (R Z5566 u42 42) u106 106),Z1388,Z1388⟩,⟨(R Z2289 u106 106),(R Z6286 u118 118),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3493,(R Z7117 u122 122),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z648 79),Z5156,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1513,(R Z5749 u96 96),Z1513,Z1513⟩,⟨Z2479,(R Z6539 u98 98),Z2479,Z2479⟩,⟨Z3697,(R Z7244 u82 82),Z3697,Z3697⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5282 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1829,Z5853,Z1829,Z1829⟩,⟨(R u63 Z3019 63),(R Z6696 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3886,(R Z7424 u98 98),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4928 u76 76) u84 84),(R Z7736 u98 98),(R u1 Z211 1)⟩,⟨(R (R Z1283 u81 81) u121 121),(R Z5404 u86 86),(R (R Z1283 u81 81) u121 121),(R (R Z1283 u81 81) u121 121)⟩,⟨Z2083,(R Z6182 u82 82),Z2083,Z2083⟩,⟨(R u63 Z3273 63),(R Z6856 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5037 u42 42) u76 76) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1406,(R (R Z5610 u42 42) u106 106),Z1406,Z1406⟩,⟨Z2329,(R Z6343 u118 118),Z2329,Z2329⟩,⟨Z3542,(R Z7151 u122 122),Z3542,Z3542⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z5195 u84 84) u86 86),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5770 u42 42) u106 106),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u116 (R u114 Z2687 114) 116),(R (R Z6567 u98 98) u122 122),(R u116 (R u114 Z2687 114) 116),(R u116 (R u114 Z2687 114) 116)⟩,⟨Z3743,(R (R Z7272 u82 82) u104 104),Z3743,Z3743⟩⟩,⟨⟨Z941,(R Z5309 u84 84),Z941,Z941⟩,⟨Z1896,(R Z5962 u82 82),Z1896,Z1896⟩,⟨(R u116 Z3114 116),(R Z6749 u82 82),(R u116 Z3114 116),(R u116 Z3114 116)⟩,⟨Z4767,(R Z7466 u118 118),Z4767,Z4767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4785 u86 86),Z7567,(R u1 Z8 1)⟩,⟨(R (R (R Z967 u81 81) u84 84) u115 115),(R Z5318 u86 86),(R (R (R Z967 u81 81) u84 84) u115 115),(R (R (R Z967 u81 81) u84 84) u115 115)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5978,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z3124,(R Z6756 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z4935 u76 76) u84 84),(R (R Z7749 u98 98) u104 104),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1289,(R Z5413 u86 86),Z1289,Z1289⟩,⟨Z2109,(R Z6192 u82 82),Z2109,Z2109⟩,⟨(R u127 Z3295 127),(R Z6865 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z483 u42 42),(R Z5043 u76 76),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1411,(R (R Z5635 u42 42) u106 106),Z1411,Z1411⟩,⟨Z2344,Z6408,Z2344,Z2344⟩,⟨Z3561,(R Z7166 u122 122),Z3561,Z3561⟩⟩,⟨⟨(R u70 Z715 70),(R (R (R (R Z5201 u42 42) u84 84) u86 86) u106 106),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5776,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2719 49),Z6580,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3756,(R (R Z7285 u82 82) u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4819 u42 42) u106 106),(R Z7629 u122 122),(R u1 Z44 1)⟩,⟨Z1046,(R (R Z5341 u86 86) u96 96),Z1046,Z1046⟩,⟨(R Z1948 u6 6),Z6011,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z3200,Z6782,Z3200,Z3200⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R (R Z4968 u76 76) u96 96),(R (R Z7825 u104 104) u118 118),(R (R u70 Z297 70) u86 86)⟩,⟨Z1305,(R (R Z5493 u42 42) u106 106),Z1305,Z1305⟩,⟨Z2224,(R Z6215 u82 82),Z2224,Z2224⟩,⟨Z3366,(R (R Z7051 u82 82) u118 118),Z3366,Z3366⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5081 u42 42) u86 86) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z5699,Z1471,Z1471⟩,⟨Z2376,Z6452,Z2376,Z2376⟩,⟨Z3616,(R (R Z7192 u82 82) u98 98),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z745 79),(R Z5234 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1733 u42 42) u50 50),Z5805,(R (R Z1733 u42 42) u50 50),(R (R Z1733 u42 42) u50 50)⟩,⟨(R u63 Z2826 63),(R Z6627 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3826,(R Z7333 u98 98),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4863,(R Z7653 u104 104),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),(R (R Z5371 u86 86) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2027 u104 104),Z6118,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3238 63),(R Z6819 u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z360,(R (R Z5002 u76 76) u96 96),Z360,Z360⟩,⟨Z1356,Z5547,Z1356,Z1356⟩,⟨Z2252,(R Z6254 u98 98),Z2252,Z2252⟩,⟨Z3455,(R Z7097 u98 98),Z3455,Z3455⟩⟩,⟨⟨Z590,Z5134,Z590,Z590⟩,⟨Z1500,(R (R (R Z5725 u42 42) u96 96) u106 106),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6507 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3661,(R (R Z7231 u82 82) u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z763 15),(R Z5268 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1813 u97 97),(R (R Z5842 u42 42) u106 106),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u49 Z2920 49),(R Z6667 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3863,(R Z7368 u118 118),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z166,Z4898,(R (R Z7695 u98 98) u118 118),Z166⟩,⟨Z1247,(R Z5389 u86 86),Z1247,Z1247⟩,⟨Z2045,Z6156,Z2045,Z2045⟩,⟨(R u127 Z3260 127),(R Z6838 u122 122),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5021 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,(R (R Z5571 u42 42) u106 106),Z1394,Z1394⟩,⟨(R (R Z2294 u76 76) u106 106),Z6298,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3506,Z7122,Z3506,Z3506⟩⟩,⟨⟨Z669,(R (R Z5165 u42 42) u106 106),Z669,Z669⟩,⟨Z1518,Z5757,Z1518,Z1518⟩,⟨Z2503,(R Z6546 u98 98),Z2503,Z2503⟩,⟨Z3706,(R (R (R Z7250 u82 82) u98 98) u104 104),Z3706,Z3706⟩⟩,⟨⟨(R Z887 u50 50),(R Z5289 u84 84),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1843 u52 52),Z5882,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u127 Z3050 127),(R (R Z6712 u118 118) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R (R Z4651 u42 42) u106 106),(R Z7434 u98 98),(R (R Z4651 u42 42) u106 106),(R (R Z4651 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4790 u86 86),(R Z7577 u122 122),(R u65 Z19 65)⟩,⟨Z978,(R Z5328 u86 86),Z978,Z978⟩,⟨(R (R Z1923 u97 97) u117 117),Z5985,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u63 Z3140 63),(R Z6760 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4941 u76 76) u86 86) u96 96),(R Z7759 u98 98),(R u65 Z237 65)⟩,⟨Z1293,Z5419,Z1293,Z1293⟩,⟨(R (R (R Z2133 u97 97) u106 106) u121 121),(R Z6198 u82 82),(R (R (R Z2133 u97 97) u106 106) u121 121),(R (R (R Z2133 u97 97) u106 106) u121 121)⟩,⟨Z3317,(R Z6876 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z502,(R Z5054 u76 76),Z502,Z502⟩,⟨Z1418,(R Z5659 u96 96),Z1418,Z1418⟩,⟨Z2350,Z6416,Z2350,Z2350⟩,⟨Z3575,(R Z7177 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5206 u84 84) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5783,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2769,Z6588,Z2769,Z2769⟩,⟨Z3761,Z7295,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4842 u42 42) u106 106),(R Z7636 u104 104),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R Z5351 u86 86),(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,⟨Z1977,(R Z6022 u118 118),Z1977,Z1977⟩,⟨Z3219,(R Z6786 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z309 15),(R Z4973 u76 76),(R (R (R Z7832 u104 104) u118 118) u122 122),(R u15 Z309 15)⟩,⟨Z1309,Z5515,Z1309,Z1309⟩,⟨Z2235,(R Z6220 u82 82),Z2235,Z2235⟩,⟨Z3397,(R Z7061 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R Z562 u76 76),(R Z5087 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1481,(R (R (R Z5710 u42 42) u96 96) u106 106),Z1481,Z1481⟩,⟨Z2384,Z6470,Z2384,Z2384⟩,⟨Z3620,(R Z7197 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z749 79),(R Z5238 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1737 u42 42) u50 50),(R (R Z5817 u42 42) u106 106),(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩,⟨Z2859,(R Z6634 u104 104),Z2859,Z2859⟩,⟨Z3830,Z7339,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z139,Z4868,(R Z7667 u104 104),Z139⟩,⟨(R u88 Z1159 88),(R (R (R Z5375 u42 42) u86 86) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2033,Z6128,Z2033,Z2033⟩,⟨(R u127 Z3248 127),Z6824,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),(R (R Z5008 u76 76) u96 96),(R (R Z376 u6 6) u24 24),(R (R Z376 u6 6) u24 24)⟩,⟨Z1370,(R (R Z5552 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2262,Z6262,Z2262,Z2262⟩,⟨Z3462,(R Z7108 u98 98),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z621 15),(R Z5144 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,(R (R (R Z5734 u42 42) u96 96) u106 106),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6516,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3670,(R (R Z7236 u82 82) u118 118),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z767 15),(R Z5273 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1818,(R (R Z5846 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2966,(R Z6682 u118 118),Z2966,Z2966⟩,⟨Z3874,(R (R Z7382 u104 104) u122 122),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4914 u42 42) u76 76) u106 106),(R Z7713 u104 104),(R Z190 u84 84)⟩,⟨Z1259,(R (R (R Z5397 u42 42) u86 86) u106 106),Z1259,Z1259⟩,⟨Z2049,(R Z6167 u122 122),Z2049,Z2049⟩,⟨(R u63 Z3266 63),(R Z6843 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z5026 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,(R (R Z5591 u42 42) u106 106),Z1399,Z1399⟩,⟨Z2304,(R Z6312 u98 98),Z2304,Z2304⟩,⟨Z3514,(R Z7127 u122 122),Z3514,Z3514⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z5174 u42 42) u106 106),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1525,Z5762,Z1525,Z1525⟩,⟨(R u49 Z2515 49),(R Z6552 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3724,(R (R (R Z7256 u82 82) u98 98) u122 122),Z3724,Z3724⟩⟩,⟨⟨Z922,(R (R (R Z5295 u42 42) u84 84) u106 106),Z922,Z922⟩,⟨(R u116 Z1864 116),(R Z5915 u98 98),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z3087,Z6737,Z3087,Z3087⟩,⟨(R Z4737 u76 76),(R Z7444 u98 98),(R Z4737 u76 76),(R Z4737 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4795 u86 86),(R Z7592 u98 98),(R u65 Z25 65)⟩,⟨(R (R Z996 u24 24) u52 52),(R Z5332 u86 86),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z1927,(R Z5992 u98 98),Z1927,Z1927⟩,⟨(R (R Z3175 u117 117) u121 121),Z6768,(R (R Z3175 u117 117) u121 121),(R (R Z3175 u117 117) u121 121)⟩⟩,⟨⟨(R u70 Z277 70),(R (R (R (R Z4945 u42 42) u76 76) u86 86) u106 106),(R Z7777 u104 104),(R u70 Z277 70)⟩,⟨Z1297,(R (R (R Z5457 u42 42) u96 96) u106 106),Z1297,Z1297⟩,⟨Z2191,(R Z6204 u82 82),Z2191,Z2191⟩,⟨Z3325,(R (R Z6883 u118 118) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z5066 u42 42) u84 84) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5671,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2357,(R Z6424 u104 104),Z2357,Z2357⟩,⟨Z3593,(R (R Z7181 u82 82) u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z731 15),(R Z5222 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1628 u24 24),Z5793,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2776 u50 50),(R Z6600 u122 122),(R Z2776 u50 50),(R Z2776 u50 50)⟩,⟨Z3765,Z7299,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4851 u96 96),(R Z7642 u122 122),(R u1 Z92 1)⟩,⟨Z1083,(R Z5359 u86 86),Z1083,Z1083⟩,⟨Z1984,(R Z6028 u122 122),Z1984,Z1984⟩,⟨(R Z3227 u118 118),(R Z6792 u122 122),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4980 u76 76) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1326,(R (R (R Z5535 u42 42) u96 96) u106 106),Z1326,Z1326⟩,⟨Z2240,(R (R Z6230 u82 82) u122 122),Z2240,Z2240⟩,⟨Z3420,Z7070,Z3420,Z3420⟩⟩,⟨⟨Z577,(R (R Z5108 u42 42) u106 106),Z577,Z577⟩,⟨Z1491,(R Z5715 u96 96),Z1491,Z1491⟩,⟨Z2394,(R Z6490 u122 122),Z2394,Z2394⟩,⟨Z3637,(R (R Z7217 u82 82) u98 98),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5251 u42 42) u84 84) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1787,(R (R Z5821 u42 42) u106 106),Z1787,Z1787⟩,⟨(R (R Z2882 u24 24) u52 52),(R (R Z6646 u104 104) u118 118),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,⟨Z3847,Z7348,Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4876 u42 42) u106 106),(R (R Z7672 u104 104) u122 122),Z158⟩,⟨(R u88 Z1218 88),(R Z5380 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2037,Z6136,Z2037,Z2037⟩,⟨(R u127 Z3252 127),(R Z6829 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z5012 u76 76),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1377,(R (R Z5559 u42 42) u106 106),Z1377,Z1377⟩,⟨Z2274,Z6276,Z2274,Z2274⟩,⟨Z3488,Z7113,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5150 u42 42) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R Z5743 u96 96),Z1510,Z1510⟩,⟨Z2465,(R Z6532 u122 122),Z2465,Z2465⟩,⟨Z3689,(R Z7240 u82 82),Z3689,Z3689⟩⟩,⟨⟨(R u79 Z793 79),(R Z5277 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1823,(R (R Z5850 u42 42) u106 106),Z1823,Z1823⟩,⟨(R (R Z2990 u42 42) u50 50),(R Z6687 u122 122),(R (R Z2990 u42 42) u50 50),(R (R Z2990 u42 42) u50 50)⟩,⟨Z3881,(R Z7416 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4924 u76 76) u84 84),(R Z7725 u118 118),Z194⟩,⟨Z1267,(R (R (R Z5401 u42 42) u86 86) u106 106),Z1267,Z1267⟩,⟨Z2053,(R Z6173 u82 82),Z2053,Z2053⟩,⟨(R u63 Z3270 63),Z6850,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5032 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1403,(R Z5604 u96 96),Z1403,Z1403⟩,⟨Z2326,Z6332,Z2326,Z2326⟩,⟨Z3528,(R (R Z7136 u98 98) u122 122),Z3528,Z3528⟩⟩,⟨⟨(R Z697 u6 6),Z5189,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1545,Z5766,Z1545,Z1545⟩,⟨(R u49 Z2610 49),(R (R Z6563 u98 98) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3737,(R (R Z7264 u82 82) u122 122),Z3737,Z3737⟩⟩,⟨⟨Z934,(R Z5301 u84 84),Z934,Z934⟩,⟨Z1892,(R Z5947 u118 118),Z1892,Z1892⟩,⟨(R u116 Z3105 116),(R Z6746 u118 118),(R u116 Z3105 116),(R u116 Z3105 116)⟩,⟨(R Z4757 u96 96),(R (R Z7452 u98 98) u122 122),(R Z4757 u96 96),(R Z4757 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4815 u96 96),(R Z7613 u104 104),(R u1 Z37 1)⟩,⟨Z1031,(R Z5336 u86 86),Z1031,Z1031⟩,⟨Z1935,(R Z6004 u104 104),Z1935,Z1935⟩,⟨Z3194,Z6775,Z3194,Z3194⟩⟩,⟨⟨(R u70 Z288 70),(R (R Z4950 u76 76) u86 86),(R Z7799 u104 104),(R u70 Z288 70)⟩,⟨Z1301,(R (R Z5481 u42 42) u106 106),Z1301,Z1301⟩,⟨Z2217,(R Z6210 u82 82),Z2217,Z2217⟩,⟨Z3351,(R Z7042 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5077 u86 86) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,(R (R Z5689 u42 42) u106 106),Z1452,Z1452⟩,⟨Z2364,Z6436,Z2364,Z2364⟩,⟨Z3602,(R (R Z7186 u82 82) u118 118),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z741 15),(R Z5226 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5799 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2808 63),Z6611,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3810,(R Z7325 u104 104),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4859,(R Z7647 u98 98),(R u65 Z116 65)⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R (R (R Z5366 u42 42) u86 86) u96 96) u106 106),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨Z2002,Z6106,Z2002,Z2002⟩,⟨(R u63 Z3233 63),Z6814,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4985 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1340 u82 82) u122 122),(R Z5541 u96 96),(R (R Z1340 u82 82) u122 122),(R (R Z1340 u82 82) u122 122)⟩,⟨Z2248,Z6242,Z2248,Z2248⟩,⟨Z3437,(R Z7080 u118 118),Z3437,Z3437⟩⟩,⟨⟨Z582,(R (R Z5120 u42 42) u106 106),Z582,Z582⟩,⟨Z1495,(R Z5721 u96 96),Z1495,Z1495⟩,⟨(R Z2399 u106 106),(R Z6495 u98 98),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3644,(R Z7227 u82 82),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5264 u84 84) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1798,(R (R Z5838 u42 42) u106 106),Z1798,Z1798⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6654,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,⟨Z3858,(R Z7356 u98 98),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4885 u42 42) u106 106),(R (R Z7687 u118 118) u122 122),Z162⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5384 u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2041,(R Z6144 u104 104),Z2041,Z2041⟩,⟨(R u127 Z3256 127),Z6833,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z406,(R Z5017 u76 76),Z406,Z406⟩,⟨Z1389,(R (R Z5567 u42 42) u106 106),Z1389,Z1389⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6287 u118 118),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3495,(R Z7118 u98 98),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z657 79),Z5157,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1514,(R Z5751 u96 96),Z1514,Z1514⟩,⟨Z2492,(R Z6540 u98 98),Z2492,Z2492⟩,⟨Z3699,(R (R Z7246 u82 82) u118 118),Z3699,Z3699⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5283 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1831,Z5858,Z1831,Z1831⟩,⟨(R u63 Z3023 63),(R Z6699 u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨(R Z4213 u84 84),Z7426,(R Z4213 u84 84),(R Z4213 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106),(R (R Z7739 u98 98) u118 118),(R u1 Z213 1)⟩,⟨(R (R Z1285 u81 81) u121 121),(R Z5406 u86 86),(R (R Z1285 u81 81) u121 121),(R (R Z1285 u81 81) u121 121)⟩,⟨(R Z2104 u42 42),(R Z6184 u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3274 63),Z6857,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z459,(R (R (R Z5038 u42 42) u76 76) u106 106),Z459,Z459⟩,⟨Z1407,Z5615,Z1407,Z1407⟩,⟨Z2330,(R Z6346 u122 122),Z2330,Z2330⟩,⟨Z3543,(R Z7153 u104 104),Z3543,Z3543⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z5196 u84 84) u86 86),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1551 u86 86),(R (R Z5771 u42 42) u106 106),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u116 Z2690 116),(R (R Z6568 u98 98) u122 122),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3745,(R (R Z7273 u82 82) u104 104),Z3745,Z3745⟩⟩,⟨⟨Z943,(R Z5311 u84 84),Z943,Z943⟩,⟨Z1899,(R Z5963 u82 82),Z1899,Z1899⟩,⟨(R u116 Z3115 116),(R Z6752 u82 82),(R u116 Z3115 116),(R u116 Z3115 116)⟩,⟨(R (R Z4768 u84 84) u86 86),(R Z7469 u104 104),(R (R Z4768 u84 84) u86 86),(R (R Z4768 u84 84) u86 86)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27046 ok27046)
