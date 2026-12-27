import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s34442 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023663) (lf 1098979471933505592) (lf 57349)) (node (lf 319523) (lf 79173159125008) (lf 319523) (lf 319523)) (node (lf 57730333745221) (lf 963880277192015924) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 1062947375842844722) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944059559947) (lf 3457321) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328850567594819598) (lf 100066027552796) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396644407632502259728) (lf 1008908579434659898) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040943819) (lf 15570108424) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161240211) (lf 3227987) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289750364200) (lf 927843783054671912) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 134704470319301) (lf 13825441870) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990771) (lf 9932832788) (lf 1990771) (lf 1990771))) (node (node (lf 51131384569869) (lf 3375485) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 8265042159511796252716) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68725987057755) (lf 127550328922120) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445950943320) (lf 107764488110136) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 872488965) (lf 17249018097) (lf 1098981670956761148) (lf 872488965)) (node (lf 100617059360903) (lf 8265042144118633463824) (lf 100617059360903) (lf 100617059360903)) (node (lf 127557309112518) (lf 1008922871206674484) (lf 127557309112518) (lf 127557309112518)) (node (lf 6912794663) (lf 1062957271447494724) (lf 6912794663) (lf 6912794663))) (node (node (lf 774698310208405636) (lf 3424565) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816619585683) (lf 7896107269240841109532) (lf 102816619585683) (lf 102816619585683)) (node (lf 1080987069898621072) (lf 136352327729216) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507057823917) (lf 107758045659144) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108525670533) (lf 3244381) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399583387) (lf 14227767336) (lf 103916399583387) (lf 103916399583387)) (node (lf 103367511432038939215151126) (lf 131956428636256) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 8117513229723985657876) (lf 2007157) (lf 2007157))) (node (node (lf 103914386137229) (lf 109955995164712) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 8265123224305089069100) (lf 1663171) (lf 1663171)) (node (lf 123709890928797) (lf 12819005460) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153058410180968632) (lf 129754989428796) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 4764803079) (lf 3227913) (lf 936857580050448454) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 8855419019271705673744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053955576127045770) (lf 116560447045686) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129453998121) (lf 115455096979538) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745222791) (lf 3506497) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864341) (lf 954848891231698972) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410953375891) (lf 123158724870216) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194319) (lf 97865930522636) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416458901) (lf 3178857) (lf 12416458901) (lf 12416458901)) (node (lf 68723570860085) (lf 1008923970718318632) (lf 68723570860085) (lf 68723570860085)) (node (lf 66526426882121) (lf 1008919574550937678) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905641205973) (lf 7305757421183091310630) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 778255) (lf 1015875) (lf 778255) (lf 778255)) (node (lf 56630687948871) (lf 113261375242286) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332555800657) (lf 11409285162) (lf 53332555800657) (lf 53332555800657)) (node (lf 68727732084797) (lf 13556711498) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1138699) (lf 3293461) (lf 1138699) (lf 1138699)) (node (lf 59927477723179) (lf 7084324429206577840156) (lf 59927477723179) (lf 59927477723179)) (node (lf 8191291231262545068174) (lf 864793391358541882) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1080992019110461640) (lf 882786895388639240) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 114358941237388) (lf 3162443) (lf 114358941237388) (lf 114358941237388)) (node (lf 135802102669463) (lf 105557411659816) (lf 135802102669463) (lf 135802102669463)) (node (lf 46734814781461) (lf 8265105225299742343240) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577380161132323242064) (lf 8707745985290935238668) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14698127515) (lf 3539313) (lf 14698127515) (lf 14698127515)) (node (lf 864795044787617948) (lf 954857684640104492) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 104576584825608357357895706) (lf 1080983765658763354) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130743) (lf 120957688315946) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214830097) (lf 1008885487810969616) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 963870381587218484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106994141370981130044981282) (lf 1564760) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007735) (lf 16375513176) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 155655) (lf 9445859000902036996286) (lf 7674728343549600366652) (lf 155655)) (node (lf 1867948) (lf 102264245534736) (lf 1867948) (lf 1867948)) (node (lf 48933703852041) (lf 13825065012) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908965) (lf 882808887433527356) (lf 1908965) (lf 1908965))) (node (node (lf 9887652997286160605194) (lf 3244331) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1071961176664260774) (lf 8264979100320919928860) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912858284177) (lf 7822320312737077985344) (lf 114912858284177) (lf 114912858284177)) (node (lf 15772246187) (lf 891810587452260360) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801187861) (lf 3408215) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711688377) (lf 12885426216) (lf 16711688377) (lf 16711688377)) (node (lf 121510330671253) (lf 131955623329876) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986896947) (lf 134150351650836) (lf 7986896947) (lf 7986896947))) (node (node (lf 85837127663781805736280076) (lf 3473789) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 141300197728441) (lf 117659287601196) (lf 141300197728441) (lf 141300197728441)) (node (lf 68725718605853) (lf 9395757068) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775554793) (lf 12348751928) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 4630618117) (lf 17248952513) (lf 8560181070686570725444) (lf 4630618117)) (node (lf 100067236438150) (lf 116557896908816) (lf 100067236438150) (lf 100067236438150)) (node (lf 50033081278475) (lf 1080987063388209204) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638257831) (lf 990900776048754758) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3506487) (lf 1171471) (lf 1171471)) (node (lf 133053390700723) (lf 900805695703154716) (lf 133053390700723) (lf 133053390700723)) (node (lf 50033618214931) (lf 9150539929242110165056) (lf 50033618214931) (lf 50033618214931)) (node (lf 131957302050988) (lf 936857579513495560) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 5838921751) (lf 3375457) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109995) (lf 16107044904) (lf 138001260109995) (lf 138001260109995)) (node (lf 135804116164759) (lf 16107143280) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727597867109) (lf 97867675353126) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 6936696433977169445004) (lf 8322048040) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953868501719538221060) (lf 1116987273910353964) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 121510666338460) (lf 891794096455729172) (lf 121510666338460) (lf 121510666338460)) (node (lf 8389615707) (lf 114362363281476) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 11208417415) (lf 3195149) (lf 9003002008747719229510) (lf 11208417415)) (node (lf 96218878664843) (lf 819740897712603164) (lf 96218878664843) (lf 96218878664843)) (node (lf 44535523139655) (lf 136351656640566) (lf 44535523139655) (lf 44535523139655)) (node (lf 108807751456828358694338600) (lf 120952655151192) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1187857) (lf 3195205) (lf 1187857) (lf 1187857)) (node (lf 11363716799950966136852) (lf 1008892086760243228) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8929188018558074372242) (lf 7822347338732888768584) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040911055) (lf 108861046964236) (lf 16040911055) (lf 16040911055))) (node (node (lf 12349259924) (lf 3178861) (lf 12349259924) (lf 12349259924)) (node (lf 68723839311925) (lf 119855089664040) (lf 68723839311925) (lf 68723839311925)) (node (lf 66526963769417) (lf 8855446078252865290324) (lf 66526963769417) (lf 66526963769417)) (node (lf 1117027414004498644) (lf 7748515307749944885286) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1319055) (lf 702640710196887568) (lf 1319055) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 123156980039726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345474257) (lf 12819251250) (lf 141302345474257) (lf 141302345474257)) (node (lf 68727329366077) (lf 13959364688) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 5033517067) (lf 3391773) (lf 5033517067) (lf 5033517067)) (node (lf 11611234445) (lf 774704906136551452) (lf 11611234445) (lf 11611234445)) (node (lf 1712209) (lf 900822188377571386) (lf 1712209) (lf 1712209)) (node (lf 1925227) (lf 11408850952) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 3293515) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 131948911951912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133264076821) (lf 8855419050058031251528) (lf 51133264076821) (lf 51133264076821)) (node (lf 132507192107217) (lf 7231871355800711905300) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14698111115) (lf 3309941) (lf 14698111115) (lf 14698111115)) (node (lf 105565801250972) (lf 7379517379178834346028) (lf 105565801250972) (lf 105565801250972)) (node (lf 138003542139083) (lf 76972189384712) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577781943) (lf 882798991359115306) (lf 16577781943) (lf 16577781943))) (node (node (lf 6509830161) (lf 7084324422609508073488) (lf 6509830161) (lf 6509830161)) (node (lf 48933166964805) (lf 927843783054671924) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 14967079004) (lf 1876163) (lf 1876163)) (node (lf 974943) (lf 129757942218856) (lf 974943) (lf 974943))))) (node (node (node (node (lf 1138821) (lf 8658067553) (lf 9002893916859104002108) (lf 1138821)) (node (lf 1368103) (lf 7379562399781945344016) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 15033172020) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 1044938474623066172) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743115) (lf 3440943) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 105563585773596) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 9150485886046581620800) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727060930661) (lf 1044936275599491080) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 83418980840616371454885892) (lf 3227993) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 67624059232307) (lf 13422362664) (lf 67624059232307) (lf 67624059232307)) (node (lf 990909030104334484) (lf 123159664394326) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662547) (lf 7305793440084505690132) (lf 16443662547) (lf 16443662547))) (node (node (lf 103914386186381) (lf 3383707) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151776) (lf 11543740460) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 68725718556701) (lf 891789698409218060) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956283577) (lf 107764756545596) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 945863679793578052) (lf 13221601413)) (node (lf 1035927981531652230) (lf 131951059927056) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175328519691862294538) (lf 105565330604086) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577781927) (lf 111057050468426) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154239499) (lf 3440955) (lf 3154239499) (lf 3154239499)) (node (lf 33538930286643) (lf 119857237147676) (lf 33538930286643) (lf 33538930286643)) (node (lf 102158438020455122562727954) (lf 9150548936441364922432) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584211051) (lf 114355115524104) (lf 7584211051) (lf 7584211051))) (node (node (lf 1499287) (lf 3490145) (lf 1499287) (lf 1499287)) (node (lf 9224227824150620029082) (lf 963883575726948392) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1108007568553951382) (lf 954876379022393422) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528305913909) (lf 108862791794726) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8117414155484147122316) (lf 548916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 117111478853765) (lf 100067235512366) (lf 117111478853765) (lf 117111478853765)) (node (lf 778331) (lf 81370236518420) (lf 778331) (lf 778331)) (node (lf 114248065300118170422165562) (lf 127556503011396) (lf 114248065300118170422165562) (lf 114248065300118170422165562)))) (node (node (node (lf 22541129293831) (lf 3375377) (lf 9003002015344788996178) (lf 22541129293831)) (node (lf 102816082649227) (lf 10469310492) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912858300615) (lf 8043744286519220420662) (lf 114912858300615) (lf 114912858300615)) (node (lf 132506789404873) (lf 1062970465587028060) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44531361882121) (lf 3342661) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508503) (lf 864785690750451752) (lf 65424767508503) (lf 65424767508503)) (node (lf 51133264076883) (lf 9150512912042392404040) (lf 51133264076883) (lf 51133264076883)) (node (lf 1974385) (lf 120955675049996) (lf 1974385) (lf 1974385))) (node (node (lf 1946378259) (lf 3342701) (lf 1946378259) (lf 1946378259)) (node (lf 33538661785629) (lf 136347764326440) (lf 33538661785629) (lf 33538661785629)) (node (lf 12691900403601495457864) (lf 1117009264142909524) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8121147479) (lf 97867943788586) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269903) (lf 7822122127965194256400) (lf 1269903) (lf 1269903)) (node (lf 127007486189767) (lf 8265069182209072152622) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214564941984) (lf 13154115652) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 114852675792889672658419772) (lf 134154378182736) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13624254603) (lf 3359007) (lf 13624254603) (lf 13624254603)) (node (lf 12684992653) (lf 837755296490618908) (lf 12684992653) (lf 12684992653)) (node (lf 62128917192783) (lf 119859250413626) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315742763) (lf 12616957960) (lf 7315742763) (lf 7315742763))) (node (node (lf 5570453523) (lf 3490127) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136309) (lf 12214255656) (lf 66524279136309) (lf 66524279136309)) (node (lf 64327672045637) (lf 1008916276016054344) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419347153) (lf 97866467393556) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 15944730714125) (lf 3424633) (lf 15944730714125) (lf 15944730714125)) (node (lf 516143) (lf 105564659515436) (lf 516143) (lf 516143)) (node (lf 120410684874907) (lf 103360468844552) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528440393833) (lf 111062620389426) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12953329821) (lf 8264925050528321617936) (lf 12953329821) (lf 12953329821)) (node (lf 57729796874311) (lf 900825483422728244) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990851) (lf 15838576703) (lf 1990851) (lf 1990851)) (node (lf 2105595) (lf 8560136028093227171896) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 1204359) (lf 8658034753) (lf 8707809062073997606972) (lf 1204359)) (node (lf 56628540153895) (lf 109960827043856) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035269) (lf 1008919572671742004) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 945863680263340100) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293082253) (lf 3162419) (lf 95118293082253) (lf 95118293082253)) (node (lf 63225878454323) (lf 864776898684125212) (lf 63225878454323) (lf 63225878454323)) (node (lf 1080987069898670280) (lf 117660629778496) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13429788193594314407980) (lf 103359999082504) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 117108525670547) (lf 3391835) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550600218) (lf 1008916274136809512) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1098999269653250196) (lf 123159932829786) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16846315731) (lf 8560172037099036901396) (lf 16846315731) (lf 16846315731))) (node (node (lf 103914654638229) (lf 10469269532) (lf 103914654638229) (lf 103914654638229)) (node (lf 614467) (lf 9150539918246993887276) (lf 614467) (lf 614467)) (node (lf 12839492374438441811996) (lf 76972190007308) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445854497302812360888) (lf 115461338054716) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1044942872669519940) (lf 1105927)) (node (lf 57728185999369) (lf 8043735258429244735504) (lf 57728185999369) (lf 57728185999369)) (node (lf 129206509461643) (lf 7600959378354602573878) (lf 129206509461643) (lf 129206509461643)) (node (lf 66528037642343) (lf 945870277333106768) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11745239183) (lf 3375425) (lf 11745239183) (lf 11745239183)) (node (lf 64325524299827) (lf 10469998620) (lf 64325524299827) (lf 64325524299827)) (node (lf 118211795902611) (lf 113263120072776) (lf 118211795902611) (lf 118211795902611)) (node (lf 7449927727) (lf 1099005860212703240) (lf 7449927727) (lf 7449927727))) (node (node (lf 12282159239) (lf 3195235) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026805) (lf 1008922871206674472) (lf 35738222026805) (lf 35738222026805)) (node (lf 48934106603593) (lf 8265123242996786741326) (lf 48934106603593) (lf 48934106603593)) (node (lf 112434528969722038816768052) (lf 120957419880486) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 221207) (lf 12885426211) (lf 221207) (lf 221207)) (node (lf 8412670170696942895236) (lf 837765196524503086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827035) (lf 12819152934) (lf 1827035) (lf 1827035)) (node (lf 16846250171) (lf 13288276038) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 79791760605864921497911300) (lf 3490065) (lf 9003074085033454960744) (lf 79791760605864921497911300)) (node (lf 1053944578930204810) (lf 1008892084880736284) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 114912858267791) (lf 7379562422871689527354) (lf 114912858267791) (lf 114912858267791)) (node (lf 136904835899593) (lf 801717702841434120) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10035389081661512712200) (lf 3260743) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 101717107957927) (lf 900815587817930792) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995625029) (lf 8855392028460266979400) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129722695761) (lf 8707664920497642422284) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6107389979) (lf 3441009) (lf 6107389979) (lf 6107389979)) (node (lf 106115557187757) (lf 837764092583641132) (lf 106115557187757) (lf 106115557187757)) (node (lf 51133398278219) (lf 9150593984532266614870) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986667575) (lf 111062083518506) (lf 7986667575) (lf 7986667575))) (node (node (lf 1564823) (lf 819734300642836496) (lf 1564823) (lf 1564823)) (node (lf 127008023109831) (lf 1008901982364893230) (lf 127008023109831) (lf 127008023109831)) (node (lf 942181) (lf 13959299135) (lf 942181) (lf 942181)) (node (lf 114852675792886373586534460) (lf 134154512400466) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13624369291) (lf 3227943) (lf 13624369291) (lf 13624369291)) (node (lf 1062952877763674252) (lf 954848888547082268) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750363153) (lf 12483264570) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040960235) (lf 13959299080) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161191059) (lf 3244369) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542185) (lf 100063880069160) (lf 35737953542185) (lf 35737953542185)) (node (lf 102762974726248130400632852) (lf 119860592590926) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587536) (lf 108861583835156) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 33537319477261) (lf 3539321) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564847) (lf 109962706092076) (lf 1564847) (lf 1564847)) (node (lf 9224371956933029609626) (lf 114355585286152) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528306077785) (lf 127555295051826) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1843361) (lf 9664102416) (lf 1843361) (lf 1843361)) (node (lf 57729259986953) (lf 105561438289972) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 16376127604) (lf 7852597349) (lf 7852597349)) (node (lf 2105535) (lf 8560172056890246201400) (lf 2105535) (lf 2105535)))))) (node (node (node (node (node (lf 90117) (lf 2023615) (lf 9003002001051137835064) (lf 90117)) (node (lf 352291) (lf 7379517363785671557136) (lf 352291) (lf 352291)) (node (lf 48933166948361) (lf 1008916274136809524) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709733) (lf 891813887665029176) (lf 15906709733) (lf 15906709733))) (node (node (lf 15944059559941) (lf 3506473) (lf 15944059559941) (lf 15944059559941)) (node (lf 96218744414351) (lf 7084387479601361141788) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716465226540187664) (lf 1080966173472718906) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16040943787) (lf 15838576648) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161436819) (lf 3277139) (lf 14161436819) (lf 14161436819)) (node (lf 12953526455) (lf 954865381221548072) (lf 12953526455) (lf 12953526455)) (node (lf 117112149942421) (lf 117661971955796) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255348851) (lf 120956211920916) (lf 8255348851) (lf 8255348851))) (node (node (lf 85835946946058649289785356) (lf 3391869) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705601568) (lf 9150485875051465343020) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 53332555816989) (lf 129749620613128) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643749955258445950943288) (lf 108863999754296) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1409359877) (lf 17249018081) (lf 9003056046445689634876) (lf 1409359877)) (node (lf 127005875364007) (lf 9150485859658302554128) (lf 127005875364007) (lf 127005875364007)) (node (lf 127557309112516) (lf 116556554731572) (lf 127557309112516) (lf 127557309112516)) (node (lf 16040927463) (lf 909835982755938374) (lf 16040927463) (lf 16040927463))) (node (node (lf 774704907479523466) (lf 3506485) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 133603213631667) (lf 8043681221830785957916) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728595) (lf 12885917760) (lf 1728595) (lf 1728595)) (node (lf 131957302051044) (lf 1044942872669356040) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 954848892909928580) (lf 3277149) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001394393259) (lf 14362001448) (lf 138001394393259) (lf 138001394393259)) (node (lf 103367511432038939215052822) (lf 136354475212896) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867123) (lf 9002956945263654748180) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 121506572181645) (lf 327715) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 981879285088993324) (lf 1728707) (lf 1728707)) (node (lf 123160135155924) (lf 9932890132) (lf 123160135155924) (lf 123160135155924)) (node (lf 2056315) (lf 134153036005436) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4765048839) (lf 3293449) (lf 8560226107782356140102) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 9150566924451595370512) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1053962173196812426) (lf 117659958689846) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66527500509225) (lf 990907373118521426) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13892706439) (lf 3522881) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299797) (lf 8043744272225569259548) (lf 64325524299797) (lf 64325524299797)) (node (lf 133605361344659) (lf 131954818023496) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175194287) (lf 101164465455116) (lf 16175194287) (lf 16175194287))) (node (node (lf 101165808402580) (lf 3211625) (lf 101165808402580) (lf 101165808402580)) (node (lf 68723570860061) (lf 1117010363385823272) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332287332425) (lf 8265105231896812109908) (lf 53332287332425) (lf 53332287332425)) (node (lf 1117027414004498644) (lf 7674692302657953431590) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 86441664369572614215221262) (lf 1008919579315667022) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 47834057990151) (lf 116559910174766) (lf 47834057990151) (lf 47834057990151)) (node (lf 106390194929471084095537184) (lf 882798991828877354) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 68727732019293) (lf 129755928952906) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1006739467) (lf 3326229) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964941) (lf 94568469331996) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297806) (lf 109963645616186) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1117020816129425608) (lf 891794094777597960) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 936836693155233932) (lf 3195211) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7010591510958326464662) (lf 109955995041832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135158293) (lf 9150548940839411433544) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577380161132323209296) (lf 1062926485121859596) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12550627475) (lf 3178869) (lf 12550627475) (lf 12550627475)) (node (lf 105565801365676) (lf 1008900880973856812) (lf 105565801365676) (lf 105565801365676)) (node (lf 121510733439179) (lf 9150666047623862812768) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880279) (lf 127554758180906) (lf 16577880279) (lf 16577880279))) (node (node (lf 4362346525) (lf 1116971880478474256) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 864793387331960884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892581) (lf 778328) (lf 1892581) (lf 1892581)) (node (lf 1007727) (lf 127558113624156) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 155659) (lf 2105473) (lf 7748515319844572790844) (lf 155659)) (node (lf 15302230148) (lf 7822257235954015617040) (lf 15302230148) (lf 15302230148)) (node (lf 57729796874249) (lf 14227767348) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 936852082962071612) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887652997285959254020) (lf 3309867) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664260750) (lf 9150422815860589019164) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 132506252353743) (lf 7896107289032050409536) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224444023324234301610) (lf 97862440861704) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981046450943836164) (lf 3424599) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136352328261814) (lf 954868679756480552) (lf 136352328261814) (lf 136352328261814)) (node (lf 134705007206549) (lf 136353669906516) (lf 134705007206549) (lf 134705007206549)) (node (lf 7718199347) (lf 7231970434992514236436) (lf 7718199347) (lf 7718199347))) (node (node (lf 86322065875085) (lf 3506557) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194305118368) (lf 123156845821996) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 68725987057749) (lf 12818939916) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905775554745) (lf 127555697705016) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 4630683653) (lf 17248821441) (lf 9002902928456405270596) (lf 4630683653)) (node (lf 126456052433063) (lf 117657408552976) (lf 126456052433063) (lf 126456052433063)) (node (lf 12175328519692063694914) (lf 123153624596532) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911047) (lf 1044943972181205062) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973575) (lf 3522871) (lf 1140973575) (lf 1140973575)) (node (lf 133053122240658) (lf 113260167282716) (lf 133053122240658) (lf 133053122240658)) (node (lf 102158438020456222141603906) (lf 954868682440998976) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 130307833233580) (lf 108857557303304) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10256777044238822162438) (lf 3408225) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 138001260109979) (lf 16643981352) (lf 138001260109979) (lf 138001260109979)) (node (lf 135804116066455) (lf 16644014200) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727597867093) (lf 101166210285606) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8117288054694580748428) (lf 11677319203) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940559313576148996) (lf 837765192095268910) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123160135106716) (lf 909808494965243924) (lf 123160135106716) (lf 123160135106716)) (node (lf 8389615675) (lf 115461874925636) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13355901063) (lf 3244301) (lf 9003056051943247773766) (lf 13355901063)) (node (lf 129204361732267) (lf 837755296490520604) (lf 129204361732267) (lf 129204361732267)) (node (lf 100948774286038799349235726) (lf 12214829110) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 108807751488355205487591464) (lf 127550328922200) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9346855575561) (lf 3227973) (lf 9346855575561) (lf 9346855575561)) (node (lf 1499191) (lf 1116978477817331740) (lf 1499191) (lf 1499191)) (node (lf 8929206032956583854226) (lf 7896134315027861192776) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040911023) (lf 114358605185036) (lf 16040911023) (lf 16040911023))) (node (node (lf 12349341846) (lf 3244397) (lf 12349341846) (lf 12349341846)) (node (lf 35738221912093) (lf 1117015860944044072) (lf 35738221912093) (lf 35738221912093)) (node (lf 103972048137830297584173128) (lf 9150593983432754987092) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 134706416615636) (lf 9002893904764476096550) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1564833) (lf 7084252365015470014480) (lf 1564833) (lf 1564833)) (node (lf 98531217821732469624815622) (lf 131953073193006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890896033) (lf 12819300408) (lf 123709890896033) (lf 123709890896033)) (node (lf 68727329235005) (lf 120960238452816) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 9597722763) (lf 3473693) (lf 9597722763) (lf 9597722763)) (node (lf 15906218155) (lf 783712100559470620) (lf 15906218155) (lf 15906218155)) (node (lf 53331750412361) (lf 113262180548666) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449976939) (lf 801734195516096520) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 3342667) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 8321925160) (lf 1515577) (lf 1515577)) (node (lf 64327403610181) (lf 9150566955237920948296) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192074449) (lf 7748380189865518874644) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14698373275) (lf 3252619) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 9150404810258172526636) (lf 532543) (lf 532543)) (node (lf 121510733373595) (lf 81370235961352) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577650871) (lf 101167015591986) (lf 16577650871) (lf 16577650871))) (node (node (lf 6510092321) (lf 94567664025616) (lf 6510092321) (lf 6510092321)) (node (lf 57729259987013) (lf 954865381221548084) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 15570108479) (lf 1925351) (lf 1925351)) (node (lf 909407) (lf 134155988795496) (lf 909407) (lf 909407))))) (node (node (node (node (lf 1204357) (lf 8658067521) (lf 7674737350748855124028) (lf 1204357)) (node (lf 30239724216359) (lf 105562780467216) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614661) (lf 16107044916) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007269) (lf 891820484734795844) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049483) (lf 3457327) (lf 95118293049483) (lf 95118293049483)) (node (lf 32439284441139) (lf 7822284264148849655836) (lf 32439284441139) (lf 32439284441139)) (node (lf 123709085524113) (lf 900825486912454720) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727060930605) (lf 882808885621522440) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10182981059645553156100) (lf 3277145) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 33539064422427) (lf 954873077803057192) (lf 33539064422427) (lf 33539064422427)) (node (lf 1098999269653364884) (lf 131955757547606) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662515) (lf 7748515297854340235284) (lf 16443662515) (lf 16443662515))) (node (node (lf 121506572230797) (lf 3473791) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231119008) (lf 7896161321232462676012) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 12839492374438441861204) (lf 909804096918732812) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 136905641238713) (lf 108864268189756) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1220741) (lf 3219847) (lf 8117513256112264724548) (lf 1220741)) (node (lf 31338833174537) (lf 136349106503696) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233317385788735498) (lf 7822284278442500816950) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15503777959) (lf 990902975072010314) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301985295) (lf 3506491) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579221) (lf 123155772080156) (lf 31339638579221) (lf 31339638579221)) (node (lf 102158438020456222074355730) (lf 9150593972437638709312) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584211047) (lf 1044949469739221000) (lf 7584211047) (lf 7584211047))) (node (node (lf 1761431) (lf 3514795) (lf 1761431) (lf 1761431)) (node (lf 9224227824150619963546) (lf 1117005965339246632) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1108007568553853078) (lf 8043744299713359953998) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329169461) (lf 114360350015526) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8117414157133615890572) (lf 8321925155) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026937276696404162) (lf 8264961095818015064110) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 778327) (lf 990873288258060308) (lf 778327) (lf 778327)) (node (lf 16846315739) (lf 129755526299716) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 22541129293829) (lf 3408145) (lf 1098999263142838360) (lf 22541129293829)) (node (lf 837765199746654346) (lf 954848888546983964) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 131405666967755) (lf 8265105215404137693238) (lf 131405666967755) (lf 131405666967755)) (node (lf 136904835915977) (lf 1062977062656868447) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10035389073414974177288) (lf 3162439) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730989123407855654) (lf 900814488306286632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369477) (lf 7896161336625625464904) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856946281) (lf 127552744914956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3959660571) (lf 3285391) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810925) (lf 7379481350381815316524) (lf 68723570810925) (lf 68723570810925)) (node (lf 12691900407449987498056) (lf 8265123247394833252438) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121147447) (lf 101166478721066) (lf 8121147447) (lf 8121147447))) (node (node (lf 1564827) (lf 8264843985735028801552) (lf 1564827) (lf 1564827)) (node (lf 113812943986823) (lf 9150512897748741242926) (lf 113812943986823) (lf 113812943986823)) (node (lf 1153045214564843680) (lf 13288333382) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 114852675792889672658288700) (lf 14093582418) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11476787339) (lf 3473695) (lf 11476787339) (lf 11476787339)) (node (lf 15906349229) (lf 864776894657495068) (lf 15906349229) (lf 15906349229)) (node (lf 53331750412305) (lf 123157785346106) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255266891) (lf 13153894408) (lf 8255266891) (lf 8255266891))) (node (node (lf 10134659219) (lf 3539279) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 927841584031383592) (lf 35737953558569) (lf 35737953558569)) (node (lf 51132995510293) (lf 1117002667073142856) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419314385) (lf 101165002326036) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 51129237069845) (lf 3449251) (lf 51129237069845) (lf 51129237069845)) (node (lf 1581247) (lf 7822284272944942678060) (lf 1581247) (lf 1581247)) (node (lf 9224371956933029675210) (lf 107758515421192) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440393817) (lf 114361155321906) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 15100813469) (lf 837748699420852240) (lf 15100813469) (lf 15100813469)) (node (lf 44535120453641) (lf 12885426228) (lf 44535120453641) (lf 44535120453641)) (node (lf 1089999768121016514) (lf 15839256684) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2105591) (lf 9002857885863061717048) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1204363) (lf 8657969249) (lf 9002956967253887303740) (lf 1204363)) (node (lf 56628540203047) (lf 7822320286348798918672) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044949476249747652) (lf 1080977167783411764) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7986815079) (lf 107758515585092) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293049477) (lf 3309875) (lf 95118293049477) (lf 95118293049477)) (node (lf 63225878437907) (lf 109961632350236) (lf 63225878437907) (lf 63225878437907)) (node (lf 1008921229322158224) (lf 119859653066816) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13429788191944845590572) (lf 1044938474622779400) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10537312389) (lf 3490139) (lf 10537312389) (lf 10537312389)) (node (lf 103916399648939) (lf 1117002666804314152) (lf 103916399648939) (lf 103916399648939)) (node (lf 1761367) (lf 131956025983066) (lf 1761367) (lf 1761367)) (node (lf 16846315699) (lf 9002893894868871446548) (lf 16846315699) (lf 16846315699))) (node (node (lf 121506840682645) (lf 10469531676) (lf 121506840682645) (lf 121506840682645)) (node (lf 680003) (lf 954857687324721196) (lf 680003) (lf 680003)) (node (lf 123709890978005) (lf 990868890211549196) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153058410315284664) (lf 12617187388) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1098986069003272260) (lf 1006706695)) (node (lf 1333122668064743462) (lf 9150539902853831098384) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 129207314768011) (lf 7822320307239519846454) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129454243881) (lf 114355585351760) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13892722831) (lf 3408193) (lf 13892722831) (lf 13892722831)) (node (lf 64324987412501) (lf 8265069172313467502620) (lf 64324987412501) (lf 64324987412501)) (node (lf 133605361361107) (lf 116561655005256) (lf 133605361361107) (lf 133605361361107)) (node (lf 7449731119) (lf 81373255860236) (lf 7449731119) (lf 7449731119))) (node (node (lf 14429642887) (lf 3228003) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 1080980466318344232) (lf 35738222026781) (lf 35738222026781)) (node (lf 66526426882133) (lf 9150566958536455831630) (lf 66526426882133) (lf 66526426882133)) (node (lf 112434676543674628493180980) (lf 127554489745446) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 221199) (lf 12885450816) (lf 221199) (lf 221199)) (node (lf 1026937276495052932) (lf 105564793733166) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1827031) (lf 11140849702) (lf 1827031) (lf 1827031)) (node (lf 16846119099) (lf 127556637229126) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9740205152082650513412) (lf 3522833) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1053944579064422538) (lf 1116978477548240924) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 131405532717255) (lf 105565599039546) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905372803273) (lf 1062926485121237000) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114908697059469) (lf 3424585) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802102669491) (lf 11677319208) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327672045651) (lf 9150539933640156676168) (lf 64327672045651) (lf 64327672045651)) (node (lf 111225898279995991999184976) (lf 7748479264659274694668) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10537361555) (lf 3457393) (lf 10537361555) (lf 10537361555)) (node (lf 106115557187741) (lf 864785690750517292) (lf 106115557187741) (lf 106115557187741)) (node (lf 67626206978123) (lf 1008923972597448790) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130803) (lf 114360618450986) (lf 16712130803) (lf 16712130803))) (node (node (lf 1826967) (lf 837748699420753936) (lf 1826967) (lf 1826967)) (node (lf 8486466157489772093634) (lf 837769590141796404) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 876647) (lf 13960208464) (lf 876647) (lf 876647)) (node (lf 1056891) (lf 14764703832) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13624500363) (lf 3326247) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 1008892084880834588) (lf 1433647) (lf 1433647)) (node (lf 62127843385361) (lf 8265069188806141919290) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846266603) (lf 14093533192) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013723795) (lf 3260753) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 864793387331960872) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510330785989) (lf 123159127523406) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153054011731837136) (lf 111060607123476) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 33537050976269) (lf 3187075) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 7600959372857044434988) (lf 1581121) (lf 1581121)) (node (lf 9224371956382669815962) (lf 115455096930312) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528306077753) (lf 129754318340146) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12953329809) (lf 927820693310439440) (lf 12953329809) (lf 12953329809)) (node (lf 48933703852101) (lf 13422362676) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258181) (lf 16375513183) (lf 7047258181) (lf 7047258181)) (node (lf 2056439) (lf 9002893914660080746552) (lf 2056439) (lf 2056439)))))) (node (node (node (node (node (lf 155653) (lf 1958111) (lf 8707908139066776682552) (lf 155653)) (node (lf 417827) (lf 7822239221555506102288) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 1080973869248479284) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 101161445818424) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957921293) (lf 3522857) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971431) (lf 7379535384781250838556) (lf 131403384971431) (lf 131403384971431)) (node (lf 123709085573321) (lf 1116994970491748410) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846250187) (lf 16375513096) (lf 16846250187) (lf 16846250187))) (node (node (lf 1220629) (lf 3424597) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 102262903357480) (lf 136902151184567) (lf 136902151184567)) (node (lf 134704470319253) (lf 119860995244116) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852679251) (lf 127553281785876) (lf 7852679251) (lf 7852679251))) (node (node (lf 85837127537679366701088780) (lf 3416479) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 900814491796176940) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68725718605909) (lf 666609717040283660) (lf 68725718605909) (lf 68725718605909)) (node (lf 113643749955258445950812216) (lf 111063023042616) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 4630585349) (lf 17249018049) (lf 7674737355146901635140) (lf 4630585349)) (node (lf 127005338427527) (lf 900799098633388048) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663051) (lf 1008923970718318644) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 945864779774967878) (lf 16577798375) (lf 16577798375))) (node (node (lf 774704907278172292) (lf 3359031) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133603213598867) (lf 8265042150715703230492) (lf 133603213598867) (lf 133603213598867)) (node (lf 50033618231379) (lf 7896161332227578953792) (lf 50033618231379) (lf 50033618231379)) (node (lf 1080994218402152620) (lf 1062957271447273480) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1237015) (lf 3293533) (lf 1237015) (lf 1237015)) (node (lf 138001394393243) (lf 14630469672) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804116164807) (lf 15033401440) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306159669) (lf 9003001981259928535060) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 121508719730837) (lf 548904) (lf 121508719730837) (lf 121508719730837)) (node (lf 1613893) (lf 9150593961442522431532) (lf 1613893) (lf 1613893)) (node (lf 1008927827197329564) (lf 801722103908155412) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8389615731) (lf 108864805060676) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 11208351879) (lf 3326217) (lf 1044943972181147718) (lf 11208351879)) (node (lf 90068884532267569981440010) (lf 981863891926204432) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478159274122) (lf 123157516910646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807751488355205487820872) (lf 1044950569250971730) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13892968591) (lf 3547567) (lf 13892968591) (lf 13892968591)) (node (lf 11363464596172608782356) (lf 8265105201110486532124) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8929206034056162730178) (lf 136352864600136) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040943823) (lf 103363488743436) (lf 16040943823) (lf 16040943823))) (node (node (lf 10738647188) (lf 3260777) (lf 10738647188) (lf 10738647188)) (node (lf 35738221977645) (lf 117656066375720) (lf 35738221977645) (lf 35738221977645)) (node (lf 66526963769429) (lf 9150548947436481200212) (lf 66526963769429) (lf 66526963769429)) (node (lf 136355885498596) (lf 7748479278952925855782) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1319067) (lf 1008923977362178134) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768226848834) (lf 117659421818926) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 106390194929471084095471648) (lf 936842187357421610) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 70926889558125) (lf 134153975529546) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2885787659) (lf 3326231) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723149) (lf 8043555121041219354652) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125265038) (lf 7822320309438543102010) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1117024664621465800) (lf 1044916484389896200) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 114359947894926) (lf 3244363) (lf 114359947894926) (lf 114359947894926)) (node (lf 9076653869361651925142) (lf 426024) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133264076869) (lf 963880279742267464) (lf 51133264076869) (lf 51133264076869)) (node (lf 13577380161132188991568) (lf 9003074034455920082956) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14698111123) (lf 3195253) (lf 14698111123) (lf 14698111123)) (node (lf 105565801365660) (lf 94566321913900) (lf 105565801365660) (lf 105565801365660)) (node (lf 138003542139091) (lf 1117015861212676192) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880247) (lf 129753781469226) (lf 16577880247) (lf 16577880247))) (node (node (lf 6509830173) (lf 79173159026704) (lf 6509830173) (lf 6509830173)) (node (lf 1646665) (lf 900822184887795764) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 14765514844) (lf 1925349) (lf 1925349)) (node (lf 1007711) (lf 129757136912476) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067577) (lf 882808886963765308) (lf 77978150488493595035746308)) (node (lf 1867908) (lf 8855274904083629555728) (lf 1867908) (lf 1867908)) (node (lf 57730333745161) (lf 14362001460) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 103360469073980) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887652997286160605188) (lf 3326251) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1071961176664227982) (lf 837755300919853084) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709085573265) (lf 8043681241621995257920) (lf 123709085573265) (lf 123709085573265)) (node (lf 1941613) (lf 1062947375842476040) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645553156114) (lf 3178841) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1531963) (lf 1116998268757737512) (lf 1531963) (lf 1531963)) (node (lf 134704470204565) (lf 14228095060) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577896691) (lf 846758099712180244) (lf 16577896691) (lf 16577896691))) (node (node (lf 103914386186389) (lf 3539325) (lf 103914386186389) (lf 103914386186389)) (node (lf 1153027620231151800) (lf 131952938975276) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 53332555767837) (lf 9396019212) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905775456441) (lf 129754720993336) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 10000375941) (lf 1157561459784024256) (lf 936856480538820676) (lf 10000375941)) (node (lf 126455515504774) (lf 119856431841296) (lf 126455515504774) (lf 126455515504774)) (node (lf 12175256455500754599946) (lf 131949717749812) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911015) (lf 1062958370959122502) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154255887) (lf 3178809) (lf 3154255887) (lf 3154255887)) (node (lf 133053390676114) (lf 116558702215196) (lf 133053390676114) (lf 133053390676114)) (node (lf 102157552558725185994768402) (lf 8043744292016778559552) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 131957302001836) (lf 1044943972181000200) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1237139) (lf 3440993) (lf 1237139) (lf 1237139)) (node (lf 7010609527555859234970) (lf 1015848) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1108007568553951430) (lf 8043735292514105196622) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727597867061) (lf 103365233573926) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8117414157133615939732) (lf 11677491246) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 97926681115941660810297348) (lf 11677368366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826911) (lf 936830092729516052) (lf 1826911) (lf 1826911)) (node (lf 8255332411) (lf 13154058308) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 13356032135) (lf 3293453) (lf 990907372917162066) (lf 13356032135)) (node (lf 102815948431499) (lf 864776894657396764) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465358) (lf 8265069186607118663734) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 108807751488355205353373736) (lf 129749620613208) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 44531361898509) (lf 3260741) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339772698647) (lf 94561490010152) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929206034056095482002) (lf 8043708267617806041160) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040714415) (lf 115458116829196) (lf 16040714415) (lf 16040714415))) (node (node (lf 12349341844) (lf 3260781) (lf 12349341844) (lf 12349341844)) (node (lf 68723839311917) (lf 123153624596520) (lf 68723839311917) (lf 68723839311917)) (node (lf 12691792317210438565960) (lf 1008922873085821012) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 136355885383892) (lf 8707755006783841157158) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1826977) (lf 7379400270195359711248) (lf 1826977) (lf 1826977)) (node (lf 98531217821735768159698950) (lf 136351119769646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214564942032) (lf 12819333180) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 68726792364093) (lf 127557308317776) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 10403029131) (lf 3490077) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059277) (lf 95667980976156) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843434569) (lf 116560715481146) (lf 62127843434569) (lf 62127843434569)) (node (lf 8255283307) (lf 11945787400) (lf 8255283307) (lf 8255283307))) (node (node (lf 3422724115) (lf 3359055) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558581) (lf 864791188308672552) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972254741) (lf 981894678251782216) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419347177) (lf 9002758786880050085908) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8043618171440365453450) (lf 3375481) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 7084387488397454164012) (lf 516155) (lf 516155)) (node (lf 138003542139035) (lf 1564680) (lf 138003542139035) (lf 138003542139035)) (node (lf 9150697582724241866934) (lf 103366038880306) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1319069) (lf 7822194185559232315408) (lf 1319069) (lf 1319069)) (node (lf 40136939708425) (lf 1008908577555300404) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990887) (lf 15570821224) (lf 1990887) (lf 1990887)) (node (lf 909375) (lf 134156257230956) (lf 909375) (lf 909375))))) (node (node (node (node (lf 1597573) (lf 8658034801) (lf 8560226102284798001212) (lf 1597573)) (node (lf 56628003282983) (lf 8265006115321614434320) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595147973) (lf 16643981364) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876165) (lf 909834883244310596) (lf 1876165) (lf 1876165))) (node (node (lf 86321394720901) (lf 3506479) (lf 86321394720901) (lf 86321394720901)) (node (lf 30240126951443) (lf 8265006121918684200988) (lf 30240126951443) (lf 30240126951443)) (node (lf 132505178546321) (lf 113262583201856) (lf 132505178546321) (lf 132505178546321)) (node (lf 110016824881924623630630956) (lf 891816085010481160) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10537312403) (lf 3293529) (lf 10537312403) (lf 10537312403)) (node (lf 67624059232299) (lf 963880277192015912) (lf 67624059232299) (lf 67624059232299)) (node (lf 1098995421161226388) (lf 136353804124246) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577880275) (lf 882786896731209748) (lf 16577880275) (lf 16577880275))) (node (node (lf 121508719730843) (lf 3506559) (lf 121508719730843) (lf 121508719730843)) (node (lf 565315) (lf 8265096202707324796972) (lf 565315) (lf 565315)) (node (lf 12839366271999406669852) (lf 936825694683004940) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141303956185273) (lf 111063291478076) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 9002956971651933814852) (lf 13221666949)) (node (lf 57728185999399) (lf 9664692240) (lf 57728185999399) (lf 57728185999399)) (node (lf 129207314800843) (lf 9150449851752004452406) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266164902) (lf 1044946171204460618) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956875) (lf 3522875) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864371) (lf 131951865233436) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410953392339) (lf 1008911877969543232) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211023) (lf 127550328864776) (lf 7584211023) (lf 7584211023))) (node (node (lf 12282159251) (lf 3539297) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 113258019799080) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798001593970114710) (lf 8265105228598277226574) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676557187077582389332) (lf 115459861659686) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 270351) (lf 8322048052) (lf 270351) (lf 270351)) (node (lf 954873085387358340) (lf 102266258800686) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 778319) (lf 1044916484390510612) (lf 778319) (lf 778319)) (node (lf 16846315707) (lf 134153572876356) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 40134926016521) (lf 3440913) (lf 1099005860212703320) (lf 40134926016521)) (node (lf 1053944579064430763) (lf 963856087935942684) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912858300559) (lf 9150548930943806783542) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905372803301) (lf 666609712007053320) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10035389081661512728588) (lf 3211591) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 93696104730989123407855638) (lf 11543085096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610195) (lf 8043735289215570313288) (lf 64327403610195) (lf 64327403610195)) (node (lf 62129856946257) (lf 129751768203276) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6107144219) (lf 3375473) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 95669054717996) (lf 68723570810909) (lf 68723570810909)) (node (lf 12691900407449987481672) (lf 9150566962934502342742) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 7986896951) (lf 103365502009386) (lf 7986896951) (lf 7986896951))) (node (node (lf 1826971) (lf 8855139796094808195088) (lf 1826971) (lf 1826971)) (node (lf 127008023060679) (lf 8265105211006091182126) (lf 127008023060679) (lf 127008023060679)) (node (lf 843877) (lf 13557555274) (lf 843877) (lf 843877)) (node (lf 114852675792889672121417788) (lf 127557442535506) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13624270987) (lf 3490079) (lf 13624270987) (lf 13624270987)) (node (lf 15906218125) (lf 900805692213329948) (lf 15906218125) (lf 15906218125)) (node (lf 62127843434513) (lf 131953878499386) (lf 62127843434513) (lf 62127843434513)) (node (lf 8255266859) (lf 13288128520) (lf 8255266859) (lf 8255266859))) (node (node (lf 10403094675) (lf 3178833) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 954863182198259752) (lf 66524816023607) (lf 66524816023607)) (node (lf 64327672045589) (lf 116562057658446) (lf 64327672045589) (lf 64327672045589)) (node (lf 9445818464107210014928) (lf 103364025614356) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 33537051025421) (lf 3473785) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564859) (lf 9150449846254446313516) (lf 1564859) (lf 1564859)) (node (lf 8191345281055680184474) (lf 108858027065352) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528440295513) (lf 115460666966066) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1319057) (lf 864770297587728400) (lf 1319057) (lf 1319057)) (node (lf 57730333745223) (lf 954868679756480564) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876069) (lf 15838576735) (lf 1876069) (lf 1876069)) (node (lf 2105583) (lf 7748515317645549535288) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 873778601320824964) (lf 8657969217) (lf 1044938474623008828) (lf 873778601320824964)) (node (lf 88859811120682653817520134) (lf 7896107262643771342864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114362699792580) (lf 113258019799092) (lf 114362699792580) (lf 114362699792580)) (node (lf 7047274567) (lf 990899676537126980) (lf 7047274567) (lf 7047274567))) (node (node (lf 6346382602072256233604) (lf 3326259) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 92487031301390908245950482) (lf 7600959364060951412764) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1080978823360086160) (lf 123158187999296) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 13429788193594314358828) (lf 891820483057057800) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14295474325) (lf 3178845) (lf 14295474325) (lf 14295474325)) (node (lf 103916399648923) (lf 109959484866600) (lf 103916399648923) (lf 103916399648923)) (node (lf 48934106587207) (lf 136354072559706) (lf 48934106587207) (lf 48934106587207)) (node (lf 16309182643) (lf 8560181044298291658772) (lf 16309182643) (lf 16309182643))) (node (node (lf 121506840682637) (lf 3489988643) (lf 121506840682637) (lf 121506840682637)) (node (lf 1614019) (lf 8265105209906579554348) (lf 1614019) (lf 1614019)) (node (lf 123709890977949) (lf 1044912086343999500) (lf 123709890977949) (lf 123709890977949)) (node (lf 1121531563521933496) (lf 120958896275516) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1543577607) (lf 3178761) (lf 9003002007648207601732) (lf 1543577607)) (node (lf 10920940896786378440712) (lf 954842294161932304) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1053962173398212802) (lf 8265042165009354391606) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528037642313) (lf 990906273606893648) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11745222795) (lf 3440961) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286613) (lf 8265096193911231774748) (lf 33538930286613) (lf 33538930286613)) (node (lf 120410819158163) (lf 117661166649416) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194347) (lf 91268860657676) (lf 16175194347) (lf 16175194347))) (node (node (lf 14429905047) (lf 3309923) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311931) (lf 1117009263874179112) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332287348809) (lf 981897976786665550) (lf 53332287348809) (lf 53332287348809)) (node (lf 112434676557187076642734132) (lf 129753513033766) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 778267) (lf 1008916280780783688) (lf 778267) (lf 778267)) (node (lf 1630279) (lf 109962840309806) (lf 1630279) (lf 1630279)) (node (lf 1827023) (lf 891803992060379174) (lf 1827023) (lf 1827023)) (node (lf 1130536563082215610) (lf 129755660517446) (lf 1130536563082215610) (lf 1130536563082215610)))) (node (node (node (lf 9740205152083120300038) (lf 3178773) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1417261) (lf 85770228793372) (lf 1417261) (lf 1417261)) (node (lf 113813078204559) (lf 7822284280641524072506) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150666052579048063176) (lf 1098955282677071880) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 114909770817677) (lf 3457353) (lf 114909770817677) (lf 114909770817677)) (node (lf 101717107859607) (lf 1116988373152940072) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995624981) (lf 954873080487510088) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577380161132323242088) (lf 846753701665669132) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537361547) (lf 3482023) (lf 10537361547) (lf 10537361547)) (node (lf 103916399599773) (lf 900814488306352172) (lf 103916399599773) (lf 103916399599773)) (node (lf 104575551798932480008470554) (lf 9150593986731289870426) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130791) (lf 115460130095146) (lf 16712130791) (lf 16712130791))) (node (node (lf 1564815) (lf 9664004112) (lf 1564815) (lf 1564815)) (node (lf 7896134315035445444742) (lf 12214255668) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 942183) (lf 13959422032) (lf 942183) (lf 942183)) (node (lf 1056879) (lf 15570108504) (lf 1056879) (lf 1056879)))) (node (node (node (lf 7453250302387237781643) (lf 3375401) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 1080949679992504348) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192721) (lf 8043744288718243676218) (lf 62128917192721) (lf 62128917192721)) (node (lf 15906726091) (lf 720904) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161207443) (lf 3162451) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119913) (lf 900822184887795752) (lf 66524279119913) (lf 66524279119913)) (node (lf 134705007206611) (lf 131955220676686) (lf 134705007206611) (lf 134705007206611)) (node (lf 1153054011731804368) (lf 114359142055956) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 51129237020685) (lf 3219847) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806208975238779568160) (lf 7822320301741961707564) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1810525) (lf 6376062984) (lf 1810525) (lf 1810525)) (node (lf 66528305946681) (lf 134152364916786) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15100813457) (lf 954842291477315600) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874309) (lf 927851479636181044) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852630117) (lf 891810589130145842) (lf 7852630117) (lf 7852630117)) (node (lf 2056431) (lf 945857082723811384) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 90119) (lf 1958079) (lf 7305793462074738245692) (lf 90119)) (node (lf 1409156) (lf 8264961079325340647440) (lf 1409156) (lf 1409156)) (node (lf 57730333810761) (lf 109959484866612) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638241477) (lf 1044936275599810616) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887652990688889487364) (lf 3162411) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 855780147877691534) (lf 102265050841116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 132505178595529) (lf 109964048269376) (lf 132505178595529) (lf 132505178595529)) (node (lf 16846250155) (lf 882803388063301640) (lf 16846250155) (lf 16846250155))) (node (node (lf 29139004465171) (lf 3359063) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622839) (lf 900825483422728232) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206597) (lf 123159530176596) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852679219) (lf 129752305074196) (lf 7852679219) (lf 7852679219))) (node (node (lf 85837127663781805736280084) (lf 3441021) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115557171361) (lf 116559775957036) (lf 106115557171361) (lf 106115557171361)) (node (lf 51133398294557) (lf 765688908842614796) (lf 51133398294557) (lf 51133398294557)) (node (lf 113643749955258445145505848) (lf 114361557975096) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 1409392645) (lf 17248952545) (lf 891820484265033796) (lf 1409392645)) (node (lf 127005875298439) (lf 113259361976336) (lf 127005875298439) (lf 127005875298439)) (node (lf 58829979639883) (lf 117656066375732) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257863) (lf 108858027212870) (lf 15638257863) (lf 15638257863))) (node (node (lf 774704907479523460) (lf 3424567) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102266796662930) (lf 9150485866255372320796) (lf 102266796662930) (lf 102266796662930)) (node (lf 63228026216531) (lf 8043735284817523802176) (lf 63228026216531) (lf 63228026216531)) (node (lf 1080994218402152620) (lf 1098986069003108360) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3691175955) (lf 3318163) (lf 3691175955) (lf 3691175955)) (node (lf 102816351084699) (lf 15033172008) (lf 102816351084699) (lf 102816351084699)) (node (lf 118211661586583) (lf 136355548954736) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415221) (lf 93469628776486) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 121508719730829) (lf 8321826851) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953940565910847266882) (lf 1008900882853265452) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 123160135155868) (lf 882786897200971796) (lf 123160135155868) (lf 123160135155868)) (node (lf 8389615723) (lf 111063828348996) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13355835527) (lf 3178765) (lf 1098987168514900038) (lf 13355835527)) (node (lf 102816082665643) (lf 85765396955164) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 131953610063926) (lf 1695823) (lf 1695823)) (node (lf 108807456308923179341512744) (lf 1062964968028889170) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7600842263877932630150) (lf 3178821) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363716799950966136882) (lf 9150593952646429409308) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8043744303020015894674) (lf 13422788680) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040943791) (lf 107761535320076) (lf 16040943791) (lf 16040943791))) (node (node (lf 101165808402580) (lf 3309929) (lf 101165808402580) (lf 101165808402580)) (node (lf 35738221977629) (lf 1008926169741606952) (lf 35738221977629) (lf 35738221977629)) (node (lf 66526426865737) (lf 8855419056655101018196) (lf 66526426865737) (lf 66526426865737)) (node (lf 136355885498580) (lf 846767995316830246) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1319063) (lf 702640709391581200) (lf 1319063) (lf 1319063)) (node (lf 98530627489893313900199942) (lf 119858445107246) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 106390194929471083827036192) (lf 11945893938) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 68727329366109) (lf 115462680232016) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 5033271307) (lf 3375389) (lf 5033271307) (lf 5033271307)) (node (lf 12684992683) (lf 8264916049926136627228) (lf 12684992683) (lf 12684992683)) (node (lf 8781650092016033906830) (lf 9150485882748046737466) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117024664621449416) (lf 11140382728) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 114359947894924) (lf 3260747) (lf 114359947894924) (lf 114359947894924)) (node (lf 9076653869361651826838) (lf 116553870114856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327672078421) (lf 8265123239698251857992) (lf 64327672078421) (lf 64327672078421)) (node (lf 132507192107241) (lf 91269397528596) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12550627467) (lf 3277173) (lf 12550627467) (lf 12550627467)) (node (lf 103916332482716) (lf 7084369473998944649260) (lf 103916332482716) (lf 103916332482716)) (node (lf 121510733439131) (lf 1117024657305698416) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781975) (lf 134151828045866) (lf 16577781975) (lf 16577781975))) (node (node (lf 4362346513) (lf 774698304234946576) (lf 4362346513) (lf 4362346513)) (node (lf 44535120453701) (lf 12482723892) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 14764728412) (lf 1990885) (lf 1990885)) (node (lf 974959) (lf 134155183489116) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1106053) (lf 8658067569) (lf 8560172059089269456956) (lf 1106053)) (node (lf 15302230148) (lf 837748703850086416) (lf 15302230148) (lf 15302230148)) (node (lf 99135754491495030974873608) (lf 14630469684) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1941733) (lf 990896933999181884) (lf 1941733) (lf 1941733))) (node (node (lf 86321394720907) (lf 3359023) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 7379562406379015110684) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178595473) (lf 8265042170506912530496) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727060930667) (lf 882806686598234120) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10182981059645083369476) (lf 3211609) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33539064487979) (lf 105561438289960) (lf 33539064487979) (lf 33539064487979)) (node (lf 1098999269653364932) (lf 119861129461846) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846332147) (lf 9002857866071852417044) (lf 16846332147) (lf 16846332147))) (node (node (lf 121506572230805) (lf 3359103) (lf 121506572230805) (lf 121506572230805)) (node (lf 9445602264933595545760) (lf 136350985551916) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68725987057693) (lf 882782499154460684) (lf 68725987057693) (lf 68725987057693)) (node (lf 141303956283625) (lf 134152767569976) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1155205) (lf 3162371) (lf 8560226106682844512324) (lf 1155205)) (node (lf 126456052375686) (lf 123154966773776) (lf 126456052375686) (lf 126456052375686)) (node (lf 12175328513094792527882) (lf 7379562420672666271798) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577781959) (lf 936859779543466058) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301739535) (lf 3359035) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620322962) (lf 117658213859356) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 102158438002440724053245970) (lf 8265105220901695832128) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1957999) (lf 1098987168514752520) (lf 1957999) (lf 1957999))) (node (node (lf 1237127) (lf 3473761) (lf 1237127) (lf 1237127)) (node (lf 9224227824150620029098) (lf 954876376337989672) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 999917328870719638) (lf 8265096221399022469198) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306044981) (lf 107763280150566) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 8117414157133615939724) (lf 426019) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953940565910645915652) (lf 1008901980485484590) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 794719) (lf 945837291984273428) (lf 794719) (lf 794719)) (node (lf 8255135803) (lf 120959433146436) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 891803995751956615) (lf 3326221) (lf 1098993765584666706) (lf 891803995751956615)) (node (lf 129205167038635) (lf 900805692213231644) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929432590) (lf 9150539923744552026166) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136905372803303) (lf 1044956066809110620) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 18143082815497) (lf 3293509) (lf 18143082815497) (lf 18143082815497)) (node (lf 65424767508519) (lf 819749693805658152) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 8265069196502723313736) (lf 1744981) (lf 1744981)) (node (lf 8855513644349823500462) (lf 9395961868) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269787) (lf 3309933) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 1117024657037197352) (lf 68723839311901) (lf 68723839311901)) (node (lf 12691900407449987498068) (lf 9150666041026793046100) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2023543) (lf 9002956955159259398182) (lf 2023543) (lf 2023543))) (node (node (lf 1269911) (lf 85771570872336) (lf 1269911) (lf 1269911)) (node (lf 118211393167559) (lf 11677958190) (lf 118211393167559) (lf 118211393167559)) (node (lf 1013431976714698912) (lf 13154902084) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 114852675792889672658419804) (lf 129756331606096) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11476770955) (lf 3522845) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 819740897712701468) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523123217) (lf 117660227125306) (lf 44535523123217) (lf 44535523123217)) (node (lf 7315742795) (lf 12348489736) (lf 7315742795) (lf 7315742795))) (node (node (lf 5570207763) (lf 3457359) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813353) (lf 900819985864507432) (lf 31339772813353) (lf 31339772813353)) (node (lf 64327403610133) (lf 9150593976835685220424) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057856721) (lf 93468420816916) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1286173) (lf 3408249) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 7379562415175108132908) (lf 516151) (lf 516151)) (node (lf 138003407855819) (lf 778248) (lf 138003407855819) (lf 138003407855819)) (node (lf 2039929) (lf 107764085456946) (lf 2039929) (lf 2039929))) (node (node (lf 10805813393) (lf 95667175669776) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852103) (lf 102262903357492) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990891) (lf 15570108511) (lf 1990891) (lf 1990891)) (node (lf 115457138689183988937637950) (lf 846777890921480248) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1138823) (lf 8658034785) (lf 945859281747066940) (lf 1138823)) (node (lf 30239321546759) (lf 864770301614358544) (lf 30239321546759) (lf 30239321546759)) (node (lf 128107132035271) (lf 1015860) (lf 128107132035271) (lf 128107132035271)) (node (lf 1892455) (lf 936856481008582724) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 3522863) (lf 95117487743109) (lf 95117487743109)) (node (lf 32439150206995) (lf 9150449837458353291292) (lf 32439150206995) (lf 32439150206995)) (node (lf 132506252353681) (lf 116561118134336) (lf 132506252353681) (lf 132506252353681)) (node (lf 13429734148749317144620) (lf 936852081955274760) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14295408787) (lf 3359067) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558541550665754) (lf 981894675969933352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003002017000365523092) (lf 14362312790) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 8117450179329202356244) (lf 16577880243) (lf 16577880243))) (node (node (lf 88521223348365) (lf 3539327) (lf 88521223348365) (lf 88521223348365)) (node (lf 581699) (lf 8855392013067104190508) (lf 581699) (lf 581699)) (node (lf 105181121531399715726983196) (lf 945832893937762316) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1153058410315284712) (lf 114361826410556) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1613957) (lf 3293443) (lf 990899676335767620) (lf 1613957)) (node (lf 57727112241161) (lf 8043708236831480463376) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416439435) (lf 109963377180726) (lf 120410416439435) (lf 120410416439435)) (node (lf 1908841) (lf 1062960569982378058) (lf 1908841) (lf 1908841))) (node (node (lf 9731956871) (lf 3350935) (lf 9731956871) (lf 9731956871)) (node (lf 33538661834773) (lf 136349911810076) (lf 33538661834773) (lf 33538661834773)) (node (lf 133605092925651) (lf 1116998269026631744) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584210991) (lf 134148203937800) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429642899) (lf 3162467) (lf 14429642899) (lf 14429642899)) (node (lf 1548349) (lf 963886874261880872) (lf 1548349) (lf 1548349)) (node (lf 53332287348821) (lf 9150548944137946316878) (lf 53332287348821) (lf 53332287348821)) (node (lf 112434676557187077582258228) (lf 11140792358) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 778273) (lf 878307492936286266) (lf 778273) (lf 778273)) (node (lf 1026930679425286276) (lf 8264979110216524578862) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1843423) (lf 1062930883168428052) (lf 1843423) (lf 1843423)) (node (lf 16846250203) (lf 114362497499206) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 9740205138888510980100) (lf 3457297) (lf 9003056064037875679324) (lf 9740205138888510980100)) (node (lf 1053937981860438154) (lf 981870486713860124) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 131405666967751) (lf 9150593966940080570422) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789388489) (lf 9395339272) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10035389081661512728584) (lf 3227975) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 93696104730989123407757334) (lf 1116987273641295912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972369429) (lf 8265096218100487585864) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926084186217) (lf 134149814779916) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3959644179) (lf 3408241) (lf 3959644179) (lf 3959644179)) (node (lf 68723570745373) (lf 819749693805723692) (lf 68723570745373) (lf 68723570745373)) (node (lf 1794139) (lf 981902374833176662) (lf 1794139) (lf 1794139)) (node (lf 7986798647) (lf 107763548586026) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237135) (lf 702640715028725776) (lf 1237135) (lf 1237135)) (node (lf 118210990497927) (lf 9150593962542034059310) (lf 118210990497927) (lf 118210990497927)) (node (lf 876645) (lf 13556768842) (lf 876645) (lf 876645)) (node (lf 114852565098911132447113276) (lf 129756465823826) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11476885643) (lf 3162407) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884109) (lf 10469408796) (lf 130304812884109) (lf 130304812884109)) (node (lf 62128917192777) (lf 136351925076026) (lf 62128917192777) (lf 62128917192777)) (node (lf 7181262891) (lf 13556596744) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013707411) (lf 3211601) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 1116992771199516712) (lf 66524279136297) (lf 66524279136297)) (node (lf 64327135043605) (lf 117661569302606) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 107762072190996) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 18143888187405) (lf 3506553) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564855) (lf 864785694777147436) (lf 1564855) (lf 1564855)) (node (lf 9224371956933029675162) (lf 111057050353672) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528440295481) (lf 11946098738) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1581217) (lf 900799095143563280) (lf 1581217) (lf 1581217)) (node (lf 48933166964745) (lf 1008911876090232884) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315726437) (lf 16375513151) (lf 7315726437) (lf 7315726437)) (node (lf 2105567) (lf 882806687940509752) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1089541) (lf 8657838145) (lf 1062952873400926268) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 8043681215233716191248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127556839325892) (lf 963886874261880884) (lf 127556839325892) (lf 127556839325892)) (node (lf 7047274535) (lf 1044942872669577284) (lf 7047274535) (lf 7047274535))) (node (node (lf 702640716170477700) (lf 3375413) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 92487031319405306755432466) (lf 7822320292945868685340) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1080987069898670224) (lf 131954281152576) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057873069) (lf 936856480001851400) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295408773) (lf 3195229) (lf 14295408773) (lf 14295408773)) (node (lf 138001394393267) (lf 13825065000) (lf 138001394393267) (lf 138001394393267)) (node (lf 48934106587159) (lf 14630748250) (lf 48934106587159) (lf 48934106587159)) (node (lf 9224480056519836713138) (lf 945837291514511380) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 121508719763613) (lf 4496719912) (lf 121508719763613) (lf 121508719763613)) (node (lf 1630403) (lf 9150548925446248644652) (lf 1630403) (lf 1630403)) (node (lf 121510733455517) (lf 1062926485121916940) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153058410315186360) (lf 127555966140476) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 2617319431) (lf 3211529) (lf 9003056050843736145988) (lf 2617319431)) (node (lf 1400875) (lf 8265123208911926280208) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 9150485880549023481910) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528037642281) (lf 1062963868517261392) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892706443) (lf 3473729) (lf 13892706443) (lf 13892706443)) (node (lf 64325524332597) (lf 9150539909450900865052) (lf 64325524332597) (lf 64325524332597)) (node (lf 133605361377491) (lf 119860189937736) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194343) (lf 93467883945996) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416376981) (lf 3342691) (lf 12416376981) (lf 12416376981)) (node (lf 33539064504349) (lf 116556554731560) (lf 33539064504349) (lf 33539064504349)) (node (lf 66526963769431) (lf 9150593980134220103758) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641320661) (lf 134151559610406) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 188431) (lf 1015843) (lf 188431) (lf 188431)) (node (lf 47834058006599) (lf 9150485876150976970798) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843297) (lf 12819185706) (lf 1843297) (lf 1843297)) (node (lf 68727732084845) (lf 134153707094086) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 9740205152083120300036) (lf 3277077) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 33538124898317) (lf 774704901304713244) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092566125297862) (lf 8265006138411358617658) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1117024664621465828) (lf 9932275720) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 87970662170764) (lf 3490121) (lf 87970662170764) (lf 87970662170764)) (node (lf 135802102669479) (lf 102258474123304) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158341) (lf 8043744296414825070664) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577312605488510992464) (lf 8707709956493916209164) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12550643867) (lf 3506545) (lf 12550643867) (lf 12550643867)) (node (lf 106115557073053) (lf 11543150636) (lf 106115557073053) (lf 106115557073053)) (node (lf 104576584825608357357961242) (lf 9150666044325327929434) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130775) (lf 11409227818) (lf 16712130775) (lf 16712130775))) (node (node (lf 8191210140627507527822) (lf 954842291477217296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486430125394151096454) (lf 954863182198259764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942187) (lf 14093639762) (lf 942187) (lf 942187)) (node (lf 1056863) (lf 15838576728) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1155085) (lf 3424553) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852366) (lf 85770228891676) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716473473078771784) (lf 8265105217603160948794) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 15906726059) (lf 14764703752) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013756563) (lf 3195219) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023593) (lf 12482723880) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510330785941) (lf 136353267253326) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153054011597586640) (lf 115458653700116) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 51131384569877) (lf 3309947) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601592) (lf 7896107278036934131756) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 53332555817045) (lf 120952655151112) (lf 53332555817045) (lf 53332555817045)) (node (lf 66527500640313) (lf 103366441533496) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15101075617) (lf 1008885487811067920) (lf 15101075617) (lf 15101075617)) (node (lf 44535120437257) (lf 954873077803057204) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 936846585403932722) (lf 7315693637) (lf 7315693637)) (node (lf 2056383) (lf 9002956965054864048184) (lf 2056383) (lf 2056383)))))))
set_option maxRecDepth 524288 in
private def p34442 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x207c2e191111869470e017827504150cc61ba8330a383073c0a151bf83f21742446c67100ca1784120893f116e22328dec037077546ee07c84caa37318c43168808a36f091c197429d840a0a728dac3a301f213228d9c3a3099146c630e80410c9246be02d91ad928e210e4938842a35704c417351a98c5208aa8d3c0ad06de1adc40d847d223642a6371888fa152223a8d2c0ad05010cce1ba8332a347057c0d751a18d1201ec12c519f901a1cb43e9428d86f20a328cec37303e20e2a8cdc613041d46662fd8648a32f0a248cac6cb0d8e17ca1d4c3950751464e10180650485174e24888270ba54646211841f08ae0f8a822ca19153602145bc5039a08a40e41fc9026910f098c4435045880a0fb4822439390560e4a8c7c4050bf60eb28c6ce6f01a23b0a8c5c7fb0fe21e7a8c4c80f0fa5461e79782371f6146160998530a3070dd43878713066946060149176a2ff07140e78144a2fb080c0348242a2f709c489e51798e8e1c4428851778bfe0eba443c5ff0ce20e5410180650052090c44383ae919f249c4675175838a073c0a551738c2a00dc10651718c261d128b7c92710c145b60178206a2d704bc07d822f0bda0aaa8b4c60b0e89459e4688863916e218a8b2c037041541fe2f585ed0f7924ee2f285e70f792226319907e90f304240c348578a8a170a231c5b7091a02ec231438f86e620ac0ff838e8eab11f40f4881b0b5e1adc1b880ad061a24a4497899112ba21c4447898f10ae256c8b0828101aa035c37086e3047e187c01f8065004219c42fb824311162224493896b106e24ec43c800d0bc20874093875503861fbc0a787a30665458e41581ff0721458635b8371015a09fa8afc983130a255a1c1c81106d607ac1a68382a2bb204c1c0515b8b5e206c23e85c4a2b307ec1c850638132024c83180450039455e1ca85ff075543c603290f0a2ab17f43e4869a829b20ac0a651538f1a1e54404515189de043a8a7c28f00ea0314220514d80d2090244cc97b1131039e5c586931a49038607381c901c1452e019820c829b16dc0ff85d2829305240e3814ca293040c26642d586de0b528a3c0250756015c41fc83f119144361b5910ca28b00941d55143873e011c06283e2a2830b6483f513f84d244f6017820aa27701c421f513982c2057421f513788fa11c45135135917244ce4c8888e830b16bc2e28185125644c64c28868a25f04cc0a5512d903616bc35a844f22571b8c053d0a911d9028e0518011014d44a60388440a24f1a1421e87b30be544961b98392a24718143c9865ea24306ec06a511f83f6039a88ec6b70dc5446e35b8213050142c62de80c5216144660388442a22f1ecc25d8576a22b1a142f951138b5e07ac88685c522232304498c9331261443e1b782f3221b07ac1c2510b86de084c35b8281037e0b5a884c13103ee0c0c0a551078f5e056418b510586ea1ee435e8808a20716dc2d085d0a20300d41db50ff841a00dc0198518a1fb1c7408182aaa1f707ec06f41b38e1a17cc3ae8748836306c40e281b2a1db1784876869aa1f30aec27b80ed022143de0fa814a907f25f441f47a18d861bea3cec7a10fe61e7287ac23700b543ce3e3869aa1e300840688086a1df20c446350ed929225ec49b50eb8f8e13d439d50e98cde1a5a873c67104c61a5a872c7c90d31217e0f68146906b233441a885f0215438e1d590e18d36437e465894b92d6252a86cc7c90e75221e86c8886a1bb20d44b3873aa1b71dac09e82e491c3238486cc97b118d435e368849ca1ab180401584f7075d434e37686e71011434638d87bb0559433e27180ef022143363b5813d0a61432e06b8983130a214a864c95310bd431e470897b108d1e263c4878f1011431601883b6a1871b0437d50c18d860a3285fc609041142f62db85d2a16b0e8485a50bb8c5242e616e869d809208ba34cc69d0bae1a6285bc1410dff04fc0ef46f98df21fd437f50b58d1201ec22050b381ea03cc0ef4941913225ec4b148778c92250443b50b18d9a118a857c379051542b62de86cd08cd418e0c581970126077c079809f003a062c0cb906290f716f4231483b907621ea84bd097110d42ae3f786e3131e42a64c8895491a725ec47048319062234a853c8d3128325ec4a048e9873a23a2852c97b110d428e46a88e2a14304cc0ef4903906a240a4a1c649106720cc4a1509f8c92177439a50918c0e424246ac83311a942763bc8ed6a1371a6c84cc8e1212f25ec4a45095901e1b8a849cec504e63b52848c39d08320eda474c6110a1a0eea143c379050d20e641c88e8a11f25ec43b48ad90ee25ec456508d92d62222845c61f0c914226497908792ba215a356c13702760072354c6ad0bca1aa209ac139026a0072842c12f025a00721c8c3730721420e05680d6a1031bec30186fca0ff0134117507d86b607c41c8507b915e26444c04c3586d60e0a3a6c0f705551d1e3a685e70e8d2bde61a82fb05da0be457b4c3595da30d41778b0c95db0bc417e8aeca0f303dc83bc713055541d60f68131029541ce0ae8161088541c60e481d1035d41be1f5840508023aaa836c7f90fe2057c19845f181ee00742f882aca0d73e8436c8f9ea0d3330423e8a18a0cf11dc2368cfa8fef1fe43fb9065808a418e02481dea0c300c41dd505f805a048a82ec39509da0ea282dc1eb0701) (ReplayFast.packedGroup 6 0x4546081871d0559453e0078019024545363e985fd0fa91d561ba8754a28f0de490f5063805a418a8a2c3a1238d2236101888ca25b182c35150e3872a438a84fc5f9213d449e1bb91aaa2270de48cb510f87f246c20c2c1e5030943e61ca9146a1e70e848a750f19dd64742875c02322a1215e40b8856a10717f4875505d8bfa43ca82dc36b2225265e238912c932b0dd490849938b62477a4c8c025231d0eee1d083ba931f0dc48d2498586f246da4c1c13122d525fe1b5915c92fb0e548bb497b872a45124b9c677229925ae13190f092cf20a437d495d903e443a499c3a1224d10ce01590f8870b0dac1c2427f86e209fa121c2030485091610182448483080c1204399873210ca493c1e7210517162d785c4878b0e5c1e243cb872e0f2a16bc36f05ad0876100821c843f080410f428186e20a02217c399085d0b4e1b782d2853f081414f491b86d6416a1c0c36b07010dfe1b5837e86fb0dac1be43ab872a0eaa462c02b20b90e9e1ca83a6875f0e541d744af873612ba1e3c397078d0f261cb83c8879b0e5c1e644ab873612aa259c39b096512b61cd84ac8abb16c42ae45618b621582226c5b50899230e46288c2916b231445a48ab918a22aa44bc8c5112d2216462888490b7231442d41c39266070a436c93310d923c649988f091bf24cc48d48599266216245bc93311bd04ae45b812a909f22dc4274845916e211244ec8b711390036493800c924b249c4924915924e2452426c9271099256e4ae895a91df257447748dd92ba2372449c95d112522064ae8880920b25cc48248a192e62282485c9731215236e4b988da92a726144c14919930a246249bc991126d20de4c88836922f264448b49079322241a476c99111d922be4c888ae914b2644452493f92a6259a491c9531245244e4a98912924325ac49048f992d623e2472c96b11c9212e4b5884a921f25f448748f792fa23da43ac97b10e920be4bd882e91fb25ec47e47ef93261fba49ec9970fdd24e64ca87ee926f263c3f747b192fe1ec22f0c9390bc121d649b85e090e724fc2f04871927a17820e1c8750385219643981c2906f21c40e1412b90ca04aa006c837001920be417800c90d307942d785c5125626144348153030e260c3d587d31252264445782bb062d48de01a8509245d0c5e1b6831686330db418c455f8b62157a290c5b30a41148e2d98522889716d4225444f8b6a113a216c399085910c61cc843088570e6421544b1873612c22e1c5af0b8547c61ce91f09e3f07ac78f45d38b6e174a1c9c1ff072546fe2db91bea0c30e7483051bd873a46f28c2c5bb230946ee1d191baa28318cc8a0515b83d2456a91ac81f221945f633b917ca2730e8489c513b874244ea8a4c71d229144661d09118a1ab0e5486a510383e6440a883c36d220d44a61d09128a2030e7488050c5873a431288bc5b9222d43061bc90c0a46700cc103428986f20a22147c379051d119e2de8466a4630e8483043b9873a0ee21dbc39d076d15ce2dc8572876b0e741da522f873a0eea1d9c39d076511161d08444887f0e8421f443d874210f2230c5bd08c1117e2de845e88cb16f423242e786ee0b9a174c37705d113161d184c4866b0dd419a432f86ea0cba196c375065913361d184cc898f0e8c26343e1873e0f8229ac5bb0a6914ce2dd85328a6316ec29842e586ee0b9283ec37520f90f8e1cf83e287bf0e7c1ef43db873e0f6a1eec39f07b911061d0844088870e8422144cb8746132a296c5bb0a5914be2dd852e871b0dcc1c6438b86e60e2a2e8c5b70ba115ee2dc857a8aef16e42bb45758b7215d22bcc5b90af141ce1d090728b9f16dc2e745cd8b6e17328f5c39f23d53d261838f48a387183c8e1522d8c26452a866c5bb2199436e1bb90daa12300c484848e9806a23a2915c6050e8948a636186fca44f0394022822c851708a4117862d05154896444822f0c52107a911c0f9024548862f1860923da08b290fc0f9216646148a1521d80560eb290dd167075921864938861021d4866302865f242f17b43a2487f92e621fa90ac1330289229e4b988a69283250414e52138d861bda908c2470659483e098830b029148360f68144a4171254904c1f501c9481e0af81a8a40b08a4115800f0bc60832901c73924030eb48ffc8cf12d13bb607691cc9dd33ba477651fd83e20e428fdc30b23f307dc1c851f7a2de25a28fac04523d208b28f9c6310c521e628f8c60d077547be0fc814aa3db013420f51eb809a18cc1f151e9818202f400e43ad872a0eb27a4c3770ec204c41724f1f8b5e207c2e14f159e063e740bd8ed09dd73bac26a84ef09d63c4a775ceeb09c6137c78a4eeb9e3e13dc81844c987461322774cee91dd613dc7a44ee989c6137c77451e786f202e48604f4b82663d2a8f2c153030d478e2719032a3c3079449a818710df231443751c583d647128efc1590f5e12942af51dd83ea050a2e3c5af0b8d476e2a2853b168147663148662a3af1afc35e85f285c70ddc09882e2a3ab24b44b8c97312e1474e2d781e50b1a170a8b2c61522c9474678d903b09ae40d28e7cf25207a138482851cd872a00ac08791670759132638e84c89e9f057404981a89e9716ec3b383d50a653bb67768f4f09c23d2a8e5cfb51e1213847ec44c9820613228e4c5870b1a35728e3c41f084611441f151c58b5e)) (q (ReplayFast.packedGroup 6 0x43a4dbc9b717c54eae0e7857aa5f302cc97c49b7936e2a0c630c35518c12db63f988010ded26de0f68c610a160cdc4db917f028a06a49d58b6d06a62f8a9d5cf4f013642129a8c5810f5220440f292e106aa4d429d4c1f707154e9e2009198a74b00fc012805b107e0ea29d1c16b0f7615da9a9c81126a54e86411879aa73f02d405b801ca73b16849cdc82324cd49fe93f8384a733054c3d58316a72f1da417453959046127485e5393903e4e3a9c8c35f07214c6e0f4847326354e3e0f484790b8d4e363ac812905ad22c645388b090d7256c4354ba38ea60b5a073c0e71a4129965328ba30b0629a2532c5810b1e2992930c63f24c14e2e34987d8a71304f429a53878ea21e129c2c15b03514e0e08080fd03bd4e0625e85a6a6ff12d4296537d801e005c052537b8f5216148c4537986ea057c0ef537782be0cca9bac6cd018a11929b9d1ff0e694d2e094934aa66b4cd41d55371a26a09fa93dc1eb24f54c1e0f39161103a44cc45c838490f305542c388788ccf24dc98346658cca178c33352db8d6e02b4433886b2266421c4ad92daa243078442c886d22414dbe970936da11203529b5c0c104420a329b4c117023e0072432c86501a94d9e25a8530a6b74d6c0b282a6a6cb00fc10e534d8d9a4d329add0fd26b60aa29b1c82b0ba14d863438258a6bf04740d6535d8f521f52459c8b3030d4d6e38d8576a6ab162c9aa48ef91de24ba883c293220d22ae09488aa98cf0a4c633535981ee0a9a9abc13d0a654d568c4924322b54d4e2e19351a4861f4a455c5b306da1d6414982d5115624f25e9c0af015a2f4a922c81124894d3e8f4828ca69b0314146534b8eb20b529a4c14b0292047c84251df901e0784349808523bd4d1e3f887f5268b15e49a1c1d110f54d064378188916721b445948698b1e21a299fc249215d4cf609991b086330c642b088df116520e60e885788bc320cc2f0444d889e113430e883908614cee25a90cc82af055c18b52d986b24b6292cc0c524b14ce60439337909e23420a8c10702a14cd63249333906623228f8c03123e13c368108f0d09ee4032998c1d101c94cbe31783e0a65b237c0aa87a90386147c2af532ba10a052a994c5e50bde1d22993c61304114c9610382090022179412b441b879e106a991c91912554c86181838ea63f30d40c4931d90da230298dc0af01a94c6641390bca62f07b40d452d9a5be091c1c881c503924b6298ac7fd25494c4e3048662a62320a48ac530f81324ad296bc15325ad4c3635b911b111e1b82985c15b02ba0072984c1330a654b5e1a192d690cb421c432530792aa1b82982c64100aa4932981c1ed023a45fc0d45301877a4bfe31b841ea5fb0ef422752f38d6e02b4494892f2266421c4ad916125e603524a8c84f12a14bee3b18808a5f31aec22647178e2e202297bc1f125eb20a41c852f384c61b82978c033041d4bbe839846690e3230449885c6907320e443852ed8052022a975c7b906654ba625a85770ff614c2973c0ad0d6e477a94bc34f252d4b9641491f88d730d0c35c52e3815a0352970c58f1022171296fc2470fe21fd419981d125494b76497895b210e24a489980ad0d6e4b6e88e898f046e035a96cd2a50ffa0cca96bc7ab063142862dd90a0a5ab204c969cc3525a31f54967c9531175237646e892ea59b046c08a801c9093022c324883310914b2e08e8148a4ef07ac93b52c9896a4612963c03107694b1608282eb02914b0e84485c6a58344cc42852bf826a0b9a95ec0b3089d4aee3dd857a82a305440c352b98d4217ca95bc097012200728a6c57b0af212d42d547578eb204a429146b98f56054c1b6858f102207942d78929125622bc898895306320c5c0c381890faa1f4c8a680650ce21c1c07686971292429444c887504820a743ab86b9126d4ad60fa80dea56711f493b52b182620b92937c6b524dd4abe057844f07f21b8a956c0ad25514aae016809ea55330d493f80d4a54f02dc072498d8d6e2632952c247215d4a8e87e8334931b4a0c4b086e090df21bc4c6524b8312492c06a52a183924a7e0eb8144a48b49142e25121a242062294ec62904594a6e30683b2a53349fc61a5297902630d294ac60f04114a4e0b08578a5231ad4226528f80aa035a946c63307c14a2e0aa85890f521582944c1ed023a06aa943c16b0f7615e2942c3cf08ca1b9640085328dbf1b943ee86dea507078c940c81d186949fe42c88c0a4fb02e4857527b903e30d293cc0b924b549de40f9273186949d6098830aa4e744442e252718262051a937c0af089949b64ad86e2a4d70efc227496191862582934c1fd2179499e0f985d0a4cb02e406f5263877e1042930c6b50dc5497e2e2925d9262257a92dc6c3215d496636690aea4af1aec14051cb9dd6472a92ace7d1ce613ac7425253910a2582928c27122d9493e30383b2a49b035c42dc85b0dc5492e843886aa493240c4665247823a0512922c7d52487254c4955241a2b648fe84480d687270dcc1c9523d919e21c291dc03324731824106521f9f1a3d4c7c088871d8548460068870a407070c49c51df81aa1b8442dc85b12c147463608464a38f180490151b78d821bd28d8c3cf0a6546ae05780d6a34b1b0437e51979cae3a0c1318e68a31f3b4c7f482631ec545de24a86f8a2d71b0c14448b5916a24d28aec23f0631) (q (ReplayFast.packedGroup 6 0x11dc5184e9f945e11ec690444b815e11cc2254e9d86fa44d44c743f19d3a0fc475983f91d590fc674e8ea91d3e0fc47514e9d9d3a3acc8128eac9d3b3aa474e50259d66102c8124ead9d5a40ba759c3ff080a0fb48214ead88160fcc8144ea99d5a3acc1f58ea89d5b0ff41f38eacaa6b48b48a58609279941968dc9065045d54ce0ea81d32a631c5c156552f8b7a02ec0ef551b8a7e546aa96c921120154ae19c833b14f54abe35a80af118222fc42c88f112b64abc06b55298d8a17caa93c7fd10f55496056847d26da456a82dc81f20b5548e349880f0dc1548605784750d6a113a9b1c1ff26c5547e03c856b08855276412949caa3b1ad4a5b551b902e4e1aa8cc935118648d2a8bc3eb24394e9e99993a6966f2cdc29f8b38aa2b1c4c3a255138c265446017820caa1f00041d6494181da1c1c4a093eaaa1b03dc091541f8582507aa85c5ef0bce1aaaa84c06f04ad541e30690c4a81f080c2fb940e834306841b4550585560cd2a81c68f0c8954069999198a9ff1f1c39a54fd861a221aa7dc401274e4ccc1d554f9872a13c4a2190df230153de00d8122a9eb23444279416a37b18548de54f388920f22a78c3af266e022aa6fd4df119153be202897aa85f1014a1754ed8cfe0962a75c401075553a6285945aa9cf07ac40f838522223c7aa72c3eb0759538e99b83aaa9c3163c68f52c388e602bc0f492c301ad537e4198644a9bb0c3c8be54db8e26536607b82aca9af4f7c99b897c8793010c31083c8a9ab47543c354d384e25312a68c5b70b72168a86ed0dd119950ae2f1942aa887098ca2154cf8bde1332a29d45311a1533603d86890889532e38982aca99316dc2dc85a6a98f113c3ee85c4a98b184c89e54c3821e47de8fb873aa33700cc8cd54c1a4ba1712a5fc54d26e3243c464510d903e443405986bb26e107360ed81cd028952f64258840a977207435a81e708ea52e69368384a96f206c23e915b24bb497437154b5903a0dfa936d26d117d52ce96787d2a963003c2f183b6a95f183c8a554ad81f2131aa30c70701da0eb446388d1119a22644319460a2930e8c8a454ab84e64a52a54c27325e3183c97854a78cfa10f2a52c8110fb1528e3dd816b066552862ea83aca5a7204c3d492d2a93f19bca26c5ff289952760fb830922494a36026928ca937121c23248578b5e162c395885723aa1e12a4cc8210f3d08d63bf82350c91525e31494748deb20843cb88010de95256a0184aaa9270c6c12c54918ef2152aa47c67f0d4d523633e8440a9171f1c68654898d12110aa43c0d10119435e3379479290a435c34b548580ce021aa41c5a302c216aaa40c5a30b5651fe0b0857aa8fb4334155547b8c3a0fe402083c8a8f3019c337842ea19f0b0c86c817b12d245bc86754778ce2098c8c9547585b208ba9b2c61f26c951ce30e83f90c9151c6a0184aca8df0b64155546d826614ba9c4c76b271151ae2f285e308a20f7ca34c0170881426e033866f213610baa33c24d02ce0cb2a32c02d0246006c05254638ac646eaa30c93f053e10cc1a1873aa8bf20641c0889d0f09517600d80a0842f080410b821924214c7e0f1931e896303c438584b0a8b7182c3a5545980160a7aa2bc60b27b52276461897890e70a7c44e8872a8ab20641c2545390c6043a14ec0ed00560a7241dc83b11a14f5e13493d6a8a3005c050544f8026006c04f544d875e437c34b542d8c0650b2a25c6710d360d0c8be50d989c61c1486c544986ea0ddc9ac5447807e016aa22c77b0e71510e338905ca8830164a1fd1ad0c8d50f63bf8648a877428c2175439911621349ef54378e2246caa1ac83f075950ce01283ad107e0162a16c6ef0cb936e6a168db8a863452c0a2542f84720094a09542d86ee0de4902542b8bd61aaaa14c00f0415509e2f586a2a84b17bc3515423a77e223c4c7542182de16aa776c4f71dd9507e3bd8c14a83b17bc3a2541b8e2203e428291b2a79b0ddc1b993cca833010402d541780ca021aa0ac97b28272344422805a8bc3178432454119086016aa07c67110e9503633b842ea817003c91754098bd61102a03c0ed05764faca02d1f721d54fae2fc82bb27d512be1e585dd095d500e48188d8a1af111c06490d6a7d71c1c9f55401905e20f402d53ff8c66013411853fd8cb61e5a9fdc67d22314fe600b809ea7ef4c740c353f588a242d29f9c61d07894fc62b19118a7df01a433b8430a7db019c04553eb8ef213bc39c53e78c224f9a9f4c7110e854f9e2839060a7cb19f435153e3912e24f29f0c48f01c94f5e1ba837927ad2fbe19d8beea7bf019404553dd8c0a1d2282fc1a320bd4f6e388874aa7b329cc538833d14fd4f5e0378252a7ab0fe430e804107954f4e1f5861d2331226e31383e0853b0a74430889aa7a30dd41bb82a9054e179c9e7c01304194f369e1830aa7971c1c39c53c983b2072c0a553c78e2246ea9e2c1d9039605129e1c7f910061e5a9e0c61304194efe35b86e0a633122c98c51d1891e47429dec34912fd4eee1b687ab126d2f969dd8bf1067a2f929ddc341069231629dcc33d02521d6414982ed05aa25fc45288b8a76f2074954c1e725514ed653a8c0706862f9238bc71b0e2d0b4e3a9829305e20b4a3eac7ab0fa94cfe00e91e9267d4ece0fc81330ba24ec63f98532a75f07f424b9318a75b072443d485d90ba) (ReplayFast.packedGroup 6 0x101474c4eab9d5640b475855ef80360ab2ab8c62b07b554ae0e39570827302dc09c804e951b0ce41a3834915192fb60e395ee951354ac6408a8906aa2fb2b05c7132c1558769b48144ac37586cb0e85410a7632228c8d1910c56107a4dec9bd2c6e150429d936919ad58de4de8ce10a8e4da46a149bd938a15044de563584f20cc412d56338a9214fc64555f599664c7629e8cb09d6b204c6b24a6f9d6a29ba5f0c75117c1060e0f183472bea4c740c15619868e0d245654805900e1ff440287f52c3158c619a8364a0af1a042205049a07a415c1f59048ac5f1c4c8b8562d80da01ac0ef562b806a140c9175629801e0044063562781fe0c741535625808e0f7ab11c68304ad58865a5853d1685587e03b81de9d531fd440093091d521742b0ecc910a7232a2b0dccb11916151c6524ea98c563aa2b0cd1b90461585e3988bf8ac2b062c0525613a412075c87b5611855a0ba2998c1c52661583e28885190e221d12b06c3a3073a143ab05cba50a29582664e8c9508d6321ab03c72d0e5629e2071c1c701c557c63d4858902aa57c2b02c581181d580e91382e8ac031a0c12a55ff8b12326aafec693182d21e61a38878abf7084c9c655f98fea20049fe55f791e2230294fd29f256956be0fc85d30d7e1b043fa880126121744754d5af1d5157d60f18347070157ce0f484730b8d25fe0f1834f12fe22743c255f1830e21be437919ea3e347c421155ef83ae0392071c1d701c557b625b8530ab7f1644adf45c3901a07941aa85c2ab97454486645c38b1e1cb4ae585c2abd74eec3d5834313021f4a311c6230cbd22ce9cc834302a622caaf4c6790d4d54a636495288f0b2034395878494c30d545304b9397262dfc5c1853b16f9579e2f995e587460e7c2964ba587461c742f94b9f82620c1c87b4b9d85f62b325cccb99174a14f45cf4b998a9215045ce4b939726150429c8b9897272e4c2a38b9eabc70a4438f55e1896e4612aefc4b70a5957762f995db896e4332aecc1f90ba53aa640083db07be461490a80191d5213fc0c78122abaf058426555d58e561f4aae9c0c703bd57460f289caab9f125407055cd8e621cb459f4ee984263ba2ae5c92d125625c44a987850fc2467aae4d1b30af5571e6798cdd0e62301aae2cd2b0e62305aae1cd25198e11ac68055c18af6073c29a55bf8fa621bc0c355bd8e663052573c72d0e562b9aaddd50904ae01cc06f55b9902e171aadbc01b0032031aadac1ff0ba556ce09e82e88a4304a429051e1a3c21712a52c953294956c60e28576aadf163c1a7956eab5f003c1ef52738af215cc0b291b29237207c939891a92df254c4b755ad9036171a81cc8a705ad3a8681c8ea0ab5702ec2449208ab5342948c950418f7e24da816d04107da40b2ad3c16b02c6132a173c13d05cd560e07f9582ab4b0d3c4bf55a3a706132a9a0c15526824d7227cc4a309f121a64088868ab4313fc82f559fa3d6450c143533387be03041435199a3324ccc1d3559d8b364d8a04ec06d0139566e03880a0ab3334243498d0cab2f205c04655958d26328aac9c693198d5646693853f1a25563e0b58334ab1b0134116483f907e017aac5c693165956262829214ab0f00fcab35585913a1e1a75ac75310ad3a8675a906f1d413a9e7578eb907d63a9aac1c31d0559560625a850eaaff20343968784aafb42ec0ef557ba3da08ba0c8c83b2a2d02760c8809caaf30c243325577914e4e32abac1f92179237646e85c68797231c41883ca86430c8412c5413807e504aab9c1eb0119148e1df8522aae3075c06f556f9e3e444448d556d83f644925cdc5a1093d2d865b08b9b0e5a2e62ab5d383099955a63fa88010f2d02362a48089a9aa171a001c08d00060222ab3c02500b220fc4bd5565a3aa171aab1c97112b1558603780a097531ccc3988ba8aabf07140e880deaabb03ec155555b8e0e471a776c2bb1dd95566383955781da0a7aaaac00b01154abe23d92aea9f717eca7d488d84c62232871c5ff21c551162fc94449d3b079c74e54ff8bfa53faa75c02929d5436616190d890af203442b50cf8bfa433aa43c021290d508e35b9422a717203c9c5498d903a2632956c1e72559488630a922090d30d0443450f386f243caaa1c4eb2a853ace3118eb2aa6703fca99552583d25492a8bc5fb2a2d250615d8940aaa700a41d752e383ce4b8a959c1e92565446e1b8911aaa8f098caa3555189fa515aaa7c82922494d9611b9364a9371b04a4d539986864e6294bc1e3252d4b860f292e0aa9b07e48975181872a46024c8c395132125ce10189729237207c48d53c78a0a4f1a8e8c0bb23a1552e1b1836902be0cd2a77c5fb29dd552630a917aaa8f01943388240aa8b100c27683acaa87180420183acaa83158c221553f80660694091553da166048a9abc76b26ad54ee311862510114e460f8939090af151442b4a378b3e28daa9cc75305a954de037806b215d491e2e288ef089d28de25a9042943f28dc6738a1f08e63332821c1610aed28fe0f985ce946f28dc23c846f1a7128de51f846b146d40be0f69246a05320043fe871f23ad409e02583dc9d573aac1ff83f3204d3aae75583e71d4140960e781c703553ace33c86030be53ab631583de9d53201c40085bb027614cc751c04703bd289e5138a2f08de33ea513c47908d6289a74fce9f08f2)))) (q (q (ReplayFast.packedGroup 6 0x1aec109898eae3b180c32e571b8eba1d6c2f95719a62209b493c57178d6a11d4370527f83ce49fa7fec33722c53fde7fe900109be3fda9d0c13103f21d847a48307028e536c9d05715860e449ab89c75f0f2d5c463af970f879e46c4b86c1d708c95c2e32d9498a4ff49fc06b4295852a0b52b84c48b0d82209c37e5707879e1082b80c81b2e01446e21b8466911f18fc40a80ad223a223c88d5705902a11f4b80892d125e25c44ad87812e071f9c371570183d211f42e356ff8a4e012c1f044c38ebe14ca02fc4c30af5017602f800100b95bf635b80ad26095beeb408e7d1fba10147d656e59fc23f9c2728fb4ad035a0420684011ce52c4eb728b12adf30f6cab895cd8c5e20225a8d5cd16a15b565f296d4adef45fc0d556f59f1a1f1c7c756f3a51a0a343669570ade3046c08a837923d2077c0ae92cc96a3305459e873316a12ba631e8ae8addf079c61a56d599260ce46344f21902a3c8297cc6bb25f25b5414053e38b6a0dc435d93e305015bb693f80d4add71c4426256c78bda1972b4cc63d0f0d5a5eb6396992d2d4a6694c80d8add317b4b1256e7a04e0512659ccb31f5e3f9c27b8f028d4b178c2f586a4a76f11d49db56e5967a18f459d5585ab0a0e129a0c1e106ae02149a056e3806a0ed2b70c68508795b7e3fe87f10ded572eae590daacf7205423b967aadbb1fc43fd8796adb741ac7cb4871903207ac91a854910e15b663fe87f10df55b5e09882e8adab23c444a56d383f2415641190bc8227208437e410d8226001408650478c0617ac33d91530cbd317e82a83f9208d06060be81811de92bee5268b0f06862bea544ca8918bd5b265a6858914b15ade6788c8f069e2a92b35c6410dbd55160119544a9d717eca7550d98bfa4362867c027219d40b640b902cabdb1d8caf655df8ec6577a95ec6bb2579550e0129542abc31d8caf042e78ed60b9aac6c6332b194cb62d8932c90e70814439544b84c2512a986c37126194c1623d9304a32359ac8c8568f9f163e041f58f8299c75b24b478cef0a6e338ab58d6b12da65adc65056d385e60bfc62456d185e63102b5bc2f718615a36b5b96d105ee0bfc6175621ac425a32b68cc3f05e63242b67c4571d595b3686f83a6a9eb53d41d556cbace61df43bf8feaad1f5b242a2968ead93335c66d853f19a55b1eb4b84eb09da3c22b61c23d10fe22f2878c7792401419eb61906708d633f2775d0f11dd613b42698f22ad8b180c35356c3a0ce3482b60c1cf0aed5afe2c996bd9242232ab5dc0790ae205b2900c601005613dc900873c8417183c1054cb399663c242788ef6996713d42798fb498af0bcc17f8c56995f32bc2a08cb2957b2af45528547158d18b6316822aa4bf206c92f86e0ad7313ec8de56b7960e2c6c17a8aeead6b39bc7c582371e555ace583905b16315ac65958b0905ea2bc2addc1f501be02e4add56af9612416c59356adaa5643dab55c1f5253d59d6b3a9280ad533e2c7c084051cdd5a9e20283ed2095353e32186411a9d59deb3b8cc2aab71de4aad567592c259d2a06c06928195a9617f82f716cd5a8e0fa8144ad4303bc27091ccad3f18b4116569d9fda13dc78350f9808243e2b4dc6d91d055a667f084f71e015a5e7da8fad09de3bdab4acfb91f5a0fb473e4eabad2a3aaab44d6892d2b5a5420483fb1ce55a5673c84031f515a26b448fc8ad273ee473e83f91fb95a4673e8fdd046e3cdab47c53b19c154bea978e791f9a10147d4552faa5e0ff42058e72aa5f3a041ff8fb0a63f2fb499880e52a5e589219dc33b263d530640d94c0ad1b2c6c58c853f16295886b1085410a922d02b45c6430c82349a774cc3719763ba45de56899cfa0ffc7d6483f92f6009441f4f4d808200fc7a65687805613dc8e35685808200fc798564b8e3a592ab41cea120df41bcb40ce8108063ec2837c40d20de39ca936c81d24da4a0ab3fc5831a094c7e0a9931eacfb4e0c263567bab5a18f492e4f218c7a1b8a78bcf2109be3c5ab3cc81d070959de2388cb8aceb207437056739f123f743bd8fe0ace307ac40f85c7222249eab37c95b0db959b64b09280acd70e7c1ce841eacd3040c28a5667848e057c1ae8332accb1ea40aa85890abd598e2f382ac916b4b8445a92d6acc34d9c2d3563d83f21fd4400963cacbf12ec2d555e788d21be2ab2d5e12bcd546e40b853f2aca546ab2ec1cf03ae01f4842565b8d02114c21e5539aa7206e418b53538e5615142c59352aaff16749334a178682316a4fdc9fb08d627da4fac89d2afd087650b835513e9010e021821cacb3071c2e85657867e0d0454c52938b3a4a4a816c81920592f4605780ad17a157c61aa95f09d333a6c74c55ffabfe328ab2ac72d101a079c17d93bd270f22749c356538cf21a8ab28c1eb0b8d022640b87510a7e0222b27c3cf26ad593609891eeac97040c2655649944e2862b23c9370f7e1e02b22c47d193d590e3968731147902360f4808caae72064ab9408d902e11e404649d793ae0d241a789c893af275c1a38a00ac834fe41ef563f890a55d2b1ed30908ae42f2b1dc0f90a1d2a161a08a84a7f3003c9fc56398e2245c2ae0c7fd10025702b1bc293116540b64068cb491bb093403e441191ba1042807c8190701317e54a8c5f068632d2758c62b07c53a6e74d8401081a3a4a74dd00f08063a6a74cd01d201a) (ReplayFast.packedGroup 6 0x118c23285ef0a4e41cc0ef4a399c960fec70f48f59046209c47a8a391a5a11ec5214d2d9a8e3352522c469039242f441397a49487357c3958d6088ff16d42d8847f1a5928e651c8a430e562912bd2c5b12f4a32fc2da85b108f633e405d8a2caf4b16c468d57a389d6387abd0c5af2f3f16c468c453583ae14d2bc9c45f08c21ff40e8857a9073117c23087fd10714d0e2b985750ffa4d0a95dc16b25755dd668a8d170e56340a23fc5b50b6211fab83d5c108bd351e51c847b1a8d58ae3d987b70be5500e360887a877300d41dc4d3d80825e4469dd403078d33b63009792923f16cc47dc5af1a2123de03c844291eb3354676872b19d5154e31287630be51206680872b19fd11fe69d872b1a790eee6fd84812e0e0eec8b985b30b5e386c70c84070ef21354bbf854a877737ec24086d90776101c2da85af08fe23ec4898552877758ac6fd84812e0e386cbcd83bb1b3223d472484fb20c123d66fd84812e0e386c01886d92f3616d42d79775123e23dc23f83e5076d0eeeb158d7d1bf61204b838e1b0db25e6c20588f52f5223ec718803712465dd472484fb07755dd6bdb9788ac5737ec24097071c365e6cb1557078bf20ff4bd2979f11ee23244bd8d7ca92323841cc53fb808e0f8a9d6c4e71c3923d62da85af11e923e6bb8817d11ce248c2ca48f588165ed2240d7ab2f4237d424091bd1bf6133c47c84fb11ea524448688fd2f22470c6cb4d378186007247cc4cf073a5e6c6fd846911ea1de4a48890d11fa5e449d685131b2e5f0401a910111f25efc69b83d307a217cc3d991170ae603d403c801c9a6f34dc89485730aea1fec0e78530a75b37ec26788f52922243441893f30ef20e7431b979b08d2140c9d697a31b214eb61ce8031218a108447c84bd097612d469b83d32a525dd400e4d378b6a16cc2d78d371a6a208c2e648f98b6a16c49fd97b10b9a1fd441193ad1a7523d68e18d9889035eacbd08df50c6e5e6c6fd85b50b5e11a401b91bd076e133c21097c311f252447248d7d2e0e034428184811c825e9c47a48f9af8611a431b979b006e0edc21091bd099e37ec47c85032e0e379a47cc90d11fa5e4448888f90b6a16bcbda8d7aaf8746f42678dfb09f6378ca48890d11fa5e446ef57c1906223f49f997911c495efe33d867d0ae55dfebbf9790af7b35f42778d6aaf7736cc2778e48ae0f0e74bcd8dfb0b6a16cc234857d2f464a6cbdb8d032e0e33d2bdbc4e709ea36c2bd1c5b50b6216cc2d785132f465edc6888cf71a1e17341e884bb268e5ee633e85f2af6f16d42d883cf096a33e2bd1c5b10b665e8abdac0d109015e86bd58dd11bf617e4bd057b380525dc447083aa873316d42d880690cee0e62bd8c5b50b6216cc2d78d53079e34e2bd7c2c128895eb672584091b015d9ebb997672f115eae203840b1af95ea62da85af2ee611fc47b88e2ae272084b89579b8c2a5e6a2a9c7790b6616bc2a954918b6616bca4857a3997a12d465f4a3f8b3a28fa872c26521c95e6e6e88dfb2f465e6abd3c8fd2f215e962da85af0db211fabced79d07595e8e2fa978b2f43378cbcfc5b30b5e13ac3bc83a72f3b4dc42a557718b6a16c4bb8579b8c1237babccc4eb09e23922bcbc4ff2375518e27f9462af1316c42d79788af27137cbc95795a4920eb2bc9c3ad24925e462d885b30e0a12aabc7c3fd07f6392aa96ce1f080e386a2c9c5b10b661c1426d85932a5a12aa2c9c5b10b5e1f1c26d8592af1b135470d578baf16386c2048d72af170ffc1fd8d7caf0f16c42d984df0e0a5e1c4be57898f8e164abc3d24909555e162a68041121a5e0e41883c6af0316cc2d784d70a9a5dacbbfc8fd12195df6a01976aaef74fcc2a9977992262362bbbc615076d5dd6035807110f55dce2da85b10cde10aaa23c023288d4fce2da85b327e55dc6033842caedf00ac27083a924925daabb6c17d0b295dae2d885b301de12b2bb4c42d2ecf234c48e57658ebe4612bb1c041078d5d863bf840d0c995d7e2b384cb098e1d8c98444318cde10c2a17c03f285d5d762c7834f25655d6e41191beaeb3206c2e246958f9217f434a52f981664be248dc1eb12355096305942522d15926b248cc108e632e2babc3770ec22022baac74f10020b5c108828ca5731a7c95c57538cfe1aaaba8c81d2df9522603d9488ae5b0134b9653ada75a173aba7c1f90b9d5d3632a864f0be55176009945cae5b18cc1ef4e8b90523a2cb969212ae970c241c957498e5a2e0aba0c7670a654d861d184b923d10c8e1919360ae7b1b0c860973d05115cde2f585e50cc5571e1f48e74ab8b5d04ade95c49d17458c361839303fe174cb9b4e8780aa3a1a744d5c72b7a2ffc3968cda9d0f3a2c74483e91d0d5cdeb9b90beaafb55f48605747802e02f411790c0ab7b1cacade57458e321c5440457438ec6202438c8534ae833434605872d1a155cfe3c9922aae7b02f412c573b84ce42fab9bc2670c125cdab9cc629045d5cde14490af008a18a48ec8305045d5cd61848ab6ae6725bc8cf52d7901a1eac96b907b0fa55cc685d8144ae5f23e4465572da956458ab95c70f0e1a2022b94c27101454e1e0f38819270e0e12b93c1e106ae02140c457258c261d2ab91d1190f721a24199528f83ce0d3461a412183ce11bc9474119823204848f449c5938a5872b90c8210f41495e0599256ae3f)) (q (ReplayFast.packedGroup 6 0x20e41dd85b519ea0e741dd88231bf616d424049c585d6553241cc59b26ce138e0e385ce87770ec41ce84632f3611a425f83bb22020ecc2cd84b50a250eee23483b1097e0e7423183bb0b36560225fc7f50fe65c3a1ddc4692f36118c1d887f32bca10ac1ce8827104619741dd442b8bda0f6496843bbaf360e74413846308d237ec1dd83b10fea208c2158a39197510ae267842b08be0f3c1ec83b30cba4eaa1d8c39d0b660ec425f88231a2912fe2349575073910ee32d86fc876337ec1d8872b0b66345a215c43b18990ec62da85b319ee0ec41ce84632f3616cc234842b0b3658342e685cf268e209c0e281c903fa10d488b84651456344c2f9847b07a232f2215c5b31a050ec63b7839d08c637ec2d984690fea17342cd9774873b118c6fd85b30b5e11a46af842b073a0ec426784e3097e0f3c26488391ab21cc46124839879e3134858958d0b6616bc5ea8b411e92314c1098dba89c737ec231839d0762313421584692f2610ac6af85b30b5e0f3c68843b1873a10ac6af84632f3616cc2d78469076212fc1cf83cf07a60f446a1962b0a1e1454696857d0b3e04146ad8ac509c610dc9b444e38b6616bc0db92bb10f631fc40095292bc622ca25fc4691abe0e7420e43b1873a357c234841d074610ac6af84632f3616cc2d78469079e0f4c1e88d43097654a42f9843510f607240eb80bf13890e762158d5f08c65e6c2d985af08d20e742718a37097e0f3c1e98d43097a12ec1d8801d2a5210dc05f887a897f0e742d985af097e350c25e84bb076213eca94883908ca10dc69b44bf897e4b4251bc4e30856357c1f2846307765e6c6fd85b50b6611a451b84151a5e35f47208d3d1c4d34be2d985af08d210ac6af979b0776118c2718dfb146e10541f285b51a5e23fcbc88d7b2f0a3892697c5b30b5e357c27183e5121e153251bc39d07ca16cc2d78e4b08423914bc083cf07a60f446da8d432c56142401a93430aee10dc69f44e39bf65e6c231842b0876357c1dd846909c6270c20a845f08c220040eb91b1123d270e72584ef1b69138e26795de8877133c91780352f6e5eec2b1843b09de138c720443b9b6213546d7442b9abe350451b8d5f281610542da85af2f360eec23185b31a6a270c21d91151a5e0f946fd85b12c564eb425f85f30cd248dc7138d7d1c6201041e388d711ca10aa91bc5b50b5e270cbcd85b31a6a118c6fd83bb1abe28dc21d91151a5e139ca9397bd246e35faa93c5b50b5e5e6c1dd84631abe16cc69a89c3146e10ec88a8d2f1bf613bc27395272f76577e01a922eaa4f16d42d789c32f3616cc69a84630776357c51b843b222a502c20a83e520c248dc6c28da91b565dc402090a3078d502e2da85af2f360eec2318d5f0b6634d44e18a37087644546978dfb1c96139c2778e4f246e36d29d6c57b039e14bc20a8e4b09aa391288ac3e5096a0ec488a83d5082a58ac7258e450ae65e042848db4887728dc2da85af138616cc69a8d5f07ca118c1dd979b087634bc25a83b1222a0f5c1ea84152c56392c72297811b6a48dc2bb80791a7f059400e443b946e16d42d789c30b6634d46af846307765e6c6fd84691a7e392c21084d507ae0f5421d8e449a7f5e6c51b84cf0b6a16bc4e185b31a6a357c2318dfb1a7e3504a05843a9a8316cc2d785b51e9634d269fcd5f146e10542da85af0b6651b469a443b898212fc2b185f30876007401a8c7baf6e5eea626cc4d09d6139c26a8e1d0ac63862626ce1b09be13c472085631c9128de2da85af1bf65e6c2318d5f08d2108c20e8627146e34bc6a08733183128de2d785b5138658ac2d98d35036e4cec25a850f0a2a28dc626857d020a2aec6a08d3f257631ec4598293183134fe2da85af1a82270cb1585b31a6a28dc55d81050afa4cec62684b5036e42d42b593ad088217bc69f801318320aac19a963718f534fe2da85af138616cc69a86ad0a621d7c60c872d1a7d4eb62d785b5138616cc69a843b2bc217ca9d5d7a31c95445625a95df26fe14bc3fd8767039e1ab42f9843b0af5357e2da85af1abe333c88a93ab07de10246ba53ab9c4e0fcc6be51158b5e16d46af8ccf222a0eec31397aca22b16bc2da8d5f199e5e6c88a83de9abf16bc6af8cc0a5a354a422f8465086a075cba085f287f70fec70d83e71c4d0fee1f783fb1c2549a69d68e1a9abf247c6af8463096a5e6c1d9978a9abf357c48f5115801e0edcbc54d61839e075ca93857a9abf118c2348d0f1abe20043fe845b275614c26afc13308d2343c1ec839f08c65e6c29887fb0ec634b443d84350be534b60e8845d0af5118e2d784632f3d343e297852d03ae20042324a438b6216bc2d98d5310024612231c47f08c6290c8c24a45a5a20e02521c4690fe655d2231c46308ff16cc2d88d0e88c716d423184691bf65e8423f83cf1a5911fe23f81f90b9e13ec20e447f83f2415485e87f30fea14ccb86847e88c7118cbd08a450b6211a46af87f51046209c52181fd0b9e13ec65f979b0b6a16c42348a390cba189c2328cf894730eec51c4d5faf42291423483a32f3616c42d685b324d242f452181cb1a8e1b04ba2887b08ca343c29283d9222a202247ac5b1197d118e2d884691bf65e84522846311ea55d26a3c5b51a5b16c467c4a43997e28b423d8d1a88c716b493481fd0fea1fe441185cf270611fc2d484c70996) (q (ReplayFast.packedGroup 6 0x56e2bdac7cf22be1b7290dc1310d39043690d810cab671dacad95501880a5404a775439a87251dabd6cfed1dae098c7b3534b83ee49c2458c3410526441c458934a846b187c11a5495807e5eb2968d2d123d54f56a4a93d4af5b08cc02d578f89fa5e3abd5c6850ad2110abd4c4512e595e9e32a971aaf4b01d422a843e8cbb17b42f3865caf4715a4b70546b8a125b8aa04d46b08a20edc007801128120f7abcfc45107bd45be8b7810c9a7701041fb851d1a7612b2bcdc6110e955e4e223947aaf1f1c44bc5c56309955dde0eb81c9023e0512b8ac7612e295dd62c6905aa533079c1a5808525315a663a885412d3142a68549160a2fb0d5439687d8a12f098434d909722f95c460a98343031134de4128d369073179441c4e9b9d363a828bcd1790e894f660d693e703512a0e9ec8a8d2cae2a0ab87c37506e609cc1b1570d8c061bbc351570789e2554ab81c563278d587e0159452ac1b17bc26552fb8bda179c33145bb8b764beaaf2c5e70d45578e23a967491f707c447d44bd8a32550428a41b582ca12f42ba40d98a0e184491740d381a606d406c55a3902a22f445f897112b65c0c3c353b789d2139c78447298e521a443e75323815e4eda2b0c5c526461582ac0c7e1062d55b61ac9162aa7320a41c65533905255b2a19c5fb080a50ca8d4c62d23521bf2a96c5e30bda1d2a44fc341113d549e06297452b45511612980732c3d502e17f9234a4bb206cb80847d24b94eb62b284c49dd33ba45884ae795ce2baa9d5c63f04794d1e33e8442a687579429881df01f24e7a82cc5ff0bf6180482c53398bd6179432f52f58bd6179432e52d1a19a222291bd3572b1a0b9a8ffc379104e1b0c40451b18c0e189c20a8662a22b475c37b5111842630c2807c02702f6022a703c61f0c8d3816098837710120ba419595329ac30bcc1098f2a9abb19c434d418183023aec0bf8ec49aaf2ab4686858f1a0d35561d391ff2889351e01b97769a7f080c032882e9a1f1bbc3544ce9a67225ea65cc51d27a932b630693e4914b126c745849c913f0bc414987ab0e5a229444f82c698ff07e40a24c7d90521bda452c8a5115e54e2561c7d10fc61b7251bd701222259e2515c585132524663af852c9213246448445cd8e821cfc2f9442b86f21b2c40443a18c4e0f6a1cec42b073a11a451583a1158618442e785cd038a208c51b8c518e2214043a14ac388d210ac1d0839d0b362b0a515ca2b07430e846a34a2b873a28ac30284692f160e842da8423197128ae234842b073a28ac38787111586166c63f4ac3ada61d1a515c46908560e740fc8a2a946f15dc3f885cc9457173c82a859b0e8527160b48d3e91f70d7c97a48398bde1d2a2d6c1332419138e0b081ed0355116eb5e859488570e841ddc5b50b5e33ea1d0c3bb222a116c23483a10b5a12fc1fdc5af19810eee1d087f30b5a579423484bf08b60fec1dd87f50b5e10ac27185f3086a21ec05d8a3689c70e843f985ad07f60eec1ce92c909c516b62d9845b11f5138e410874288b70fec1d0882307760e742d9846908b6138c2cd87430c22181488a84231979138e234974e88b70fec1d0882307761fcc1ce8469107212fc3a19115198a27141ce83bb0742208c23483fb0fe620e43a19115097e20ac39087e5036e1f7cba7857d0b3a2a6c6438cc7069e356a1fdc3bb07421fcc23483fb05d6116c561847e88b716bc2d883a107f616cc6a982eb0fe60e748c293c702910feebd0847f0742209c2d884690b5a0fec25f8ce887f70e84413845b0ede0eec3f9839d08d20f9488a874309c60fec51583d90cb9138e280850709c614c22d6c3a10b6211a425f85ad197d1fa63b787448b5b0e84415845b073a1c843f485b1036e1f7c31e878312f2230c1c28c9a88b70eec1d084692f42116c17585ad0fe62b0e09981f92e9e051cbcb918488b70e8422d85ad8b6216cc2d78d531046355222dc45b07421fe43fa87f1073a16c42d685af08d23574b8887890f22339c70384071c09116e1d085b1104634721ddc3a11a1e20ac411845b073a1c4c3f987210fca16c40db87df0b6611a41dd8d57195a3554ba7857d1586356c17582f525623142561c5b10b660cdc1a7833d158641b463e4d5b8fa64b3c8074d0f8b5e5e7c22dcd0f07421fc41ce871108b615dc0e787f30b6616bc2988d109a1f0e8423487f1073a1c4422d8c7f8aee07142e7445b88b6166caf0891e88b70eec22d891e94874b3c61a4a3988be34b443d445b87420e7420dc8230e8d0eee1d0839d0e220e8e3f9918487430e742348c7f1ab60e84388870d07460eec6b0853087770e7438885ad14860eea1d1c39d07421c446ad85ad08d20eec22d8d0e8743356c63f839d0b5e11a41d086110c0a445420d8cc0874311a46ad91b1074216b451c43a187460e841cf9706947354a421592d12c5617cc21a887b03ba28e440451b198fe5e8288ac39d0c2218145154dbb896a341a6afd62b0be610d42bc4d5b98fe247a6acc5b3155d350e3878711208534f60b592bb099234f26a0c16b1a7b1eec1984d3786120e32697ce4709c2388263fc4692ae9314e3af91b097ab22743c14a398ff614946964a379d3e33024b7c96f0f0128aebc7952c890318441d944638742182cbdc43bbae561c4438681d90a610ec60fc9318873b0e74234957508d2118c1ce83b10fe6) (ReplayFast.packedGroup 6 0xe746d64ddd873a377270bc39d1c2d35e61ce8d789c7b0e7471e4dff873a37fa6e2c39d1b8936561ce8d949c7f0e7471f4e2f873a38ba71cc39d1c7138ee1ce8e3aa3d300548f4560b8bda582ab1ec2eb2d953aa6b1e8ea8acaf0ce4b2b487983c621e2acfd2592b3d61a60f38851210e44cc45f898f0fba0e12973c81b25cd619e23496d2b0cb49ec89a8280b0c71a3c43a586188d2617e4139574b0bb209c8814e0b873a382ac2dc1610b3e4a229b6d36d0b894d7e0b081ed26bd61663968fa2b0af054cb3d58558c7e1b8ac29c1330985216e40d86b510b64c6a947c813251d6146057927eb09f163c93b52af83ce2074957584d8c7a49b2c25c2ff0c7e52e2af1c1e72bc5264e19e96ee921324244c945218eb21482c24c47910e1611e32d91b6b08b1624c045581ab020b52c21c32d038a5fcc197584186121d1a9c9c81924fd1f6600a80e1241202dc95b47d78fb21f6c3eb4523877e23b4483844f0fce148a9aed35d272560fe6918cff08e2349aa84c331065a1a1ca8453e181764f82c1ec1a3307701c495551db8dd21bc4b954b37a3b62cdac1cccf1154a162467355038402187ca818874906b00ac41a58379e024edc781583588fa27aac16c02b01de20d641a83acb05333546328cdd19a622c461d475b8eb6030c05f9828a967204ca59837eb053075c0e4893b802a4b340a2475b83ae1d6c26184590b7a1b0441081dd2eca5d143af893aac3b207c93f493b802a20842de81dd0d82202437e974d0cf61bea3adc6c1018a030c0eb81c90b7a60a422c982d12760514183822910420774c1a875d0eb65872c1ac821101218d43da961cb0670d2455c493bb05a1b0441081dd03ae07242de893b10121d743ad81452c3b1bdc00a92b9246524ee2de81dd060e1b04c16982908b25f8cb0e80c5018608a449d80150ff618d441086f72fca17ccb958796b05b1954c165831802a1ed43dc974cb05b075c0e49430b0570094871503389d613548194f1589ce139426890348303060478a5829afc6587436080c3017e07742de982922a6196c32783e108be1a1422158298d82044abf1c48b2da5587600a982930561fec3db87b32e9a02fc41080c303ae07243cb961d305926de4db97e3305f0d0c5fc582d83ae07240e8857528360512c15c0153052030c05f81d7039207442bc93192c3b58742d54a1583ca078c0f08a14b0531b0441081dd0b7a1154c1491530df960a622a84350f66005436088212e9a1bf2c13c5ab0ae96096c128349068e2b02c12cc23069e29e2c11cb3914a62c2cab78b3ea9732074a5c58218c061a8a957d2af2cf1607e30083aca5cf07a423e92e6b03b208490953fd90424ff2a8cc81f2a3112963ac84a4a97b1bbcb4152c1924e4b044c7535da112249a921c73105f64e1a78fc025282928aea5e80568a4312944848a2a894b129429044a990220d3478f924326b90f061e084a92421023632182f701195466a8c9650b0371b0437b581986b62a32bf0d7e1224d605e17f956ea3cb0d0c8f255fb85de57eaaf1c6b52bc53fd67fa84eb09a63ffa8e0c1ed238206a2c0ac50b0f39604e9b883a8b0232074371501ba576169a808d01b09a64042c07c51d200d60369fb96eea65b0dac99688c1252d602e89888bb06f960260f18155030d601e3d488130fa52fbe0f088b283ab07544044a8d82be0cb2259c5b30b6212ca412cbef15191d563aa847d25b90e36412838cb00b17fc4bd5803a1de0eb2c00c5ff04c61a5c86f897aafff1fec3f8879aaffb04c418391ee8087188402157fb834a1452bfbc1e908fa497a1c5c3032fee0c6c1c5506d86b641b2bfcc815015e11d435a863f249917a616f822e802b17a400a820cafef07dc18181312fc20b92bfac7f10ae55fce3f88390afe3216406b5563aac61e0a35cd2e110d21ae2b3dc1090e6656fa826c5492cf51f561a187d4a06f413481b84df20a547f6360845ea15b0314856506da0da47f2b89c5e30bda193c88a52718cb65c4a5cec30724e12b5e5688b9d15ad5fbe0f6937897df0d3c5414a8d95062a345f7512583ee20a41819124afdb1644559456f901215bcbf55661acc216aab97c60b2fbd120eb978482afd75d1426557e9904e499a903c35d240d5f9e24786f891bb059c46e4411903618f42a484109493292c52e889f1491569657e889f163947860f2858323c141562c781e5248930a603c84448a2f15bc28b446b88d630a20fec1fd20a952962c795a5069e529445d57e58cf219ec40455d3ac5a574abe5d7cb0721509e2f19426afc7595c4db57e18fe64492befd1950be619fc857527d8cf219fc93e57dba69a415cbed541d8bca50721c4c32307122022beed5b302064332bedd0b505115f6609b97baaf831c4426556f1817e5f028cec35f23393c3e3f985309e1b07b4b7881469e173c34bec8f0b09d63c3abecc4ed09de4042bebc379017a01e40ef4b438a8a14dc5a14ffb86ca09e27facff509aa3feabeac62f0ebe0f8abe9d19b0f395f462d585a72bbb158c28a5381a70216aa1cfc39f07aa5772be7cc9d0a8a325abe6cc9d0a7e3262be5c1c905195f2601583aaaf8f02ec05a8440af8b09a4a8457c38fe6200437e5459861e516412157c1887221ea758c6c11d615efe7e88fc909d63ea2bdec03707695eee3af8530af7318a490d54c788e602bca6355b983d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2022310c6210a92150461258cb86e620a49c14c5790120dd41b24b99980a2ff42388c029707315c6574b7f97322e0c5bf853f170163262c785811545631e0b1801cb18b20cc2ea532f8a564cbac61c60327c963062808480b17f541c07058bd8ede56f42a2858b20a561a6179821330d162ee23c9518b1730ddc09881deb16f006c0b490d10af562d60fa80b903bd62ce18d9150b1634b3404f58af8b364d9c3f985d0b15b14942b28567315720240c896ceabab1644aea47d78e5616443eb58a98266051a3e0c80d0fc21f043c158a788a247aa024c049008a077aa72c5f909ee5392081c1030e3a51bac46c4ff29595bae27e96eaa43b0094c465167808208e41fc93bca11717e48454f2584ba4592791c601243910ce27b843322ce607a78dd53b0316077a78bc50b20bd3c4e78b8f1b1e4613c47894f1b89b2136c78d4f179e2e3c92c52c37305be0b741c498a380ee077ac50c0af0d6a4c12c35c1f102be0d6c0d4580b96f2564eac98cc29d471d0c751870d0e1e5b1e37586f310113a8eb63874283230644751464d83221932786c1911e19476e0c891daafdf0644c3557d783225f5aae9c1912ba55f960c897e48adf06442b757eb83225faababc1912fdd0e260c88388802b064400a5445832251129a1c191268510ae0c8842a9c0b0644702567d832259f2ba1c1912e8554c60c89530aafb0644abe562d832258b2ba2c1912e895cae0c8972aadf30644b7c50478322411aa9ec1912ead54ee0c8953ca0cb06448325383832254ea38bc1910e2d4de60c89378a37306449c151478322451a8a9c1912371418e0c89062a20b06448a9478983221e22869c19121a542de0c89104a167064485b46ff83221bfa5a1c191216520260c8880883bf06440ef4b3d96862cf2aeac80d2ba921e60f18347301621e2ab5c1912e8a55aac4fd71b0f3553460c88ea307bd00160058005010d514e3be91c6a5f3514c1d450e78db2439a6f4c21325f135162f685e70cc11886601853f1801076e29e8d44839b188443a419183220734a688de88323076c0c8429f8e160a7a8f0c15523c106468178190b13b1074313865eb137179c32f4eed8c023bb2c4cc6012399625e42293bca99309a48b64b4b8e0a503a3a4c5ed0e9106460e694c91bd1010e0c8804296872d0c5a55895801e08b2a6bc26329ad27d607689f4b127189c1f158918bbe438a52bc58114ad0436015810cb11f00ac0889167075162360688ce88e771cec2ef9154ac3f17ec01583ae93eb587c86a45b9a85e53ba2dbc1eb0a7e1d444fa457f84225c520e6c1cd311a04742db85b90afe346469285851a0d15fec47858b0afe347ac47cd0d0b023412c46c5b70b72622ea708d251a32162455954e1a9c22ae42c08ab0a9c3160ca705605ac0a305ab3fd88b0b1a59fac45cab10afe2ab2a28c00f28a112be02084aeaa4f57ec95e88f11151474e2a291d28f3f0c1c3b097150f3e18a4116814920ea453a2dec6cd0b7a0de4a9345178ad2145a399c7330b221f4ac44d58d26ad12be28e80ef0a9a243441888fd095d516638385fd0f9219c439d8963214a2264a2c5887817e030c9b458858c0a1e4ca8a509f8ef210041d388cd119224fc419909eb10743f495d5605ac0a30423e1c8bf12b6203c35b847d2eba4efc3e186e2a6df02149b7443b890e10ea06ac1e901a9620640d86e2b0ff110c233587d8b3e110ac3dc1e12be1504634d9411129d4fbe6ae909927dd212625a852e8f871a4434986b703d202b440d85af06e2230445c893110b244ccb8085c501ae03548b082810f860084206823700ca187c49b877510915c9e8989726b0f342140a258778c0a1d2a751c04b1d454d062c4934084af01ec3448256b0eb0b7c3b65873818600729a9c1e926a5615e3d59856b0e3023c04a9084a6bf167c9af456182aa07942b0524188fa07a4920400180020024087561580da58523ccc8010fea1e62ae6c4ff23694f3e2cd85d1038e4d9a326c6290c0a1e3c3c4972b0d0e17ca325c613279e532a2eac64d0baa192a9dec02300b53c3631595cc9213242425249f585f627d49de4015802a3c32befc0152fbd5cbe00a972eae270054b89534f802a4d3abd3c0152f4d173600a85cc9abf00546af562b802a58aa2a9c0150aa5445600a9114938b00544e24119802a0462985c01526155c6e00a971aa57f005495f574d802a5d3295cc01525714cae00a932aacbb0054b2e5529802a54a2814c01520513ace00a8eb2a67f005499f539f802a4e7a966c01525994da600a9368a32b00548ca52b7802a4ada9a4c015269147d600a91f4a3af00548eb5113802a444a831c01520c506ce00a81b2826b005409a5085802a4212356c0150d59007600a801c8be700542f9586f890a12fcb1f5581917a22e445388af2b0161b638c8565099961ae00a87890d0e173274ec6bb1d39611e4109846ab4718fcad1487381da1c1c43958118ffa1bf20eac1d303a9582e2f3960a9327204c4c9503389ce40caba8c6b7302102363a9808c904b0dec412438b83ee0e2ab4cc0290751592640a9698946f07ac51b4a27944e5922b83c1e72ea10a560938294824302bc0904ea983f23aa2b28c81f2ca14eb638c93acade31804b8356cb90521e829a5c303269547fe0f3967882cb16dc8ff405f82ca017a362c6c52de1502620994089b5b) (ReplayFast.packedGroup 6 0x409c2b753978f5252ca342cf0d322115beac6939707b5145e404856f2e8a145c3425889b11256cacbbc4211eab65ac0a2405980b2097494a44499eaa3e5c7968f9308923e52cbacb1d1632163c5275973839e01f409a4a7386a229cc1a68a7e953f163c54f567f881a39d2aa5c2ab2a9532c664b96711a0d3156b418b108b0f59fc68c8d070b0e2aca5c1cb830a9214f462a82f31961652658899491779608e65e982319895d0eba197410be565c62fd94df074d5fee2d397fb0b45608e29f8cc0b02f3434c118c97155a342cc0b8d06b2df5c6c612406f86ea077a02cc05900de1be2cb6c02d2a7565ae025813307c564f65a191b90a29625603b90a0a88308dca2054f38412081c2f198948e93178c3a4543bb27a4caa241c48322ad01be12e993b00dd19dec5a9226889319dc0348449287653caca4c213186d1a1634287bc84ab1a1c12a54e59822539c5f9510d96122c9c58f910d15b501be070805980de2e7c02c48438c261e5a02cc25d22da0162322cf91080639c202cc06f0ede1254247825d0da203248b2994932d6082410385e30bea184c007801f006608bc1ef91e7264a5eb48cb918f2d0a656432289471086233c02c82371e5e3cc4a728ee6b2d7652412e91652df565a6ab486f6b2bb2c9cb388b08a853178ca1458e18412081c2f2801108816016ad995bbae5a4d5aa58c22b296208a289fccc1198e2a6c2c78cc124ee321a037c25d22da01ba749c4051d0507ee7cf8e71046e3cb2037c06f24f265247f896df16da09748b28495091e1b44064955f232e463c749882918fa07ecc5586bf01be5a0c10380b7003e08b4cac9685227d4776662872d198d44fecad805732ba211411b88d11e5e601479e4e9384ba45948c7995b232e54ac0648e930412081c2f185e7001e004c00f83df045a5a0cb4282e932b20ab4186805732ba20f411b90a51d7a3c9ca3b8f3c9d2754ac12e820706161fde01991dc80df65247f8825d2b7644fc01780dd01b601bc74985e30bca0964052921323ce057c3fb98e0ab77097410485e52b7561b6c368514b2cf18943b65965ae8e0952cb1cdcf1ada10146f659618c2a431254cd54123950d461a2835106a62a62c1cd4e13071657e7ab8ec704c63ecacaed43f00b9656e2fd85f71f65656630b861f0c3a0f7c798595185ca65443f988012101655e65e8cc717f6321c66285b719816556683905b192d654e6439519198165463b482e4b29f07dcaa7594d823a0da2ca5c1d721760a32190c07706415cf612c973d0c525d1aca4c25d217d4d2605e9348b28f004ca985945a2020522ca1c52510111a2e34585f2b2832fb40a2565facbe169ac9fd1d9272d64f60168148b277182489e5939902a1e1a3dcc3350f6a1ee28e4c6052e561d1255fd1c9157d64de0388466b26b5cacba28514b2676434b0ac02d2c2964c6304917ab06360c4404592f90021fd43cd592d8c4e5d02c95c375101263ae85b98eab24f1fecc935929ae361e5ac93c68b0ed1563e3dd958eb24b5f943de5923ae364ff2c90c60b23b61d2ac8fd62d01496476b959168abf31af42e695f8b23706441f15919ae8a46cac8bcc9317e21cb464859158396077406f58118fe26042ae5d5cb23d5644eb959170b22306441f04b3d8036031a59bcb371679643e0248228b21b037406d81deb2171da44045909808a08bac83c0c1320b4da40a25903801e398ac80d34d093d62961c398a4b1ff4a8414658fd9112107ac73c2070412003cc7358fb825e013ac7cc13105060ba2c7bc6c306f22084b8d8808b1eb454c11758f385be2022c78c4f31e2563be78984f7239d63b633d98eb8f6a17ca2ddc5bb0ece17cac74c58f14ed12a62c084a8940b11cc64a485783d24d4c3f0885693fb28f44fe8a3b140a227c5055561883e108c24391ea9e3b075c0e4814a8f731ee42f94f19805e5582788c03302893996ba28d51a37246ca55fcd4b1aa2163c55f4e639e1a0f7a730ce611e3239941f68f1c9cc3398420283eb1cc5398673083f91e215f16307948e8ed31da43b285f2938b27142bc56438d961b1c2e69568a65f1a14404531f8f161e444045009a1fa51b2803c67f0be53a56b2189fc9d275f142f2913c87cf40248038e9507ce3a4a803c3f307fe401a8fbc60f0d55408e025932ea03b072c0ee80e49fe703940ee931e9fdf3fbc7f990230efa40727f9c77b0efe40827f8c7f9100e1bda088d1f702213fbe7f98ff10ef23fbaa84d7e50d55094e037950904a5639e2f1822e8bd318c42f458e5a3360522c71d55f31696386117930b026a077ac4bc19d0326077aaa2c4ed2a8a20d44688009312d637e24194eeaf275e4c85a58c583da4282809d5430ef2631446442a5854a17ca804d0131d2e0fb480440a180620282c6ec01308d9510601f861f288108c68a98230b1b752643ce860b2e35636630586aab1af4c2c0ef58d581ee0072c69c7c70f9a3e8a9edc6110a024f6a42fd08510bd6346b158572b13f1fcc40086faa19f05b40ef4fd39f363b3c7f08fdf219e3f4abbcd7790a95306e489854a8c43188460a4b998b9a627a4ffc7c71fc127ee4fd89fe88db1c5c155446b9732306c236846a98372e6460d847718315b0eb8a98b90cc6189470250978ce2425a61cd6c30709280e50184731871633ec348120b19b0ca413c5831ac5655aa612c3753062)) (q (ReplayFast.packedGroup 6 0x1d84a6587968be34c445bf82a10ec220841bb86eb184a651c91c42a196fe0ddc02c8131224a4c4423484952962351c2f882a10132025cc868271041a05ac309917505d6169ca9b94e71e22538482d8caf190d54de7ce8e993071539eb7d96b6951f645c6468a8f26a2324a788c5a71fc23f6c3e594e115910a865bf8131262201642f882a103ea4ad4788939e8be304c41bb85f1012e539cc865533a9b254162f3820c8be307d409892b5016e02d40a280330be1539e07f9663041952c6988849503ea32d45bf837700b21bac37992fb0c12198c8ec93832d86036c91c8013055a0c7cc66531196fe07d4098931100b140d626e98f1206950c600b822c9c0b0ddc37886e91c0a6432988c7d901ee051265ac05916fe1a840fa813128612fde5fb835515292b265648cb5068e30aa549ccab06aa2a4a6adc80d1ab52bb617d8aeca4535d14298513d84ce58c2657c54919410a961528332976703fc0ef4b7f80b22ecc6578b7f2c254126650872d194540b6a42895121d13ad629f8d069acb538448d4d4b90421e6a657c09116fe0374a1d4c8f8e265c9258ed8dd0419293e5278b1d069e2c1a5ecc01b02ce54125ebc69f31b52ede572834916592ecea958b7f21ed2b1e099930910065d0a562cbfb198a318c663889f186d2a265448e9b19812afe0f18a459026291255ec621157a2afc6578183205a3ad255fcac70a822b1255eccf1154a323c4098182937b2af467189bd157e35946a595bd20912dfe02c81f516fe44f40488097247661e25d7cbd917662f5c5d7889f176d4566406872d0f05358674284031f692dfe6b0922922b21be49888b7ea2b3470c6b0cd612622489c37c8b7f96fe0c2a6b0d5cf03ea4ebc6b0915916da1be4b6f8ff129621fd4a73955f2a564ad4c558145016a02dc8b99309245a4da498789bd1a45539e5bf86f8a96331f437b8821061550a6b15871e854b093c1528330a7c315b42d34be3b05e2f8a630d65718c12a5e9f085492c322a5a9f0caa10a7e2a9a9bec5bf32ad4de62f7868732ce2022356c6ad0a614d0e25a8574a45309c402c468ba3ae1a2a0edc74707ba076c987515984e60162840c5bf29ce58220dac57d29c206d45ba4d619ac248a492881f52102456294fccc718c621a454d520b956e34ac4348c76977f2efc1098c3ea3e301dc12d515983ea4f846b0805923e24a7c04c8091012e42149a19369022e0c2c05b8373105245641ac97192416077c13b816d2dbe2db463e93672df218b4027534380b24a7c0488097210a5a8a94fd1f123c707d495a952b016a02dcc8251cfa39e63bc8f18f12a4fb416c6434b758b7e2dd28f8d1f11a8e24ec0fa805924fa1be47f8929f2663024404b80db2a7661e294fd27d1fe22db48f881f527c2358495a955f2a5602dc0a2929f229648b42f183df261f3a847448fe0a53f076c0199342a4fb358402c922704ee48a6988830aa44f016435081f52a5650c28f8c4952b9e47c48bb51e786e60c2a0edc5bf19c6150c2a481daa2a761b428c4d6180b2358432a913d012e083289ec1f5210354ac91d81449ac349f45bfc82103ea2dfc37b9569245a4f040a2802f2a552dfe41080590d3e1ba435091c316fe64a257dc82515f52dfe0fa9915256a54acb9580b5016e05149b4874a927707d402c8099261e54ac05a80b712752dee2d585650a292ddec148bfe96eb355c2c5858d15712dae421820c96c756ec17345bb8b76202233bc7f70ced29a6410971294c308446dc93310091297e1088db9244e4a74c089152814b2d9452f8b5a80b3029402c8ad48fef29a45308b768cef55bc5b14497a43607d402498b50459082e1088db903ea4cc433b40a5814a07d4c9d81efa4664a7a052c1ef042236e4052813129e645b4c7140a583ea082c93c86c301724ad489e9537005e0292105c22b285208a2052d379014907be0f781f500b249f424a84970fee54cc5bf820b16da449c5b58f888fef49f43fb8059100e1ff43fa849503ea4f849148b788fef1fdc9198b6f83ea04c40a247f783de1fdc63e830a8fef48cc0fa91c3253d07be3fb81ef0c9e486c87b87f703de193c90d82111b7207d418381452e7202dc0249615256907be3fb882103de082c90994f28417470c10541ef8fee0c1c0f78b538d8618b20f7c30710421bdc5a987f701724ad4a15822f03de4df25a9c7f7060e420424a888905d652749d781f527c20164a58968316dd1fde41087f7100e6454c9d94ec8fef42fcb8a91e7293a4ebc41081f527c2016493e849516ea2d4c3fb87fd24511fdea7686f7041754ac3fb820a96eb527441082eb0412183cb6f922916df2dec5b74b6985fa2e045ba4b5396d22d4c6b08b6eae7b01e421f56cd809208b2a76d1c30ded4f8e32b85f2a4fb1be48e180e0863f0c7ca985229a2ca081cc819682a3530584b6640b38ea6203405982130f564f8a840c821235249e4361972124fa48a4840996f2e794de62f185e52e8e1a749bc825883df07bc93c80b923ce5d1c34e937929d94f760f18384a4af5cac9ee4b8185f20bfc60a4b7b97022d4c5b48b7b246a084c92b4a5f869e297ab66c1d303aa057cc924a6986920d1c53456a590320dfa92bd13524ad55be5ad8b652ade297a5bfd12f16fd2daeb528b7505e62daa0a1c5ff2d9a1a5a071c14330e2038acbdc211045665e66dc91528adf) (q (ReplayFast.packedGroup 6 0x1ef498f455d922e157253ccbf517d6308c6108a79104a1eac2c78abeac6313ac26a900aac3358646518355152158661a39832ac2b41fc7865613a91242c22aec1550ab9490e0e79242833f067c0ca81deac233e5c7e88f731eb647447e756039002649a90bc5e3242d5696c1f9602a39f3bd47d182bb1ed92ece77e82c31fa103ee07d8bb2a06b2bbcad28b1a9e27473c78984f52069582e3b08796ac07482c6915583afca44b2aa0c5ef0879533eaa085ef2f1530167828feb05763de2193d583055a0c9c13c44bd8a2a146425e8563299d01be07f80fb00de0aa2574cc1515d22b8c31f8c0495d3190c574536ba6d65a2c594863d165557f63408442abf33bcc7c782bb1ed557be9f68efaa19f0dcc1c38359219d579697c92d6abbb43dc7a955cf99ea2074c2855bb89da134c77f557d8e8e3f82311d92f0c45537e389874a888b5e3c2b184fd003620e4222532fabba1462340c681265d44de89b94deaadf2c445948477164d24ce82b89329f7f3be47df82c31f25131e2b184c6a75f4ebc01580291d7544de89b8a3108e633f2a63cb1f165211d44ee5067a0ce531a5fcc83922590d5ea9e98f486970d5c1a58bf8aa8b03dcb344b97acbe14524f6cb9713d954de1bb87612fc954ce60989f908fa3042939c79124e51b963729742aa571f8c96a55078392119a836cd4120da169a499c9331011540e82b8441087e1edc98f49f589ee27d2a73c5eb0bca1982a70c58d0b162aa2a6fca2f19f611d46904b8b971a60d45c54b97972a11f45cb494192823db2a6bcf9b04ca3b3aa63d6771981413e2f6989a89b3136482754b1a2a64412a52cf8f1de613dc7c0548d9a0e28a423e8d08a8b35b94a2c8fad09e23f6aa2cc4eb09ce3eba9dbd3b7306e13bc7f35439ac7a59cc7c587791f1d4ebe76380271ded4df659489dd08fa2c9a9b5cb11198a18fc661535da6d64cfa996cab50c7e2ada98ecd0b164218fc68453119a5632841a78ab6a61f25047d152f98bde579296bc5190a2a166c26652b790020ba293ed58d0c66567a93cc5fb29be0eb2939c78b2fca1732937d2b916d949869ef808b00ce3d62921c1c7035148762019544a02710048094c2590423092904c3ff2439439e2fb90e693eb0aec4fa45618b0615828e9c1312c21474615c9458a2fb0d04c2b485b8a76490a399c3550e6511c6238885aa2ef1384c1647f7abfa2d7a1a8c3510fed444635f95f8886700ac21950f78052535a840c5ef2c15411e01995329e3309a478c4e9b902e474a3d9c47524dd017e3d9805e8997158c27d85e50886006c2f384ca9c0b0c6c2f382670bca57bc12c4d65842265e26aac5f72a0533a60f0980c996f16249964caf901e5ed25fbc6011aa92e0e0128ce896ff0d54b3d438986e60e225b5c67130012b261bc957c957b2054930441188ee104254bc1e529492a3e0f494c69513098ca1c4729902a1ca253dc80d22f9298611c976094bf0404baf49bd86864b5a4dbc1ed2ded19e633c90468c6b1a8495c91d70c6915be5dd9111161112566508ca30e56325a247d0db04462e92152c4730111058e0b182a4828719c40a143f19a0e33d42398a28864b00ac97c42a19f363f7c7bb8fe128b23d7a137d7cd194109b641289b71505089e28a85190b3e13320edcfdf1f5a3d7c4438ece83ab11e49ae41b597065a3209cd5c51f1d01669d7805881732b245fb8349069e29ea02ccb7f05423d2402c91c303b5016609c8b7f224a07d4098805903b6026403f82a106ee02e437c97e722ee2db40a290f708d26434c0282e9020a0bac0a786212e5a2af40da81d51a8e3a6c9be41d5952e0d1c1aa9633196d06d619b836502d63594b19931d151d02e60fa8b7f026206d424a92090ca202e493941b596fe04c41508b6a8273076c5bf8377026206d4c8680db092a123c0fa8059012e02641508145300a03d495b8f1b02721a7c35086f10dd2541c3b4991d03aa38149f082273062143a09cc0590272076c5bf8131036a12542478469224a0264150826f16da5b7c174972d04d2351c1978ea104da09de41289bc84df2dfc09881b5054232ba136ce9b1e2104e602c81db04ee2dfc09881b5092a123c2349125054204e45b692b105d20bacb96969332a504e602c81db04da49e45bf8377026206d4c868495091e44940fa8099054205148ba988901ea15bc1b292b7064a04e416f930e836b2dfc89281f5026201640ed82a114c21f6400c927d0d3e1a84137876932a249e4174958d14be4a748e887f1065e1084048948d05d61f6404c98bf15120fc40da9080a4fb2dfc09882a10df2627c1748629041529860fa8b7f0262076c150805904ee09b437c989f24f20ba4530929ca103420493e530f8dd61bcc0ea529f9946163c548527385422dfcc4f9602a44f04d41725115ab1e0d9265ad2cd262d076e91381da937b2f94649493b86ee642a0edd2b5016a02dcaaf8b7f06ee54ac0fa80e1092a123c65a82a116da5b7c17484972e5a178c2f585ed2f8e1d1488a8145261224ec880936903b616ac93989bca22b4ad405a80b703ea54ac0a2910126d24c3a788cbfb253e330265ac2a116fe0384a958caf892a2dae304993f0cc517c62f8884390860bec5c08b2a90872c2417e8ca08be32b945c08bf285432dfc1508cb50be220843b08b6b0546210c88a4b6b8ec232bc0098b6a995f) (ReplayFast.packedGroup 6 0x1c66bcb856532861c6281ed3590e9a1c6c9bb432b83be0cacb0a503b826a0ba278ac01928e91c66ba291b489b729442c88b2c89b31c6478a84d909e2136a26ccf1509b240ea4b0c9612cf140de6868c97067a31b2819d765219a0c2a2ddc7f30b751b9610888891b7214cc3f986e4865f528cb25832e8e3340dc819903d09a64142197c32f065a1c64ad356a78c7e1b7a88ec63f2239560e0b085748b771fec40085baa89b06bc0ae92cca82b1d34155812d02894f26b2594a322a14c3608096baa38327e460b8ae518262eb45ee880f015a4c324b0c9610dbd19e633c9820a27f1e2cac150318ff6200440185ba91ef19f447b406f80de0aaa74ed6c3111242b226dc4db2061313e5e18a291882342c684888f16412da698f913e95af2da456b4bd7993a2f245178e9d19f50056098801494af295c34b485f955a302c6868d0526a2341a3b2c85f2381050e62793c90eca2f5c0a1503f80b240aea2686f89d4f3a9cb53902b07f240fa9e4c7652ec2313e3b288210c9e5c4c0a186e70d3e4ae4bd3879b27925caa5efd62b0af52b9e5a88ae718290bc61788bdf05f60bb46274ca9804a00fca0a42f197be30cc1788ca883bb07440ee8684a89b606c24d47658eca050cca7944d2e251d96bf787650da205247c48f8b1cde3e04809922d1f1d5fbeb898765329e5ad4bf7944d8d3e1a84a2657efb29e2db489396b0afdb277423c8b26acef301c00b80192ced5dd6517808515654dbe0f4936eadc32dd4bf68d24a89b5134b5856b783f2209c2e84ff99a4615046884bdf982a2fd417a8bde8ecb3fe43b256219ce23e441f68f92a8d306440ef94d1017e0072039c19103be01cc00e518d9d8a3e5c0688e708ecb653c8c697130eca5ac28c6d469329e01648c690bf028609cc91d91c1043a3dfa027d085009d51a68e181428ecb449c3b286252572627aa26c769224d372eb588dca90b7321c65d8a19198a32f442d8bfaa4f3004c1564b17817211e410e485f8136024c42f4aed99422bb45f94b1580e6628a57ec3db07ba17aca344aef87420f8400b80c3268e21ea484cafd15de2c544848b16a35f11540ef510d86525fba802ca51010a27727fcc6ef02853cae7d18fa10f8e3e72747c06b326d359675d80d11df9275e7838eef04c63aea4e5c1a3255508764eb821d1395338e3fd92be976f00a4a264ad98ce2513252bd0df0755191e5db8b088c43075ccb9421b80ea077a0dad37729465b820b2c58f14ad050ec098143042236e45b696df22ea0594ca78f1d029245d40da981316da526437c96df0436050cb89862124b609247c48f2b251a3a8458d4621ab1a3a8458d8f88836b604cb6f8b6d028608446dc917502ca653c78e814922ea191cc098b6d29325b7c37c821b02865c4c31086c324b64a941248f2b2c42411c95881b48c8f604cb6f8b6d028608446dc91750c8e059641381f902ca3592323d94f1e3a05248ba98131d1e2db4a4c96df0df2086c0a1971315b21b0c92d92a504923cac671811d06ca191a795c2111b7258f498498c5009a2224bd4936925624534b254ad99d1e1b4409d958d19c63e047378f8b1f06133c012861d245a50e493c464797ca3dfa10dc14330265c4c211841f090e563444486c31e3a4a94ae54143b0262db4a4c994f224e5ac40a18f1d2182604c5b691272d525ad43688ad915de3e047378f2b1f16086c8028025007e46bc3234143b0262db4893994f29325ac47c498132d6a1be4243849107ca3c74860994f16da5264b89825d1ff22cdc26786d1221a08fc0a14ff9b0265ad478e8b6d224e45d47f89713230a631487e86f90922653c23496df227a0cc4c0845278a2a149cb5b4e9196422c9c584977514a13a3e7488ff9081a3a3a748c40108063a427fbd62d013d031e03a80c69feb3fd47fb5229b25a17cc2a9922882873e347c081431ea54086361935ca02f408480684df202d604e91d8148b0232b9457f8a51165a21a459355f5805e48e25f8d58f0b4d2c6e5f88b0715c60bec58d52379436335c2398cc88c435ac491b86212c420bf417c95f517e118363069100b01b1e74c00c8e9029105b600c816cafdf1a1c3de4d659aca5b32294c5291aa15f9e377985eaf9b068c05157b589221aa2bc5d87125695d86be98148aebf65ac20f5023a046119aba3c1f726555d0609993572e8208baa2cd45916415d0e02c849aae332cdcb588f88ae2f189cc884bf19702324417e8bf0ae2748cc0a44b6997022da45ad478fafde1e3ab72c4652dab030c94e518da31a3e1ab61c6cd018a0a3ab5bc5150a321494b30416d802e05b402456a3b0261542b45cfb31f220994763567b804a015a802c5fb0bfe4012acad595193d59de0b681909837563420e473d919a1de460d47378e7a176439b5673ae2e029ca9053418d26203c9a05633917e256cb1955018c3e5402b34c8890d3a130a3c7c78f2e5661dab31c6110a0e0ecab2bc05913ed29163f18a44ac7b4334444852d0a5e18c434e56338d261b7a09dd23704525634115813b2e8158663138660ac2b03ec156558bab162ca2642c33f06aa321250bca1719450ce619c834918f12a4ec128a9317e92afe3c8972b157d4c7e6638c87069e2a6a603d61507c12f965f296d5180d2e56509847519292dce5b9905b1729308664b8d0d0692302a5f5d61917e629dc1a78c16957f)))) (q (q (ReplayFast.packedGroup 6 0x42c4a578149061604c49a395d920c60cbc34f86a1041a45cc007841f0846149c8c893030de224ea981d2a1278a05249f0960ea0c74c0c049809b20c60cba981d303065d50a65f9891b182132d6950956a94a7169cb2f9428865f46f49a392e52bb21a8413591c3041a452c007801122fe32d4975832f1e16294a818c115206142c6c109825247642c40a45825a1621e72c10c6a10d3e648ac0dcc111816162c60b57efb1261072b23c34318dd3a8e32a8ea2895f135c2575565949655920dad0b503694f261339324863f1fc418f51d184c247421e0c39b07811d5640d8754a6f32034b23524b83c2492a105d21b04152c769e88b1c9e371a0c9bc4ea3904265ba1ffc3ff31bd32de0168f1a974f18147514873857621ca247c1e3196d0b9e24782e6863f1ff418f4ba18d621acc43a4a67974e2e842c48a66a6170f4c9e441afa61606ba33bc67714e60d2c33b575fa78a23da310c62105c9427e2fc84eb213d14ae29581deac27584cb615645ac8a284a9a3d75f0d5123de8bf841f242a646a10dc8f704364d1ababd4d90e9a04c4bab57dda48648328cad195215d418e842902ea06308446dc9062960b305c5f9833d17cd292e3f99030867f292c582833f14b9136e26d8d56aec3105c233575fa1625cb6a578148ad2b627421155d183d25742779d6951de559663f99658ae3b107c211848507c51c6627f8718ade75d7c0a556e9a2960522b6bc0332a753dae7bf8f8f05723daab4ad6951e120af47d15695857e0b0477a4ef39efe3e3c1618ef2854f03ec153537da6fa6042b1dc09f00da01ac8594b95972a327aaffd5ff152158c6a8097e4ac33151429d8d108d93304429f8c0c88c321ec23086c907c1406e80d8364a76f08dc773513fa76e60dc7f084f51fb542c68b98162808b22248568044962f2c5c98f4ef9a162563489f43f99cbe3c141fc8ef8a13b07e490a4f45a54242ba75bd09d1da5317e62f8eb69e833d0428e8f44ac2b3e7c3bc8fa2a5474a8c18555e5802651d6a3785ed28e9571e5968b2516462bc457f88b115c946662fd9198a793547c232514386ea0a9a545c2491515444e9a797dd22853e967d88f051fd63bb47bc4cd999b218fc66d416382c6276c7d296fb02c53e960b183e527912f8688993fe93b75a544ed84032b8d27963a98be093b739cc1fb8fa493b327644ed889f13c956462878c850999444e92c9112a6675bcc06080c507b9444e889972d0bc64cca9f4c4fd27d154060e585d08aa7154c984544d978211d45e551c1b25a130cb8e4679b1060aa20b1c16324764f1433c50fb8322624a642d63b0a312cfe94e800f2471296eac88d20809f013c00e45878b0e3f2a145c8c323fd058e145816304e6458a524ca4914b5058e1398162959763f4b484a8ba3d20a1a1a0cc8515960d04545416384ea0a2c0b190fb295e4a820b1c28b167e34dc181942725f2058c5624c4fa226563259fc28b0606509c97c816305160c0c97c91f90fe21fcc1b98aa903ee107c211888908d2127c9a6845108b20f4c99e8b3f189e0474a804c4fa5f23544a3f85a304ea51344db4b3f84ea0a2c1b98d37060607dc62784cf25f20aa4554868d295e4704af28b3e989f4be45548d510b56136462755e5ac2a58620b1c26b0c1e63b4c21816305555406c9e8226a9d30044106428b851653a4a80559f813661e2a74caa925f21fe49e294e9237d4046b189010aab707e4c8255018516556ca579500aab70a2c0fc8423083e1214a578145284e65aa59ed14f2a762cf4091550183f2051490a9697025a579465d4719ae8a1c628a1d14305192f8e7388f9f1e5a08dc5f15337a66e53baa7dc82332514c3e92c948921590a2e135828aa5d7520c65a85aa9d6b342c75a8d02a56b024c04d81ed259a61e2145c27505152aa697c942715522fe2951c769235d44fe230845f01865a7a789d27d1e25444e92c972d22265ba41434f13a22617b4acf432f952618b41978f12a077519c81d4be39f3e39c47c895011e592ece5d98f96907720ec9b24b3fa75e3e8c8e78f9f1f363e44aad8f6c9673397c7398e6d08663a12585cbe31b9929e67cf8f9b1ce23e44796823729f506a60e881c90351277e2118459083d0a2ea57917f25424ad413993171616183c950917f278a1a34106800f0516277c5fc969693bf2a4c0fd89de85170bac145830705b21d1c196862d1e16473c53c4b0ba95e09cc8bf93170c1e4f14106801316720c2c5858791227d2c2e28a8b0b21fa18b47b68ef51f222cee7768fa2967345fc98b82cb060e1a8c97c942525d60ab43168f6d1dea3e7c9878f9a96171454b6e92a294a7355c7ce49df967e2ce459d89df16165d745295643ac864ed68f490ae98d34e7c95a4c61850e07240eb80bd320d2aa69399168950b4ed46308a85155131861aa833f18d12f8e1b983750c59292e1aa8a4a950758f4c3a462d97c62a0c4128c60808b5634114862d008a119a5f1c82517c62a0ab5dd07921fa1442525c3411495586655c8341150d0e7e444839f23d527c610989f092731adc49c561586aa0cfc63c551f817e61ca9f0d02f0b4e4f845bd814103bd41a674f9069198546beb6b830a8d0b547c8d741dda75a077434285672cf956ce0cd814480bf017c1535373b03e18049b953c98c0658620cdc19b031e077a9acd5b327924332828c3492965) (ReplayFast.packedGroup 6 0x49b20f8c6d32081059e7d98fed1ef610cc78340c79f6a3d5c7b791d11f6502762c4858f168d01de0f8811f00ee0474a248167013a0d9418e90b3310e0c6c0a0813f2bb21b4463783e51fee48ec20f8b6d032204748a585e307c6461425a9661071502760f88077289255140b38c6f10520e1c09f83030556589c23695ed0d82031c37c90fb083901de0f88c6f16f6027417486f90ca2195c03b82db08390ba624881f102ce027424384b7190a31bc5bd850f023e050409f830b24760ba225bc4ff034a24ec85a901a813b31bc0b381f10da20f941b98829070e174c06386f92d961bec86186510cae40a48eb80f909fe12dc25d811d027e047c20e83e3002e064402390cf2c4602741c5d88b044d031e0f8923b03e204fc0b3838706e6047c08e8ff70606045c24384690ba620a46378b7b0da20f9420f96df24263c34063850f071612d4c45923304ce089a1c5c41f070e0dcc1f180170322011c1c590cf24650e2e20f83bd02d60e2a063c37303e2107c4148c6f2dbe3c341de921316da059c1c3811d0606121c23485d316f613fc2d38cad018e4aec1c5d81115961b241978baf188a3444a938cfa82cf07c40b3923b084501de20e8117023e05041858651313e0e2c8d787f52b1a08848fa93b526d201dc56442db8616627cb6c91af0e3e563496882210be61b149b440c78ad642cc0c89887018d059e0f88c6f023a04fc0a0811f022e1334972944909222dec18582db0cee169c287915122924d5c1eb8417003a5b7c0b38073066519de86896c7083e411c0b580732945133697286f50a1e07c408b811f028204fc6378b7b06160ba420b93570ced0ba61bb841f05d21334c4483d70fea4d849da989500391bd60f884ff027e4b94819867798de2dec185923b05d1133617492133111089e73f8fe51f5e3b445b58f6083e331bc0f882270cb61bd2113c4cd044e0c2c9ab876b2c9e3d2caec8cad0a31149e36494e4899b07c463786f924725ddc4f8841c87171be432b8651313e1bec3d086bd174a306c8d7422798de20a40f886f9218619440fb8f55083907c628c849103e2169c2d682270d86149cca5902e844f07b428a8487044e1bac37993c5326a0e2a113cc6f090e3fc411341f198de2dec28c857d0a2a07c450b8487092211a425a859f0aca13341bc86c32542149c86086f331e6294a293c6c32ac263fa266cc6f16f60bac85f836917a219dc7cd438baad656dc26641f1942e31bc28c84910716169c0f885ad0a2a20a41b98bf10dd632d21c5c5150a32167c25a932f16f620a41b98491176e2fc4293838b14a52fc663e820717af003c8c84bb786ce4b92174cb6d2ac20ba250bca170a32097424886d1099e31bc5bd8bd70ca2195c37586f3082e0c2c9e2993526ae4a8409885f327c240bc40497d10a4e0b6c12783650c5a57d45db91cf0d912f5e63784871fe2089c5eb85150a3212442d384b527f2121c20f83e30bc654425ebcc6f1fe2121c5eb822783da16b4950975f327a17b41134bd798de2dec50b85150a3215f4243849108d2133c17585a72fa24e0425a8bf106162f4481097772ac243025e8cbeb04de1b2482d96af145e348c6928bd717a24e4c3968f1b846e3faa5f8cc6f04ba1b445dbd3af1f823f7ca4f8fac942f31bc50b8b7b8cb62dea50bc5190a2a23ec24885a70aca20a41b98c6f03ee0c0c5298bf118f90ce619c8a16940f19c45db49f1801e00440099893097a500a4f0ca0713e22782408c8110b8d2dee5b693fc94a71bac32b86510922146428a99352fa2169c2f98527096a3c6a293c6510cae149a345ce691ce23a148e88e6c8a4f149c2d38b7b0d151ab67d48a531f9112e600d84b90d5940269ab900894e717ec1d3434b869629ca758cebb1dae0aec7604e0f8e564e1a33bc3510ced11b68a1846c9a6b3cfc77382bb1e5132b6cb5902f2cc115667e28fe70ab23f62638d25b32120a22637c1b325292fc620f81451e1a115ccb54b9783661aa2554c2371e6929e672b82371d7906ce13981b294a713b477e493b97e20d923b4c5af0b6616d469a473fa8722caa364c6c918290cbe905853f18de2abc4348d1684db163c51a41d38f2648620e5c6c32d3d06ce19781b30c165ba20d9c1b3065e058c5fc93db195a182c283850d284e1a8ca128aa931a21e2c3c8837303a6072c1ba963127b209b2386c7ab0f5231c20d9c70d065e06ccc00470d83660cbc0a182111b720f5495c870d0e1e476c869842287ab19441cfc633083d09b6316988b1c1d06cea57869f065e09b40d9839f0e8e54b441083d50dfa1b040f69976873f0cbc34f826d03664bdc1cf878b10421cfc88891a903da4c5c7a7959e873f182c90b9515254642e4817426d8c161e4c91586ed0dce1c3c1cf91c8836709b4197874710421a7c30581b328ae0f5437e8421084648bc00791851d610f569e2992084db5764136439f9276479a136d173084609b419793c1003e004c8b9826b16161a7c30586f10dd2121c8ed991d25721dbc30b841f0a220e7c1ea84cd29460c243168a7884db0cbc9e0801f22e609ac585869f0c16169ca518423083e1bc4374848723b60e7cc8e92b90ede185c184826d14f1149e5cb85aa8a270cb4a3398c6865f4d1c97293472bb2418c197869f0d4242c4a578149278a0c2c3b485270ca21bb437392b90e2e5d1452985128a4f)) (q (ReplayFast.packedGroup 6 0x3c563f98829235d3b860249738970b5d245c24eb98f560d0c82a4eaf883e11442114e978e265d5a749c08f093d396ebb0887a9a9f17fc52c4cd9ac8a327265ac8190f0532b6b5e83ae92a33e3476195dd1f0103ce079990c83134f7c4a88d5c819b06ec0668188990b075c8114c698a6614bc3f987fb0af25faa630c4cf2366136260fc5cb0a31306e2f385e31e2a51ba1fec6d907fa295a5a5d0fd27464d6a1cdc39b16952fc602c807697db1bbcb6245cf8b9e1744413849c97a31264c2e849c976f48541d04bafa18a26da24cd74309312ea616b8ba584224d32088c70701da04425cfd2530479148e05791ab0a4621425a6d7ef08452d1677084031cb52d06338824294b300a4a7192ec94ab59b4ba8409d94aa29645a68b41096a027252aca550b1e160c5a284b51691295652a8a5d096a05925bdc78924ad2dbe84480d29593189c20b979e950b023c04f4a67a3725e3a0a3c59b096a4f3c2e887fb2b6103f68d991b501fa051a52fc541183d250615d9558927709acbe248798b3e41fa2d2c5a507ea103475747e1ab162b523b6ca671f3d1c5eb4e8fb28dff25047d145a5a0960fdc75c45879f6a3a142028fea8af73a4c7d94449806a1122289cd410b4d130626085a8899b1f9cacb44498c0e0eda1c5cab508ee2aca105c6d9288107f669586931a4d07d61c583f52cfd06363e598d31fd903967f287c91fcd038e38b910d1011036ea66832c817700840138e5e813317f42fb8fea812f44f41b440918a4a18bc38a876c811f02640488097023648e4047837706e64f349e18dca816f063437f40b5a4ee2fca04cc09101760264a62408f8122023c0fa80db016a046c08a80e130e2039205ac0db016a02da06dc091011e07d404b80e330e2036a071d6ad016b024404781f5016a038c09f811b022a0384072d39f196d038e05a84cc81b7036c65b40bb812e024408a811b18d102de04881f501c502d604b813f0122045408d80b5326631a205ac091013231a204bc09103ea0514950978a812302d480e8513016e024430380b5011e07d407295df2541024605a81f5041602dc05a808f03ea01642bd94e70cca07f42248091012e61e4091953b01f203d405d97c7304e419c2d285868af702dc05a857b2bea447a2bdc0b5083a15ec05b47d98fc21e0a2bdc0b503ea0394ad592a70fb24a84c4980f9206502de05b85138892023ca3280b5099b07d4ca04449816a0382105cbed029502de26680b501c2025c04783b52a5e02440fa80e5254202dcc6a80bb04e209a48a585130bc617947f9820b2f8e15ec98f84488af754bc02c814d150a2c448338b6e899b02d45bd8422892f48ec9e240b583ea02d40ec814b2a6a4f1205ac0b503ea3c740a4808f32da5ab205ad1730169124e9d98a5f28d90b6e78683e081bf322482d8cd6816b037c05a916c83df178c2f6874b0f2d037e05a81f503dd02d604781f5266207d493280df00b2058c175808f2d56452c916923b00665b5ca8685e30bea179409181d1016a02ec24b962501f20b6cbe3849306060c241ac84cc8927023c02c80c913b624ec5fd8c87153632ec9b588792dba15ec65f42db84f258d412d87fb0fe25b7481d91fa81bf023c0fa93310912124c234808f03ea557c06f80b72542452c916923b0066178c2f2841f273e5f1c1f180f915925d942d284d905b52dee04791bc8ba700fc2e94b6fa02a3d0c11b8e9696cf4754c9c4b13a9120112565cf05276e397a564c4c1304d299e7b18feb1ef23ec47f48f0509ee4742532c67106a1294e77a8f9909c23e4250bcb131a9e336249dcfb11d023eecb4190f890bf56f45d48b648deb013400e468b8c220ee2293c2f905de2d9a16dd5c510bd0256999930e811f0b6c08e81f523c60254047987885b7478cafa91e312761bd48b984230912149c09881f506ee58b40a2814b2296025c20f936923da09a463080590bce17d49e0827107ae00e4c86849308d2058c175910907ca2e7c26780c9142e1a2c823816b05b6564237ac52722121bd48f1893b0a4e04c40fa83772c5a45cc26780c90b324c7c138914b26d217d401c8a179f22174c738493b8a4e04c41bb91e303ea1bd408f991e8deb2dbc293d1e303ea1bd4048809730f248ec37a91e304d2478c37a80910a4e07d404b8a1730f24da48b9803900b250ec0b183e5099e03248a593c10bea179c3a6893b0d17031c2e9868b1d0524ee8b9852723c61bd450b81f5012e0244c3c936923da00e426780c91275285e8f186f5012e48e437a91e304d2478c37a80910a4e07d404b9879022e4e7c8b9943b2296179c3a696fb14a6481450b931f30862a12529d0af2c861fd48fd4a178192133c8b9852723c61bd40fa8091012e61e49b48039127707ec49d49f1b2b641647d8493b9f2239c4a198f9e86a317f434d90df21a902961a880a48e3f54bc44d8eaa8deb45b48f146c993b6226cb7d46458c8a3e6a362cc1731d2304233bc1630d51174eb3d8025286916668b996fa8a4f49448f1434b829248ec8a585e32de502961a580a4899b5a0c562432f8ad65cf216dc57d2d5e149c2d38beb29463e6cad28a5b065e18fc5598d21193a0b6c5e444bb8c02437225bc793296111b63bf910e863b17e418e438b9d020fdc7dd438782fa166218ec7790e690c6e0e7836906ca0cd4126908485d3299453342db8d6e) (q (ReplayFast.packedGroup 6 0x1d063a086590f392bde2058e7c95bb2b7440e88131a512b7664f880f1945285e4fb808514e9002e01383ab11a2218c0058a58941f009c807817b0017002c08549fb846e3c7a402c4050bf620124f1c0072acd272e88b8d5e846b103411a91ad292911b611c846c900b559c0038b828d934414b8946798a3a334a02fd0fd0cf24aec02f4535ab8251fc23387fb0a691916ab48112893727ec2378479183106360eb82e532110396795818d01c90b8e060916c83433cb4738803f034108c61f286c8834339c47d08f910c8a17fc78f40c1834200b4171914b027e05042f1849b196e0304818944f23e9030617180c1060e06840a0813f093632dc8a585e70bc645cc91d922d046209a41389359236a5bec402841f13be4fea402ce891fc23fac7da8fd909a6285a060c27105c604fc01681a1028258b413a8269046248b491d91732296178c2f285e709361d3406098b08d9f14c481987f323f103060d08cb703a258b412e80190186011c060905f0d9e107c2e78441094241a46348c612c21126e0d082e3028200b409f811d1fed0b8e916823104d209d4138802d00fe4ea417180f7208e48ec8b995110bce0aac40289cb13c60ccc3fe97ff26ba4884b7d849a93c70b8c01680f704e209a482395110bce0aac4028131034207147fb449ba63e126a4e5c2e301ee09c413490472a22179c15591270ff645d41994805805a024c9bb903119c50b8e0169239245a1e74171449b9ce23dfc7cf8fa304721dec5a78b0d13c641ac40e92ad26462b7492c8b3285c709a4138922d22e65beca1c93a9182a3dac57b8b1b21b60b8c93e841e8463126c507827513962db495896df0df209a48b9814320624fe49128be1034260ec9fc8f1d24b608c4402882708ce12624e5c02d2471126e13a923b0df20684016813f028258b44e592ab03160474966811503be06448de951f083e173c24d4a0f84d209d413881a1005a03dc507923b2dbe04fc0a0962d208e00749bb93f8961745cc0a14a0fa2ea09c4134827524765b7c199904686f30684016963a834348b48b98dcf27a206841bc808f307a283c04797cd06f1283e9eb82751b9a37e46e48dbf1be63754300830f0f92425a1bccdcb06f121de04780a286f306841bc47cb81f256821bcc37903462c2a1bcc07f22e64f446e78877245a4f5c0d0808f06ea0de46fc8dc91bca36fc6e684f10f960c3c8e88c81141e320c9738bb8834309c40d04dcb8ff254020ecc1d9205d21de40387f9247653b20d0c37303411a2e286868a8633056418c47ad881a17742ec823928790a6e11b887726c9055e3d6829b02ad2ce601494f08993402426449e183da023c9ca470d93c24c9c59c85ad12361c325ebcd0d1a0a31b462088b11a05246e8b9861304ce3c4c20f470d9bc226dc2be86ed03da2e744f081490f222ce49938dcb1d460cdc0d9872106120bac0b7917304ce2f5c211939d0b3e11a47aa856f12361c346924f559e7a3c9c75e90f71e5d372e1088db9111207b48bf89b7083e41943878dca9d4727840a48791099e2f5e8b9972527824f142d68bd72e55378699381ed0126567a6edcddb09e613b47ed4ddb9e0213947814b39a64e28ae0f68f4f2b3e5f72386c70d29650d8e3768362835b07b48bf81ac816b02d460849e19bc207b49508b9d0dda4f14153920d025a052485d879506120bac2d6917f07ca05bc0478ddb2c7e4d348b99697167248e485f95f5003e097498b9025066e15f45158f55285234d475889e1019e3a8a7aac57d05d66552751c2eb0c6e12dc357856f20b652e469049e19a6a278482d8a12945705bc73a8d351d6200fc0688a2b290d39d604795329bb745cc906865332d607b495093c502921e5418482eb0b5a18dc047841d1d264e74933859d2cfa472c64b8a291a1252ec67a49859ede3bdc15d8fb48ddb07b437681451bb61bb44c290be9bc31e4c0a44ddb8dda336c0a44dcb8a0e5e6a66dc6ed158e483409692a1061207b45ce815f31ce08248b693270bce4c5cb6e95692a960a349924ac7a41a261609781ed256a481a376d233130a1bb40af811d06ba2b1c19887b52e4a5b72577ccc7190e0d245fd4ac7860e07b4a0a85e72295261608d92388ddb26140f6815f02364cac83a86ed06ba42fc3ce918b23062f624c2c1ed02364cac12690bf2fa51bb60af903d06591b9ea9691f28a5714ac40446aba396145466d4039800e00e4120827b0459131626291bb2429029e0538abc8b774c544c2437788f20dda22fc81905fe56121bbc8170a92015491f938e867b16ec296421b98de0ddc37786ed0dce180c355869f1b961fec10d8627257258acba2918515dd086e355821b04e61bb48fc421b8d5609d435583770d3e372c6ed97e704e61bbc37686e70c06016410d8a271f923e5c6638c87067a318c7518ac73045086e1bb86ef0dda1b9c301846508be07240eb8075043648a4bd587bb2c5641c413b864f30463e6a6edc6ef1a8e5a22355c6030d560ddc37697e52e6e1e34b894dcb8dda180c86993832f4e198a1f7c3ef081239d21bbcddb0cb60ddc1b9830b06e60ddc6e54ddb8dde37846ed8db906ee0de4ca44ddb9ada10246ed4f2389ee3c8a7a1c79d283d082e068820a95c310646a3484b89da100c086408b80ca4234425894b28ee022c1a18d5c949b29341aa834f15c1293652383491499) (ReplayFast.packedGroup 6 0x4a8a5fed63d24f92fbe37986eb239103ae0758f7b02e362147f640ebabea03ac083c17b1da903ae7d08f7b1fbe3a0c91c800f002651d4b9d90bf003e57d48b9909317de05c417581e1019637d47d98df11eca3cf486a8395007e231c69f80eb020e03bc0e18fd7118245441be835917e52fbe2778fb31e7a100c30085d297d313dc300946097c308dc8454bdb88a244a225dc02b09ee12ea5dfc49917e2127a5dcc7c921e12eae36c80d120592d76132873a958306c40c080e5227e2b0254cc1e328a91cee3e485fd0e75295e3bc8f3a82b7056c2b8960d20e5031e0638f9093af086c08944bb8976607a467cfeb0e0e3de2352c21b0cbe058c3524397953232ca0e6c39703991f66b4a860908450b7616e990e84af40e4448425584ae511412a960114ae2022140c6b705010f2e40a985487131f6c3ec429bad0639bc7c08f831f1653bc020861d07950a5e0d9916480733c0430a8ef7007225a446795431cbd00e614b92510072185477b8f0109d617d43078f070ef21c842008ef50f921cdc39a8ef30bba1c1414d42978c1e3c1c78087790c2a3bdc27584010bea3aec9d782971dea1f2413298910e690a5e30a8ef70c1e3c1c78084eb1d764604468884f275e00e41488e0516ba3bbc4eb87c7110e43dc5f794168073185477b8f0109d617d43078f070ef21c8420083950bca178c778870727960c74a7f82b9056a57e47818ef524a23aec9d79181118e232485288331aaa3b9c85c838904ba099c7778671110e00e414b8d3e87133684c73820729e60b7c008827b2a8e3bbc141828506420c8c0cf8389012d2d767028eef0c2a3bdc78084eb0bea183c78387790e6a1c1477f9151061a221c9288eba85373bfc87e810305963b9c14d8e5e8aa3146c2a84b538c3a0fd4324497b811e12820bbc0650bfe48241ca867102ee05c401090e3064e25ec5c1880f118e032c85295470d6e1b8c4af81c301d600f469f4b4f899613ec91780110026533a58ec0752a3e11020dac0f72a1a53640d281b52a3e5d5a079c1a301e63c5a582c0ed0e0e530a581c0ef0586501486c4af5811e4fe2571d7d928f919e61f4867895bf17242d540f5880645da079c0f501e6513a569c08f05c51ebe10d98da86331ebc18c45298bfe43a225cc01309710cae3ff832a838f071c29444af87ee12ba541c487308d295e4008c84949b02fc88d431f8ffe0c7a503c22f0bda178c8ca8228878707ac04795d087830f0c1e0475583d21d52318c63115050c9e2ff8a5681ff03fc19349f3801e4c2a38dc21b23810cae38d832a8a53075c29449e5a2c641b247bc2c131311bf60d997b486730ce458246fb8dfa086c37d47698b3646fa357c7a91ab511ae3608498854b300c5fe846b08e6595a0fac36f101a1d4c3f741af83da06ba03bd17300ed02ce0fa969280ef29340598c7d0d7e07dc03b83730d8223dc0a2996b025a04bc152912516a620a4909949d25ca1b44b4186af0ed227949e48c7d0d821b4492893af232e463cb42805b32b66564a1f49e5a4a24f248cb918f046e29e442bc2631e4d1da6368885715965a4492893c90ed2135c26784ed2d2e50dc7d547698ed2395c7348a071ce51da63b488fb846e29e47938a071e5d215e569835915c51abe7f48e831e9a3cf4783995b046e381c154d1ad277901de1529125149a02cc63e8b530d8220a4909949d25ca653c0fb837300b21b44928914b246645cc019922d04ce179c1ac88fb167a0aa403b95710d5e5a0cb4889e510ae3fa474182371e7927967428c191dad215e42b8e811cce1de45df485790ae1da63b48ed290af08dc3bc8f29187e319c60a47699ec62dac7d846af854a29340598c7d0d8201640fb912525ca5274ca7922d22e648cc47d882924260dcc0198b3d00ee55c41ac968315c50a9641482a5272248cc2d642a5949a02cc63e95af0d821be45b6994f03ee01641529185242a00d4282807709310a9652680b318fa20a490981f70d820dcc02c921500662cf2059d12525ca653ca4e8af5217e0d6447d80b3182a18dc175882906e60164390922b3082472497d95e10d5e1b0c36095d90ed2279442b8a7f1856280460e8c2703c20a9242bc80d0f0625b489993bb17562b7c5ed89f32e3e2fa2059c857169e42fc9728359293a2bd48928e8b09162f9c60b8ae518122f745d680b31829215e42b949d15ea3054892805917f62b944fc8bdd011a304242bcb4f293a2bd460a92e5066e653c17580592bb2106403b8c1713f2304442b8c0a95eb4b94a4e8829224a07dc1b98059169e1bac8e48609041a08248a58b1d22e6004c1ac88fb16ba2bd45f089fd1772472a57acb5114923df4784810915ea0a4c5814be196ba44945a786eb25ca5cec304820904ba45cc4148b1d22964944a4e8373239229343688be100aa57147588c199ece3ed45b58fec97c339cc5f08e851cbe0aec27b8e6b140e3a325f0ce551cb20aec72e4bb9a42a64625aecb4f0dd6653c304820d002645cc414914b293a0dcc8e481f700b201dc90a866322a6632a5a7ca4d1052430c0fb8b4f0cae08348a59173001e48545a64035806a140c9114b4f949a20a437d86bf293a4c4a50bca1716b92b8e81a8ae2961f1b0402c8c6f144d2936a5592e4868f29345878aeb068e2972599c08f143118be2c08cbe87bf14c4297862f07bd2c3674080d11f99)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d8c9e0825d0ce224e43e480c106a22b2a002c0f5073608ccb5a9173230e250407481fb000a3fa4a57929502c609ac565825d1ec605ec032802527be2ce442385d700ee42948c9830d0671001607481fb073603d479d803f1bd637bc8b99187128200942ff82652302231c46888cd1196423c431884f127e252c0458a0f1596452c91685e712721f245ae91550d320ae42ed85df0cd619b47bc87350e9a2054165821f000a03448544005909e000c0028433010e05d40bc88951126018c0e187ef0ea204aa074c07f01ea37ac6f78f3b073645cc8c3894129563fa48c088c7113203a49198acb042a3d8c8c7810c842b081c00882090bca48cc565932701ea381412c8807119e30141869556821b4604468884f004a43dca0b805502ed03a68c088cb1296234442788c7214a17fc01f82011bd637bc012839504ba099c7b1896b110e19c4aa38ad91aba34fc18687ab04fa085440780e9215621d43848701055a3de207ac39b22e6461c4a082370bf6264446388d1119a232c852884f127e252c07a8acb246652bc916825d1e7a24e40868a790d2a07ec13389eb1e4e3d5447d800529f225ac44395471aba1b5c06792db23c91a563e491550d32177c31f8734821b03d45698aca81eb0e6c8b9918712822644465894b080a08dc07a8939021a3af48e19251299245b479e81fb1e4e09743e482c30ce2480431f8694821b03d449c839b22e6461c4a0899111a2213c42288c7080a17ec11b810d03f652ac79e885700a23bb479489dd01de1cecc59915129fa3c9a4eec025072a27ac69f8a650411215ea558f3d13ba27ac1048eed2cf63ca40038e0510ae2e0a532ce051e4d2776004967a821b10142fd82c302f6043207ac39b22e6461c4a0899111a2213c46385fb046e184c993951114f2277479a80ef13d607ec0bd80f52d2127ae12e8025072a099c7938d3f00a2505a4eec39b0c26544453c932704ba45cc8c38941080a17ec11b871100163ce427e9724801705f4005494192822b2c2769690928348b449c84eb2d2108ce11c82331e751cee5548fd4873745cc739839b1d0a48b4565873b09da39f239dce8107363a149e0802f14f24c9c12e922d159645cc73985fb0e763a0ca5589408e773a041cd8e85278200bc53c932704ba007c9168acb22e639cc2fd9181118e234446590a5109e252c39d81fb04ce39a487b888715b2551ca0b8d5d21ce07840be87ab231202b4865473ba2e639cc8c088d1109e218c993825d141d0e6e74091731ce61c844ee8acb09ee0e6c009802f14f227ac74191810e76232c2ef87010e0e1c144a58e6d1cf60ab418688871cd262cc0fd89fb84ca45524f5ce810e422774565839b005e29e48b98e7309ee17ec94a94ab04ba250613581fb1cd205ec0328b388e773a0439089dd15960e6c0178a791cce45cc73984f70bf60e5430f82012302231c46688cb1132503c43a893f129639a43378e770e764684104830d128239b470281fb05862d7239dc25d0e750e6e8b98e73041a081c307825d1d060e6c72b826904e239a40fd87c914c90e6e7338e81041a183c741820704ba45cc73984f7072a187c8c088c7119a232c49f894b0736503c734873b84ce07ec161873a8737081c106860f1d0645cc7399181118e233449f88cb12960e6c73d825d0bbe1c1c8aa8e6d03f64544133830d110e39a24eece8122e639cc49c9233295e097492a8e8315a629e48c088c7119a232c49f894b073639ec07c89dd0bbe455482e81fb1cfe13fca9f439b84ba3a042fc8e670c3e1c141cd8e6904ce07ec3e487350c7e1a624eece671d0245cc7398029072a17e430f82012df65a443bc969932e24dccc3188c692733a1478d8f3e900f3ca473682371ef1200e00e824d041d1e2660d820c8cf70624302821b225a594c33d878928491ffe36093752dc91fe63bc8f088fa3023c4f5445f8c86117a3ccc3890fa116ee75987988a1b0dc449c432d848e0cb40e885ba892f0974b89446b815a03521bac08f13b90dce23584a083b3003c00b9878831327ec8de84971bda14346fc85f913f6459412e8d6d0c2a1ffc40387f910060dcc0ec970f22f6099c6f98d8b1b7e00841ba8de518ae1f1c0b7818886eb27ec28493c483b30dd41b98dcd03b218b2286c9fb183a14349e24c1da37a27ee6dc8c1d1b9e17ec31b99631ada00fc4fd4c278cfa5c3260ed3c5247637b2601c5fb26692d1640e93dc8867505c043806304fd0b863bd823928e50a7676a80d11f9d041e01f81670ef2041a0b8c40d1fbd030604780c082cf10349de4107a35a2f82075c0eb22e63eca075ce8301d645cc91d829d020e05c47ef840302cd05c66018793217e57d4304827902e24a8c8d7830b2652093c170902f0c5a3e820b8c79303a63c548fc410782e210cc08380eb217e097427b86011fbe100c0054433abea3b5214ec10701d648e400795f522e648ec3149739292e4a741658c1d1dc62d1476c84ed086603b441a8ee50bb2448c14e86c3056e3b7cb9d8f44983b42fc91c801f01d6041c12e8c191fbe13b446288d110c6213caaa810a9833100c7ef4107a4763c1a075d23b1e0e45cc7ef80eb020e30644fa8ea498330aec07690eb21922334aa18fb2820f3064afa81071f41306607582911fda300e3c9973b0c1248ec9e291730e8a074ca0e871125f62fbc20e8bfd00ee) (ReplayFast.packedGroup 6 0x4bc3398be5210a301c24e80610b760e04269980e8703406480583df1db50ce614a8253008e0dec2ce85a10afa023c7448b1b067214ec6728a1d1802337c0f383490d5d0ce660a8ceb144633cc1a481e710260e049679806852b011c2ce85a10afa33746698cd50f520a5466e837b16363a248288bfe852b011c2d0808f1436079c66e86ed2ffa319461d93b917fd094e0f685a10b3a1d8c2be8253052a052490682eb02620ce43768b77121212948de91ca894b1e4ca9690b900090ce614a825303da16842ce8763008e023c3a397bd23961aac66e8cd3143659545ff429584a6011c1bd85a103da023c08a811b034606940c796e306720a5409f8da123d2216c0f686ed2ffa2f945d399491e8d0a56023837b0b4207b40b7808f1e3a052c83a932b00c20a5441186ed2da619cc5f2849d201a3b742dd901f07bf564c6a742959d121d1c14a4339831e094c023837b0b4207b421c8c3f196e41d42f185eb2a5a53ec7448295ad1a4002129c5a1034f07b40d3818f2dc6094c61f8cb70bc617aca9694fb04ab57142c342538b42069cb7189da834f1684bde81a72f7a276a0d3d17f03da32dcb7d40478b425ef42d0859d008e069c12985ad02920bac906813104aa04bc0f687630e3e172414a86ed180e3a843c991cb0f622fd214ac12f0e3e45fc14a91cb192d0a563a48b39187e3a8212acc891916324c6468c2f094a14843ac890718b225b437687851921094e0f6859d008e069c08a811b0346063c2d096e304a60a5412a9075034a321c7c4962115da1bb419c4255829604bc61f85e304aa17240958c071006597212ac71f190d094e2ce825307be10e2129c5a12dc6011c0d389db190d069e41582530b420954c20830903da16742629109029a023c8bf81a700ee1274332930f174e5a445738fe0834f4834097882b0c61011e2ce85a1008e20ac2628255034e10e4906812f0c6341f4603443983da04fc08a811b031e066ca8f838f83220f7212ac149034a0e3a0d3c82b034e094e0d291f8834f0c240f685a10b3a13143b191091056053495087bd282a094c45281a70d9a42b412a94890c620a3a12ac4390d91069e18483b10cca45fc2d098410b3a1314884882b03da2e9c8fc835f034e2e4c94a8255000a2b9cbd648a59baa0532129d2a122fe023c1ad986b158e6064198972304a61ff423388a48f7b4a842d0984106120bac0f6859d098a1d8c884882b011e179c97d83b3239641f415389fd16ee3a9c73087bd14be30523decb5105763a1a3b1d88d254227aa262c1ed07be1312023c59d008e1ef4099853328da16b43b197968f7b168437347b1995632946538c5d116230ca023c59d0b4207b43d8961b10461bb4603812f008e36823d8c59d07bf04cc0f6920d1b42045408d818f008e547c67183df0bda5e5a262c1330a5e14cc3b184c48873321421c87bc8dcf325c6438539193116ee5fc92f90b761e74c6184668ce7050c373921a8ab758fc20b975e88e3319cc9442d3ac664a3a14ac1ed225d085e830841e801b1d4c1b7863f08fa07a42d788150d6a11c455e97f92a3a42ac010895912be0144453897111e20a543c191590f661cbc39280670ab619cc10b800d05a61ec222fc1e708bd375603b8dcf811e1272249c13303f2114422a849303bd373631b800497af2f5c6054dcb850244d45a24a9990322f5454c431782a60c5a4f4ca6303c607844f44dc99e121dec7824189939e2aac23a8ab481e7062407942dd83120b7212ac18904a92fbe0c48bee8a5706242954b1583122c5219ec189067936fe0c48ee096f706245bd42db83120b6a533c18914cd02de0c480b69b730624b6b40e38312038a6d0c1892b650a9e0c482a69b170624b6644b7831212da0eec18903b91c660c48718833706240cd4b3d83122cf2342c1890d0935b60c492289ab70624b3b4d518312625a039c18900e5338e0c49468838f06240e34c078312301a55fc189157d32de0c4971682db06240b6478f83121e3a642c1892bf903ee0c480fa833f06240cf4c8383123542499c18912651a060c4868099030624a81435783120d5a634c18924e5319e0c499208a2f062428b4c57831264d261fc189322130ae0c4991c983b0624c894c1b8312398a602c18931e92e9e0c4990e97070624c624b5d831262b2024c18900912d0e0c49508967306245d34ad9831253420c8c189032119360c4864c959706247864aa98312476a545c1892ba529e60c497e494cb0624bf549eb831259f24eec1892a6125060c4974492730624b9548fb83125be2467c1892141215e0c49382901306248dc48078312441239dc18921651bee0c48b428d93062440441df8312077a34cc1891cc91a569b384b52d8119b60c48b1504b519ae00894f68baf175c18390bf0f39175e18398e486c70d8c1b44531856e0ae478444cd83121b22260c7fb31d512e68338059144d10ce826863d08ee133208cc119241908ce0088232873707840f1832d811e284a13ec18903da635a119c01b1515087e5968af115fe227c5724215a53e327204ac095093107ee85a94a282f312e4260853082eb209c3b441638d821bea095c45115f9043637886a881eb18b419680a4807300e478240e98df244da01cc0391e110306a4e8c1480c701dc1854005873645cc8c380f5000a3b4c8e19251299200bc8b68fe903f6)) (q (ReplayFast.packedGroup 6 0x4342da85b1082e14d4c0f84d1119a394c71a89232f1211442628e4e8a6b37ec2da85b109d65e64718856308a233e2268cdfb0c025ecc014810d0b6a16c4c0f84d1119a393471889232f12114472484c58ac633e2252c3e51bf600a4676810d1c8e455c4638831094a389420b8e4507323902252c32b1af50e6627584d0838f0f1c0208d80821b31bc29a8d47098a470c6fd86a70c1e04346e886012f3216146cc81c71b3a1bbc2ac88c711a60e6435741c78b6616bc3bc84010a964dc4539410d898a37ec8e18d470a6a1a9c307854f021a19cc3428b430d5217a46d38e1b0e7a17e426784d51c322504ae681c70ece1c6c8038e1f094a370a39ece1b07ee35ca2fcc5b50b6616bcba98dc30732239c471891311aa152c9f983c50ede387c30b942c8bd31aa430786010bf2366427583e90bd216d42d988e311a6235446386abaa1e0f1a353cd951c2e1a9c71d46a99c26389c6c886a78c0213ac2c246739a8e3744262810d0c1e1a146fd91c31a8e153c29a86a70e3217e46cc86731b2d1a9e6d385f91b091a1637495e88ce737ec27591c32f22240c46685588bf318042c284eb1bc514d66a38535098a470c6fd8d931c5e38540148e3109d61344355454f9a8e14d426291c31bf6153c6c680270bf2385427b8e3109a316cc2d784d08bf337ec8e184c50a6a351c6c6854f0bf219cc6e846038b6216bcbb6454f8d0a16cc2d786a90d4e364c6ce86030dde2fb4a4792f51b0e1dbc1cc8d9911ce244c2a746afa91e361a353c6a90d4e1aae6878e348d5313dc2778e1a8d4f1a9c30085848d4f343c70f46859b2a38bc70b86010ce713dc2c246318b6216bc6bb88f91afd17a61cc97531b0d14d629a8ddc8b7716c42d796f109e25afa29ac67d098a2fb46fd860f0d4e37bc6f186f10ef264a429a840d1add1616bb888e12aa5157e300981f238e23242ee89428ab3550c6b445358b6a16bc668848b19dd14a6bc68e18898b470c6fd81b31b1a13146f14521a1de4fca262c26b1b8237742d985af1a8e3744300802909d613146eb8c271bde1346200873d303d1316a489552894b4fcc85183988903240cbb54439a8f2426429443df8052455a195c5b50b6601041f683c685cb1fec19582e4876b23b448b844f0fc6157a1d1d185261207e4411975b16ba5b4a1cfc7df194616c464d85b3193216bc64e87e5037a06dc02381f902662a44c578c9716fe2fca12bc257131d0bc63b0970a834f1fdc609418f8dae22cc8f2870710ce21d430d81f0827305840f68133119e1a1422c853481fb4a84232404783da011c0d3818f06be0d7409c957f0b3a28fc0b087f30fe2208c24292930aee454407e8075088217ac178811502364cac8fa91ae85e303f40eb8c7e81fb04e40b0859d2afe1fc42bb9293008e28fc2428823034e063c1af95d903da077cc5c8b83025e0c2c96580fd0bda17bc2f3904f22524094aef971c827304e42f3914b05e104e609c85ad0272063c0f6811d034a46ec1c0c3a30ba10bc62d68139834e063c0f681392e9e5d6c178811d295a1d1cae28381016e5e947f38fe11fb215642688d048703069c0c7835f02725d6c2f882f1023a57143a394ad06ba41d480190011ffe13445eb42f186be068a09cc18f03da06940ec818f034a31fc02395d9031e06940d385a105e20d7c098838106165ac409c43818b4207b40eb89eb0262011caec818f034a069c178835d10465b4c0a482eb2b8e2f5c8e584190f2e17a4002434ba3fe57dca9041af83da3d3cc3c418f808e57640f6808f22c645cc0c787f310461f6424285c9069606b4185811502360b8c8a5923b035e468c2f391ed23a5063e88191bd008e58fc0d381ed0696063c097813f256a490a0c7d103237a499c0d3808f008e57645cb81ed18fe045408d82e3031e48ec20f807304f10ce60f396ec85e31c343a341a7a466069a169d19b034d0a5693a8c7e84a70e7cb8e41a7a2ca42fc0238207041216b400785e32e39056e41386f6808f07b4023815b034e094c2d6917f175e178c61f4253823a5b8a0d3c0472eb65fa433296fb011e011cba784692fd24d8c12981a70c6e331c6438b7914320b4c661425383da011c2e887f1011e173cba7815b08a24a4cbad9363013626dc08e8b1b198e321c5778cbf2b8a32ec2c29396813707b495a8093013606440c59878834f011cbad97e90d52602c9b58fe882b707b404780470b9e17443fa815b241a4a844db812f08ce4ad4017959a82b7011c9d981ed011e173c2e887f50fe25d6cbf49363023a045408d96e30e8e547c233815b20861364a4481a703be41cc2f2914a834f4ecc0ad9043023a5b8c08d975b026204fc84282f1034e2f645eb41a78cba5a3c65d415b82360454a8f8467023a07b4a56815b149a42140ef40478b42167426285a1034e011a0d1d20f2419011e12981ed0b4216743b182950672208c37681a3008e4834950812f180e0f7c1da83811dd50ed61da83b30902493c00885e52ad261fa1efc339034607b4023920d10460a542d0859d0ec627841c091cb2536493ccb443818f2654b485c80051621011e19c86ed008e0dec0d18be5197a5ff412981ed0b4216743b18115023606940c7813f087236848f48ba732923d020d1ccbd06725b4c3768823052a094c0f685a10b3a1d8c023837b02de023c0a48f1d0296046c0d181a52dc6) (q (ReplayFast.packedGroup 6 0x1040e384fb07320ee46ba8041038e13ec6ee810d1bf650246bf8d772ece360a1cccddd008242440868dfb1ca6392c72797671c6a502471583f71b01071e56980411bba42440868dfb0732071c7298db51c96391458195491c21071e0208ddd1bf616c42d981c71c821c149ea83cd1c4d071e0208ddd212237ec20681c7079b104ccb043999af637ecbc888fd12c637ec5698041021a360c6b590d92a9235c21c3c5b30b5e153a06ec5b50b665d8a020cdfb01ba0104934804101ba5e646fd404187da023c06e8041004a0e6417180dd00820fb40128dfb070e0fd40868dfb09be39221c3c10d1bf636cc1c38db68083023c06e8111021a37ec2d885af1b1e388470e87c72ece38540388041123a0f32020c1111b1e37ec0868e2101ba3874bb38e1500e21f1c04785b10b5e01041e6c59702de00bc04f40418222363c047892512d20b8c6fd88311bba043471080dd1c3a5d9c70a87c707da16d40208e1308a2146469840418b6a16cc020947b078e0f3470f83e50c2e1774a7f876f26250fb66b980dd1bf65e6406e8d7f021a37ec1f6802b070e360a1f6c08f085a0fb226fc3871c9910b61718d6a87db04446b443878c020e1a1cccdfb0c0204440868d9f1b360e1e656978881bb37441cc8ddd1bf60e1c6be802501ba36c421683ed19da3c8c72088c70ac620c489d832b08a2389a1f6c3e507da101471384e71c9503766be8025021a39346ee8dfb0a6a0f941f684051c4e392c31387cb1c82137c1d78e31307a114406e84f48a6b37ec67687cb1c8113de1f2840307d236046ba84510c4e13d61978ad889cf1144564832f0932172c0c843879bf635bc275838689ab16d42d985af07d21534486891310622334355442d821a37ec7268db11c6200ac27b83ae873304441cc8d8e87eb13dc1c3c5b30b5e0e1a1d7d77311c225f21ccc1111b3204446fd85b30b5e13ac6b48387aa86100ca5f4111873237ec0868e3f085a38e41d78e3d0f8e16ec70b81110a6a36b2088c7c70b76385c2d784f5070e248c4a694431b8a0444161916504ce382a088c4f507ea38bc3e385af070e248c4a694431b8a01ec344892512d205f401385fd210604442ef8dff20ba27ec12e94931c150ebe1cc8dfb021a38fc71d85fd09aa385c01484eb075e233448984eb0b6616bc2a684031af113562168e390b6a16cc2d78b4f09f638bc337947911ce234c48989492f7a0f944fd8e0b09aa36b4277854c89ab03e4a9f442d885a385c2c98e3d1c7613542848dad1a8e0f94bc044d5885a385c71d84d52f2223fc48785b30b5e5ef41f2854c885b00a4bc343999bf60e6427380292f0e10b46ef44a58b6a16c465f8cf907d21144712442d9bf60e6421684e7005217f41d788cd12465e2448985e91bf60e64252842d09ce17f42c28dd70fd616c40db81c10fbe16bc2b184d11a3232fc245848d1a3628b49828b248bd316cc2d78e491afe100c2a645038a065b8a2a7c779081a152a294d37f0fe6051a278c45128d9124e2da85b31a06124c67a44c7898e341a273c4a51a8e3742263c5b10b6616bc68884b51a3110b62528dfb099e10b4263979918f65b8c70e44c7899e0e642528dfb09ce13c4294946b01f2153c70a94630bf2131c38a93088a9f133c2da866f28f2234c4a4953f13f63822294c4cf09e214a427797bd1b4d14a6bde8e1a89e3133c27584f71b6203e42948029074a17f42da854f0b9213c484d8e310ac6596c53244f1899e1f24278454f899e16d42d885af1a323134718947911d6213ca1093ec8a530994278d53f1c19139e2738529005213acbc38e4089cf133cbde442d9bf6129427384f1099e5edcb718e1a873304341cc8e4c87eb019c2da85b12ed2180a1ccc10d0732360a1dcc5b30b5e0fd43bc977927e50e6608684a50732388421683b91c5a0fde2da85b30b5e0fdcbc2442d821a37ec27784e71b6e51ac72843b9821a0e6471094091c6e360c033810d073238842528dfb0b6a16c42a7840d1ca6181c21688e71206248cbc88e47077217a46db454f8c2a04342d985af0a9e391c1dc8db70a9a244449085e98c06394427d83b28773140c1dc454f821a5e048808db6873312940868dfb0c0200a472684eb073216147298e370a9e38b42628d831c8e100c676454f9bf613ac2d985af07d252fcc0f44c58b6a16c431384511b060f6c2018ccd096a3322252c10d094a45cc7108029098a38b472683e5021a37ec275981f118e20c42a745358a0646f20e3c5b50b6614d446c85e9038e38aa2f4c5b30b5e1de49f9854b2efe389229ac5b30b5e240c48997910a961de472244cb899e46f2252c4a507ca37ec2da85b30bd219cc6e884191c56392c6c08041078e236446b890312262394a3c8e350d0a14d426784d509ce577c72284cb1c9d14d620c97910a6a3912342ce4b0b6616bc4e1854c8ce7104c20b8e1e8bd312942f484131ba117e62288c4d2a82518a2f4cdfb094a378c3bc83e50b6616bc2f48e130bf2152c48688fd2f2214d471245f99bf613542738e252d7238a22f4cde30ef20f942d985af2ef515662909156894b12941f28dfb0c025ecc2da85b10b5e156427b84eb2f3236c47188563311a33e4c378d188ab314d4252454f8656360a29ac5b30b5e134424297a11b763442268c5b50b6216cc67b8cf9096a33d2262c4a507ca37ec30097b30052) (ReplayFast.packedGroup 6 0x1041cc83a30a16141419a43a387323774242813d008e010421687470ebe0e8a216c10500821c843f281bd036e1f7c2d9941b1a06356468b92bb2c8e56fa1cccddd03f201049e3847f28da461422c87f3085a174219ac57301ba1fc41cc413d88aa0cd409e84b30081131e023914e89675d6c3a344558b6a16bc67d8ddd08a2009c1d2804109664f1c21a85af123e01049848a4b0c0a3abc22a44b39bba12962288493a8da247a22ad68319810cd609e8ddd008216c42d78505066a1154244849308a214b429787fb039e15dc68c44939bba04f40208505066a11541dd84898b6a16c4244845119f203760a387f301b9122629696590a5d11566ee839d0fd616d42d9891f26c633dc689847f193212149d18cbd07321fc441190431a2a3564316984c87331da423f43358b6616bc19a8ddd0b6a16c41cc848b104e051c67c4399808214146ee85b50b5e13c467d43359a2237742da85b3091633da0dac60b0de21a8a09ecddd0082142cb8181b508a6114419a848509160e64273813c873301046ee85c912720e6471383cd30ee392a1ccc0271bba1724020849309a612947128569079a2dec722413d808237740da8453066a172449c97030a1604f4c3b8398866b16cc2d78d111bba06d422880412e0651b20dac105027a01042859703066a51b40da43359bba06d4bd1832f0776172c2e483352f4a596c295433580820cbc85a97a3066a1c843f285b5037a06dc3ef859d19ea2aac6358d0107f70d0cadf43999b1a009c0148e471c023934729839909a649241c341b58b6a16cc67b413d9bba01042d985af20f21c4ca6d83fb09f604f4b8181b5002211542448451090a4e24688448988821794a6f445580825c0c2da85b308aa4334665445580825c0c2d885b30b5e1154228938919be33842b585cb317104f66ee804120f2536c1fd85b10b6612cc09e93a30996122466f413d808241e4a6d84fb027912ce0208ddd20f2536c1fd84fb0966004438984f5236a1dac29484c7077614a602090790e263774a6d83fb09f613d4b2791b489eb16c42d985af2746132c228848509e913ee02085b50b6216cc2d7850b0a0a4e8c8668d531a66121466f44b3a9b65434376874687f7010401383a51bba0fec1f284b289eb4e246a944cb8b6a16c42d990cd1a6512ce02094db20f212cc282813d827a004403a8e972a1904f63899079236a1dac09e84cb08a214ca265c499098f110420d8680896716d42d893a308fe33e4244c45127110fee1f2871320f2142cb8198772d06433409543f5800e5e0a1e6cd8d004e00a41f5855883e71a2c0a440279ba2009c1f28d4681bb1fc434a40d989ba5daa013cd8d01b20f346d383fb096607cc06e83f50912121c2638e1b02de009c2d885af1a3234842cf8d25172e341c71084d70d26386424085631c29131e06c81f307f612241e784b307ea36341e680dd1b4e16bc70e90251c3614bc27484c689130eec1facd8d079a12cc06c83fb03e603742da85b130de06ac67c40dd9b4e16d42d880dd30de2aac67c817d1c3a166c67a810907e903762da85b10b5e037469c8abb02fa38742d58e1b096a5e0470c40dd80821c841ce87e50b6206dc0e087df0b5e12241e78e13145e3464559817d02f638742d58d25099e12d43e980dd219507ce1fd84b3123e16d42d9848519ed06ae2ce816103e606aa1fdc3cd01b2369c6c684cb07f638740be8a9a89cf182c9f243fb89960f3406c83fb09be32ec6d38a9b02122fea26fc5b10b3632fa265c5af07b3011c66043b988b22e0a06cc4b3079a01042da85b10b6616bc30883b901b215f426f84e70996339c6678ce11a8605846af952903560f64a8344cb8afa409402084130995139e1dc90250b6a16c42d981f3035605842738413090a499c9d88d3289cf010430885b10b66337c1d998c11e1e440a26fc3b90afa409402085b10b66502426f81f3035644e40b0848519be630429744df877250242be90250082132e308891f0a5e130c62840d9879a12cc1dc80410c22379c283966301b2104c00884cb09be0cf448f84850b3a10fa19ec33d12324ca226fc0410b6a16c42d984e70e864ca4387833d290251fc26f44e78b6a16c42d9891909ce137c2d144e780820584a968bde89974f6c0204481aee2431c9f643b9808236342658413083246f42678501090235ac6ba8d7b2efa0ee2240c4e701ba389cbc08e2481bb03741fb88d909023902273c0410c2216c42d985af1b6236a46da8daf01ba4f5446c870112261fa42a544df890a34ca265c0410c2216c42d9966307660edcc6084cf0026132c26f8d6b1b5e36c42738da50e26532c15593a3219a337a273c5b50b6203c42588d3b120236a447294092ee236aa26fc17d1c925e0472144cb8082598c30885b50b6216cc2d78a9d154a2a84551852907b25024c6844b3879a385c71d8dad00825e049ed8e38885b142c2e580471b710fd62da8c0887db104c34543cd9ba223a402043b9a7e603746c043998e1603c42594387880217ec1d641c7880217ecbca976a82230fac086c5212a2d01060888d8d0082132c02091bd1bc601040e384fb07322b4c6ee810d1bf60ee41f683871b6636dc6d49767281236aa1c3c041006237741e68dfb070e243c4b293eb0ef21034489894517c20ee40868e291c5a36f46fe94ff0f121eb470143ed9bf6)))) (q (q (ReplayFast.packedGroup 6 0x14f42a48d14878b1b24b158c848773652c90643af8f520e62136c9cf04da28ba1b0c3610c5a3dfa152c49b05490eae0be8efc87534224b80439f88ae0f6a0c7c1912fa9009e013818e873b009c28641f5804e07d20bbc02702ed07c601381f08733009c901433d804e199a19ac02726f10cae01390aa85db009caf542d3804e4eea0e3c02710c9070e01381c28383009c41b41bd804e1fba0dbc027127906d6013893681d311a407441abb1aa489a0cccfd31e01051e56b81470bae149c56882ed159d02de0cc80b680930124117414796b62b3456b82f30bae2d5a09ec13d19e22a942c88cd6827b538454f8cdc8273134c7cc41118d3e1eba020cd510b4d009e0139513008104360fb921481b3012c00c802d0316065c6714027804e04e40d5811101b204346d884e12ed623fc46a832b1af9043606c81ab0222363401380290b6a16c42d984d307d2043425684ab00121764c0183c6821b009c0d5811107d203642698d8d005216d42d988ff1206235446694a1078903660d581110082377409e80d9021a172c0a38139004e36bc72084ed07ee35ea0d5cddd027a036408685cb0b9204e401383a508a20cbcbd181911596156c60d41118082377409e80d9021a172c0a381391b1a009c0148da91c4e044471284ed038e38aa0a3c5632f4a299a088c027027236a427681111bba04340208605028e1214bc084d11c49051e08680d90b62051c26f8cd4828f043406c813d008216cc2cd8563067a334a088c13d1bba036408685cb004e100427b40d98272009c06c8db10222100c6b54111828e044447a4147827203646d881b7027a377401381ab1b6a309c6db85ff028e13546d44147827a377422881468357009c09c80d91b6204440db813d021a37742da85b30802070465d8da901ba114466540d9821a37740a3848b091a03620a3c1b70272009c1d285b519ea134428840d98222043409e8ddd093a11449d9811101b204349b1839f027216cc23f8d1303560cd45574111836e04f40868ddd0b6a16cc2428cf509a2122467b40d9836e04f40868ddd004e01042da80d9037a19f40da82d31c92393c20081111c52114457e94a7028e3322169c10d0082377409e867d036a499c0db8d8d0b6216cc0be8aad1562037455741bd836e363401380290b6216bc7288e4d1ca606f422d838681b306dc09e8ddd004e16c42d78c271ca239340de8595123a248c47e88cd01b2231472383e9098a38b20dbc027036e0b4c2798e4885a706dc09c8db08383009c2fd8d8d00520fac29083aa836f04e40e08026827b04e401381b71bc604f40e0c4ed09ca36ca09ecd8d036e04f4bb888d3118e378c09c802700520ea420186311ad504f66f181b70272009c6c685b10b5e38cc6d5813d02fa165449188cd118a100c31841b79bc60434169859b0afa04e40138d8d036e5dc446988c729d607042768da283833634013810d1bba00a402087210fd61f942da83af19ea3434657848b1a1106de08682d30b3604e40d58ddd0afa009c6c680410e420e743f285b5036e07043ef8dab027a2ab467a8d0d02f6121424687d3197628a44c584032fe10b4e1698399021a3774013839d0fd616d42d881b703821f7c6828cf90916121424684df1a3628b4200840324990e661698d8d004e00a40208e31075e161472685fb0cf6392a169c10d1b1a009c01480410b620e6409e848104ba0b4c558413d8272009c09e8daa873305bc26785a8821b0434bd04317879e51b2086c5b50b5e33ec2d98d1107720e642be810d1bba010439087e50fbe0f341fd8457085a4aec8668c73188a34941a187d3130222bc18b8293182110b627e85650a4a2b7c36443fb87320434020849309fa16aa1fac08f06e50f362d785b519f60e646ee856309490eee04789d2877316bc0868ab28747023cbba4399821a36342d78ab3073205f46f343998272368a19acd8d073a1fac0be817b1c520f3493641bd827236346db817d1ca1043609c85b10b5e04342718d18821b16c42d78d19008204346ee859f18ce2fe2086c3bb1bba5e840b0891f021a0ee46e9410d821a009c2d78cc107d2378a086c10d2f6216bc2d885b31aa601042d184fd28d904361dd8ddd090e0f942be816f004e363402087210fd61f942d985af021a34446908d25079e06f471b8caf0bf65eca0decd8d004e00a42da85b30bfe455c34997b3118e29641fa8e22821b167c1dd8ddd090e0f942be816f0272363401380290b6a16cc2d784510ac604342ff915701ce231c12e883114b2001c1e38da92ede3892086c139004e0e940208721073a1fac3f287df0b5e36dc7168d2f021a35246a686db22be1f3a09ec4ed1c6104e619a85af073204f422a928718e60e8c683810500821c843f281bd036e1f7c69283fb008204e438883a3236a03e419a85b50b5e33ec1cc81610859115602081390e220e8c8da80f9066a16d42d78cfb0732159c2d5842d9706046ca8f4139820a04f419a83990b5e0e8c683842d0b6a33ec48f8ddd290216ac3db8138885b4aec2d78c7300821c843f281bd036e1f7cac18d2507f70fec55943a387320cd409e80410b6616bc28585050ae615d43fd81cf26ce34421ccc5b10b5e346419ac5b50b620cd467c8335008e04f402087e50b6a06f40db87df07322aac67a8d0116fe30221ccc50b0a0a5fd43b44335827a) (ReplayFast.packedGroup 6 0xa2c1ed8aab08b60b921edc12105162abc55a881d011e273c0f38a512da611a435a97fd15020bccb3c94b930a222f411b957682432944b698469011e273caec83b115362aac02a845514da3a2c548812110a2421c47688bf07b6116e17c8a7687b7023c4e781e7015e0e141ed87dd24d62aba22ac3b11556576454d8a512da611a422a845780ee2a4222ac6bb011e273c02a98cf258215fc540444b8a7e5c02216c5b714ed0bee04789cf03ce0dec17d96791176254c5f5919f14ed0d4e407835312e21e643c189890fce59ba1a9c80f12b2261c56141f58192527455b882b0da20f34b1f8aab03121ad453b8a51265a0bf455e895912b60d4c4b883370f824c840fa8a8086a70324368882b293a2adc1e6963f031246fc2be8aab0d6a29dc396835314c6257c4ab88f112a654843d99189077a10943d587a9150e2ac41ac859b1a82132495d4353aa460d4c8af938a879b0d8454d8ab5011e273c1e68393156607a421943cd95362ad404789cf060655e45408a7714a21d4c02a83cd12f222141fdd3ab07af084400243cd8c7a456455c436194ee0bf4528425185d6071417d8ab6838b0dec03e8a9b011e273c099875f2eca0a2c410879b29321c44ba6992d0caa1af485b912f0d9218b40fc962b1566622c23c927680fb3d2c548807d156e1d7c14592710cb65c2c0e288e9060e55ec0028a5080fb2a4417d88190ede023c4e781e7070a23044788251077a0f3c03e8aab2a422ad2128c819011e273c0f38385118224c41fb8ab302664c243a782510a8a2ab44248361156a622c8ad4361a8da071401a923b083d094604789cf03ce20641c288bd12e20fdc559876f146e1e1ca8c8ab50c6e11a403e8420838b5764559813302920514950917f05d607dc548825120b607145ba4251811e273c099846908e64a1455541c5abb204cc2be92e9311501f655b8819011e273c0f38385118223c442c893107ee2acc1bd83bd07ae0f3c55583cd263657cc95e844b151e01fc2a28a6d084a15f4556807d22fe4d0cc45407d823e045c9b491e907f607140a0807d04a209241b043fb82662c5492d43f7811e273c1fb83b12bb22aac54d83fb07b6015452843fb85d60bd45b18a8085f70bec53b43f7aa9a2ad440c808f139e0bac8ff88bd117e25c44ad83f730de2a6c23d8f210c7a1f9c3c18ab90e5a29da1fbc08f139e2ad417591ff118223c40fc813315565484a5d92af077a2a6c97f946d006a0512145c08f139e2ad4c2983bd07d607e4b6983fb08d229b41fb86b7015a2aac145844e87d70fac49a88c30807023c4e7837b103a2facb7743eb8266023c4e79853077a2acc2018aab18a62a6c23e875f2ca20fac8ad440388fa079c40e80af0d6a5484b39924711e6230cb7787cd15710feec2983bd011e273c55a81f907f62aaca90828ba25e23cc175828a87f75d6c41181f92eca614c09986cd0e3205121fbc8232c7e2a6c55a808f07ee273a172c8232c7e2a6c55a808f139e0b941fbca6d2e0e2942172c08f139e2ad48ff88bd114e208c55786cd018a0b94364953d150204a4baa42e5818a07e41fb8a81060e04c417243f7818a1b3404789cf23fe22f4453890b104658fcbad8aaf271a0844b6183f708ce15a4a4443f78f462a6cbad857d104607e4557808f139e079c1bd83bd0eae14e4556876915722fac6ad92d5048e1a4c53143ed8266314c54d875f07622accb28905b07d7150c55692c931150f6e0f380af079a61448d593930fba214455b88ed25fa614a1e6c44701920624239846f06f32accaec8a9a86af5594313855286673ad4b0c8d150a6e348a083c237020d0b6e20b8664842f3f3411c8e788343281c0024197899e320c8e5418f96de56e20c5c64732b900b68e188212bea1bdc35e8b6d14d260740168059031e4fe411680050f2e17340c592c718a9063e8e188212bea1bdc35e8b6d14d200b43cb85cd03162084afa91c300b2011c815418b883e184410b409f88ce42b4b6a409b8ec265ea036cddb1dee13a47d6406b80b2026ca2780a3009631bc20b802d1e3200bc138809f16da5b7c035806d24b60cccac6820d0bce0ab4079c077235d036600281a08137026c02c94510082121c017820f0bc60fda025c14900830164171402d80b20104016804b090e03649fc809f2faa01ac036873b2e1503660258487082e208402091c3032e062c0c781912e1604fc02c92131515012e02c80411042036402586eb06ae0de402580410c9e065c0c58cb715b21164467404b90420164020804b23861e5ca4c80f306f24e6c815404b8eba012a06cc413212243141f685e30f2e012e16d80d927f1010602591c31042010420b8373a2221bda020d1c314d2012c02c8041273a122cb204041a38629a4025882100b20dcc24c902b08b2195484883570f26201c28c85152c565bfc02043579042050c1e6804d0ff60d5a025c04b00b2513c00c92b528b9012e410804b07b6193c32a84170dd6226c16d86c92c5629948c243db80960f6c1f584872faa4ff4a9683f78b5a0f8a1edc04b238620841fb91c310421bdc243804b2faa4ff4a9683e3092220841ed87fd230a5f048bf914c87ef5b3c37b43eb9042012cb6794ec87d301643c9902a80970164025920d27f10f6e3408bda85b71fec3af82da84b3659412c43cd8caa20840a1879b0c9a313a1e3d8231ff2)) (q (ReplayFast.packedGroup 6 0x252c463842d0c6e54bc2fd8395239a20d415b816f1f2e534c76580e106f210ec7e7932704ba099c7ad8b6b110e0a646ae86d7281e2e84176c61b05d910ee139904488673bf47b98fa90c6e54bc776442d8c6e108a210c7211f523f24bdf8421070d10ae3bc8fc888431de49d34403907626421fbc6090c4e198a1f6ca25139a28844fb8a1114461cb454b43eb843610821ebc3c3142a2a521e6cfe91fda1de47ef43b9811e0b8c0a4406b80d6107a105c0210bee102c10543ab893e2d321c5c17721ed0e06ac483810a1648521c1c267233503762cd80dc86f30eac76543619dfa0b041598fd12c5e3dca071c0e30f7627721a6c8570cc50c1640c88131acd0946303994482030404aeb41d79a5211f4692418d90ae2b2c20f4119895e3e62088c0511a7d0256019814880fb1b0c410807d0c9e195408c8095173204443b0953d184a352c343925b22d6192c0c6409580fa193c361880703ae3a2c1828c710d0e02520ebc07d217e01f436188070f1a309408c821b2e4200b441081d71ff61a1cba691732476315a0ebc07d0d86201c08c821b2e42196c02c939d012a1a1c92c8bd0812b01f432786550d86201cb15994b04365c8432d88211ada025208cc07d0caa196c32788210d860464175994b0f1a1e4c4038c252c56075c63886872e9a35b44a0933300ee094491d83b884a30d9431691732476472cb108b76844705b411741d7860e046603e865510421b0c08887612a7a352c387874a822301f432a864f0d8631c43c797ff31ee092c111407d90421b0c909834d00fa1b0c410921302221e7449c972f022707249a4411180fa1b0c41092130c1e31a4b05825080fb208490981d7285620848df81190d86044c234807d09324d340628633254a044478841d79042484c2f587af00ee178cc94875d08561b0c08998d92aa2142c03e90332666075c55f92a12549075e3b48569215a126208cc8212426470c361836102321ebc307992931ee5c6c49c85cd2352336c43c928882330d8441092130bd617942f797df03ae04621b0c82124261b0c1a6c34d0bd619fca9b8c70869b044c410860f08e10bee9ab90cd16ba592cc4485bd30090b961a7984e804f0784013428b84665f6a12cccb9214e2d4a128c8210dee31c433f85cd3251088e41086550c9e133463884c10d0e09620fac213131e1f9c16b41c58cb629a4909822b0009062638382bb2d0d04466a3968280fb06cc32d981c806b121c36081b312cd00360068aaf00fa2acc01a8a91022210b455c403580ee00d203ec035022201f4528800d155e1d4402c89cf2bb22a6c22f845680fb00d40068aaf0222150429f8378806b294401a800d155e04443b78ab5265a01f42a0853f0a762a6c5598aad011e273c55c81f5152252ec55584852e9e15f42cd82fb0f522ac203ec1110ede29449968ab5006a00345578751327225dc4bc89751262230c4ad84031522023c4e7844b15660f34415963f1556062455e403586c20442006c03515220944088800d153601f45598549006a2a4443898bb071601644e7407d806a2a441fb8110806b088c0888361006a2a040068a9b022201f455981e90866449455a407d83fe00d4540800d02220c0caa783cc806b00d422b800d011e273c54d811107ee0bd4c248ab2806b003404789cf02221d4c54d8ab5079a18f423d8a9107ee0bd4ab98ab2801b01f403b81c51566023c4e781110ede26644cd8ab5026607dc5289109225e05149968a8105d6469c53b8a6d001a2aac1e780c5215a51b446797d7006a15c420f93390885071603e95b5156a023c17289ce822307141758111156a11542df8ab7011e0c1c1848a51150229dc548895d07d622f455788a7271a57ec1a6828a8447023c4e741c588aa044455a85bf156e29441c18a9107d62abc1eb81c515021d64179895d117a22e44539133271a442c1a641c587062a44528845b156e5c541eb8111156a11542df838315220fac557808f139e11f491a8a3720b6071429b857d15362ab43a08ab931161f0c536822322ea272a145c111156a2aac35a8455139e11f40f481290eb20bcc4ae94b9051622f411b903887af11542df808f0222127c4e78ab514a20e0c548847d08b63e1a1c1d49d156d0446088994f2e6a04421a6cba514d9044622a8059139e2adc54883d715560fb408882eb317611cc54d411187da0f5c55586c1152201644e78455156e0d3454d8479317659c43168111184a29443b082f315010446088834d15360fb45488059139e2adc410845524262944536805503a9044622a8a91103e01644e783ed069a2a6c9c7893511862adc55c83830222298a1a6c3ed07ae2aac3608a9108aa2adc32d8a83090e1a340d98a631572542ca15834d095252648e28ab10ff615f49a284630f390fb61eb8aab0d822a4455b882107da071421d8a9a838b115455b853d038a2aba1f6c3d715562a4402c89cf08aa2adc1759235118224c42398a9b08f214f41f68aae88e71b04541848713ad0f5e02c89cf08aa2a4455b8a5108e62a6c03e865b155e11fc91a88bd114e12041838a8107ae4e32240c79d245a052223fc2eb05e65c2c3b08a8088e702bc239881f00aa4b0cb0e853d04a22aba22acab702422aca1edc46f0a450a2e4e78ab5103a2aac0c498508243023c4e78121156a0a2c54882e583ea2ae2145c12114a2) (q (ReplayFast.packedGroup 6 0x86c3d092df00fa4bec241807d0c524c4a241d23924f23c5220ec63722e657d401a419b8f1a30920bfc21b2d9502de31389da806b1e4c0bf988524562fbc90b874724764ebc0cd9239001e4bec20e80352bc20f8a01ac0eb217e0f9400086d1088e430c01a8f15167e02dc07a8f91231a120a0cdd239001e1e4c91592fb0e8e2fbcc42973b00c6576c20e8b4d24fa3c54861417f89d2086c305914b09e23e7c2778f79052e3ec40cd8fe31e0a13cc076817f056e5becc4744f189e2066c14b860b295e45e2278c7910f1629e413991f689df1c4c0cd82970c165454a2d83072d7513a614b867683370a5c33b819b09d22aa48b444e98c16066c9f482970cee086c33b97c318de3f74c2f9185078d066e14b867703360004c2f8b0f13ad066e14b86770436066c76987910f1629e4c6c8aa90dd2319c2858f0504e63e7c0bd800d23524c5a273d011202d04e67cd81391f211396037870c89bf25ec00044db8f12003caf244d59d521c62269c239046e0b5a268c33319611336acc8b8689674a8472d44a785fe18fcc2583850fce2f52250c06f03450d7e2f385ef0bda1a74372435d85d601bc3b2433185b20012171c06f24190a3e03789b684fb07b40379214849b01bc0a441ad80de5f720d2c06f0359066e8e1802d0df1058624f964f0941057e5d38004823b02a40dd915d051d046e1618ef0822b14c48e7410186be02de0378a2a80e71284259406f80de48cc08a811d0236011c0f6808f2476083417194af245a178c2f280b7233a04040398131243604cc3ce80052e31040691d8101000a057a080c0b7023608342f1811503da486c8fa81df02ba4caa05bc11b041a179c2f285e3245a52bc04782e3247645cc0379233022a04740f682eb027e01cc0cd91f5016e1cec13e827902c2040402691ed23e2129c26c968304422dda0cdd23b000a07b408d8115246601bc04782e3295e08342f2813f00e6057e9169173023a5162039c1a5033609e48f4866c80df48cc08a811d0236011c0f6815f0dda0d74037824d027e0cc4185923b041a48b42f18d8b00e600145738b371fc1132e89b800080e74d5c03993588663046c0af824d24660d740f697f306060cc4a82941480df48cc1ae815f022a046c0f691e92cce2654c5c87b500dd0936a57923306ba023c12682e304f10936919811b03da093499544c58932130625c8000896741a4000437783d20dda06dcc2901b512b60728b908243011c090446b88fa11aa16ec815223908063f884c0839f073c16e41cd840207321cfc62b073d12ae3088c50895300644f940098a0a0022253c1330d9d0ff6275945284c317ec1fe408b84c2022a04ec09d09b503360f080cc894b0f9438f449b8b4a317a249d7ed162112369ba88892c2512260428a310d2628d2240c1fd171d11fe92c8b13269911c6a95967488c74dbc97081bb2e4e24aa0f8c721101e07c21e0c4a7078107c631b81f10e9e1e5a0c5c8290315117e3608f1d08c9116ec008149237a185428490fe83e707cc570980c84a35b846ab41f3b01a023c0f9865b082a0004b6991370c0e052478e88e90c4611920f9c25103e61e720d8c1810362003222bceb71d9d0a5e14b8d46881310247404455abea1be2197c45109320cbcbd185cb0b92064460d4305986a4a04182444b993e11ec509443b993a478464d44338d061a1c403442d9f1a39bc7c08f850cde60aa0c6d07f031910ae1f297a920dd1086b148b3c878b19449f1438b88a60f12192c8212e1240aa00ed51f003a0c9443d43798d861afc360943120ad0d860f382bc864b01e40ef40e9811e03a2170c46920d247f451342bd9026290cc0342178f5621bc8f2410790be2d82048c65d2455010eb018620804f20040488466800345cc01386ad008600047e64043804e010c7e881071ee61c4cb9f8148820f3ea4b4495f51d96010c7e886050c6e009c77e8e790d5a376407681071f0e1e4c85f86a504ba3f3c2ff8325106a0adc0bb8f972e763d6a083c027258a3bf2021d1730085040e206810680873ea430080271dfa3f2427787211bb239e4b4480012a863bb47e688c71ee642940218f330ba648e485f802f04ba3b2c0818bb32e7609cc7ad838b1f9d040e12e8fc9004e3bf442596a102f602047e38f9722a262cc139830d1eb62d047e74043804e3bf47768f732472003ca4b8148804f009c30a914a804f48b4bdf800124763f32004c7112e49000673c8fa9085a000477e80091ee6009c7c38043132250bc79988c91066233448984050bf60b843bd8fc91f6e1544946402781ee00cc7d48637004a1e2479980050c3e100c165907708423f42004c0011dfa3ea473c8009004e010e9168fd0804f081477e8fa91322233449f88d1109e231c20285fb004a0e546ec870705723e5ca548fcf1f921de418e94ff2466494412e82671d963d6c87b8b6b110e19c4013941680132644466893f0bf648b47e8870708561ce2000c105086604147d48e79132223444228863080a10b42fd8637004a010c7c38217285e459c02d8f331f6e0024000928d11ee20d415e8fd11f2e1c4ca69837906c25c947e584fd15c5010e7d4899111a2211420286371f92010c7db91411e660014a2340439322231c418804319723f1a021c63721fa040c1658f33000a010a219c4331fa23bf47b980ed040a3ea473c89911196) (ReplayFast.packedGroup 6 0x5a0a268d5cb27fd133615b8be8898359b436f44a7973e1b8a24ec211269a2f22001d337000512662ab96c902ca160c52e429f8c7a190459540f181e20a7a249d09510d64792241c7b311de456a23bc79d000a1cfa239c0ad248111beafc82c1056a3bc2231c6eb08a6373a219c2472b1d10765ee8bad182627e457291a71821102e01a8148880f070c44a8280812310743c9809083a732d444e9454806b18140e991732a2218dc01a440583ce078c4ea43e78d6a0f9a1f8c0af07db1ad4895929087cf2054371435398c2136407c8cb2869b023ca274329a2a246ba16ec1e926d90b660998c52849f093c35c42ad8fb61f8c37140a398de028c2744243ac2a2f8a0eac61f180505865018c3c80b3124c02c956e82430bac12640f5964203d409081d502c2527464b808f14525b4cbfe846918820bcc0008491090a573c684421b842237320eac12101ea2c84047949d1452325c0f3816110465764b1f96d32ffa342467a846918821ad41799679297222f411b8dcd114e22249c698531a05058607a949d192e023c51481211642341c686816104220754239807d19ea2f0c05786bb184261920eac08f1452079c684975d001a01bc0f686ed0b5a2e746368c0b1a064ee462041619a0e023c51480051b9a5c5432d8c411a1252348d3800132022f0a090cb211976048402a808f1451048665d80f50242341c0b0805910420ab4514949d192e086c0ea807d1785086e07a949d192e01645148b210a7a01f46818bc330a6249cac698692e2a31020b0cd071976342423b84de824332ec07a8b21011e5b4ca4e8121145211a464b81e102c2342424e86412e0e20745e192990d9a03149a68b8704224a9461c93a12da1058607a949d192e023c5148823164201f4bf18bc319ea633c3cf8c4081eb2c8468580f500b228a40b08001043632ec02a82d91a0e122c67a80af00ee325c121939285b30164514881703d215242e38935118601dca058c96843703d40b080010922341c03b8c970486416c10d951882c303d402c8a2902c20ab416c8cf508de576465d42d982c203d41d882ad88d201640b183f081eb03d416c80f508d20584aba40f5811e0ab407a8c96855b023c51482ad008e00340f080011a16342440a931d1642090cc2594bb0d6e33d45e18485269a32ec108805518710ab66858d09102a2c84683808f145207a41568c970486416c8ff84a7117e256ca4596a6855b023c07a4161855a0b74047816101eb03d468642dd855a0b64415816085b3023ca4642ad904e01646838829192e28a40f382431642342ca0588c11262612465d82ad07e234343f9933d0666340cb2a8c0a855b202ca8c85c504370ccc13e825082c334346848c970486023c514931d297633d43f98d0b1032079c1c288bf12b622f44b888c306d62c844168047001a0d3c0b0846908f65d3c65d857d267a340c3a88783039e291436e41cf8daa1efc0db41619032000425396a70b9212143e386651fc503d65148b211a12527468580f51786223c16e80ad188225548998281042207dc18197e081eb4c746858d0901ea0e4c8b182eb06060cdcae28c0b06a6310444f84cd25b231b207ad31d000228a46848d07093e03149a681f701ea0cccb1e816106be04cc46795a7008a0b8c98640f59a165714b8240a3865252bc03b808f043652ac0e786c1069a1bc41f3800507da0c2c61582d9014602cc15680f52b190fb6183807d24090f9e1a382ad1621073ea57917f04364a54350869f00ee0f1424c81f9052a051490a94fb2e3601f40e7838f155218d21a6d4ab078a4694413834c878b617c260434da52a0ca403b82eb011e2084000868d162e3e7c73891c32126102c06883ec86534a54a57917f238609cc98b41d183a24bba173c40715ed0ab67388f9f081a3e6a051d31f055a0da405191cf142e3b12156d31f17f609cc8e7406b80d6108a151d58d11124a3417390cc80db376c0368fae84db101487a425bb1aa43444e284ff316d044e12d81132549096e363992f0d961732127c58f08c5092eb4d8e8084872c8417f8d0a847f32441a78aa68403003c00b8221257d066e9228eb90cea090a0bfc06f2a1903feac687fe81e703ccaec80e281e703ccb9b860901c647648b192a281e74bec85f923901c657d49898013104e215c156821b3199038e071923b247245cc59f95f5001e004400980f30436196c07f8bef17e24bac56040ffa17e086c13c865b313e01dc18591af01fe0f1412791d281ff17bc151825a81e748e4008800f2bea038c3049173247642fc07987930c9e086c13c843304b65d340cd82010dd61b047568eab00b245fc00096352d2e420491b40f3abea038c59f860922e648ec85f80592e6e4bec98987450c4e03cc0bf92a3043603fc98b8001162e46341f38a2513ee6164511417f81c603cc30492fb23ae086c4b340f3a6261894b9b9239002257d459f8609217e1bbc3798279069a096c19480f281c742fc361807d02fe1bbc379823f2e6e48e430493132bea004c8ec834d0c4a09e4be580e3254508fe0bf8487083a106402c8bbf0cae1bcc37784690d86652c03e90bf247657d413c824b048e0f146b68941239601dc81b84d082ff107403e90bf00b205fc241821b0f424b7c91d917308aa2fc413c823f034618b48c68f0b147a28ec1368a0b1d2a26f44e84483a17e))))) (q (q (q (ReplayFast.packedGroup 6 0xd7c096815900021bac25b969713b6037a0acc0a105c604940d28031032a01bc950835f03da0c1cb9898fb0b5a45cc376833700ee0bac023846901e6129415296092b861444631816110260a4c0ac958106fd028602383892bce0694018819503da0c1c03780770dda011c1c4981d174e45cc410857d05d60b8c2d6812f180e0282018c06f0062057401697dc82bb00c402384c501e72084023838900de1d6c36091b708ca45fc1af40a1ad060014b59403180ee49d401881ad008e13140d28d5108b203cc166403180de5f740ae8047098a1b040378e8f014200c40d7415d80ee0c2c02384c50d82069403781ed07864c5c9c281a902ba07442339483283a4d5c25e43c381e65a0c1e141a5834a01bc0f692512ded0f0e16683a988d200b42ac42d1808e0da2167c371059e0b4420340d588fa0ea406a43bb8a4e0f0c1dd83d68ad3127c23d8c12890f1bf41c4445f81465cb221fc00d171e02142584185830a06ec16e438998de09ac0394373904209ac32d8372869b017c6a04333a45a0a52178c72d12ee262c13bc389233d0076243801c84a745cc20f41c5904209ac0e2830705e103fe4bd9374803b117c16680ff2bb200741358a8304a60bac03b80352542526c8d88bf1034616ac659981684a700740a440ff803a052413b80ff04a6108a13bc26b150657641994253806a2fc207fc01d04d62a0c950949b23620b3200ec26b003a604c37c401d82c609ac54186c1095204fc0a08033003a06ac07b80c51e2a03fc37c41ab8df6007200dc033267e006c0d5418d963a1cea06cd163008e036208cd71d0322107a06cc34d1e2e4f9c01a8af52df6036408c88270b92108c13b40d9a7ce00d41a68af501b2166c69e952d0ad2451498f40d98b7e0d3478b93e7006a028cb75818d263e3e6c7cc8e711dea12bc7c9928d01b106369f3803515ea094cb8e8005242e1dbc1a38be2823316fc316843f1ce215a427e859b02320634b8e4119980e3e4c08c8f9a8ad354b4a1b971d07c23e4c7cd8f911f3204e433c42778146330c13b96da8777079c1dd4565883e01ca2acc23500c5154e78287f91e01154602380728a9f01dcabc44059ac23f82047c08f08091076047841c8897023c2254161811e05822a6c08f19b10b8604782e08843023c2104489811e1222192c08f06490f5e04783d68757023c1d542a5811e0a922a5c08f13d1150e047937c8a7b023c2e74539811e2e2a29ac08f13d914ce04796448a63023c4ec452f811e2e52296c08f200914ae047885a843b023c10e4529811e531a050c08f0141149e0478a148a4b023cb144523811e2e6a290c08f1d3d14460478a1e8a1b023c500450b811e271a284c08f13cd141604789ee89c7023c51744b1811e28ca24fc08f13f1126604789c888db023c5044431811e28d21ffc08f14590f663608c7c860b078c182416589322d240b28b46874b182432f415386da054a0adc26b02b50e06a528950821700ac08590c9119a587c4be8fe8841f099c107417f806605fa17dc395247a0f7a17cc7090369026e410826b2932462c909809a857b09ac81f423fa64e3fb211ac077190e04f60478a1905f204f41bd823f263e0bac0478001060e33146638bfb0e5a0af40fc88272d6e0bec11a42bd83ce209c8df81750afa0af465f413d827a330217cc13d07b108fe09e8001047e122c660423f826247bc262413d827a04c4171413d85f2331c17285bf06f62c6c11f905b2a3214fc09e98c926762a8217cc37b0b7e12e466382e507020be453a4381800200b466385bf06f6416c2be838108da2da21c0c62f20b5098639587510a76517a11accc7198a286465e8cbb0a76383a112c469059903861358b6c80e7023c03940db811e5ca2064c5f7004208d2014c3a51d32136c7b6802904ba48cc9938b3b1de900a67388f9f29de136c7b688cb1296231c47e88310afa00a403f80c9084a0e0421880012db60b348c680e121ce09841ff82250cd2111c06d4431887a111c228947b1f250e061d285570ac63e6409c84b0819339c47cf94ef11a2232c4a5884f118e234c1d28e99005217dc7ca8bab00ce51e4218948527da43a400084470aae03240b786d109c616a424f84cf0b7e172c7cd841f23d6146c1c096152f39138e2fb94ef1196252c7ca88d1109e00a446388d31756435c000417780ca17fc0bb8a58897f135c07a44b996322c1ccba8a4f24ed117e13584bf218508fe648823f19dd083e702820e87d7617c2d343998d26404a166c26b0df10a8e3d595d4847f08fcc278aa6836f02b40db8399112e0b344c7426b88be09ac23482a307d5117e051826b08d20a8c271845f0971138ec30826a88db01bc271426ba52a06cc1518d4704d63aac0d98d47054652f2135c26b00021bbc0d9827306ba351c15185051ce23e4c7c88f9f004a17ec2368f9a8a0b06cc0519539263d09ae0d98d4704ea09ac139825d0002028ca9c82a30dde5a3c7c08f8b1efe3d4c76185fb00ca331c643834f14b10a8e27b92f103661a7c35080a30546050c30684f689f701bc1b444f78146052227ac4eb0aa913c6047913689974ad4147435f83da2e0c65b4319811e132a112ca0d063229020e1c8892e820d7c984822524dd054e0a981c289df179410644e9805253d226cc72b26f510fe1b2862d1de910f621e843f0bca53a2197c3e5065e) (ReplayFast.packedGroup 6 0xcb464a852f015e5fe435a83ed0796014c213842912be255c46f88f112a6599422787290781012601895d915ba328c64f8047001a0e6c0468c99065a208cbfe963f186232541b781290eb202bc35a80490ed2326c0aa83ae809300c4023804881ff166c5a5958f2e9e4a1c24290b4814f20343d485890fa6261c4c08971036a1b4c3c14049809203d2046cb09014e321c07f808d0ed600c40fc97fd26ae461465086431d52055c41393192d6e1b24c0281370e322fac18f8bb71f3d055e04680a7006207e48978bf3190e2c24bfe8ca10c860bac9ab83bd065a015407f800d073626e44dd8c9f08962054bfc96fd192a2eec9a682112756129c441888110fe1f9c35886b3116e21644ba89590f06456420780d32cd61804392808521d9029e0468031065a61bc9ab8c95077a055c65095d9193e14bc58480a72a41055e04697fd006104ee8be8bf281ff011c01840a982aa30c41b7832d122e070494580af084a3a7464a408d8062023406e8c9b008e07e40068ca3073602a465080ff31520414af88bf281ff00c4046830b01535d6cbb284ff2139023601880f5008e07e404688232eb65b4cc29976500922d742d4408d86165534018c0a902ae3284018808d02760f62046c157006202a4250800d0be23274650808d065a0d8c0f480ff1932546c390917317e103fe046815700c602a45f9832d193a00c41b1933b01fd02a60ab85f117e632746508031065a0d8c0f480f52f9e1cc4054951b125a3264482827d1f120034819858d021213e20abcb09011a071401840ff994641249a88c9a8153057c018408d865a3274018836302b200c40c7808d049a02d4129408d806203fc65082d9193232741968363193e206c0f480a90b8e24b44538157177606141838bf3186204a40464185801a055c5dd818f215a109407f8ca1193a0cb40188363193e206c0f480a90b8e24bc4ad892b22620f944dc89bb03e60524b898253020a18dc32c865324ba1b7c15686b10d66158464d84350be6328c10a870123ca1a440c28c5b05f622341238f68831f00c407f8ca105b232640ab8bbb0d9a32741968363193e206c0f480a90b8e24b448583bd07a61d5c61885d7060e1d8400d814881ff1dbc0548031193e0cb464e836303d22c2431f85f1078502a601881571776327464f881b065a0d8c0f480a9194209bcbe7813304fa00340e183cf042a51b485688490b8a128c2128c9b0aba24a2054c031065a32741b181590062055c5dd8c9d193e206c196836303d20b6464c853701ea2fcc0548c31025206942e2892d114e0232054c03102ae2eec64e8c9f10360cb41b18131060e5c547a4902f0292088407b8beb001a041408f9369087610dc12d408d96121d641778ba8806301cc643832d1946327423c81e9098a1b04018800d25c224bc8438b0900aa034c06b80a9015a093c5dd4031811a01bc0188148811b32741968c8708f232842a48817161201541bb808d031e4b0c07f80a9015a30c464a86c11776093c006809120e9093e368832d08f226e44dd808516e24a9462d824f194503fe1968c9d190e152423c95b9125e421c0f480d7015a2eec40b92c3192a03fc64f415f865a32741b181e91022328a0abcc9f0d6e0cb4056827b193a206c2a681e9137226ec1eb815712f60f940af82150b8a0b74a5b97f712524bcc96e85f7226622bc8b0898f0c3e00fc045415f83da01bc171814922fe04c405a815f16110f5e64f832d193a11cc0d2c57d034a08520e1ce9302ad049e093940082af1534000408b8ce20194010805b280220f442090a510ea022c0ab8b4082771dbc1378133193a205c1968363029209f4082811f022e003409d83d7192a0f3c4248beb087504eeb89845b028604ecc09902103850f663b785f11f110d8e502801d0a6507be0fc84c703b101262678b09009248ecb6997fd06c6131c0f74363b0a63d2cb34836283df45cc411963f083e5c74bea81ee80932c245f997fd2eb645cc0fc800d021205241ec84cf2d2e3bdc01a95bb0b5254b4002856700910f6600681091e010f5e223815887874974ad687e716cd03fe20883bd01fd0e2e3f394b886ff3a141618e5e86c7105c002435f828641d444441c9839210821a1d44d0a090a8e1a182a2854f09ac22a42a58056133210bc26b07b1075e135921283a309ac37b40eb814603aa0d7c26b14d106a6135893a834708dca09419f8ab642f20cac035123505e61a1821682c30e2c499400b89e6002a09bc13702f1057615d8b0481e7075c21840e9951a144a06fc38901d102d6afa84a100de00d406f865b03da45cc0ec86530f2a1e343768659060e011c0b781ad06c60574000841705c64a84265812d054e3a4c2be8001088e02d4229838b0a2e2934bfd40b5866e0e2407980b482bb06b403780350cb607b48b99697060e5cc43768637008e0e240b7815d088e0b649a682e3254204b41539239002203d425e80f30839057632d804709e10566749800081e7097475882670176498442388d301e65034a3c8f6481e73f1477d82bb1ee1037e04885508143011c048956f09bd02460378077034600c60378077006206948b98821032a011c0f680910b3e13143ad86c101e6067c5c18469025e1a6411888210afa0bac1c480df07d2472a048c1a522e600c40ca857d00de01dc17580470142024495082e30b5a)) (q (ReplayFast.packedGroup 6 0x3e423d84312be20ffa07cc63d15ba0e6c0188385117e256c45e89711e4225843f386b10d66456454c89c1137e347c397872502aa43b42448182818b011c006849f182630542b48c17181e20540aa8589018600c45f58ce88187304c24f8303029a2b945ee8dcf111e11fc5d640a9809202fc0298047001a04146618b33198a030c181814d162230dc2348dcf111e2ef4062873b17f602a40b58ac48187330c02382eb001a00c45a288bd11424c7c5fd91dd059102fe0298049027e07e4bfe96d322e6373c05f814f03be030c06284590452276c588923b000902fe023800d00920c241cd80312eb615f402982eb020a2b745f593f707090256bad8823017d014e024813f104e5adc0298095017f130c26a97ba812b012402997fd008e003403b839b00620bac04a8cbd186e4c7c1be88bd114e4e3403e9948812b0124b5b946b0afa011c0068077073600c40fc931905d604145f5837d118221b40c3814f071e276a029c04930be11a4b5b946b00ee209c2ac89db00a63aa438c903280a70124c2f96b728d611a42ac89db03f24c64413839f07420742024c053104e07e48df814b2c9a51ac097804880a7014c6e784692a9a07e4023814b025e003404a863715c202fc1188cc3198e2ccc1aa81e1072600c452a8bbd2f724d3205fc23117f50256023800d2c9a3c74aa6810503f2351c6dc8393012a00c45f58305117a22844b880bf2df64774b4682c8817f304c5fd8c0d182a2f7417a96488153331c5998cc530f632fa04ad8152eb5014eaa6810503f2011cb69814b029a5d3c097946b094a00342958cc7198a2fec1cd859b2be232fa024c1432f72075c114401980921fc43fa805300321214ba780a9012a28e443d80f90066547a04ac1f90ad6117421b81df0e76025484240a980a60064242974f0b3603d40248823008e00341cd803102920bac20d95c517d63c240848c17181a098460a408d8a762c8a00cc0490fe200641f0808d0152166cba7812b22fe15e2054c5ed0bc6208c0fc80f50e920ecc9508196811b00641f085ed0bc6014c02488230fe2440404680f50e9246d41a98d2d0b9211842b5873b094a2c6c7fa408d8b365d3c08f812b13890066946804910461fc43f9880b008e00341cd81f90062003c00b801903224cacc3c814f02d60bac082862d070a230443681870afa5d3c09585730a0602a4263405383f2011c02983dd204e14f40078019028a166c0914053a3d6012441187f303f2014cba78413011a003c00b801903224cac0b581ef015346bc19494cb0a1d0236029974f082647ac02488230fea1fc440583e30bda023405480f50e920d4a054c5ed0bd65d3c20b8047001a0e6c0fc8031022e4da408f8169138a2fac90b93f500ea063461a90f303be62e446081252aba03fc18d8fef096231dc5e98152811b17b42f180532e9e104c02488230fe231fc8bf812d0aee583c8d940538092166c2e4805303de2d32029c0490b361fc402981ef07c5014e2f185eb0bda48bcaef8011002645fc22095c88093011c0fc9575237e1da407a804900a6023420980a915961d243dd93ad0c5a0d9427340a9aaea07e48df804900a6104c3b480a8811b55d40fc91bf00a6105c3b49173011a2b2c054c19f098e0f8a046d17303f215b4b6e952d0231014e47d856d071d01263b480f5237e55d40fc8047090a11440ee92bb0c5a45cc1b2813880630cb4018808d19322c24023800d07360124643805500a6316c09b80bf2ffa328c61881290152166c07a86e707b632541d88add027502a601880bf2da611a4bfe8049190e0cb441181370afa014c023800d073607e4584808d1936356c0548c950762327c56e96fd177642b4a4496c302da088c83f8c04817f04dc2be8031008e02fc2cd8c9b02ae0fac2458469015232520abc0310092321c6508b090c86011c029862d0cca0d947cf413780622c240248c87011a3264bad8ca10c861504b5b86651fb902fe07a808d193201246438ca10a821d44584864300a6316c0188047001a328c24a880d12de0a8a029cbf300a6327c1968b090092321c02a8031008e00341cd81f9011a3264b5b931930be15f464a8469015e0efc8d5885110a623b44a9844f0fba1f8c0548c9b02ea03d43998ca281530124643808d19320efc19680af161201540188047001a0e6c8d5885111da113c3f6885511b605541da81c10252147c61892632ffa190c6504053817e014c0548c9a817f2fcc58480310be20bbcbfe8c30815301246438b090c821b4419680550062011c006839b011a326405f97fd2da6328c56e8c311b9e4d04b7e812916e22eec9a68247042202a443e823c817f01246438b090c821b440468c99194219942a08fdc80a705ac0248c87161219043688031008e00341cd81f9065a2b745f598a12dfa32545dd80c5269a62e40ef8dbf13063e7c21983688093023464c80491942014c07a84950a7655f2029cb090062576464f8049194218fc0468c990ea22b74651832d00a6166cba78469090a325405786b507da2af42128955250e0b4c62d4053811a32640248ca10ea200c4aec8c9f065a014c24280bf18625ac42468129177615bc35b8256817f00c40298131090a58fc3fa84a903f2556c63f8011017e06aa029cca319361ea401880472bfe2c24aec8c9f0092328431f8add001a0e6c0468c991372) (q (ReplayFast.packedGroup 6 0x163c0cd402da45a3fb2005d23b0005001e60c8fb307ca000c22481711fd1000e0a4800301d63fa2001d1730af618dc7d981491d06000c38b80071ef6136c79e80052749001e8b9857b1f663c1c0018eed1fd9000e8b9995b0af63ecc78397c9118e20c4001839502923a0c01180071b9a0144a8984db1daa0a747bd820501da20bc69f80671eca3f0c9fa802c800f45cccad857b1f663c1cbe488d1108a3a0c01180071e7a00fc13640078e4245cccad857b1f663c1cbe488d1109e211446390a51d06008ca89823f1daa0974a0c805b00163ef40038fe52b1a403c13d8fa104ce3d9492c8bfd12e611147e14003a2e615ec7d981491e0e011426d8f7b00063b54a8992511fda0a947d0400382923a0c8b9804509b63deccad857b1f663c1cbe488d1109e01240328f651dda08fc12e8267000605ec7d040499e0e45cc7d98e830046021c12e8eed047d01168b9995b0af618dc7d98e831e7a0014ac3402d80ce3f0cbc98fbc803b18cc8a386f480375a5c07a4017803645cc03b803105d60074048800d17d60e6c1be88bd1172229c8998017104201f40d7802d098a0af4360860901c61e34c958364805b006c18382eb076200640fc8139028a276c0928b1116662ef40fa8c36802f006c00b80190529005e00d8063012245cc1758017009200b41fb86092e6e0d5c17083c70096655a016c03100360bac1668469027a5a04025401d803645cc03b801d2bb200b4022804917e200d490b941d2c5e184c070841f2aca47ac8d74049ab8a1d1c2d582511fcd0116aec801d00360bac32d8373038a037c748402d803645cc03b80b504fa07b403784a1104207440ec9190803701dc24b802d07ca116c00b80450036196c2f8404584d61b447378f851f023e34337814e8037116c016841f005a2c2c22d8053082e0134b8981cb003500b6c09801708b62c2c02484c500a60fd4022812308d208d403a809b1cde111c016826b0da239cc7418e771cae0c941af806b0871026e04f968280eb014c00b8b0b0092131402283f508b601d404f80da80eb604c585958d00ea005c02484c5008a048c018805308d208d422d826b03ae0c94b40818b00aa0bfc258407580a611a400b8b0b00921314022823508b6604cb54404980a61244024814880a7116c02998130845014e00b8b0b1df20f1200bc01700a6604a00bc05301fa005c22d8143085654ba00bc053002e007407e821700ea050c05c80ab01365c246608cc50a7e0a6a07ec017003a351c00b86c103a20b344148821002e5c2400e846901fa08d4b46995281fb02e4b4140db88d2054a05cc01708a20b3203ac45b00a7005c360805300ea20840e8407580a608940318017003a08d4000845100a65c249ab83c7002e00740298091042e5c24175804b877600c4a8c8b2709c60154025405380ea014c570801708a2007423489db0ab101d602986f30c9e1e3432a8161002248e2029c01700a620840b14053802e007436083f7247603f200bc0b9087a42d400b84db2b1e6384016826b04f201dc02980b506c9014e05c8077005a42d4c70826b04f2005c26d8379087a074409d88210941005ec70828b002e01d429284ef0881005e05c8017088245cc02984c501b62fc4640941c81b713141f2801708821794106800f216a638406d84cb22e600b413586d1027d036e26280b9002e11042f2820d001e10f42f5807722e6158c8199145016a16aa029c0b9002e11042f2914b087a1edc82b90b524b601dc8b988270ed20a54aec985f03f24274340869910721d840298ee8802f02e421e91730022005c03c93c12472083439d85e30bce4cbc06d84c503f242740cb80f481b74cbc03b91452066158c65980f4817363848b9814306f2604c0ad84c5003703840a183d523da0524912801b045902ae0a19683083e026c58d406b84ba14b421f82ff0061012e01884c51a46330459384e30096190c40c80ad093a30e2025cd232726138a020c0ab01ad00b6afa9513008200b432240418082012c03b830b09420a5405c925100d60d1c31683310a2501ae92882cd22e6012c0358e99075102e605c80412a2645cc28c40b98082012c03b82950942544c17580db04a216ac15384691f3a02e454993110a8a62f4a8c961720a5054eb418234829f0094193413f84a2089a09dc267222904e600c81f9213a5b9a09bc071150904b63b981ce825745bc4b441299c0a0822091c39300ee01ca02fc3550afa57c40bc80ff01f2346c5c68c7500be0d644f240f9901a18fc07c87e70fc65ccc3c140ff95aa087c5928359069903e640686e312b2255c4b8895304ed03166948d2b1a022cb462588150c7e2af43a99562817f2b9424f8c09182a1ad440a8abd07e225644af866f10fe25c44789521017e2f74062874f0ea24c2462140c5a2b2312a05fc81506de1d4c19587830f7e1c0c34d8949039a08ea059c03d007e2e8a054c7792a864dc427a4053aeb60cbc2318806803302fc0548053018a03e4ae2859b01ba5d3c00c89db15c202ca07cc0c500a602a405f80f90b360374ba7801913b62b84474849a81f35b8c3a38404818b014c05480bf0092153c9b1959d28d6610412a4053815202fc029804700920bac08280c501f2153c9b1946b2df503e6006803107362b745f58385118221b407f80f91a3657c469440ff9a3a611469540f98736) (ReplayFast.packedGroup 6 0x48e400980630c12004400790fd00ae189c18383a480af005c38e9009099212f496b8073075654a4259401f809203ac2fe90bf04ba48e400f8011001e018c26d95f50522014c77b8e5f1d763b9c1ef803f118e234446688cb1062211449f894b00ca3bbc1338ef521ca27ec3e485df0cd219bc02b8efb1d7618dc029804901a2032c6b28ac9072e3efc39a83c9102a0fb2032c3df1196252c468884f118e42942fe94f909d251dc9ef8d5d019e22ca031c63700a60124005898508de64c4b9d83950c0242fc07593af1d6209741ef88c711a2232c852884f1296018c72f8ef11dde2dac102870729f213a4a3b93df1aba25ac5d080cf0925018e15d8e6d1b8e05dc7a84053adf6005c30483e5016e1982024d17300c6161c015d1731f6a018c7f585fb00ce00ac779800b09b6014c79f402b8056117c003402b80da0a44024833722e63ed40318feb0bf63c249288f670ce21a347da802b1dae5eb4035806521c60c9c52c87ab02fa4e6483d918880db01247b3820322e63ed40318feb0bf63c240158f7d05663e3c05180070ce201b412e80091dae01ac03290e3064e0a6452c880f0da60bec0be82ec80db01247b38f091efa0acc7c780a3000e45cc7da80631fd617ec9288ed72f5a01ac032830d14b205bc1b3406b9f6a00ac76b888702122a22024cf0900d23df415980491f1d01a613381288093019c8b98fb500c63fac2fd8e85009232a479f40499d0a099c03391731f6a018c7f585fb1e12639ca7984db040e082416f98f9050a00442f298a506460c84035804880cf45cc7da80631fd617ec784802b000a019c0058f7d24a252ac15980ed1f1e3a140348267264a081c10498e705060a1400885e5314a0c8c190806b2d2e042a035c00b02de025a034c0071dae0f7c46383952f5a3d9c08884e880cf018c0028feb09b63e3c11c8e8480c718dc8b98fb51bee3c243048e852a2242fc76b825d080a018c1ef817711a23d9cb4b8863109e099c5078fa280c7001c07582731de50186206861f007e0aa4324405399523a12026c9f51ea1012690e8fe0808b3cdc52b8f3e8087005c039402f86823052016c0171d250026a89827104ea2b4c003802d005e3bccafa84db000a002402187c91659010e77a8f9f1e5a39c40818f9a80132b4c78491731f6a00ac1388ef309b63cfcafa8feb1f460024267837f0b0e068c4c8402fa2e6544c016804304ea001c00484cf04d22b4c12e802f1e121f2477786711dee01140128e5e805f544c016804304ea001c004826904e201240268fb5002e00ac267897d1196252c46388d3214a17fc7b38671005e3f14034944b085e003422385a10a460c62017c017005e04dc02985a11cea0002022c5ff00890136017802d04ea001ca8980430f92019c026825d04e209a40048063012601c400b80070f923d5c2fe80490afa01fc7d380610b4e458c6518add001a0cec84b4063950a05bc0314067a472136c0028aea80c7133c7c0806302561cda031c77d1f5901867ab8fa7000e1f242fe855727dd01361348009005a097413a95130086012400387c9009a0d42029c0712f5604dc9bb859f033a5e9488c80fb1aa217bc09a82ae809b005c2ef86690ce219bc25d8f5907ca01c4221859b00e501265698518808b43844be404384e2010cafa8f9e808745cc31b82711f3658547d18ad31dea00242678e991f2200ac2af800509b63d0c7bf402d84ea001ca898009099e09a41388ad304ba45cca8895f5018e17943b6800b0a2a146401c82a127e200ac2008387118e42940168fa32c2a06247b6402d805a3d9c7be94dd1f8900b62008bb88017473c08a811b1ef90026004802d0086002c2d581930b46184cb92952d0e222f7a016c0f515a600b2021c009191e03d4005861304d209c4569923100da15f42d180e90ac6294c024804500860c3c025404980923d5a025c01718e901160258f6e8087010c0248045061e012e7ba84e11de10116212807f008901267ae84e11ddd0116639846d0906549463592591769010e77b8fab09ae3eb2005c0f515a6002c016d1bd00d9002e004827103f22b4c0a4921501b1002656991bd0035001e7418003245a001c00583cc800f000c5698ed5004200cc0058fe9000e37c48b98fb332b653bc46388cd1192429449f8833005a3e3411c85b918064f4c2ea8f3d0bb6177430d86191f7a01340048fed008a3dec0bf98d50086133c0308f650e6a203c41f80d128460cf43d58244808b00247f6917300163fa47d9802d1f1a08e40018ad31daa00840038c030bba0ad41fe8fde808700247f6800315a63b5401091731f66001c0058fe9005a3e3411c8c030bba00cc0bf820f099e3e8415f8bf68013002c7f491731f6600b47c685b91e7a53bc464883304724f4c7de804d00062b4c76a8021000e300c30c861b0bb617544638899214a00cc6f880092336184c7eb825d100a0a74068804307063e840228f7b01ee200ca6d404585623054078838d06222fcc40e833c8087000c8cd825d0c262b4c76a80331eca0194120919304f60c349ff84d129b61144021402d800600b48b9800b1fd23ecca7788c91066000c0038be11e7a48cc26d8f7b1fbe1c1c12e800700163fa48b98fb329de233449f88d1109e231c852995b00062b4c76a802109d61ce439a82b91f42099c7b284e900ca4f7c06880cf0152)))) (q (q (ReplayFast.packedGroup 6 0x163ca5b40578ede00be3168d37005d00de00080371f61011607b80451e4a13dc003825d2d2e036c03180f4808b011412e94c4808b097485f825d0122125c0519165000e5bec02282cb02624424993923304120b8c01c80eb04ca015c26d8fa506d21bfa02bc4970146001c12e8091008a4c9c9198209007203ac1328307000a01a4b0a8b2a808b0974993825d092e639c8b280a3012203dcb4b80692d16011487e805680d3001424b80a3000e09748b2809101f6011403497ad231e03c48cb4045ad2e4ebc4f880052df6001c7d280fd01e63cfc0228d350abd03ce1d688c91066381c34980f3274a057474240fd9cda4e9479440fbb2be3ed47398fb11dee01a4a038f6e81ef0974919409181220f9476780f72956001c1318f5f04ba01a47bb80fb264e3f8207dc25d22ca3eb477692331e01024607b94ab000e09748b296fb012103de76794d71f36001c12f81a91ebd03ce7848e5f1e0a3bdc078c399213d03ae12e90bf004503a60fc9173198e025400c8145025e08c204ac133012a4272059c0b30081039e45c88af1182216449392e30116263203fc00922d9017e00385ff0002017c36c824b1da62c344f1920880bf000403f952f052e0f94173840900bd01fe000807f00025a2407396d32361039e1f78fb907e639f2035c2330492281a02fc001000e01ac7ee4017802e017a062c0170189030e00b80c281cb005c661408f802e023a071c0171651038600b8b8c81bf005c16d40db802e069a06cc0170a85034600b87d8819f005c27240cb802e1f82063c0170a6902ee00b83428173005c73a40b5802e14a2055c01726d5027e00b8ae88137005c6a24093802e539a048c0172b2501fe00b852080fb005c332407b802e20b203bc01714f901d600b8c4680e7005c6164071802e358a036c0171b9d019e00b8bca80c3005c693405d802e304a01ec01719f900ee00b8d2880473b3c7698e570076008c0028ebd00e2040c4228ed711a226447638067052e3b3400385f700c21dbc255403b89da45cc763402380da3b3472b8ed300e6008c28080f480471c447678e57081a008c6c48ec70bf60e1c466891300763b0c05184db000e4c9c760825d01da20d48e682b71d8a099c75f96392e4a19c43b784fd0aaa3b442c790e28077008c1c388c91066233448988d1108a17ec206877f047229842aa816700ba487440d81e5007600f423e81c702e60b72039cecf1da610340118ed708ae501c76084db1d86116c16082390abe3b1a036d1731d8e0e547698ecf080204149d78387118e233449f88c9106601b476b88d1108a218c418814901de128c7678ed31cae32e40878ec900e2136cac6963d251a4c9c7608195056e3b12038ced3000a3af401f816680db3b3c382877927d65ebc18e8ec11d86117c0038d5509b63af2033c06d1da23b3c6a38e5700ce3b4c20c841500023b242e084ae80cf01b476884dd1a8e395c76780ef051e0034033800108263b2428e84af1972160ca384067802e11a42e080672e9e3482036c507097e3b3a030ce5700c23af2035c0170db20b9c6614067852e00de36c8006803f001c19b80491de6002c2fe87c90586136c75d801f1dce00141328f0500ce459413c837f006e02ec105800100d601b434d83f9129e502442695ee80db3aec01f80bb0bfa5044035c6690cde3bec03d91bd001a61f40d8406780920b0c19b8ef3003e3c1400584db1dce187c00293af0aa6019a01bc0070092002c0c0837f0bfa0b0c26d8ebb1dce02ec00f8f050c3e082c0008553000a019c01b86152d720edc0cc8eff082609647df406780a6300c77b401fa2e6007a031c01708be018c033800700d656541a2806d09024e7443b83691d8a1224006406d802e019c22f800700d656541a2806d1f3642fcb0a406d80d60b44031406b802e018c415910308be019c003949d03fa458c9288017001a122485f845680cf5c4c00b845f000e019c5b8806300d612049ce80a506d2152c7d1801705d60df445c882306d6117c0038b8d172207c485f8f9e80d7019c5b8806317220d24396806b1f4616841b4406b80ce2e44396804908be653407240679722005c22f8007293a12045c6872d217e3fac31f87e080c7005c22f806305d6001c073807322ca01ac29c80011d2601b4a4e848122da2e4439687d100923b5c0f4951b17120f3ca36827d09fe12d4033406d85d6005c29c845f000e039c5b8905b0afa146427d84ac80d7005c22f800701ce01ac0369595068a59c48e289ff01e501b600b806b08be018c00380e705d65274240806d01e61cb42e1800d00de0122036d16d00d645947d6801708be001ca4e8001217e3a4c240806b00e64594036801708be27c41f2800708a23f847678fdd1f821cb43928d29137e18e433782fa80db005c8b290bf0ac901ae031916500d6005c0008e9300e6117c00380e705d642fc2b283cf00da565482d857d24661462036c01701ce01b4a4e84810a7e345a036c0170d26527452d406b802e01cc23490bf0845018e03192331de5018e919801708be001c267804922ca0ee4008846f0f3a01a42408063061a0d9c0b7838105823722033c43f00ce3f9c7ed8779217e3f8a033c2e9001a0e8c2c1808507fd01360268eee80cb098c0bb401180220522031d21f05823bdc75d88871ddd0046b4b801100af145407a4011802e) (q (ReplayFast.packedGroup 6 0x5c092810518fd01863a99121249622a417881b909a50176ba58d2b2e9601840f081ff2e96203c67f8c49015e1ad48ef8b8f00ba55b463b405d8f5658dc4558105242a3452028c72d01f1005602e801500a22fccba58c15182e2034031846900e6121403493630b36302460786b50f5201dc5f3836d15ca18fc195875300d901de00a849f182e01dc034805117e64d8c2cd8c0f268255b45af407780d200540288bf31056440c006406980d203d2039c06901ea00540288bf32b3a0054031846900a22fccba58c1501860e4a036d10917b901a600a806300d21214243805d00a22fccba584cf0e8e11a460a80450726001c175830315ca18fc60b95bd0d223fac06f80be80d300540288bf32e963054034854700ba18f403e8fdc80d300540288bf307265d2c26787471d12153c04f8fea80c70054075805180ba01a460a80a300c60054411805106f6127cbfe91732c7e2fac5ee8c09001a2b9435a82f324da4c041a5406980ba305c036806900a200340518063093e00541a79297118222ec45f88f112a6256c07a8c0d135e26c42c895d509b21f5cc37912118121f8c3d287a7055a1a4404080af089901b6034805d182e028c40c805100c60dac1bd849f002a30345f5800d30de03749418c09181e22e435a87a90b120d849368771036901a660b8051001a0054031805d01461d4440c836b093e0d3c94b88c1117222fc4d789b111e2256c034974f090a302405786b52bc64c8c1f381b50d221a3c04087a50f521132034c49f00d2017494b88c111be21b44d889af11720d3c05184cf0ea220640f3836b002a15f42cd84712242303c34880830f520d84b329809036a1c8c0778ba110b901a63a8876f00a201a403980f500ee14ec4bf8b8101c501a624f806923fe22f44b8806d01ea1d4429d878480db127c03491ff0146308c29d95a315d501a600a805105d605248f7866b00664212031cae500ba127c0f38063182a01f45c09455117a2fec43f805507f5018e24f806323fe230442c80a3117244cc45f895b017222ec4a988af10da22f4453887f103a079c1bd8015008e5b4cbad97fd01d201b42be8bad13622fac5fd8bdd001a1b3423880550c821a44347927f047a52e415681bb037e084410c87e70fa6061c08e80f280c7005417997fd17b901460238015802a127a017c81b0d6e02b4235833901aa21643bf895f3101005600a8bf318220174017975d182d00be0608051005e0bac965402f80a200545f9805d01463044017905a802b305c60881e900ba206c05180450712001c34880150d6e01a4060858f25c2018ca92847312524b7489988af133e26748b0898f0c3e00fc045949d053d01a608080688183017400a86b71822206c0518a47018222544af898f04361b8a00ac0151759030602e8c1112621b148ad402f814a581200ac0152c0a0054362802f014b616c928935e805f606c00ac05d1822456c49a88c3014a2fcc95991ff05d600545c0824d068d00561c48069182201740528bf325660cdc8ad8935118600bc8ff82eb01f61d841008bf3002a2092028c051181500be5ee8c1100ba456c49a88c3014602945f992b320b60bac17a802f13260cdc03483890122091c5f3402f866e305403480511846044c126802e814b305c0348101001a01a496c8c1100ba09ec02880a317ce456c4958953226224a445781e910365c443ea91e5116a4e6404180ed2a8e2184445406981b603c2028c05d008a304407b80510a12456c49a88c300d22fcc0a391fe80d301140288acd18221424267805d00d230542a2863f020e5c12034cd37008a01446088509014a298c19b835b16ca2d643d5935301810146608805101fa2fcc07b805d0146416c081927680a3029407e8bf3182203dc02e849925660cdc0348a6b014607acbac8935118647fc084838900a104265c08a4681fb01a405284cf00ba3044080849914d607a496c8a71293a305453f96070f564d5419b93a905d60c0c537406980d203de267981a81931adc494892f126a44cc843895b1186263c49397510dc203241c2406980ba02940518c1101ee2fcc0f5905b24ee03f4034849902070cdc1ae4069aeb224a489989310d6e497ca60881b2a4a11cc96e9161131e00845448313062a0e740348777060222b49b240fd982201740518bf320b601140a340f7814a011407b85090202126207bc05d1822206c05181e922b64b7407b8101148d03de0228acc814b30442c680f7182a0294a4e8c1103ca0174051975902de01145f9927705ca0cdc10e89b513661d5441240a581ee3054a4e8bad17e603dc60a8c1100ba16340b78389014a14345f98c1103ca0174051858d2eb224d44619296814b4acc19b80a500a303ec02b404180a2010207dc247012103de267816f0b5630442c68c110a8a3f6a079c87305a903c61c4800681731adc4939751046e263a051c49f017211a405180eb829a2fca066d29711860d3c40e836b0b124b4c09683608147619c60a8047103a0dec23a847b08d2305c5fd8c09001a2facc379297181a22f446088bb12e221b44a980a301ea03acba7857d0b3603342478c0e81d711ec5fd9867182a305c023800d08ea3024c378c0d252e22f44b887511172117c1b580070db21b5419a40a38ea21f5cade853b0db21e02048c00904f101a635b80ad06e20b3c0db40638d6e) (ReplayFast.packedGroup 6 0x6e000800d03ee00cc08b801b000a009c03c807300ce1fd41338390803700340008303005900360a491730019000e1818002801b00041818309000707dc0ec92a1021a0172000c00d00060004916879c8003000c037800d22e604143b781b307ca09741758015060e050491684230062001c02180992ad211a400280e30012452c2f3874d00020d1c5f182670036133c00e401b800a001c00d8fdd1cfa076c7d68f371eee0a4c201401b806a22f445f88a112b60b2416297510e0e006c8458947128a245449f8555063a012c82d401b804a3cba000c0050002018c1338be2800705240068015060e000c067800d060e00548b992a1083e222401e80032782004c83b8613000a038c35b8031103a108c23483bd22fe0bac1b5876f068e00d45f188c11172099c1b2809711e21ee43d192bd1e960f440da8af30eb22cc2001d173083e22240028009275e0f940d980030ede006c00f8515004243f44c281d51a6900f6004876f00ce099c02a81ad00ae2f8a006c5f1001900b68a591730bc655ea010c0091bd63e7c1338020804b1de41b8909f074e46643df87c511a2232c2ed861b0c32187c0de884f12961a5c7338ebd1126009401e40219f623b4c7828e8100ca3d8a00ecdb913be0142006c00d1cde00c400481b307ca09740a4922d22e6034420f84691f123e3ca1c8f8b1d8611dc7c0802109d602a4b51905b0a365bd4c53842c801b12840209173083e00541858131006206cc00e80051656003400096a5117a228401681050066452c16285e305224adc040402d80da0a54016401da2e6107c1858131001206cc04182df009e00cc0a0801d00ee016c03088dd06ca0242027c01522e6107c04184db03660a54950917f00f6013c048800b00b23072027c267012e1ff4027405da322489403480050019000602e8000804f09ec013400d84f60032028c27b00a101ae0358000803b0074000408384f65632040d113000101e68f4800080ef5f5c0004073a69e0002036d34d000101a6146800080cf0a1c000406385120002030c0bd0001016e124800080b30a140004055848e0002027d0af0001011e8bf909d03f20462021d173060e63f201fc515183e202496b403d850202b405880868077016425c40198032010a01ac37d296a023a017c03522e648ec0424017a5b20002006c017094200ec0d98017000e2cac0188045000200fc0178375165a079c07183e5008e00344d189a5069e00f2023c1e701c6011c066800c808f11a4ba78b25016a166cc37808d01e900be01f80171656000459383750a7e0eec0718031103a11f401780c922b615f40b2809d27462becb7787c3165900fe00b834706ea038c000801700622074b7788b922661adc4c788c110b202b401d81b3000e0f9402084692552249c010803f00b6211446883df22e63eb2020d17301a100f6056881d14aa5bbc3bf85f70c724c1c6e5927f007e039a01dcc6f00e5005e00b838900e6009e080800d002e009c5938001293a2cac1ba803b01c61adc12e83e5015a11f4596858f25c200f4bfb952508e624a43478083007e016c899883d2b5209fa01dc1e501c61adc1f28375015a11f44c78891112a44cc453893110b22554b8092e108d6035cc40877f0eea26a44d38af90102020c16b80b3024d009e181810127520d6406c4017905655d48df963f08d215f4023800d2e962cac596837500760e4a000c001293a005c0218adb0a0a010400681e1002e2f245e6804f1786019c31f847d00c202245e2813300aa2f04b278026809f019c31f850508fa151403083c2804f019c56d8bcd0c7e00040fb80171792206c282847d008200340f08bb105ee1d4c0448063178a2f0c7a58133242a08ac08b811f00aa2f041e7933d062e621c027802700f2233a02ac50500ce02bca8e89970b060ef44248bc6802f1414020800d03c2019c0008adb2e9620ac5e6863f00aa2ef4b1f80bb17825fe48848bb1002a0bbc00b405580025d2c56d83e500aa01f47404041800201140808b548003028c023806715b6141400080a30062079c40e847b0c8226ac5e789ad001a4a5c1a788bd118222ec260926d10fe21b442c89530d221a3c3f186b300da0104040808300d22b6c282800100aa0f94018807d00ee2f32034d75b002a15f403487d280032ef401880a3179e02940069297117e256c46088f1118631bc0038067103a14140f3836b15b6022c5e0848530de0004b698bc50db22f3417f8751013d022e23a952101160ef431b8252814b011c051c067006214145e78bc92eba003423e812120b6162c2c08bc3014a2f1a04fc1cf03a501de002821100ed022e35a9094802345cc00840858022005203bc2ff275501d61c581d280e7032c003406d80aa034a034c1510e4e4842031c54529aa3a6a030c2fd0029017619b80fb15f501460e48db880971cb439394fe807b21a400a403b81c60c0c00a8af1163e02bc35a91df113e2b54181801501c62bc43a9836f0e5a0d54175825d00762bfc1ac8adb007a029c59281fb01fd00f640a8a7b22be4efa01dd2d915fd005e7fe801526c615f402e8017002a0144415974b1a0203146258abd2b8a223c4af89550ed22f3c89088af1a3e02148838b9125b231e200bd3630afa01740f08075007600f444f87530e5a02bc0258061010a038496c80671bd2084c35d842504ae))) (q (ReplayFast.packedGroup 4 0x1d1c8b8822f099e578479d83e12d064e92004c00b000201f400a845f22e60024071800d08d22cac00b80110e4200c442180751f16078c0f380a10a15006e9a59217045d0066005833300230004008800b00fa005400b91dd1fd5005e000800b01550046005800100fa1662005c00b245a0044205800a8023000400880e50016331c40787210012184ca4e801502924a84018845f000e45cc10682eb060e0dac1a486910d1e003c01094b50da622f445c88a105920b1c0118205002e00640d0863b04ce0bec7c84019860e5274008876f0002268405085e10076185c30e861f012a08bc1f08f30802f1e9417c4011801600042cc91730136024c30280b70be5002e00580010031002e000801b162200548b996970002117c0038011005e006c03f801f00424ebc01580e50ede0974002863b09b62614758800b072a0f7c00b8267118e1c9ca07804c80230054008879c803745cc0294017a1c6177c9b9400d84ba017c01b4001801a48ec000400d829200bc000c00d00de0004a4e80170036003400081f71e3a44240a5812f00660014ba3802700d5006e0068001221200b200bc00d05d6005408280010606006c00e800501c6009c5a88b2b002e01b42988815067e292416481e1114623c48b9841f077a54845978b3522fa2c0200ec02d0019) (q (ReplayFast.packedGroup 3 0xa41214005802a0064950801b0092003c00b8039057645ccb4b802100a6179c2fa845f000e0044009807f008a0c1cab4802b055601a40028f771ef200944c240018002298a015c00131cd009e000814680430004b89401d80020da200dc001264d00660009232802f000485f40118002081a007c001041100360008b7c80170004022804900a62e12004c001018e2dca000c0110016000403e922d2782003c00480050036002c000807d001200141088011245a005c78280150062210c7c5823b0032136c4408f79117e0adc93d96a5296a01c2004c00b000201f48b980171f623a0400893c1001e48b4004934b242e) (ReplayFast.packedGroup 2 0x640108015000252748b9802f0036000c0054001808a45cc00b800f003600642f185e700a600040109697052a011c950909d2da600fc0064001802a117c003801b003201fc00f800f002e45cc022802700425a5c01c8023000a1284000817d0012146400e8f911f36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34442 : (runProg 6 (evenMask 217) (s34442,get4 s34442 0) p34442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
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
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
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
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h68 h76 h82 h84 h88 h90 h102 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34442 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3257 127),(R Z7681 u108 108),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4825 u90 90) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1832,(R Z5545 u90 90),Z1832,Z1832⟩,⟨(R u49 Z2549 49),Z6443,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z249,Z3512,Z249,Z249⟩,⟨(R Z1154 u24 24),(R (R Z5118 u38 38) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2052 u38 38),(R Z5704 u126 126),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2738 113),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3701,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1418 u12 12),(R Z5250 u84 84),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2170,(R (R (R Z5795 u38 38) u102 102) u126 126),Z2170,Z2170⟩,⟨Z2912,(R (R (R Z7090 u24 24) u88 88) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z691,Z3873,Z691,Z691⟩,⟨Z1629,Z5378,Z1629,Z1629⟩,⟨Z2351,(R Z6019 u68 68),Z2351,Z2351⟩,⟨Z3092,(R (R Z7502 u24 24) u88 88),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3295 127),(R Z7726 u108 108),(R u1 Z36 1)⟩,⟨Z960,Z4864,Z960,Z960⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z5568 u90 90),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u49 Z2610 49),Z6563,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3566,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1273,Z5151,Z1273,Z1273⟩,⟨(R Z2082 u102 102),(R (R Z5723 u38 38) u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2792,(R (R Z6843 u68 68) u108 108),Z2792,Z2792⟩⟩,⟨⟨Z503,Z3745,Z503,Z503⟩,⟨Z1481,(R (R (R Z5278 u38 38) u84 84) u102 102),Z1481,Z1481⟩,⟨Z2212,(R (R Z5811 u38 38) u102 102),Z2212,Z2212⟩,⟨Z2965,Z7159,Z2965,Z2965⟩⟩,⟨⟨Z714,(R Z4215 u84 84),Z714,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5408,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2387,(R (R Z6114 u24 24) u88 88),Z2387,Z2387⟩,⟨(R Z3123 u108 108),(R (R Z7520 u24 24) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3353,(R Z7777 u108 108),(R u1 Z92 1)⟩,⟨Z1046,Z4895,Z1046,Z1046⟩,⟨(R Z1920 u102 102),(R (R Z5618 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2666,(R Z6655 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u79 Z343 79),Z3618,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1304,(R Z5177 u126 126),Z1304,Z1304⟩,⟨Z2122,(R (R Z5757 u38 38) u102 102),Z2122,Z2122⟩,⟨(R u127 Z2840 127),(R (R Z6946 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u76 Z603 76),Z3793,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1507,(R Z5299 u84 84),Z1507,Z1507⟩,⟨Z2250,(R Z5834 u126 126),Z2250,Z2250⟩,⟨Z3005,Z7344,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4619 u38 38) u102 102) u126 126),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1782,(R (R Z5473 u38 38) u102 102),Z1782,Z1782⟩,⟨Z2465,(R (R Z6295 u24 24) u88 88),Z2465,Z2465⟩,⟨Z3184,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z194,Z3418,Z194,Z194⟩,⟨Z1085,Z5077,Z1085,Z1085⟩,⟨Z2025,(R Z5662 u126 126),Z2025,Z2025⟩,⟨(R Z2696 u84 84),(R Z6738 u68 68),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3661,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1377,(R (R Z5224 u84 84) u90 90),Z1377,Z1377⟩,⟨Z2145,Z5775,Z2145,Z2145⟩,⟨(R Z2883 u24 24),Z6999,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z648 79),Z3832,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1547 u90 90),(R Z5333 u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2319,(R Z5867 u126 126),Z2319,Z2319⟩,⟨(R u127 Z3051 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4780 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,(R Z5515 u90 90),Z1815,Z1815⟩,⟨(R u49 Z2524 49),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3237 63),(R (R (R Z7560 u24 24) u88 88) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3263 127),Z7690,(R u1 Z9 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R (R Z4840 u38 38) u102 102),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90)⟩,⟨Z1836,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1836,Z1836⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6495,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3521,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1177 u88 88),Z5134,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2063,Z5710,Z2063,Z2063⟩,⟨(R u113 Z2745 113),(R Z6809 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z478,Z3718,Z478,Z478⟩,⟨(R u76 Z1439 76),(R (R (R Z5259 u38 38) u84 84) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2180,(R (R Z5799 u38 38) u102 102),Z2180,Z2180⟩,⟨(R u49 Z2927 49),(R (R Z7094 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z695,Z3877,Z695,Z695⟩,⟨Z1645,(R (R Z5384 u38 38) u102 102),Z1645,Z1645⟩,⟨Z2358,(R (R Z6045 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3099,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3299 127),Z7738,(R u1 Z42 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z4869 u38 38) u102 102),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1886,(R Z5581 u90 90),Z1886,Z1886⟩,⟨(R u113 Z2624 113),Z6587,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z300,Z3578,Z300,Z300⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5156 u126 126),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2096,Z5736,Z2096,Z2096⟩,⟨(R (R Z2803 u102 102) u126 126),(R Z6849 u68 68),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨(R u15 Z531 15),Z3758,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1491,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1491,Z1491⟩,⟨Z2231,(R (R (R Z5815 u38 38) u102 102) u126 126),Z2231,Z2231⟩,⟨Z2976,(R (R Z7307 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨Z718,(R (R Z4251 u84 84) u126 126),Z718,Z718⟩,⟨(R Z1734 u38 38),(R Z5417 u126 126),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2399 u102 102) u126 126),Z6135,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u63 Z3127 63),(R (R Z7524 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3373,Z7793,(R u65 Z128 65)⟩,⟨Z1052,(R Z5060 u84 84),Z1052,Z1052⟩,⟨Z1978,(R (R Z5623 u38 38) u102 102),Z1978,Z1978⟩,⟨Z2671,(R Z6675 u108 108),Z2671,Z2671⟩⟩,⟨⟨Z353,Z3633,Z353,Z353⟩,⟨(R Z1314 u18 18),(R Z5189 u126 126),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2133,Z5761,Z2133,Z2133⟩,⟨(R u127 Z2849 127),(R (R Z6950 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z3810,(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1513,(R (R Z5306 u84 84) u126 126),Z1513,Z1513⟩,⟨Z2259,Z5847,Z2259,Z2259⟩,⟨(R Z3015 u90 90),Z7356,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4754 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1788,(R (R Z5477 u38 38) u102 102),Z1788,Z1788⟩,⟨Z2494,(R (R Z6350 u24 24) u88 88),Z2494,Z2494⟩,⟨Z3195,(R (R (R Z7547 u24 24) u88 88) u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3452,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u82 Z1108 82),(R Z5087 u126 126),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2030,(R Z5671 u126 126),Z2030,Z2030⟩,⟨Z2700,(R (R (R Z6779 u24 24) u68 68) u88 88),Z2700,Z2700⟩⟩,⟨⟨Z406,Z3668,Z406,Z406⟩,⟨Z1393,(R (R Z5232 u84 84) u90 90),Z1393,Z1393⟩,⟨Z2149,Z5780,Z2149,Z2149⟩,⟨Z2888,Z7058,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z659 79),Z3848,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1552 u90 90) u126 126),Z5342,(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨Z2329,(R Z5955 u68 68),Z2329,Z2329⟩,⟨(R u127 Z3062 127),(R Z7448 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4788,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1820,(R Z5524 u90 90),Z1820,Z1820⟩,⟨(R u113 Z2528 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3242 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3267 63),Z7696,(R u65 Z20 65)⟩,⟨Z917,Z4849,Z917,Z917⟩,⟨Z1843,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1843,Z1843⟩,⟨(R u113 Z2575 113),Z6523,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z276,Z3539,Z276,Z276⟩,⟨Z1235,(R (R Z5139 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2073,Z5715,Z2073,Z2073⟩,⟨Z2764,(R Z6826 u68 68),Z2764,Z2764⟩⟩,⟨⟨Z484,Z3727,Z484,Z484⟩,⟨Z1454,(R (R (R Z5268 u38 38) u84 84) u102 102),Z1454,Z1454⟩,⟨(R Z2184 u108 108),(R (R Z5803 u38 38) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2946 113),Z7128,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z705,Z3881,Z705,Z705⟩,⟨(R Z1656 u88 88),(R (R (R Z5389 u38 38) u102 102) u126 126),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2367,Z6067,Z2367,Z2367⟩,⟨Z3110,(R (R Z7512 u24 24) u88 88),Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3318,(R Z7754 u108 108),(R u65 Z68 65)⟩,⟨(R Z969 u81 81),(R (R Z4873 u38 38) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z1896 u38 38),(R (R Z5599 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2635 113),(R Z6611 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3593,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1289,(R (R Z5160 u38 38) u102 102),Z1289,Z1289⟩,⟨Z2108,Z5741,Z2108,Z2108⟩,⟨(R u63 Z2808 63),(R (R Z6864 u68 68) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3762,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1496,(R Z5286 u84 84),Z1496,Z1496⟩,⟨(R Z2238 u108 108),(R Z5822 u126 126),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2981,(R (R Z7311 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨Z722,(R (R (R Z4387 u38 38) u90 90) u102 102),Z722,Z722⟩,⟨Z1753,(R (R Z5434 u38 38) u102 102),Z1753,Z1753⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6151 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3149,(R (R Z7528 u24 24) u88 88),Z3149,Z3149⟩⟩⟩,⟨⟨⟨Z147,Z3392,Z7839,Z147⟩,⟨Z1063,(R (R (R Z5064 u38 38) u84 84) u102 102),Z1063,Z1063⟩,⟨Z2004,Z5638,Z2004,Z2004⟩,⟨Z2679,Z6695,Z2679,Z2679⟩⟩,⟨⟨Z366,Z3641,Z366,Z366⟩,⟨Z1351,(R Z5197 u84 84),Z1351,Z1351⟩,⟨Z2137,Z5766,Z2137,Z2137⟩,⟨Z2859,(R (R Z6955 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z619 15),Z3817,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1517,(R (R Z5312 u84 84) u126 126),Z1517,Z1517⟩,⟨(R Z2266 u12 12),(R Z5852 u126 126),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u63 Z3024 63),(R (R Z7398 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4761,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1797,Z5484,Z1797,Z1797⟩,⟨(R Z2503 u108 108),(R (R Z6363 u24 24) u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3199,(R (R Z7551 u24 24) u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3460,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u82 Z1119 82),(R Z5103 u90 90),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2038,(R (R Z5675 u38 38) u102 102),Z2038,Z2038⟩,⟨(R u49 Z2707 49),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3686,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1398,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1398,Z1398⟩,⟨Z2153,(R Z5785 u126 126),Z2153,Z2153⟩,⟨Z2899,(R (R Z7082 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨Z676,Z3860,Z676,Z676⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5364 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2339,(R Z5987 u68 68),Z2339,Z2339⟩,⟨Z3073,(R (R Z7493 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z787 79),Z4809,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1824,(R Z5532 u90 90),Z1824,Z1824⟩,⟨(R u113 Z2537 113),(R (R Z6393 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3248 127),Z7640,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3271 63),Z7721,(R u65 Z25 65)⟩,⟨Z926,(R (R Z4859 u38 38) u102 102),Z926,Z926⟩,⟨Z1856,(R Z5562 u90 90),Z1856,Z1856⟩,⟨(R u49 Z2595 49),Z6547,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z287,Z3553,Z287,Z287⟩,⟨Z1242,(R Z5147 u126 126),Z1242,Z1242⟩,⟨(R Z2077 u102 102),(R (R Z5719 u38 38) u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R Z2777 u38 38),(R (R Z6834 u68 68) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z492,Z3735,Z492,Z492⟩,⟨Z1471,(R Z5273 u84 84),Z1471,Z1471⟩,⟨(R Z2188 u108 108),(R (R Z5807 u38 38) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2955 113),Z7134,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z709,(R (R Z4153 u38 38) u102 102),Z709,Z709⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5401,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2374 u38 38),(R Z6083 u108 108),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3119,(R (R Z7516 u24 24) u88 88),Z3119,Z3119⟩⟩⟩,⟨⟨⟨Z88,Z3326,(R Z7760 u108 108),Z88⟩,⟨Z990,Z4884,Z990,Z990⟩,⟨Z1913,Z5609,Z1913,Z1913⟩,⟨Z2652,Z6631,Z2652,Z2652⟩⟩,⟨⟨(R u79 Z334 79),Z3614,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1295,(R (R (R Z5164 u38 38) u102 102) u126 126),Z1295,Z1295⟩,⟨Z2113,(R (R Z5753 u38 38) u102 102),Z2113,Z2113⟩,⟨(R u63 Z2824 63),(R Z6882 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3767,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1501,(R Z5294 u84 84),Z1501,Z1501⟩,⟨Z2244,Z5828,Z2244,Z2244⟩,⟨Z2989,(R (R Z7316 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4517 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1762,(R Z5453 u126 126),Z1762,Z1762⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6238 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3165 127),(R (R (R Z7534 u24 24) u88 88) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z164,Z3397,Z7852,Z164⟩,⟨(R Z1074 u81 81),(R Z5069 u84 84),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2010,Z5653,Z2010,Z2010⟩,⟨Z2687,(R Z6718 u68 68),Z2687,Z2687⟩⟩,⟨⟨(R Z379 u24 24),Z3647,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1369,(R Z5212 u84 84),Z1369,Z1369⟩,⟨Z2141,Z5771,Z2141,Z2141⟩,⟨Z2871,Z6969,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z634 15),Z3828,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1528,(R Z5328 u90 90),Z1528,Z1528⟩,⟨Z2300,Z5858,Z2300,Z2300⟩,⟨(R u63 Z3037 63),(R (R Z7403 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4771 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1808,(R Z5505 u126 126),Z1808,Z1808⟩,⟨(R u49 Z2511 49),(R (R Z6373 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3203,(R (R Z7556 u24 24) u88 88),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3501,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1126 u88 88),(R Z5108 u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2048,(R (R (R Z5679 u38 38) u102 102) u126 126),Z2048,Z2048⟩,⟨(R u113 Z2727 113),(R (R (R Z6799 u24 24) u68 68) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3691,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1405,(R (R Z5246 u84 84) u126 126),Z1405,Z1405⟩,⟨Z2159,(R (R Z5791 u38 38) u102 102),Z2159,Z2159⟩,⟨(R Z2908 u88 88),(R (R Z7086 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z685,Z3864,Z685,Z685⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5373 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2345,(R Z6003 u68 68),Z2345,Z2345⟩,⟨Z3085,(R (R Z7498 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1828,(R (R Z5541 u90 90) u126 126),Z1828,Z1828⟩,⟨(R u49 Z2543 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3252 127),Z7649,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3259 127),Z7684,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4828,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1833,(R Z5547 u90 90),Z1833,Z1833⟩,⟨(R u113 Z2568 113),Z6459,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z258,Z3514,Z258,Z258⟩,⟨Z1167,Z5127,Z1167,Z1167⟩,⟨(R Z2053 u38 38),(R Z5706 u126 126),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2739 113),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3703,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1426 76),(R Z5251 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2171,(R (R Z5796 u38 38) u102 102),Z2171,Z2171⟩,⟨(R u49 Z2917 49),(R (R Z7091 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z692,Z3874,Z692,Z692⟩,⟨(R Z1630 u24 24),Z5380,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2352,(R Z6023 u68 68),Z2352,Z2352⟩,⟨Z3093,(R (R Z7503 u24 24) u88 88),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3296 127),Z7731,(R u1 Z37 1)⟩,⟨Z961,Z4866,Z961,Z961⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z5571 u90 90) u126 126),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2621 113),Z6571,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3569,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1274,Z5152,Z1274,Z1274⟩,⟨Z2083,(R (R (R Z5724 u38 38) u102 102) u126 126),Z2083,Z2083⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z6845 u68 68),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R Z510 u90 90),Z3746,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1482,(R (R (R Z5279 u38 38) u84 84) u102 102),Z1482,Z1482⟩,⟨Z2214,(R (R Z5812 u38 38) u102 102),Z2214,Z2214⟩,⟨Z2966,Z7162,Z2966,Z2966⟩⟩,⟨⟨Z715,(R (R (R Z4217 u38 38) u84 84) u102 102),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5411 u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R Z6115 u24 24) u88 88),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨Z3124,(R (R Z7521 u24 24) u88 88),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3357,Z7779,(R u1 Z104 1)⟩,⟨Z1048,Z4896,Z1048,Z1048⟩,⟨(R Z1922 u102 102),(R (R Z5619 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2667,Z6659,Z2667,Z2667⟩⟩,⟨⟨(R u79 Z344 79),Z3619,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1307,Z5178,Z1307,Z1307⟩,⟨Z2128,(R (R Z5758 u38 38) u102 102),Z2128,Z2128⟩,⟨(R u127 Z2841 127),(R (R Z6947 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z3794,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1510,(R Z5301 u84 84),Z1510,Z1510⟩,⟨Z2253,Z5839,Z2253,Z2253⟩,⟨(R Z3012 u126 126),Z7346,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u15 Z741 15),Z4636,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1783,(R (R Z5474 u38 38) u102 102),Z1783,Z1783⟩,⟨Z2477,Z6311,Z2477,Z2477⟩,⟨Z3185,(R (R Z7544 u24 24) u88 88),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3420,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1086,(R (R Z5079 u38 38) u102 102),Z1086,Z1086⟩,⟨Z2027,(R (R Z5663 u38 38) u102 102),Z2027,Z2027⟩,⟨(R Z2697 u84 84),(R Z6739 u68 68),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R Z403 u88 88),Z3663,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1388,(R (R Z5225 u84 84) u90 90),Z1388,Z1388⟩,⟨Z2146,Z5777,Z2146,Z2146⟩,⟨(R Z2884 u24 24),(R Z7029 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z656 79),Z3842,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1548 u90 90) u126 126),(R Z5336 u90 90),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨Z2326,Z5869,Z2326,Z2326⟩,⟨(R u127 Z3056 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4782 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,(R Z5521 u90 90),Z1817,Z1817⟩,⟨(R u113 Z2525 113),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3238 63),(R (R Z7561 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3264,Z7691,(R u1 Z12 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u84 84),Z4842,(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨Z1837,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1837,Z1837⟩,⟨(R u113 Z2572 113),Z6507,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3524,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1179 u88 88),Z5136,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2064,Z5711,Z2064,Z2064⟩,⟨Z2750,(R (R Z6813 u68 68) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R Z481 u12 12),Z3719,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5261 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2181,(R (R Z5800 u38 38) u102 102),Z2181,Z2181⟩,⟨(R u49 Z2932 49),Z7118,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z702,Z3878,Z702,Z702⟩,⟨(R Z1653 u88 88),(R (R Z5386 u38 38) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2360,(R (R Z6046 u24 24) u88 88),Z2360,Z2360⟩,⟨Z3101,(R (R Z7509 u24 24) u88 88),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3300 127),Z7740,(R u1 Z44 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z4870 u38 38) u102 102),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z1892 u38 38),(R (R Z5583 u90 90) u126 126),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2632 113),Z6591,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3579,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5157 u38 38) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2104,(R Z5737 u126 126),Z2104,Z2104⟩,⟨(R (R Z2804 u102 102) u126 126),(R (R Z6851 u68 68) u108 108),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R Z536 u12 12),Z3759,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1492,(R (R (R Z5283 u38 38) u84 84) u102 102),Z1492,Z1492⟩,⟨Z2235,(R (R (R Z5816 u38 38) u102 102) u126 126),Z2235,Z2235⟩,⟨Z2977,(R (R Z7308 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨Z719,(R (R Z4333 u38 38) u102 102),Z719,Z719⟩,⟨(R Z1735 u38 38),(R Z5419 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2400 u102 102) u126 126),Z6139,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨(R u63 Z3128 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3375,Z7795,(R u65 Z129 65)⟩,⟨Z1053,(R Z5061 u84 84),Z1053,Z1053⟩,⟨Z1999,(R (R (R Z5624 u38 38) u102 102) u126 126),Z1999,Z1999⟩,⟨Z2672,(R Z6679 u108 108),Z2672,Z2672⟩⟩,⟨⟨Z354,Z3635,Z354,Z354⟩,⟨Z1341,(R Z5192 u126 126),Z1341,Z1341⟩,⟨Z2134,Z5762,Z2134,Z2134⟩,⟨(R u127 Z2850 127),(R (R Z6952 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z3813,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1514,(R Z5308 u84 84),Z1514,Z1514⟩,⟨Z2263,Z5848,Z2263,Z2263⟩,⟨(R (R Z3016 u90 90) u126 126),Z7361,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z745 79),Z4757,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1789,(R (R Z5478 u38 38) u102 102),Z1789,Z1789⟩,⟨Z2495,(R (R Z6354 u24 24) u88 88),Z2495,Z2495⟩,⟨Z3196,(R (R Z7548 u24 24) u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3455,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u82 Z1109 82),(R Z5088 u90 90),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2035,(R (R Z5672 u38 38) u102 102),Z2035,Z2035⟩,⟨(R u49 Z2701 49),(R Z6780 u68 68),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3670,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1394,(R (R (R Z5234 u84 84) u90 90) u126 126),Z1394,Z1394⟩,⟨Z2150,Z5781,Z2150,Z2150⟩,⟨Z2891,Z7062,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z660 79),Z3854,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5350,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2330,(R Z5959 u68 68),Z2330,Z2330⟩,⟨(R u127 Z3063 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4790 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1821,(R Z5525 u90 90),Z1821,Z1821⟩,⟨(R u113 Z2530 113),(R (R Z6389 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3244 63),(R (R Z7565 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3268 63),Z7698,(R u65 Z21 65)⟩,⟨Z922,(R (R Z4850 u38 38) u102 102),Z922,Z922⟩,⟨Z1845,(R (R (R Z5556 u38 38) u90 90) u102 102),Z1845,Z1845⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6535,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨Z281,Z3540,Z281,Z281⟩,⟨Z1236,Z5141,Z1236,Z1236⟩,⟨Z2074,(R Z5716 u126 126),Z2074,Z2074⟩,⟨Z2768,(R Z6829 u68 68),Z2768,Z2768⟩⟩,⟨⟨(R Z485 u12 12),Z3729,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1455,(R Z5270 u84 84),Z1455,Z1455⟩,⟨(R Z2185 u108 108),(R (R Z5804 u38 38) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2947 113),Z7131,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z706,Z3884,Z706,Z706⟩,⟨(R Z1657 u88 88),Z5397,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2369 u38 38),Z6071,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3112,(R (R Z7513 u24 24) u88 88),Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3320,Z7755,(R u82 (R u65 Z69 65) 82)⟩,⟨Z978,(R (R Z4874 u38 38) u102 102),Z978,Z978⟩,⟨Z1897,Z5601,Z1897,Z1897⟩,⟨(R u113 Z2636 113),Z6615,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3595,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1291,(R (R Z5161 u38 38) u102 102),Z1291,Z1291⟩,⟨Z2109,Z5748,Z2109,Z2109⟩,⟨(R u63 Z2811 63),(R Z6866 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3763,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1497,(R Z5290 u84 84),Z1497,Z1497⟩,⟨(R Z2240 u108 108),Z5823,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2984,(R (R Z7313 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨Z723,(R (R Z4417 u90 90) u126 126),Z723,Z723⟩,⟨(R Z1759 u102 102),Z5439,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6155,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3162 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨Z153,Z3393,(R Z7845 u108 108),Z153⟩,⟨(R Z1070 u81 81),(R Z5066 u84 84),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2006,Z5639,Z2006,Z2006⟩,⟨Z2681,Z6703,Z2681,Z2681⟩⟩,⟨⟨(R Z376 u24 24),Z3642,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1363,(R Z5198 u84 84),Z1363,Z1363⟩,⟨Z2138,Z5768,Z2138,Z2138⟩,⟨Z2860,(R (R Z6956 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z621 15),Z3823,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1518,Z5317,Z1518,Z1518⟩,⟨(R Z2267 u12 12),Z5853,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u63 Z3025 63),(R (R Z7399 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4764,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1798,Z5486,Z1798,Z1798⟩,⟨(R Z2505 u108 108),(R (R Z6367 u24 24) u88 88),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3200,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3464,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z1120 82),(R Z5104 u90 90),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2039,(R (R Z5676 u38 38) u102 102),Z2039,Z2039⟩,⟨(R u49 Z2717 49),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3688,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1399,(R Z5239 u84 84),Z1399,Z1399⟩,⟨Z2154,(R Z5788 u126 126),Z2154,Z2154⟩,⟨Z2902,(R (R Z7083 u24 24) u88 88),Z2902,Z2902⟩⟩,⟨⟨Z678,Z3861,Z678,Z678⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5366,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2342,(R Z5991 u68 68),Z2342,Z2342⟩,⟨Z3074,(R (R Z7494 u24 24) u88 88),Z3074,Z3074⟩⟩,⟨⟨(R u79 Z788 79),(R Z4814 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1825,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1825,Z1825⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6394 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3249 127),Z7642,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 Z3272 63),Z7722,(R u65 Z28 65)⟩,⟨Z935,Z4861,Z935,Z935⟩,⟨(R Z1865 u108 108),(R Z5563 u90 90),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2596 49),(R Z6551 u108 108),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z290,Z3560,Z290,Z290⟩,⟨Z1254,(R (R Z5148 u38 38) u102 102),Z1254,Z1254⟩,⟨(R Z2078 u102 102),(R (R Z5720 u38 38) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R Z2778 u38 38),(R Z6836 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u76 Z496 76),Z3739,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1478,(R Z5275 u84 84),Z1478,Z1478⟩,⟨Z2189,(R (R Z5808 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u113 Z2956 113),Z7136,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z710,(R (R Z4155 u38 38) u102 102),Z710,Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5402 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2375,Z6087,Z2375,Z2375⟩,⟨(R Z3120 u108 108),(R (R (R Z7517 u24 24) u88 88) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3328,(R Z7762 u108 108),(R u1 Z89 1)⟩,⟨(R (R Z992 u18 18) u24 24),Z4887,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1917,Z5610,Z1917,Z1917⟩,⟨Z2654,(R Z6635 u108 108),Z2654,Z2654⟩⟩,⟨⟨(R u79 Z335 79),Z3615,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1298,Z5168,Z1298,Z1298⟩,⟨Z2115,(R (R Z5754 u38 38) u102 102),Z2115,Z2115⟩,⟨(R u63 Z2826 63),(R (R Z6887 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3769,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1503,(R Z5295 u84 84),Z1503,Z1503⟩,⟨Z2245,Z5830,Z2245,Z2245⟩,⟨Z2990,(R (R Z7317 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4519 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1763 u102 102),(R (R Z5455 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6239 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3166 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3399,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1075 u81 81),(R Z5071 u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2015,(R (R Z5654 u38 38) u102 102),Z2015,Z2015⟩,⟨Z2690,(R Z6729 u68 68),Z2690,Z2690⟩⟩,⟨⟨Z383,Z3654,Z383,Z383⟩,⟨Z1371,(R (R (R Z5213 u38 38) u84 84) u102 102),Z1371,Z1371⟩,⟨Z2142,Z5772,Z2142,Z2142⟩,⟨Z2880,Z6986,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z645 79),Z3829,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1529,(R Z5329 u90 90),Z1529,Z1529⟩,⟨Z2303,(R Z5859 u126 126),Z2303,Z2303⟩,⟨(R u127 Z3045 127),(R (R Z7404 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4772 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1812,(R Z5509 u90 90),Z1812,Z1812⟩,⟨(R u49 Z2514 49),(R (R Z6374 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3232 63),(R (R (R Z7557 u24 24) u88 88) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3506,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,(R Z5111 u90 90),Z1129,Z1129⟩,⟨Z2049,Z5683,Z2049,Z2049⟩,⟨(R u113 Z2731 113),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3692,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,(R Z5247 u84 84),Z1407,Z1407⟩,⟨Z2167,(R (R Z5792 u38 38) u102 102),Z2167,Z2167⟩,⟨(R Z2909 u88 88),(R (R Z7087 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z688,Z3866,Z688,Z688⟩,⟨Z1606,Z5374,Z1606,Z1606⟩,⟨Z2347,(R Z6007 u68 68),Z2347,Z2347⟩,⟨Z3086,(R (R Z7499 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z792 79),(R Z4818 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1829,(R (R (R Z5542 u38 38) u90 90) u102 102),Z1829,Z1829⟩,⟨(R u49 Z2544 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3253 127),Z7651,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3260 127),Z7685,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4831,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1834,(R Z5548 u90 90),Z1834,Z1834⟩,⟨(R u113 Z2569 113),(R Z6475 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z261,Z3515,Z261,Z261⟩,⟨Z1168,Z5128,Z1168,Z1168⟩,⟨Z2061,(R Z5707 u126 126),Z2061,Z2061⟩,⟨(R u113 Z2743 113),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z459,Z3710,Z459,Z459⟩,⟨Z1427,(R (R Z5257 u84 84) u126 126),Z1427,Z1427⟩,⟨Z2172,(R (R Z5797 u38 38) u102 102),Z2172,Z2172⟩,⟨(R u49 Z2920 49),(R (R Z7092 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z693,Z3875,Z693,Z693⟩,⟨(R Z1631 u24 24),(R Z5381 u126 126),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2354,Z6031,Z2354,Z2354⟩,⟨Z3094,(R (R Z7504 u24 24) u88 88),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3297 127),Z7734,(R u1 Z39 1)⟩,⟨Z962,(R Z4867 u126 126),Z962,Z962⟩,⟨Z1871,(R Z5573 u90 90),Z1871,Z1871⟩,⟨(R u113 Z2622 113),Z6579,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3572,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1280,Z5153,Z1280,Z1280⟩,⟨Z2084,Z5732,Z2084,Z2084⟩,⟨(R Z2801 u126 126),(R Z6846 u68 68),(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨Z512,Z3747,Z512,Z512⟩,⟨Z1483,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1483,Z1483⟩,⟨Z2229,(R (R (R Z5813 u38 38) u102 102) u126 126),Z2229,Z2229⟩,⟨Z2969,Z7169,Z2969,Z2969⟩⟩,⟨⟨Z716,(R (R (R Z4219 u38 38) u84 84) u102 102),Z716,Z716⟩,⟨Z1712,Z5413,Z1712,Z1712⟩,⟨(R Z2396 u102 102),Z6119,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3125 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3359,(R Z7788 u108 108),(R u65 Z126 65)⟩,⟨Z1049,(R Z4897 u126 126),Z1049,Z1049⟩,⟨Z1923,(R (R Z5621 u38 38) u102 102),Z1923,Z1923⟩,⟨Z2668,Z6663,Z2668,Z2668⟩⟩,⟨⟨(R u79 Z346 79),Z3620,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1309 u18 18),Z5179,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2130,(R (R Z5759 u38 38) u102 102),Z2130,Z2130⟩,⟨(R u127 Z2846 127),(R (R Z6948 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z3797,(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1511,(R (R Z5302 u84 84) u126 126),Z1511,Z1511⟩,⟨Z2254,Z5841,Z2254,Z2254⟩,⟨(R (R Z3013 u90 90) u126 126),Z7347,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z742 79),Z4680,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1786,(R (R Z5475 u38 38) u102 102),Z1786,Z1786⟩,⟨Z2478,Z6323,Z2478,Z2478⟩,⟨Z3188,(R (R Z7545 u24 24) u88 88),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3430,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1096,Z5083,Z1096,Z1096⟩,⟨Z2028,Z5665,Z2028,Z2028⟩,⟨(R Z2698 u84 84),(R Z6745 u68 68),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3665,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1390,(R (R (R (R Z5226 u38 38) u84 84) u90 90) u102 102),Z1390,Z1390⟩,⟨Z2147,(R Z5778 u126 126),Z2147,Z2147⟩,⟨(R Z2885 u24 24),Z7036,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z657 79),Z3843,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1549 u90 90) u126 126),(R (R Z5339 u90 90) u126 126),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨Z2327,(R Z5871 u126 126),Z2327,Z2327⟩,⟨(R u127 Z3057 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4783 u84 84) u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1818,(R Z5522 u90 90),Z1818,Z1818⟩,⟨(R u113 Z2526 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3239 63),(R (R Z7562 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3265 63),(R Z7692 u108 108),(R u1 Z18 1)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),Z4846,(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90)⟩,⟨Z1838,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1838,Z1838⟩,⟨(R u113 Z2573 113),(R Z6515 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3525,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1180 u88 88),(R Z5137 u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2065,Z5712,Z2065,Z2065⟩,⟨Z2753,(R Z6816 u68 68),Z2753,Z2753⟩⟩,⟨⟨(R Z482 u12 12),Z3725,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1447,(R Z5266 u84 84),Z1447,Z1447⟩,⟨Z2182,(R (R (R Z5801 u38 38) u102 102) u126 126),Z2182,Z2182⟩,⟨(R u113 Z2940 113),(R Z7123 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z703,Z3879,Z703,Z703⟩,⟨(R Z1654 u88 88),(R (R Z5387 u38 38) u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2361,(R (R Z6047 u24 24) u88 88),Z2361,Z2361⟩,⟨Z3106,(R (R Z7510 u24 24) u88 88),Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3316 u126 126),(R Z7749 u108 108),(R u65 Z66 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z4871 u38 38) u102 102),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z1893 u38 38),(R (R Z5585 u90 90) u126 126),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2633 113),Z6595,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3581,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5158 u38 38) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2105,Z5738,Z2105,Z2105⟩,⟨(R (R Z2805 u102 102) u126 126),(R Z6853 u68 68),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3760,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1494,(R (R (R (R Z5284 u38 38) u84 84) u102 102) u126 126),Z1494,Z1494⟩,⟨(R Z2236 u108 108),Z5818,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2978,(R (R Z7309 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z720,(R (R Z4335 u38 38) u102 102),Z720,Z720⟩,⟨Z1736,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1736,Z1736⟩,⟨Z2401,Z6143,Z2401,Z2401⟩,⟨(R u63 Z3137 63),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3378,(R Z7833 u108 108),(R u65 Z130 65)⟩,⟨Z1057,(R Z5062 u84 84),Z1057,Z1057⟩,⟨Z2001,Z5628,Z2001,Z2001⟩,⟨Z2673,(R Z6683 u108 108),Z2673,Z2673⟩⟩,⟨⟨Z357,Z3637,Z357,Z357⟩,⟨Z1349,(R (R Z5194 u84 84) u90 90),Z1349,Z1349⟩,⟨Z2135,Z5763,Z2135,Z2135⟩,⟨(R u127 Z2852 127),(R (R Z6953 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z3814,(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1515,(R (R Z5309 u84 84) u126 126),Z1515,Z1515⟩,⟨(R Z2264 u12 12),(R Z5849 u126 126),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3017 u90 90) u126 126),Z7368,(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z746 79),Z4758,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1791,(R (R Z5479 u38 38) u102 102),Z1791,Z1791⟩,⟨(R Z2501 u108 108),(R (R Z6358 u24 24) u88 88),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3197,(R (R Z7549 u24 24) u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3456,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1110,(R (R Z5093 u38 38) u102 102),Z1110,Z1110⟩,⟨Z2036,(R (R Z5673 u38 38) u102 102),Z2036,Z2036⟩,⟨(R u49 Z2705 49),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3680,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1395,(R Z5236 u84 84),Z1395,Z1395⟩,⟨Z2151,(R Z5782 u126 126),Z2151,Z2151⟩,⟨Z2896,Z7067,Z2896,Z2896⟩⟩,⟨⟨Z669,Z3858,Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5352,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2331,(R (R (R Z5974 u24 24) u68 68) u88 88),Z2331,Z2331⟩,⟨Z3068,(R (R Z7490 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4792,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1822,(R Z5528 u90 90),Z1822,Z1822⟩,⟨(R u113 Z2531 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3245 63),(R (R Z7566 u24 24) u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z3269 63),Z7715,(R u65 Z23 65)⟩,⟨Z924,Z4855,Z924,Z924⟩,⟨Z1847,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1847,Z1847⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6539,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨Z284,Z3542,Z284,Z284⟩,⟨Z1238,Z5144,Z1238,Z1238⟩,⟨Z2075,(R (R Z5717 u38 38) u102 102),Z2075,Z2075⟩,⟨Z2775,(R Z6830 u68 68),Z2775,Z2775⟩⟩,⟨⟨(R u76 Z486 76),Z3730,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1456,(R Z5271 u84 84),Z1456,Z1456⟩,⟨(R Z2186 u108 108),(R (R Z5805 u38 38) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2952 113),(R Z7132 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z707,Z3885,Z707,Z707⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5399,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2370 u38 38),Z6075,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3115,(R (R Z7514 u24 24) u88 88),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3324,Z7758,(R u65 Z70 65)⟩,⟨Z979,(R (R (R Z4875 u38 38) u102 102) u126 126),Z979,Z979⟩,⟨Z1911,Z5606,Z1911,Z1911⟩,⟨Z2645,Z6619,Z2645,Z2645⟩⟩,⟨⟨(R u79 Z328 79),Z3596,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1292,(R (R Z5162 u38 38) u102 102),Z1292,Z1292⟩,⟨Z2110,(R Z5749 u126 126),Z2110,Z2110⟩,⟨(R u63 Z2814 63),(R (R Z6875 u68 68) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3764,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,(R (R Z5291 u84 84) u126 126),Z1499,Z1499⟩,⟨Z2241,Z5824,Z2241,Z2241⟩,⟨Z2986,(R (R Z7314 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4419 u90 90) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1760 u102 102),(R (R Z5445 u38 38) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6159,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3163 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z160,Z3394,(R Z7847 u108 108),Z160⟩,⟨(R Z1071 u81 81),(R Z5067 u84 84),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2007,Z5641,Z2007,Z2007⟩,⟨Z2684,(R Z6713 u68 68),Z2684,Z2684⟩⟩,⟨⟨(R Z377 u24 24),Z3644,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1364,(R (R (R Z5199 u38 38) u84 84) u102 102),Z1364,Z1364⟩,⟨Z2139,Z5769,Z2139,Z2139⟩,⟨Z2862,(R (R Z6957 u24 24) u88 88),Z2862,Z2862⟩⟩,⟨⟨(R u15 Z622 15),Z3826,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,(R (R Z5318 u38 38) u102 102),Z1519,Z1519⟩,⟨(R Z2268 u12 12),Z5855,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u63 Z3031 63),(R (R Z7400 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4765,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1799,Z5495,Z1799,Z1799⟩,⟨(R u49 Z2509 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3201,(R (R Z7554 u24 24) u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3465,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u82 Z1121 82),(R Z5105 u90 90),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2040,(R (R Z5677 u38 38) u102 102),Z2040,Z2040⟩,⟨(R u49 Z2718 49),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3689,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1401,(R Z5240 u84 84),Z1401,Z1401⟩,⟨Z2155,(R (R Z5789 u38 38) u102 102),Z2155,Z2155⟩,⟨Z2906,(R (R Z7084 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨Z679,Z3862,Z679,Z679⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5371,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2343,(R Z5995 u68 68),Z2343,Z2343⟩,⟨Z3079,(R (R Z7495 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4815 u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1826,(R Z5535 u90 90),Z1826,Z1826⟩,⟨Z2541,(R (R Z6395 u24 24) u88 88),Z2541,Z2541⟩,⟨(R u127 Z3250 127),Z7646,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u63 Z3273 63),(R Z7724 u108 108),(R (R u65 Z34 65) u81 81)⟩,⟨Z941,Z4862,Z941,Z941⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5565 u90 90) u126 126),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u49 Z2597 49),Z6555,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z294,Z3561,Z294,Z294⟩,⟨Z1259,Z5149,Z1259,Z1259⟩,⟨(R Z2079 u102 102),(R (R Z5721 u38 38) u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R Z2779 u38 38),(R Z6839 u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u76 Z498 76),Z3742,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1479,(R (R Z5276 u84 84) u126 126),Z1479,Z1479⟩,⟨Z2191,(R (R Z5809 u38 38) u102 102),Z2191,Z2191⟩,⟨(R u113 Z2958 113),Z7142,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z712,(R (R Z4197 u84 84) u90 90),Z712,Z712⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5404,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2378,Z6091,Z2378,Z2378⟩,⟨(R Z3121 u108 108),(R (R Z7518 u24 24) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3351,Z7765,(R u1 Z90 1)⟩,⟨(R Z995 u24 24),(R Z4888 u126 126),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z1918 u102 102),Z5613,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2664,Z6639,Z2664,Z2664⟩⟩,⟨⟨(R u79 Z340 79),Z3616,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1300,Z5174,Z1300,Z1300⟩,⟨Z2116,(R (R Z5755 u38 38) u102 102),Z2116,Z2116⟩,⟨(R u127 Z2834 127),(R (R Z6918 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z557 79),Z3773,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1504,(R Z5296 u84 84),Z1504,Z1504⟩,⟨Z2247,(R Z5831 u126 126),Z2247,Z2247⟩,⟨Z2991,(R (R Z7318 u24 24) u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z734 15),Z4576,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1765,(R (R Z5464 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6259,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3175 u126 126),(R (R Z7537 u24 24) u88 88),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3412,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1076,(R (R Z5072 u84 84) u126 126),Z1076,Z1076⟩,⟨Z2016,Z5656,Z2016,Z2016⟩,⟨Z2694,(R Z6730 u68 68),Z2694,Z2694⟩⟩,⟨⟨Z394,Z3656,Z394,Z394⟩,⟨Z1375,(R Z5220 u84 84),Z1375,Z1375⟩,⟨Z2143,(R Z5773 u126 126),Z2143,Z2143⟩,⟨(R Z2881 u24 24),(R Z6987 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z646 79),Z3830,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1534,(R Z5330 u90 90),Z1534,Z1534⟩,⟨Z2317,Z5864,Z2317,Z2317⟩,⟨(R u127 Z3049 127),(R (R Z7405 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4775 u38 38) u84 84) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1813,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1813,Z1813⟩,⟨(R u49 Z2515 49),(R (R Z6375 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3234 63),(R (R (R Z7558 u24 24) u88 88) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z244,Z3508,Z244,Z244⟩,⟨Z1142,(R Z5112 u90 90),Z1142,Z1142⟩,⟨Z2050,Z5693,Z2050,Z2050⟩,⟨(R u113 Z2732 113),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3697,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,(R Z5248 u84 84),Z1409,Z1409⟩,⟨Z2168,(R (R Z5793 u38 38) u102 102),Z2168,Z2168⟩,⟨(R Z2910 u88 88),(R (R Z7088 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z689,Z3868,Z689,Z689⟩,⟨(R Z1627 u24 24),Z5375,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2348,(R (R Z6011 u68 68) u108 108),Z2348,Z2348⟩,⟨Z3087,(R (R Z7500 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z793 79),(R Z4819 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1830,(R Z5543 u90 90),Z1830,Z1830⟩,⟨(R u49 Z2546 49),Z6415,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3254 127),(R Z7673 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3261 127),Z7688,(R u1 Z8 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),Z4834,(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90)⟩,⟨Z1835,(R (R Z5550 u90 90) u126 126),Z1835,Z1835⟩,⟨(R u113 Z2570 113),Z6483,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3517,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1176 u88 88),(R (R Z5129 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2062,(R (R Z5708 u38 38) u102 102),Z2062,Z2062⟩,⟨(R u113 Z2744 113),(R Z6808 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z465,Z3716,Z465,Z465⟩,⟨(R u76 Z1430 76),(R Z5258 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2179,(R (R Z5798 u38 38) u102 102),Z2179,Z2179⟩,⟨(R u49 Z2921 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z694,Z3876,Z694,Z694⟩,⟨Z1644,(R (R Z5383 u38 38) u102 102),Z1644,Z1644⟩,⟨Z2355,Z6043,Z2355,Z2355⟩,⟨Z3096,(R (R Z7505 u24 24) u88 88),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3298 127),(R Z7736 u108 108),(R u1 Z40 1)⟩,⟨Z963,(R (R Z4868 u38 38) u102 102),Z963,Z963⟩,⟨Z1885,(R (R Z5576 u90 90) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2623 113),(R Z6583 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3575,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5155,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2095,Z5733,Z2095,Z2095⟩,⟨(R Z2802 u102 102),(R Z6847 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u15 Z524 15),Z3756,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1490,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1490,Z1490⟩,⟨Z2230,(R (R Z5814 u38 38) u102 102),Z2230,Z2230⟩,⟨Z2972,(R (R Z7293 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨Z717,(R (R Z4249 u84 84) u126 126),Z717,Z717⟩,⟨(R Z1733 u38 38),(R Z5414 u126 126),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2398 u102 102) u126 126),Z6131,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u63 Z3126 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3372,(R Z7790 u108 108),(R u65 Z127 65)⟩,⟨Z1051,(R (R Z5059 u84 84) u90 90),Z1051,Z1051⟩,⟨Z1977,(R (R Z5622 u38 38) u102 102),Z1977,Z1977⟩,⟨Z2670,Z6667,Z2670,Z2670⟩⟩,⟨⟨Z349,Z3632,Z349,Z349⟩,⟨(R Z1310 u18 18),Z5188,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2131,(R (R (R Z5760 u38 38) u102 102) u126 126),Z2131,Z2131⟩,⟨(R u127 Z2847 127),(R (R Z6949 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3799,(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1512,(R Z5303 u84 84),Z1512,Z1512⟩,⟨Z2256,Z5844,Z2256,Z2256⟩,⟨(R (R Z3014 u90 90) u126 126),(R Z7348 u108 108),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4751 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1787,(R (R Z5476 u38 38) u102 102),Z1787,Z1787⟩,⟨Z2479,(R (R Z6349 u24 24) u88 88),Z2479,Z2479⟩,⟨Z3194,(R (R Z7546 u24 24) u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3451,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u82 Z1107 82),Z5084,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2029,Z5670,Z2029,Z2029⟩,⟨(R Z2699 u84 84),(R (R (R Z6765 u24 24) u68 68) u88 88),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3666,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1392,(R (R Z5228 u84 84) u90 90),Z1392,Z1392⟩,⟨Z2148,Z5779,Z2148,Z2148⟩,⟨Z2886,(R (R Z7054 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z658 79),Z3847,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1551 u90 90) u126 126),Z5341,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨Z2328,(R Z5872 u126 126),Z2328,Z2328⟩,⟨(R u127 Z3061 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4785 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1819,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1819,Z1819⟩,⟨(R u113 Z2527 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3241 63),(R (R Z7563 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3266 63),Z7694,(R u65 Z19 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R Z4848 u126 126),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z1841,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1841,Z1841⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6518,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨Z275,Z3536,Z275,Z275⟩,⟨Z1181,Z5138,Z1181,Z1181⟩,⟨Z2066,Z5713,Z2066,Z2066⟩,⟨Z2755,(R Z6819 u68 68),Z2755,Z2755⟩⟩,⟨⟨(R Z483 u12 12),Z3726,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1452,(R (R Z5267 u84 84) u126 126),Z1452,Z1452⟩,⟨(R Z2183 u108 108),(R (R Z5802 u38 38) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2943 113),Z7127,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z704,Z3880,Z704,Z704⟩,⟨Z1655,(R (R Z5388 u38 38) u102 102),Z1655,Z1655⟩,⟨Z2364,Z6063,Z2364,Z2364⟩,⟨Z3108,(R (R Z7511 u24 24) u88 88),Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3317,Z7751,(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z4872 u38 38) u102 102),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z1894 u38 38),Z5598,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2634 113),Z6603,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3589,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1287 u81 81),(R (R Z5159 u38 38) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2107,Z5739,Z2107,Z2107⟩,⟨Z2806,(R Z6855 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3761,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1495,(R Z5285 u84 84),Z1495,Z1495⟩,⟨(R Z2237 u108 108),Z5819,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2980,(R (R Z7310 u24 24) u88 88),Z2980,Z2980⟩⟩,⟨⟨Z721,(R (R (R Z4385 u38 38) u90 90) u102 102),Z721,Z721⟩,⟨(R Z1737 u38 38),(R Z5427 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6147,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3140 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3380,(R Z7836 u108 108),(R Z139 u68 68)⟩,⟨Z1058,(R Z5063 u84 84),Z1058,Z1058⟩,⟨Z2002,Z5636,Z2002,Z2002⟩,⟨Z2678,Z6691,Z2678,Z2678⟩⟩,⟨⟨Z364,Z3639,Z364,Z364⟩,⟨Z1350,(R Z5195 u84 84),Z1350,Z1350⟩,⟨Z2136,Z5764,Z2136,Z2136⟩,⟨Z2855,(R (R (R Z6954 u24 24) u88 88) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z618,Z3816,Z618,Z618⟩,⟨Z1516,(R Z5310 u84 84),Z1516,Z1516⟩,⟨(R Z2265 u12 12),Z5850,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3018,Z7387,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4759 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1796,(R (R (R Z5480 u38 38) u102 102) u126 126),Z1796,Z1796⟩,⟨(R Z2502 u108 108),(R (R Z6362 u24 24) u88 88),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3198,(R (R Z7550 u24 24) u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3458,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1112,(R Z5102 u90 90),Z1112,Z1112⟩,⟨Z2037,(R (R Z5674 u38 38) u102 102),Z2037,Z2037⟩,⟨(R u49 Z2706 49),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3684,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1396,(R Z5237 u84 84),Z1396,Z1396⟩,⟨Z2152,Z5784,Z2152,Z2152⟩,⟨Z2897,(R (R Z7068 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨Z671,Z3859,Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5363,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2338,(R (R (R Z5975 u24 24) u68 68) u88 88),Z2338,Z2338⟩,⟨Z3071,(R (R Z7491 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4804 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1823,(R (R Z5531 u90 90) u126 126),Z1823,Z1823⟩,⟨(R u113 Z2534 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3247 63),(R Z7638 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3270 63),(R Z7718 u108 108),(R u65 Z24 65)⟩,⟨Z925,(R Z4858 u126 126),Z925,Z925⟩,⟨Z1850,(R (R (R (R Z5558 u38 38) u90 90) u102 102) u126 126),Z1850,Z1850⟩,⟨Z2594,Z6543,Z2594,Z2594⟩⟩,⟨⟨Z285,Z3543,Z285,Z285⟩,⟨Z1241,Z5146,Z1241,Z1241⟩,⟨Z2076,(R (R Z5718 u38 38) u102 102),Z2076,Z2076⟩,⟨(R Z2776 u38 38),(R Z6832 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u76 Z489 76),Z3733,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1470,(R Z5272 u84 84),Z1470,Z1470⟩,⟨Z2187,(R (R (R Z5806 u38 38) u102 102) u126 126),Z2187,Z2187⟩,⟨(R u113 Z2953 113),Z7133,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z708,Z3886,Z708,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5400,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2371,Z6079,Z2371,Z2371⟩,⟨(R Z3118 u108 108),(R (R Z7515 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3325,(R Z7759 u108 108),(R u82 (R u65 Z71 65) 82)⟩,⟨Z980,Z4878,Z980,Z980⟩,⟨Z1912,(R (R Z5608 u38 38) u102 102),Z1912,Z1912⟩,⟨Z2647,Z6623,Z2647,Z2647⟩⟩,⟨⟨(R u79 Z331 79),Z3613,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1294,(R (R Z5163 u38 38) u102 102),Z1294,Z1294⟩,⟨Z2112,(R Z5752 u126 126),Z2112,Z2112⟩,⟨(R u63 Z2815 63),(R (R Z6877 u68 68) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3765,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1500,(R Z5292 u84 84),Z1500,Z1500⟩,⟨Z2243,Z5826,Z2243,Z2243⟩,⟨Z2988,(R (R (R Z7315 u24 24) u88 88) u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z730 15),Z4472,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1761 u102 102),Z5450,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6163,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3164 127),(R (R Z7532 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3395,Z7850,(R Z163 u12 12)⟩,⟨(R Z1072 u81 81),(R Z5068 u84 84),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2009,Z5648,Z2009,Z2009⟩,⟨Z2685,(R (R (R Z6717 u24 24) u68 68) u88 88),Z2685,Z2685⟩⟩,⟨⟨(R Z378 u24 24),Z3645,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1366,(R Z5206 u84 84),Z1366,Z1366⟩,⟨Z2140,Z5770,Z2140,Z2140⟩,⟨Z2870,(R (R Z6958 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z630 15),Z3827,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1520,(R Z5327 u90 90),Z1520,Z1520⟩,⟨Z2295,(R Z5856 u126 126),Z2295,Z2295⟩,⟨(R u63 Z3036 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4767 u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1800,Z5504,Z1800,Z1800⟩,⟨(R u49 Z2510 49),(R (R Z6371 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3202,(R (R Z7555 u24 24) u88 88),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3498,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1122,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1122,Z1122⟩,⟨Z2047,(R (R Z5678 u38 38) u102 102),Z2047,Z2047⟩,⟨(R u49 Z2719 49),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3690,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,(R Z5245 u84 84),Z1403,Z1403⟩,⟨Z2156,(R (R Z5790 u38 38) u102 102),Z2156,Z2156⟩,⟨(R Z2907 u88 88),(R (R Z7085 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z682,Z3863,Z682,Z682⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5372 u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2344,(R Z5999 u68 68),Z2344,Z2344⟩,⟨Z3080,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4816 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1827,(R Z5538 u90 90),Z1827,Z1827⟩,⟨(R u49 Z2542 49),(R (R Z6397 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3251 127),(R Z7647 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u63 Z3274 63),(R Z7725 u108 108),Z35⟩,⟨Z943,Z4863,Z943,Z943⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5566 u90 90),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u49 Z2598 49),Z6559,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3563,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1260,Z5150,Z1260,Z1260⟩,⟨(R Z2080 u102 102),(R (R Z5722 u38 38) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2783,(R Z6841 u68 68),Z2783,Z2783⟩⟩,⟨⟨(R u76 Z500 76),Z3743,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1480,(R (R (R Z5277 u38 38) u84 84) u102 102),Z1480,Z1480⟩,⟨Z2193,(R (R (R Z5810 u38 38) u102 102) u126 126),Z2193,Z2193⟩,⟨Z2961,(R Z7158 u108 108),Z2961,Z2961⟩⟩,⟨⟨Z713,(R (R Z4199 u84 84) u90 90),Z713,Z713⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5406,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2381,Z6095,Z2381,Z2381⟩,⟨(R Z3122 u108 108),(R (R Z7519 u24 24) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3352,Z7767,(R u1 Z91 1)⟩,⟨Z1023,Z4894,Z1023,Z1023⟩,⟨(R Z1919 u102 102),Z5615,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2665,Z6647,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z341 79),Z3617,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1301,Z5176,Z1301,Z1301⟩,⟨Z2121,(R (R Z5756 u38 38) u102 102),Z2121,Z2121⟩,⟨(R u127 Z2837 127),(R (R Z6932 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z594 76),Z3774,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1506,(R (R Z5297 u84 84) u126 126),Z1506,Z1506⟩,⟨Z2248,Z5833,Z2248,Z2248⟩,⟨Z2994,(R (R Z7319 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4617 u38 38) u102 102) u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1770,Z5471,Z1770,Z1770⟩,⟨Z2454,(R (R Z6294 u24 24) u88 88),Z2454,Z2454⟩,⟨Z3182,(R (R Z7538 u24 24) u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3417,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1084,(R Z5074 u90 90),Z1084,Z1084⟩,⟨Z2024,Z5659,Z2024,Z2024⟩,⟨(R Z2695 u84 84),(R (R (R Z6734 u24 24) u68 68) u88 88),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3658,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1376,(R (R Z5223 u84 84) u90 90),Z1376,Z1376⟩,⟨Z2144,Z5774,Z2144,Z2144⟩,⟨(R Z2882 u24 24),Z6990,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z647 79),Z3831,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1540,(R (R (R Z5331 u38 38) u90 90) u102 102),Z1540,Z1540⟩,⟨Z2318,Z5866,Z2318,Z2318⟩,⟨(R u127 Z3050 127),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4777 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1814,(R Z5514 u90 90),Z1814,Z1814⟩,⟨(R u49 Z2518 49),(R (R Z6379 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3235 63),(R (R (R Z7559 u24 24) u88 88) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z247,Z3510,Z247,Z247⟩,⟨(R Z1153 u24 24),(R (R Z5114 u90 90) u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2051 u38 38),Z5694,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u113 Z2733 113),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3699,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,(R (R (R Z5249 u38 38) u84 84) u102 102),Z1412,Z1412⟩,⟨Z2169,(R (R Z5794 u38 38) u102 102),Z2169,Z2169⟩,⟨(R Z2911 u88 88),(R (R Z7089 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z690,Z3871,Z690,Z690⟩,⟨(R Z1628 u24 24),Z5376,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2349,(R Z6015 u68 68),Z2349,Z2349⟩,⟨Z3091,(R (R Z7501 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z794 79),(R Z4822 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1831,(R Z5544 u90 90),Z1831,Z1831⟩,⟨(R u49 Z2547 49),Z6423,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3256 127),Z7677,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34442 ok34442)
