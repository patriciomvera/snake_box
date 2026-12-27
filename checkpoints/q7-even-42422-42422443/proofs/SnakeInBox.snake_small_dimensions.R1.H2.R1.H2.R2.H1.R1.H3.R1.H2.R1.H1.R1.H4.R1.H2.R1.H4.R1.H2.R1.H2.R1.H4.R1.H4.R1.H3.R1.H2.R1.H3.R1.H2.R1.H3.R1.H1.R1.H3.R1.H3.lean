import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s30934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178845) (lf 7969903275824812474438) (lf 57349)) (node (lf 4362346525) (lf 963856087935942684) (lf 4362346525) (lf 4362346525)) (node (lf 13893198023) (lf 122606687084582) (lf 13893198023) (lf 13893198023)) (node (lf 1990771) (lf 747672307753074696) (lf 1990771) (lf 1990771))) (node (node (lf 84122371432583) (lf 89620398997528) (lf 84122371432583) (lf 84122371432583)) (node (lf 1581231) (lf 918839882200645672) (lf 1581231) (lf 1581231)) (node (lf 9076798002144061571270) (lf 127550328922124) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955257345633878072) (lf 101158828195852) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12013707411) (lf 16644595832) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 786484) (lf 35737953542185) (lf 35737953542185)) (node (lf 794719) (lf 111063492804650) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 9002839851673342902292) (lf 1958079) (lf 1958079))) (node (node (lf 119307817394325) (lf 1116971880478933008) (lf 119307817394325) (lf 119307817394325)) (node (lf 1728707) (lf 131955086458956) (lf 1728707) (lf 1728707)) (node (lf 62129454243881) (lf 1044943978019749958) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506473) (lf 111057922768938) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1597575) (lf 3178857) (lf 1044953868054364248) (lf 1597575)) (node (lf 3557105669) (lf 112160655638556) (lf 3557105669) (lf 3557105669)) (node (lf 1728595) (lf 860285394489851912) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 801715507710803976) (lf 16846315699) (lf 16846315699))) (node (node (lf 111061010333835) (lf 119859854393384) (lf 111061010333835) (lf 111061010333835)) (node (lf 11289920813158069854226) (lf 963882476215304232) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12691900407449987498068) (lf 1004410478975811604) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 136904835801273) (lf 1098986069003108364) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 83418980840616371454885892) (lf 1117010366271782998) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136352328261814) (lf 131948912312372) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892581) (lf 972882534818578482) (lf 1892581) (lf 1892581)) (node (lf 1157563659344281792) (lf 9002983966861419020308) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 3959644179) (lf 819738698689445912) (lf 3959644179) (lf 3959644179)) (node (lf 12027664488512300269574) (lf 14630518874) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136355549880548) (lf 111057922941002) (lf 136355549880548) (lf 136355549880548)) (node (lf 3506487) (lf 7969885250431186681906) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630683653) (lf 3539315) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 927827290783072284) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933972369477) (lf 74774039224328) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028083) (lf 7969885227341442498568) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745239183) (lf 864791194952532022) (lf 11745239183) (lf 11745239183)) (node (lf 11363716797751741530132) (lf 136347495694376) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 120410684874907) (lf 122605479493652) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 127550597431308) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893319) (lf 7084252365015470014480) (lf 10268893319) (lf 10268893319)) (node (lf 16980074653) (lf 1135007169977679926) (lf 16980074653) (lf 16980074653)) (node (lf 7315726437) (lf 1004421476508172344) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 7231952430489609371686) (lf 3244301) (lf 3244301))) (node (node (lf 1946329101) (lf 9150449835259330035736) (lf 1946329101) (lf 1946329101)) (node (lf 99739700883462732043010058) (lf 9150548943038434689100) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429788193594314408012) (lf 1098997069152944216) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3195205) (lf 9002893914660080746552) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786378440712) (lf 105557411659816) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5704818709) (lf 107764957872140) (lf 5704818709) (lf 5704818709)) (node (lf 16577880279) (lf 747678904554258444) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956873) (lf 105564055797824) (lf 9731956873) (lf 9731956873)) (node (lf 7010591510958326464662) (lf 1135002771931267118) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107537437) (lf 1004421475300212774) (lf 6107537437) (lf 6107537437)) (node (lf 1007735) (lf 1098959680723828756) (lf 1007735) (lf 1007735))) (node (node (lf 48930482233353) (lf 864770298930003984) (lf 48930482233353) (lf 48930482233353)) (node (lf 1441187619047669792) (lf 138551351017536) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7986815079) (lf 1004418178778546244) (lf 7986815079) (lf 7986815079)) (node (lf 3473689) (lf 1098969576329019430) (lf 3473689) (lf 3473689))) (node (node (lf 1319063) (lf 1080947480969510936) (lf 1319063) (lf 1319063)) (node (lf 1679437) (lf 119853210615892) (lf 1679437) (lf 1679437)) (node (lf 8855513644349823500462) (lf 882780298318807048) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342667) (lf 9003056044246666379320) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 155655) (lf 3375457) (lf 945866979670638666) (lf 155655)) (node (lf 6509830169) (lf 864776894657495068) (lf 6509830169) (lf 6509830169)) (node (lf 13893165199) (lf 122610042732607) (lf 13893165199) (lf 13893165199)) (node (lf 7986896947) (lf 7969741112153366380552) (lf 7986896947) (lf 7986896947))) (node (node (lf 83572078723204) (lf 864780749122306076) (lf 83572078723204) (lf 83572078723204)) (node (lf 16174669969) (lf 1080969471201902632) (lf 16174669969) (lf 16174669969)) (node (lf 9076798001593970114710) (lf 14966161420) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456473) (lf 1098976173398310924) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013756563) (lf 112163273048140) (lf 12013756563) (lf 12013756563)) (node (lf 66524279119913) (lf 112155823800372) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827035) (lf 127556167467050) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 882786898073387028) (lf 8658067553) (lf 8658067553))) (node (node (lf 101715631349897) (lf 702645110390882328) (lf 101715631349897) (lf 101715631349897)) (node (lf 11953940561512599404548) (lf 13825212494) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108807751488355205487820840) (lf 122608834936902) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359023) (lf 127550597431338) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3342697) (lf 1335443) (lf 1335443)) (node (lf 160535408869380) (lf 119857237147676) (lf 160535408869380) (lf 160535408869380)) (node (lf 102157552558725185994768402) (lf 882810539452432392) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306159701) (lf 7453313342881852227592) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9887797105876965343236) (lf 107214061338670) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1089971177395601554) (lf 1135019264605519912) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 136903762043033) (lf 909808494965243924) (lf 136903762043033) (lf 136903762043033)) (node (lf 9187586568371679461560) (lf 1098987168514752524) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 702645114753925252) (lf 1080983770423492698) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136352328261784) (lf 7527136373262611120182) (lf 136352328261784) (lf 136352328261784)) (node (lf 1876131) (lf 105015306715186) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 801731996492840998) (lf 3252619) (lf 3252619))) (node (node (lf 10537361547) (lf 981868287690702872) (lf 10537361547) (lf 10537361547)) (node (lf 127008023109831) (lf 16107044960) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 1099000918181838922) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 8560262125584258891826) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3342709) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 85768350105628) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7852433491) (lf 105013292728332) (lf 7852433491) (lf 7852433491)) (node (lf 138555110105330) (lf 7969903241739952013320) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 11745222791) (lf 107214598209590) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 11677368366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999919527894007962) (lf 860285396503117862) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846119099) (lf 6567788569145960087572) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 819734300642836496) (lf 14429642899) (lf 14429642899)) (node (lf 2072733) (lf 12483035194) (lf 2072733) (lf 2072733)) (node (lf 7852630117) (lf 122607895412792) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 9002839861568947552294) (lf 3375377) (lf 3375377))) (node (node (lf 87971467575444) (lf 117657945423896) (lf 87971467575444) (lf 87971467575444)) (node (lf 120410416455883) (lf 1117004865827766348) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211023) (lf 127550597431391) (lf 7584211023) (lf 7584211023)) (node (lf 3342661) (lf 9002902921859335503928) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (node (lf 1342130966160039946) (lf 117653515960360) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 48934106587207) (lf 108858027065356) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 945837291111350284) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805715081) (lf 1135012670153392192) (lf 10805715081) (lf 10805715081)) (node (lf 9076653868811560468630) (lf 1116992771199516724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510256157) (lf 122606687453222) (lf 6510256157) (lf 6510256157)) (node (lf 2105591) (lf 7748434233061047418900) (lf 2105591) (lf 2105591))) (node (node (lf 84628054252200188107210772) (lf 9664462864) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1581241) (lf 9150503900445091135552) (lf 1581241) (lf 1581241)) (node (lf 16040927463) (lf 1044942872669577284) (lf 16040927463) (lf 16040927463)) (node (lf 3440927) (lf 1098976173398310954) (lf 3440927) (lf 3440927))) (node (node (lf 1269911) (lf 963853889584152600) (lf 1269911) (lf 1269911)) (node (lf 7315497035) (lf 138546787385428) (lf 7315497035) (lf 7315497035)) (node (lf 13577380161132323242088) (lf 74774038544392) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162451) (lf 7969903274725300846660) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 9002983996548232970314) (lf 1106053)) (node (lf 10805813401) (lf 963856087936040988) (lf 10805813401) (lf 10805813401)) (node (lf 13893214353) (lf 122604673400840) (lf 13893214353) (lf 13893214353)) (node (lf 111830139851395719213236274) (lf 828737101985300488) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1812045835) (lf 89620667432988) (lf 1812045835) (lf 1812045835)) (node (lf 16174817425) (lf 688168) (lf 16174817425) (lf 16174817425)) (node (lf 48934106603545) (lf 860278798225293332) (lf 48934106603545) (lf 48934106603545)) (node (lf 141303956283609) (lf 972878680487821324) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1220629) (lf 117660831105108) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 113255335444532) (lf 66524816023577) (lf 66524816023577)) (node (lf 843877) (lf 134155384815658) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 7969903248337021779988) (lf 8658034753) (lf 8658034753))) (node (node (lf 6789122479188201341064) (lf 864774695634141208) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125358017388738) (lf 786516) (lf 125358017388738) (lf 125358017388738)) (node (lf 13282196226605860028456) (lf 945866985240674378) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3277107) (lf 7748461271151486107698) (lf 3277107) (lf 3277107)))) (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 138548935098396) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605092909203) (lf 1004411577682149384) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528305913909) (lf 828737105475076104) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1171471) (lf 102265520603188) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 119852807913512) (lf 64325255864371) (lf 64325255864371)) (node (lf 136354006220952) (lf 972882532805312532) (lf 136354006220952) (lf 136354006220952)) (node (lf 8389615731) (lf 111057922768908) (lf 8389615731) (lf 8389615731))) (node (node (lf 85771907383428) (lf 136352529055840) (lf 85771907383428) (lf 85771907383428)) (node (lf 12550824091) (lf 12214501430) (lf 12550824091) (lf 12550824091)) (node (lf 1892515) (lf 1099000916571226162) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 1098969576328478758) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 100065759117336) (lf 14698111123) (lf 14698111123)) (node (lf 1035941177349128326) (lf 138554572243056) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943819) (lf 115455969452114) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 9003056040948131495986) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (node (lf 7046766631) (lf 963856088607408156) (lf 7046766631) (lf 7046766631)) (node (lf 64327135158293) (lf 91265840758796) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 945830695786921992) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 13087752250) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 864786791604420654) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510305365) (lf 882810541465698342) (lf 6510305365) (lf 6510305365)) (node (lf 14020102025499227619436) (lf 7969741118750436147220) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1253401) (lf 79171279978512) (lf 1253401) (lf 1253401)) (node (lf 516155) (lf 981886979791339578) (lf 516155) (lf 516155)) (node (lf 958565) (lf 1099000916973879352) (lf 958565) (lf 958565)) (node (lf 3178773) (lf 8560172046994641551398) (lf 3178773) (lf 3178773))) (node (node (lf 221207) (lf 138548666662936) (lf 221207) (lf 221207)) (node (lf 120410282221707) (lf 8043744299713359953998) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194343) (lf 1099005867393450088) (lf 16175194343) (lf 16175194343)) (node (lf 3260743) (lf 7969939296925250109496) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 13087408144) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 864791188308672552) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215052822) (lf 122609103093772) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306077785) (lf 1098959680723648524) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1543675923) (lf 1597524) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813337) (lf 105558753935412) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389304397) (lf 105015306240042) (lf 8389304397) (lf 8389304397)) (node (lf 2056439) (lf 9002812830075578630164) (lf 2056439) (lf 2056439))) (node (node (lf 84122774184073) (lf 918813495263854608) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 981890278326222912) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 122608700719172) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 1044936275599491114) (lf 3195173) (lf 3195173))) (node (node (lf 1237135) (lf 1116976278525444120) (lf 1237135) (lf 1237135)) (node (lf 5167947789) (lf 9150566962934502342742) (lf 5167947789) (lf 5167947789)) (node (lf 1657395039200706664) (lf 6567707497755597504520) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3342675) (lf 8560235113882099269700) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 9002984000946279481426) (lf 1597573)) (node (lf 12953329817) (lf 837755298235498524) (lf 12953329817) (lf 12953329817)) (node (lf 131955221430416) (lf 860278797419986952) (lf 131955221430416) (lf 131955221430416)) (node (lf 16443662515) (lf 74774038790152) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885902347) (lf 13086654504) (lf 2885902347) (lf 2885902347)) (node (lf 63225610018867) (lf 16107044904) (lf 63225610018867) (lf 63225610018867)) (node (lf 66526963769429) (lf 860288693830090772) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641107641) (lf 909834881834975244) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 46732801187861) (lf 13087014996) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184567) (lf 6443139124) (lf 136902151184567) (lf 136902151184567)) (node (lf 942183) (lf 891817741525762098) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 8560235087493820203028) (lf 17249050873) (lf 17249050873))) (node (node (lf 7969822190145161576584) (lf 963853888912687128) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1026932878448541828) (lf 119861129461846) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1117024664621465828) (lf 1004421477716131914) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359031) (lf 9002839868166017318962) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912193109426215) (lf 8043699236229295472668) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1089988771729391762) (lf 1004421473286946824) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 112434676557187077582258228) (lf 7969876220142187741192) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5301723143) (lf 113260637044788) (lf 5301723143) (lf 5301723143)) (node (lf 3825639445) (lf 117654187327528) (lf 3825639445) (lf 3825639445)) (node (lf 6107586635) (lf 1044916484390510612) (lf 6107586635) (lf 6107586635)) (node (lf 8255135803) (lf 1098993765584617484) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 7084234350616960499728) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078618) (lf 138550679928886) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990819) (lf 1004411580903374904) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 7969795171841569341478) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 105563317338136) (lf 1286173) (lf 1286173)) (node (lf 58829979639883) (lf 112156629172300) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129722712141) (lf 1044957723592818776) (lf 62129722712141) (lf 62129722712141)) (node (lf 3506497) (lf 7748515317645549535288) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (node (lf 3825541129) (lf 11677319208) (lf 3825541129) (lf 3825541129)) (node (lf 64327403610181) (lf 97862910623756) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130803) (lf 9002983960264349253640) (lf 16712130803) (lf 16712130803))) (node (node (lf 1224988445433233416) (lf 918839888039215168) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 100617327796375) (lf 138550143057966) (lf 100617327796375) (lf 100617327796375)) (node (lf 6107603021) (lf 909818390569893926) (lf 6107603021) (lf 6107603021)) (node (lf 1056891) (lf 801722100888190996) (lf 1056891) (lf 1056891))) (node (node (lf 18143619751945) (lf 79171280076816) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564859) (lf 119859653066816) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 909834883244310596) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 8560262118987189125158) (lf 3293461) (lf 3293461))) (node (node (lf 778263) (lf 9150503878454858579992) (lf 778263) (lf 778263)) (node (lf 8043708269824413548682) (lf 981902372551442516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943791) (lf 666607512983797768) (lf 16040943791) (lf 16040943791)) (node (lf 3195211) (lf 8560262128882793775160) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9740061023700435124228) (lf 1116982327450206224) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745419407) (lf 864793387331960872) (lf 11745419407) (lf 11745419407)) (node (lf 135804250415303) (lf 118760074313740) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950943288) (lf 972868784883023884) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570256915) (lf 1335392) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023607) (lf 13690830900) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839492374438240485452) (lf 107758515421226) (lf 12839492374438240485452) (lf 12839492374438240485452)) (node (lf 2023663) (lf 7748461254658811691028) (lf 2023663) (lf 2023663))) (node (node (lf 119307280507017) (lf 1080943082922999824) (lf 119307280507017) (lf 119307280507017)) (node (lf 680003) (lf 9298239982621621616704) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 909835982755938374) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 909835981346619434) (lf 3326245) (lf 3326245))) (node (node (lf 1826959) (lf 10469310492) (lf 1826959) (lf 1826959)) (node (lf 13758972100) (lf 1117012562409160794) (lf 13758972100) (lf 13758972100)) (node (lf 17248952553) (lf 7969660047360073564168) (lf 17248952553) (lf 17248952553)) (node (lf 3178841) (lf 9002983993249698086980) (lf 3178841) (lf 3178841)))))) (node (node (node (node (node (lf 90117) (lf 3244381) (lf 9003056051943247773766) (lf 90117)) (node (lf 6509830173) (lf 85768349745180) (lf 6509830173) (lf 6509830173)) (node (lf 16040714443) (lf 122607895044152) (lf 16040714443) (lf 16040714443)) (node (lf 7852679251) (lf 6567788562548890320904) (lf 7852679251) (lf 7852679251))) (node (node (lf 684626317392527492) (lf 89620667072540) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1433745) (lf 927847081589604392) (lf 1433745) (lf 1433745)) (node (lf 8191327264458147414166) (lf 127558314950668) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775554793) (lf 111055640805388) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542169) (lf 16107044916) (lf 35737953542169) (lf 35737953542169)) (node (lf 778331) (lf 122609640030250) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 7748515297854340235284) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 101715094446217) (lf 702645107438092312) (lf 101715094446217) (lf 101715094446217)) (node (lf 1613893) (lf 136353133035596) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 1044957722384859206) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162411) (lf 1098989367538040874) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3211625) (lf 9003056061838852423768) (lf 1204363)) (node (lf 6778429481) (lf 113260167282716) (lf 6778429481) (lf 6778429481)) (node (lf 50033618231379) (lf 1004400582565707784) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 9002812823478508863496) (lf 16309182643) (lf 16309182643))) (node (node (lf 42333143965709) (lf 131954482479144) (lf 42333143965709) (lf 42333143965709)) (node (lf 133603213631667) (lf 981896874993221672) (lf 133603213631667) (lf 133603213631667)) (node (lf 12691792317210438565912) (lf 891794096455729172) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 9445854497302812360920) (lf 972886377069330444) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 83418980840616371656237060) (lf 1135024764781297750) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1116998273120780440) (lf 138546787385396) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925349) (lf 1004421476105519154) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 1044916484659019796) (lf 3162371) (lf 3162371))) (node (node (lf 3959644171) (lf 864774695634239512) (lf 3959644171) (lf 3959644171)) (node (lf 12027736546106338197510) (lf 131956025983066) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 122609103372362) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 9002902918560800620594) (lf 3522871) (lf 3522871)))) (node (node (node (lf 565253) (lf 3178869) (lf 565253) (lf 565253)) (node (lf 819750800901554310) (lf 7896134290838605381660) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327403610195) (lf 122604674187272) (lf 64327403610195) (lf 64327403610195)) (node (lf 139104933028069) (lf 8560181037701221892104) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892722831) (lf 12215148598) (lf 13892722831) (lf 13892722831)) (node (lf 1499191) (lf 138546787385384) (lf 1499191) (lf 1499191)) (node (lf 138003407855771) (lf 1099000914557960212) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 1099005860212703244) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282175639) (lf 702640712344371216) (lf 12282175639) (lf 12282175639)) (node (lf 1581213) (lf 981884780768084022) (lf 1581213) (lf 1581213)) (node (lf 7852597349) (lf 1044940129259290680) (lf 7852597349) (lf 7852597349)) (node (lf 3260685) (lf 7969822193439333613606) (lf 3260685) (lf 3260685))) (node (node (lf 10477894764999764770828) (lf 112160387203096) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 99740291179273090748661770) (lf 981896875395989580) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788191944845590604) (lf 1098997064119607384) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3227973) (lf 7969885253729721565240) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (node (lf 32438747488267) (lf 426024) (lf 32438747488267) (lf 32438747488267)) (node (lf 7852433429) (lf 107758515421196) (lf 7852433429) (lf 7852433429)) (node (lf 16577880247) (lf 801722100888010764) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956873) (lf 105559559266368) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925158) (lf 837769590141796404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389353501) (lf 1044940128051331110) (lf 8389353501) (lf 8389353501)) (node (lf 974959) (lf 6789203541226405904404) (lf 974959) (lf 974959))) (node (node (lf 48932092846089) (lf 864770299735310352) (lf 48932092846089) (lf 48932092846089)) (node (lf 1441222253865320504) (lf 918839882737614912) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7047274567) (lf 972885278027612228) (lf 7047274567) (lf 7047274567)) (node (lf 3490073) (lf 828760191729549354) (lf 3490073) (lf 3490073))) (node (node (lf 1319055) (lf 1116976278525345816) (lf 1319055) (lf 1319055)) (node (lf 5167996997) (lf 1117012562409111636) (lf 5167996997) (lf 5167996997)) (node (lf 1974385) (lf 909801896485683208) (lf 1974385) (lf 1974385)) (node (lf 3359055) (lf 1098979471933669432) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 9002956974950468698186) (lf 155659)) (node (lf 4362346513) (lf 10469408796) (lf 4362346513) (lf 4362346513)) (node (lf 16040714383) (lf 127558314950719) (lf 16040714383) (lf 16040714383)) (node (lf 8255332435) (lf 8560036922513145774088) (lf 8255332435) (lf 8255332435))) (node (node (lf 83572548509830) (lf 89620667334684) (lf 83572548509830) (lf 83572548509830)) (node (lf 1581201) (lf 1135012667535654952) (lf 1581201) (lf 1581201)) (node (lf 1777753) (lf 134153237331980) (lf 1777753) (lf 1777753)) (node (lf 136905775456441) (lf 882806686598234124) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161240211) (lf 113262784577614) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119897) (lf 981896874993221684) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827031) (lf 127558314950698) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 9002893894868871446548) (lf 8658067521) (lf 8658067521))) (node (node (lf 119307817394313) (lf 702645111196188696) (lf 119307817394313) (lf 119307817394313)) (node (lf 11953940565910645915652) (lf 138552290541646) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282160193960349040680) (lf 1098987173548294214) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408175) (lf 1099005860212703274) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (node (lf 1315106070263562244) (lf 10469769244) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 102158438002440724053245970) (lf 882780300131205128) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329415221) (lf 7748461248061741924360) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9887797112474236461066) (lf 100066497314868) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1089973376418857106) (lf 113256140750888) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16644776150) (lf 1004413777510744084) (lf 16644776150) (lf 16644776150)) (node (lf 9445854497302006923448) (lf 945866977925742604) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 702645114753925252) (lf 131952334995552) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1531963) (lf 864791189650931766) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 122607492759602) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 828753594659717158) (lf 3285391) (lf 3285391))) (node (node (lf 12550643867) (lf 83569326587928) (lf 12550643867) (lf 12550643867)) (node (lf 118211393151111) (lf 16643981408) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449960523) (lf 1004421478253002834) (lf 7449960523) (lf 7449960523)) (node (lf 3440955) (lf 972875383295377458) (lf 3440955) (lf 3440955)))) (node (node (node (lf 107762072748165) (lf 3252619) (lf 107762072748165) (lf 107762072748165)) (node (lf 8486322024707295297670) (lf 1116978477548601372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704933397) (lf 81370235961356) (lf 5704933397) (lf 5704933397)) (node (lf 136355885498596) (lf 8560199052099731406856) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 13892706439) (lf 1080963977066709046) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 95663149187118) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331868826) (lf 1004400584578973734) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 9298289549712696230074) (lf 6789149498030877360148) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 864770297587630096) (lf 12282159239) (lf 12282159239)) (node (lf 138551351525532) (lf 138550948364346) (lf 138551351525532) (lf 138551351525532)) (node (lf 7315693637) (lf 1098979471933300792) (lf 7315693637) (lf 7315693637)) (node (lf 3440913) (lf 7453367402570055188518) (lf 3440913) (lf 3440913))) (node (node (lf 270363) (lf 10201333784) (lf 270363) (lf 270363)) (node (lf 129206509478091) (lf 1135019264605683788) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584210991) (lf 127558314983528) (lf 7584210991) (lf 7584210991)) (node (lf 3162439) (lf 7969903268128231079992) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 89619861766160) (lf 13355901063) (lf 13355901063)) (node (lf 1342130966965346314) (lf 119852807651368) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 103367511432038939215151174) (lf 122608834625548) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 972858889278226444) (lf 2039929) (lf 2039929))) (node (node (lf 1187977) (lf 13691543628) (lf 1187977) (lf 1187977)) (node (lf 1515577) (lf 102260219002932) (lf 1515577) (lf 1515577)) (node (lf 8389402701) (lf 1098983323579875366) (lf 8389402701) (lf 8389402701)) (node (lf 2105583) (lf 7969795161945964691476) (lf 2105583) (lf 2105583))) (node (node (lf 84628054252196339615170568) (lf 136349106503696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 17248559289) (lf 927847081992372288) (lf 17248559289) (lf 17248559289)) (node (lf 16577798375) (lf 1044957722250641476) (lf 16577798375) (lf 16577798375)) (node (lf 3490079) (lf 882806686598234154) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 9150548914451132366872) (lf 1269903) (lf 1269903)) (node (lf 5167996941) (lf 1135043453861691476) (lf 5167996941) (lf 5167996941)) (node (lf 1657386792662171752) (lf 1098953083653816328) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3227987) (lf 909834884116725828) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1044946171472969802) (lf 1138821)) (node (lf 10805813393) (lf 981870486713958428) (lf 10805813393) (lf 10805813393)) (node (lf 16174932113) (lf 860268901815189512) (lf 16174932113) (lf 16174932113)) (node (lf 16577896691) (lf 909801896485928968) (lf 16577896691) (lf 16577896691))) (node (node (lf 2885787659) (lf 85768349966364) (lf 2885787659) (lf 2885787659)) (node (lf 131954281660560) (lf 14362001448) (lf 131954281660560) (lf 131954281660560)) (node (lf 66526963769431) (lf 1004393986301149204) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283577) (lf 1044936275599491084) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 29139004497941) (lf 119857706909780) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279021593) (lf 113256140750900) (lf 66524279021593) (lf 66524279021593)) (node (lf 876645) (lf 860288695843356722) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 8560199058696801173524) (lf 8657969249) (lf 8657969249))) (node (node (lf 7969714099905612644488) (lf 10200875032) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 112163408068740) (lf 16107044948) (lf 112163408068740) (lf 112163408068740)) (node (lf 136905372803303) (lf 945866978798223434) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309875) (lf 7969822200036403380274) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 25841275035655) (lf 7600977378459460927516) (lf 25841275035655) (lf 25841275035655)) (node (lf 133605361344659) (lf 909832137216704520) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329169461) (lf 9002839845076273135624) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3154255887) (lf 105564055535668) (lf 3154255887) (lf 3154255887)) (node (lf 3557187605) (lf 6443139112) (lf 3557187605) (lf 3557187605)) (node (lf 136354006220952) (lf 972858889748545556) (lf 136354006220952) (lf 136354006220952)) (node (lf 8389615707) (lf 1098989367538040844) (lf 8389615707) (lf 8389615707))) (node (node (lf 85772108734596) (lf 138549404860512) (lf 85772108734596) (lf 85772108734596)) (node (lf 16845856947) (lf 117659958689846) (lf 16845856947) (lf 16845856947)) (node (lf 1990891) (lf 882810542673657912) (lf 1990891) (lf 1990891)) (node (lf 3457287) (lf 6789203551122010554406) (lf 3457287) (lf 3457287))) (node (node (lf 14698111115) (lf 819738700702728216) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575395639430) (lf 138555109113976) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846250187) (lf 122609640243282) (lf 16846250187) (lf 16846250187)) (node (lf 3408193) (lf 1098976173398786098) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 981870487116922908) (lf 31338833174537) (lf 31338833174537)) (node (lf 5973385285) (lf 122606686879756) (lf 5973385285) (lf 5973385285)) (node (lf 8121147479) (lf 9002956938666584981512) (lf 8121147479) (lf 8121147479))) (node (node (lf 9346855575561) (lf 102265520816186) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669491) (lf 112161863598126) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510305357) (lf 882796792805621798) (lf 6510305357) (lf 6510305357)) (node (lf 16980599029) (lf 8560036929110215540756) (lf 16980599029) (lf 16980599029))) (node (node (lf 13745439023113) (lf 1116971880478474256) (lf 13745439023113) (lf 13745439023113)) (node (lf 516151) (lf 112163071557696) (lf 516151) (lf 516151)) (node (lf 827461) (lf 891820491177246788) (lf 827461) (lf 827461)) (node (lf 3195157) (lf 9002893904764476096550) (lf 3195157) (lf 3195157))) (node (node (lf 221199) (lf 918817892505059352) (lf 221199) (lf 221199)) (node (lf 129207314800843) (lf 963883576398102606) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194319) (lf 134153237332076) (lf 16175194319) (lf 16175194319)) (node (lf 3293511) (lf 8560235107285029503032) (lf 3293511) (lf 3293511)))) (node (node (node (lf 22541666230281) (lf 963859940119330832) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049810471) (lf 12214255656) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441748167) (lf 115461539381260) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077753) (lf 801731996492808204) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422724115) (lf 14362632278) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 105559559241780) (lf 66524279136309) (lf 66524279136309)) (node (lf 5704884253) (lf 105015708942378) (lf 5704884253) (lf 5704884253)) (node (lf 2056431) (lf 7231952420594004721684) (lf 2056431) (lf 2056431))) (node (node (lf 101715094462613) (lf 927820693713305616) (lf 101715094462613) (lf 101715094462613)) (node (lf 565315) (lf 9298140903429819285568) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1098986074036666436) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 1098979471933243434) (lf 3227941) (lf 3227941))) (node (node (lf 1564823) (lf 1134990677303361560) (lf 1564823) (lf 1564823)) (node (lf 59928551661581) (lf 9298140915524447191126) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194345) (lf 6789068426640514777096) (lf 16175194345) (lf 16175194345)) (node (lf 3424599) (lf 9002956971651933814852) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138823) (lf 3260771) (lf 1044950569519480914) (lf 1138823)) (node (lf 864779649611399312) (lf 105563585773596) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 131955221430416) (lf 1004393985495842824) (lf 131955221430416) (lf 131955221430416)) (node (lf 16577880275) (lf 1098953083654062088) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033517067) (lf 107214597963816) (lf 5033517067) (lf 5033517067)) (node (lf 63225878454323) (lf 16643981352) (lf 63225878454323) (lf 63225878454323)) (node (lf 53332287332377) (lf 1004403881905946644) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303956185305) (lf 972885277557686284) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 46732801122309) (lf 131954482479188) (lf 46732801122309) (lf 46732801122309)) (node (lf 136901614297241) (lf 131948912214068) (lf 136901614297241) (lf 136901614297241)) (node (lf 843843) (lf 1004411580500721714) (lf 843843) (lf 843843)) (node (lf 17249050865) (lf 945837292856688660) (lf 17249050865) (lf 17249050865))) (node (node (lf 7969822190145161560200) (lf 83569326489624) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1630279) (lf 14362083414) (lf 1630279) (lf 1630279)) (node (lf 131957033582820) (lf 1044946177043005514) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408183) (lf 7969876243231931924530) (lf 3408183) (lf 3408183)))) (node (node (node (lf 106501) (lf 3482023) (lf 106501) (lf 106501)) (node (lf 10847144907794660253702) (lf 918820092333621276) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1089990970752647314) (lf 1044940126038065160) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 112434528969722038816768052) (lf 8560172030501967134728) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5301985295) (lf 10939433012) (lf 5301985295) (lf 5301985295)) (node (lf 7852204085) (lf 1117010363385823272) (lf 7852204085) (lf 7852204085)) (node (lf 6107586587) (lf 1044957719029415956) (lf 6107586587) (lf 6107586587)) (node (lf 16980599027) (lf 1044953867785797644) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691175955) (lf 684626313834856464) (lf 3691175955) (lf 3691175955)) (node (lf 1581243) (lf 918834385179476022) (lf 1581243) (lf 1581243)) (node (lf 1597603) (lf 1004413779926663224) (lf 1597603) (lf 1597603)) (node (lf 3326217) (lf 8560090982201348735014) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 7527136356769936703512) (lf 15944730714125) (lf 15944730714125)) (node (lf 50033081278475) (lf 1135019264605585484) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930637) (lf 118760074477656) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522881) (lf 7969876246530466807864) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79187223900077411688054791) (lf 3375485) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 7046897705) (lf 95663149137960) (lf 7046897705) (lf 7046897705)) (node (lf 48933972254741) (lf 122607492284428) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 1044909887589253128) (lf 16712130791) (lf 16712130791))) (node (node (lf 1224996691971784716) (lf 927847087293972544) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135801968418983) (lf 918829987938271278) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389353557) (lf 945860936248999974) (lf 8389353557) (lf 8389353557)) (node (lf 1056887) (lf 828743699055067156) (lf 1056887) (lf 1056887))) (node (node (lf 31337759285257) (lf 100065222246416) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564855) (lf 12885688384) (lf 1564855) (lf 1564855)) (node (lf 134155989721284) (lf 1004413780731969604) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326229) (lf 9002983976757023670310) (lf 3326229) (lf 3326229))) (node (node (lf 778255) (lf 963853888913047576) (lf 778255) (lf 778255)) (node (lf 8634004080183119200394) (lf 117654187327572) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911055) (lf 747672307484426248) (lf 16040911055) (lf 16040911055)) (node (lf 3244363) (lf 972878681830260792) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740061028098481635332) (lf 864780748853870616) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040452263) (lf 12482723880) (lf 16040452263) (lf 16040452263)) (node (lf 119311441649815) (lf 118753631862796) (lf 119311441649815) (lf 119311441649815)) (node (lf 113643749955258445950812216) (lf 1044926379994693644) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5570453523) (lf 1597536) (lf 5570453523) (lf 5570453523)) (node (lf 31339772715033) (lf 688180) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839366270349736509468) (lf 122608700391466) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 2023647) (lf 7969822183543728963604) (lf 2023647) (lf 2023647))) (node (node (lf 119309428007063) (lf 1116971880478834704) (lf 119309428007063) (lf 119309428007063)) (node (lf 1614019) (lf 13690896460) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1004413780866187334) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 945866977925742634) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627507527822) (lf 918820090991149084) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695823) (lf 1135026961187078234) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 8559955857719852957704) (lf 17248952553) (lf 17248952553)) (node (lf 3211609) (lf 1044942872938086468) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 548869) (lf 3277149) (lf 1098987168515063878) (lf 548869)) (node (lf 2214797329) (lf 95667980976156) (lf 2214797329) (lf 2214797329)) (node (lf 13893197967) (lf 107764958093380) (lf 13893197967) (lf 13893197967)) (node (lf 7852679219) (lf 6789149491433807593480) (lf 7852679219) (lf 7852679219))) (node (node (lf 684626317392527492) (lf 819744752848519196) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1974447) (lf 105558753935400) (lf 1974447) (lf 1974447)) (node (lf 9076798002144061571222) (lf 12818677772) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554777) (lf 828760191729549324) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12013723795) (lf 112163272949836) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 16643981364) (lf 66524816023605) (lf 66524816023605)) (node (lf 778327) (lf 118760074313770) (lf 778327) (lf 778327)) (node (lf 8658067577) (lf 7969876226739257507860) (lf 8658067577) (lf 8658067577))) (node (node (lf 119307280490633) (lf 7084252369413516525592) (lf 119307280490633) (lf 119307280490633)) (node (lf 11953940565911115702338) (lf 138552156323916) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 66528037642281) (lf 108864469827654) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309867) (lf 1044953867785797674) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3260777) (lf 1098997064119713880) (lf 1335435)) (node (lf 160532187643908) (lf 10469670940) (lf 160532187643908) (lf 160532187643908)) (node (lf 50033618214931) (lf 860288693024784392) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224480056519836713138) (lf 7231952413996934955016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887580933094851559428) (lf 11678277678) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 837769598262853778) (lf 112156629106728) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12691900403601495457816) (lf 1004411578487455764) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 9445854497302812360888) (lf 1044943972181000204) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86321931657363) (lf 119857706958938) (lf 86321931657363) (lf 86321931657363)) (node (lf 136351858475160) (lf 7527109351664846848054) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990885) (lf 1044940128856637490) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 9003056024455457079316) (lf 3187075) (lf 3187075))) (node (node (lf 6107389979) (lf 10200973336) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504384708614) (lf 136354072559706) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8255283307) (lf 1098989372571549770) (lf 8255283307) (lf 8255283307)) (node (lf 3277113) (lf 9002920932959310135346) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10000343173) (lf 3277173) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652258) (lf 963856087936303132) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933972369429) (lf 1098983321566609416) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135043461982863588) (lf 891787500258377736) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222795) (lf 13087719478) (lf 11745222795) (lf 11745222795)) (node (lf 31339772796967) (lf 819750793317351470) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407790235) (lf 105014500868134) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 134148204101644) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429659287) (lf 702640713149677584) (lf 14429659287) (lf 14429659287)) (node (lf 2072769) (lf 105565599039546) (lf 2072769) (lf 2072769)) (node (lf 7047258181) (lf 1044957721445335096) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 8560118003799113007142) (lf 3293453) (lf 3293453))) (node (node (lf 10537361557) (lf 113259898847256) (lf 10537361557) (lf 10537361557)) (node (lf 99740291233316286277107722) (lf 9298140910026889052236) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788193594314358860) (lf 1099000919121363032) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3260741) (lf 8560181064089500958776) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (node (lf 58827831894059) (lf 112155286732840) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327135043605) (lf 122608700391436) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 828743699054886924) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187983) (lf 1080969474624847936) (lf 1187983) (lf 1187983)) (node (lf 9076653869361651925142) (lf 864791188308672564) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510256205) (lf 1044957720237375526) (lf 6510256205) (lf 6510256205)) (node (lf 115457138689183988937637950) (lf 7231925398996240449556) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 84626873552489231146975240) (lf 112159850332176) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11806492703664705568800) (lf 918839883542921280) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 1004421477313478724) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 909824986230177834) (lf 3490077) (lf 3490077))) (node (node (lf 1564833) (lf 1134990677303263256) (lf 1564833) (lf 1564833)) (node (lf 59928551710789) (lf 1135026961187029076) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946281) (lf 972852292208394248) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490127) (lf 7969885260326791331908) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 548883) (lf 3473761) (lf 8560262138778398425162) (lf 548883)) (node (lf 6509830161) (lf 918820090991247388) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 105012487356424) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332403) (lf 747672312182259720) (lf 8255332403) (lf 8255332403))) (node (node (lf 83572548509828) (lf 107212853379100) (lf 83572548509828) (lf 83572548509828)) (node (lf 1974465) (lf 13690830888) (lf 1974465) (lf 1974465)) (node (lf 53332287348821) (lf 134148203995148) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775325369) (lf 909828284765110284) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161436819) (lf 1135020366734786638) (lf 14161436819) (lf 14161436819)) (node (lf 35737953443865) (lf 112156629106740) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 14966161450) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 9002902902068126203924) (lf 8658034801) (lf 8658034801))) (node (node (lf 119309428072601) (lf 83566373699608) (lf 119309428072601) (lf 119309428072601)) (node (lf 97926681115943859833552900) (lf 14362001492) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757368004648) (lf 1098987168514957382) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3506479) (lf 7231952437086679138354) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7158066364012550996100) (lf 3244397) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 160535408967684) (lf 131951865233436) (lf 160535408967684) (lf 160535408967684)) (node (lf 102158438020455122562727954) (lf 1004410478170505224) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 7969822176946659196936) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9887797112474035109892) (lf 100060054863924) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929061901273685835922) (lf 1135020364117164072) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564376728) (lf 945837291984273428) (lf 14564376728) (lf 14564376728)) (node (lf 9445854496202495295672) (lf 972888576092618764) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 85772108734610) (lf 131954482479200) (lf 85772108734610) (lf 85772108734610)) (node (lf 11585104751532957909034) (lf 9150449851752004452406) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990887) (lf 1098976173398417458) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 909818389160345638) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 1116976278525083672) (lf 14698127515) (lf 14698127515)) (node (lf 1035945575865442498) (lf 16912449632) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449960491) (lf 1044950575089516626) (lf 7449960491) (lf 7449960491)) (node (lf 3522875) (lf 9002983983354093436978) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3375481) (lf 1105927) (lf 1105927)) (node (lf 3825541159) (lf 1134992876326518812) (lf 3825541159) (lf 3825541159)) (node (lf 64327135158341) (lf 122605478772748) (lf 64327135158341) (lf 64327135158341)) (node (lf 138554908754148) (lf 909801898767892488) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13892968591) (lf 1135007172595253302) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 95663954493486) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126021967331803290) (lf 860288695038050342) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2072701) (lf 7231871355800711905300) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 9664004112) (lf 14429642887) (lf 14429642887)) (node (lf 1564735) (lf 918836584202731578) (lf 1564735) (lf 1564735)) (node (lf 893029) (lf 1098983324787834936) (lf 893029) (lf 893029)) (node (lf 3457297) (lf 7748515307749944885286) (lf 3457297) (lf 3457297))) (node (node (lf 270359) (lf 131951596797976) (lf 270359) (lf 270359)) (node (lf 113813212455051) (lf 981897974504915022) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449731119) (lf 1099005865245966440) (lf 7449731119) (lf 7449731119)) (node (lf 3211591) (lf 909828287046959160) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 819744752043212816) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380318601226) (lf 6442876968) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 103366625961301253300994070) (lf 111063492804620) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440393833) (lf 1044916484389896204) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319057) (lf 13826023502) (lf 1319057) (lf 1319057)) (node (lf 35737953558581) (lf 12885426228) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510190621) (lf 1098969576328912934) (lf 6510190621) (lf 6510190621)) (node (lf 2105567) (lf 8560090972305744085012) (lf 2105567) (lf 2105567))) (node (node (lf 84628054252200188107210760) (lf 138548129792016) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1581217) (lf 105559559405632) (lf 1581217) (lf 1581217)) (node (lf 15638257863) (lf 107764958199876) (lf 15638257863) (lf 15638257863)) (node (lf 3522847) (lf 909828284765110314) (lf 3522847) (lf 3522847))) (node (node (lf 1564827) (lf 981868288093667352) (lf 1564827) (lf 1564827)) (node (lf 59928551710733) (lf 981902372954128470) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723052) (lf 6124985639985762959368) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3277139) (lf 9002920942854914785348) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 9003056054142271029322) (lf 1204357)) (node (lf 12953329821) (lf 85768349843484) (lf 12953329821) (lf 12953329821)) (node (lf 16107815116) (lf 666607518017028104) (lf 16107815116) (lf 16107815116)) (node (lf 16846332147) (lf 972852292208640008) (lf 16846332147) (lf 16846332147))) (node (node (lf 5033271307) (lf 107212853477404) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 14630469672) (lf 1466419) (lf 1466419)) (node (lf 53332287348761) (lf 122605478952980) (lf 53332287348761) (lf 53332287348761)) (node (lf 136905641238745) (lf 101162317971468) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 46731190542357) (lf 119859854393428) (lf 46731190542357) (lf 46731190542357)) (node (lf 94300641405253634983526424) (lf 117653516222516) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 942181) (lf 882810542271004722) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 9002920916466635718676) (lf 8657969217) (lf 8657969217))) (node (node (lf 7969822190145161576596) (lf 918817891967893528) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1026932878448541828) (lf 16643981396) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803301) (lf 1004418179181199434) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375413) (lf 8560118010396182773810) (lf 3375413) (lf 3375413)))) (node (node (node (lf 73733) (lf 3375473) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 918820091528314908) (lf 56628003282983) (lf 56628003282983)) (node (lf 1089990970954113218) (lf 909801897895477256) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 112434676557187077582389332) (lf 7453367386077380771848) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301739535) (lf 1335348) (lf 5301739535) (lf 5301739535)) (node (lf 7852171315) (lf 131948912214056) (lf 7852171315) (lf 7852171315)) (node (lf 16644776088) (lf 1004421474092253204) (lf 16644776088) (lf 16644776088)) (node (lf 8389615675) (lf 1044950569250865164) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 1117024662070427760) (lf 1237015) (lf 1237015)) (node (lf 16845856923) (lf 12214599734) (lf 16845856923) (lf 16845856923)) (node (lf 1925283) (lf 882806688410271800) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 7231925408891845099558) (lf 3178761) (lf 3178761))) (node (node (lf 14698373275) (lf 9150404799263056248856) (lf 14698373275) (lf 14698373275)) (node (lf 8486466157489704943750) (lf 963882476215369804) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 137454927306954) (lf 1099000918718709842) (lf 137454927306954) (lf 137454927306954)) (node (lf 3440961) (lf 7305793459875714990136) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 9298140883638609985564) (lf 57728185999399) (lf 57728185999399)) (node (lf 7852466261) (lf 12818137100) (lf 7852466261) (lf 7852466261)) (node (lf 8121147447) (lf 8560262102494514708488) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143082815497) (lf 102265520914490) (lf 18143082815497) (lf 18143082815497)) (node (lf 101717107859607) (lf 11677630510) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389402715) (lf 1004410480183771174) (lf 8389402715) (lf 8389402715)) (node (lf 17249050869) (lf 747678909252026388) (lf 17249050869) (lf 17249050869))) (node (node (lf 48929945346069) (lf 1134986279256391696) (lf 48929945346069) (lf 48929945346069)) (node (lf 516143) (lf 12885590080) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 891820484734795844) (lf 16443580645) (lf 16443580645)) (node (lf 3227925) (lf 7969903258232626429990) (lf 3227925) (lf 3227925))) (node (node (lf 778267) (lf 7896125281440327368728) (lf 778267) (lf 778267)) (node (lf 120410416439435) (lf 9298122896727891165262) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194287) (lf 134148204101727) (lf 16175194287) (lf 16175194287)) (node (lf 3342663) (lf 945857084065988664) (lf 3342663) (lf 3342663)))) (node (node (node (lf 79790579942186610048679940) (lf 981891930814890000) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11142328850567594852366) (lf 100061195714600) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804250415315) (lf 115455096930316) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528305946681) (lf 828753594659684364) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570207763) (lf 14362894422) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558569) (lf 1080969471201902644) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389304349) (lf 122607894986794) (lf 8389304349) (lf 8389304349)) (node (lf 2056415) (lf 7305739396888977145876) (lf 2056415) (lf 2056415))) (node (node (lf 119307280507029) (lf 963849490866536464) (lf 119307280507029) (lf 119307280507029)) (node (lf 581699) (lf 1080969471202164800) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 1098986069003329604) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 909834881834975274) (lf 3260709) (lf 3260709))) (node (node (lf 1826967) (lf 85765396955164) (lf 1826967) (lf 1826967)) (node (lf 7315496973) (lf 1080981565830070358) (lf 7315496973) (lf 7315496973)) (node (lf 16175194345) (lf 7231790284410349322248) (lf 16175194345) (lf 16175194345)) (node (lf 3490135) (lf 8560262135479863541828) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 9003056058540317540434) (lf 1204359)) (node (lf 1368227) (lf 864776895999770652) (lf 1368227) (lf 1368227)) (node (lf 16107815056) (lf 105012487602184) (lf 16107815056) (lf 16107815056)) (node (lf 16577880243) (lf 6789203534629336137736) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 1335336) (lf 13624270987) (lf 13624270987)) (node (lf 32439284424723) (lf 16912449576) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526426865689) (lf 882810540257738772) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956185273) (lf 1044942872669356044) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 83418980732527781374738436) (lf 136350381572180) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136902151184537) (lf 138546787287092) (lf 136902151184537) (lf 136902151184537)) (node (lf 942187) (lf 909832140035276850) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 9002956945263654748180) (lf 17249018097) (lf 17249018097))) (node (node (lf 3959660571) (lf 1116976278524985368) (lf 3959660571) (lf 3959660571)) (node (lf 47834057990151) (lf 136353804124246) (lf 47834057990151) (lf 47834057990151)) (node (lf 136355080093924) (lf 1044946171204460618) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424567) (lf 882803390747803698) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3506545) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192706764806) (lf 9150503880653881835548) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 8929206034056095482002) (lf 1044957718224109576) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676543674628493180980) (lf 882780301003620360) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731956875) (lf 117658683621428) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864341) (lf 119853210615848) (lf 64325255864341) (lf 64325255864341)) (node (lf 8255135819) (lf 105013293449236) (lf 8255135819) (lf 8255135819)) (node (lf 16980599019) (lf 118754504278028) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 684626314640162832) (lf 5838921751) (lf 5838921751)) (node (lf 1532061) (lf 918834385984782390) (lf 1532061) (lf 1532061)) (node (lf 8929278100447367282850) (lf 1004418177973239864) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178765) (lf 801732000385220646) (lf 3178765) (lf 3178765))) (node (node (lf 1946378261) (lf 864774696976515096) (lf 1946378261) (lf 1946378261)) (node (lf 58829174300683) (lf 8043744298613848326220) (lf 58829174300683) (lf 58829174300683)) (node (lf 110016824881924623630630988) (lf 118754504335448) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3547567) (lf 8560172056890246201400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 7046766601) (lf 95663954444328) (lf 7046766601) (lf 7046766601)) (node (lf 64327403610133) (lf 105015708942348) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130775) (lf 9003056017858387312648) (lf 16712130775) (lf 16712130775))) (node (node (lf 1224996691971784712) (lf 105564055699520) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968418967) (lf 927837187193028654) (lf 135801968418967) (lf 135801968418967)) (node (lf 6107602973) (lf 1004418176765280294) (lf 6107602973) (lf 6107602973)) (node (lf 1056879) (lf 909808493555695636) (lf 1056879) (lf 1056879))) (node (node (lf 48929945329673) (lf 105562780467216) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564847) (lf 131954281152576) (lf 1564847) (lf 1564847)) (node (lf 1892455) (lf 945863686705791044) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 1044926380263669798) (lf 3375385) (lf 3375385))) (node (node (lf 86441664369572614215221262) (lf 981868287690965016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058123378647646346) (lf 1080981565829988436) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911023) (lf 801715503818178568) (lf 16040911023) (lf 16040911023)) (node (lf 3260747) (lf 9002983986652628320312) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9740061028098951421958) (lf 10939990040) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 16040452239) (lf 102261024309288) (lf 16040452239) (lf 16040452239)) (node (lf 135804116164807) (lf 122610042732556) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643491687329514818043960) (lf 91266713174028) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136297) (lf 14362001460) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839492374438240419868) (lf 108864469516330) (lf 12839492374438240419868) (lf 12839492374438240419868)) (node (lf 2023615) (lf 8560117993903508357140) (lf 2023615) (lf 2023615))) (node (node (lf 88520954912905) (lf 963849491537641488) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630403) (lf 117661435084876) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 1004418178912763974) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 972888576092618794) (lf 3211559) (lf 3211559))) (node (node (lf 2214830105) (lf 927827290380107804) (lf 2214830105) (lf 2214830105)) (node (lf 12322920488879339945998) (lf 1135043453861691488) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974505) (lf 666607518889443336) (lf 1974505) (lf 1974505)) (node (lf 3277145) (lf 9003056050843736145988) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 8560235117180634153034) (lf 90119)) (node (lf 4362346521) (lf 783712103512260636) (lf 4362346521) (lf 4362346521)) (node (lf 16040714439) (lf 122608834625599) (lf 16040714439) (lf 16040714439)) (node (lf 7986896979) (lf 7231871349203642138632) (lf 7986896979) (lf 7986896979))) (node (node (lf 79174032212100) (lf 837759151358033948) (lf 79174032212100) (lf 79174032212100)) (node (lf 12953444497) (lf 105559559241768) (lf 12953444497) (lf 12953444497)) (node (lf 9076798002144061472918) (lf 7248535564) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775554745) (lf 1044932977064558604) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161207443) (lf 981896882039767116) (lf 14161207443) (lf 14161207443)) (node (lf 31339638497305) (lf 16912449588) (lf 31339638497305) (lf 31339638497305)) (node (lf 778319) (lf 122610042732586) (lf 778319) (lf 778319)) (node (lf 8658067569) (lf 8560172037099036901396) (lf 8658067569) (lf 8658067569))) (node (node (lf 119309428007061) (lf 85772107743256) (lf 119309428007061) (lf 119309428007061)) (node (lf 11953868503918561476612) (lf 13825114190) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282196226605860044900) (lf 108858899685446) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326251) (lf 118754504278058) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3309929) (lf 1099005860212736104) (lf 1597579)) (node (lf 160535408967720) (lf 117658213859356) (lf 160535408967720) (lf 160535408967720)) (node (lf 102158438020456222141603906) (lf 1004403881100640264) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2007157) (lf 7305739390291907379208) (lf 2007157) (lf 2007157))) (node (node (lf 81000833945388945089052676) (lf 13087653934) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1089973376620322978) (lf 1117004865827602472) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12691900407449987481624) (lf 909832138022010900) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 9445854497302812229816) (lf 108858899480588) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86321931657349) (lf 119859854442586) (lf 86321931657349) (lf 86321931657349)) (node (lf 1116998273120780440) (lf 105565330604086) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1876163) (lf 1044957721042681906) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 1098959680724369428) (lf 3219847) (lf 3219847))) (node (node (lf 10537361555) (lf 83568521281560) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768159698950) (lf 138553095848026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 1098989367538212938) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 7969939293626715226162) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3309941) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 981870486714220572) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5704933445) (lf 1098953083654496264) (lf 5704933445) (lf 5704933445)) (node (lf 1135043461982863588) (lf 7748542312855034740744) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706443) (lf 100066497560630) (lf 13892706443) (lf 13892706443)) (node (lf 93694038668630720082395158) (lf 864786790262145070) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1126021967331868874) (lf 122606686912550) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16846250203) (lf 747678904822841364) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 8855139796094808195088) (lf 12282159251) (lf 12282159251)) (node (lf 16980123805) (lf 12482936890) (lf 16980123805) (lf 16980123805)) (node (lf 860261) (lf 105015709368376) (lf 860261) (lf 860261)) (node (lf 3326221) (lf 828753598149492774) (lf 3326221) (lf 3326221))) (node (node (lf 10805813397) (lf 10201235480) (lf 10805813397) (lf 10805813397)) (node (lf 99740291233317385788735498) (lf 1080976068271931468) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 127556167499880) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 891813888537444408) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (node (lf 1342130966965370923) (lf 5637570600) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1761367) (lf 108864469516300) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 882786895388639244) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715081) (lf 1116998271643877440) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 100061195714612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402709) (lf 105014501408806) (lf 8389402709) (lf 8389402709)) (node (lf 2105595) (lf 7305712375291212873748) (lf 2105595) (lf 2105595))) (node (node (lf 84628054144109948558278664) (lf 9664364560) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1441222253865320480) (lf 8855355995265201438784) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 6912794663) (lf 1044942878508122180) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 1044932977064558634) (lf 3359007) (lf 3359007))) (node (node (lf 1826977) (lf 8043744270026546003992) (lf 1826977) (lf 1826977)) (node (lf 42336231399437) (lf 136347495694420) (lf 42336231399437) (lf 42336231399437)) (node (lf 70926084186217) (lf 1044909887320064008) (lf 70926084186217) (lf 70926084186217)) (node (lf 3539279) (lf 9002902928456405270596) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 9518817189505810874372) (lf 3490145) (lf 972888577434910794) (lf 9518817189505810874372)) (node (lf 6510092321) (lf 85767544537116) (lf 6510092321) (lf 6510092321)) (node (lf 16174932173) (lf 74773166129160) (lf 16174932173) (lf 16174932173)) (node (lf 7718199347) (lf 9002758780282980319240) (lf 7718199347) (lf 7718199347))) (node (node (lf 1138699) (lf 981874339434151964) (lf 1138699) (lf 1138699)) (node (lf 1974417) (lf 13825065000) (lf 1974417) (lf 1974417)) (node (lf 66526426882133) (lf 134155384815628) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956283625) (lf 945857082320945164) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7748434236364146507923) (lf 117658683621460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 1135019264605519924) (lf 66524816023593) (lf 66524816023593)) (node (lf 12987084341976450662432) (lf 134153237332010) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658034785) (lf 7748542319452104507412) (lf 8658034785) (lf 8658034785))) (node (node (lf 119309428007049) (lf 819738698689347608) (lf 119309428007049) (lf 119309428007049)) (node (lf 125907840311429) (lf 14630469716) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196226605860044840) (lf 1099000917913403462) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162419) (lf 7305739413381651562546) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1089541) (lf 3309933) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 136349911810076) (lf 1368103) (lf 1368103)) (node (lf 102158438020456222074355730) (lf 891817738707189768) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867061) (lf 8560117987306438590472) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887797112474236461060) (lf 107214597963828) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3825639475) (lf 117653516222504) (lf 3825639475) (lf 3825639475)) (node (lf 136354006220952) (lf 1004418175557320724) (lf 136354006220952) (lf 136354006220952)) (node (lf 2056315) (lf 1044946171204288524) (lf 2056315) (lf 2056315))) (node (node (lf 83572884127876) (lf 136350381572192) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104751532957909018) (lf 112162400469046) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1892547) (lf 1098976173398679602) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 1044926379994726438) (lf 3318163) (lf 3318163))) (node (node (lf 12550627475) (lf 7084369463003828371480) (lf 12550627475) (lf 12550627475)) (node (lf 963883583311200390) (lf 136355548954736) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181262891) (lf 1044957723190165586) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 1044932977333436466) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 2751782921) (lf 8043744272225569259548) (lf 2751782921) (lf 2751782921)) (node (lf 46734814781461) (lf 105014500835340) (lf 46734814781461) (lf 46734814781461)) (node (lf 138555110105316) (lf 7969939270536971042824) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 7600842263877932630150) (lf 864793393975787578) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107957927) (lf 105564793733166) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 1004403883113906214) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389566573) (lf 7748380189865518874644) (lf 8389566573) (lf 8389566573))) (node (node (lf 14429905047) (lf 79170474672144) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 1135009369000935482) (lf 532543) (lf 532543)) (node (lf 7852564549) (lf 1098979471933562936) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 7969876236634862157862) (lf 3490065) (lf 3490065))) (node (node (lf 270351) (lf 136349643374616) (lf 270351) (lf 270351)) (node (lf 129207314784459) (lf 113256140800078) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194347) (lf 1099005860212703327) (lf 16175194347) (lf 16175194347)) (node (lf 3227975) (lf 9002920936257845018680) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7305658333200028598407) (lf 864780748316999696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 138546787024936) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215151126) (lf 111057050353676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621122665) (lf 81371108376588) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1204243) (lf 1335380) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 918839882200645684) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389402653) (lf 1099000915765919782) (lf 8389402653) (lf 8389402653)) (node (lf 2105535) (lf 801722104780570644) (lf 2105535) (lf 2105535))) (node (node (lf 84628054252200188107194376) (lf 7896125277042280857616) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105537) (lf 1135012667535818816) (lf 2105537) (lf 2105537)) (node (lf 15638257831) (lf 107759388057668) (lf 15638257831) (lf 15638257831)) (node (lf 3178789) (lf 972878680487821354) (lf 3178789) (lf 3178789))) (node (node (lf 1826971) (lf 9298140881439586730008) (lf 1826971) (lf 1826971)) (node (lf 7315497029) (lf 8855419057754612645974) (lf 7315497029) (lf 7315497029)) (node (lf 1657395039200723048) (lf 666607514460258312) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3293523) (lf 7969939303522319876164) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1098989367538319434) (lf 1335429)) (node (lf 10805780625) (lf 819740899725983772) (lf 10805780625) (lf 10805780625)) (node (lf 13826097296) (lf 1004384089891045384) (lf 13826097296) (lf 13826097296)) (node (lf 16443662547) (lf 1044909887320309768) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885804043) (lf 4496719912) (lf 2885804043) (lf 2885804043)) (node (lf 32439284441139) (lf 786472) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526426882073) (lf 1004400583371014164) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905641238713) (lf 1098979471933243404) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 46732801155093) (lf 10939531348) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719513) (lf 119852807913524) (lf 106115288719513) (lf 106115288719513)) (node (lf 876647) (lf 1004410480989077554) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 7969939277134040809492) (lf 8657838145) (lf 8657838145))) (node (node (lf 7969822186296669536392) (lf 83568521183256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 125357547602052) (lf 16912449620) (lf 125357547602052) (lf 125357547602052)) (node (lf 1117024664621465828) (lf 972888576562495562) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424565) (lf 828760195219259442) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199943) (lf 7896125283639350624284) (lf 30239724199943) (lf 30239724199943)) (node (lf 981902380672499858) (lf 1004418174752014344) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 112434676557187077582389300) (lf 7748515291257270468616) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5301723147) (lf 1597492) (lf 5301723147) (lf 5301723147)) (node (lf 64324987412501) (lf 138546787287080) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794139) (lf 1044940126843371540) (lf 1794139) (lf 1794139)) (node (lf 8255332411) (lf 115455969345548) (lf 8255332411) (lf 8255332411))) (node (node (lf 3691192343) (lf 5756068777307456864272) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109979) (lf 136351656640566) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 1004410481391730744) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 7748434242956652068902) (lf 3211529) (lf 3211529))) (node (node (lf 8043618171440365453450) (lf 837753099212242968) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1663051) (lf 981896874993287244) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 1044953873624399960) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473729) (lf 7453367412465659838520) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (node (lf 57727112241161) (lf 1134992876326617116) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973385237) (lf 105015306240012) (lf 5973385237) (lf 5973385237)) (node (lf 7986667575) (lf 972852293551194120) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035172900632860393480) (lf 13087801408) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669479) (lf 11677728814) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510305309) (lf 1004411579695415334) (lf 6510305309) (lf 6510305309)) (node (lf 140754468946164) (lf 9002758786880050085908) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 48929945346057) (lf 79170474770448) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581247) (lf 117660629778496) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 1004411581708681284) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 9002956955159259398182) (lf 3277077) (lf 3277077))) (node (node (lf 188431) (lf 918817893310365720) (lf 188431) (lf 188431)) (node (lf 8634058124478226456770) (lf 981897974907617358) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943823) (lf 134155384815724) (lf 16040943823) (lf 16040943823)) (node (lf 3162443) (lf 9002956965054864048184) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9739988966106397196292) (lf 89619862126608) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328850567594819598) (lf 100062001020968) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441748119) (lf 122609640030220) (lf 119311441748119) (lf 119311441748119)) (node (lf 66527500640313) (lf 882796790993436684) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3422773267) (lf 14631329882) (lf 3422773267) (lf 3422773267)) (node (lf 35737953558553) (lf 1116998268757737524) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389238813) (lf 107764957872170) (lf 8389238813) (lf 8389238813)) (node (lf 2056383) (lf 7453313349478921994260) (lf 2056383) (lf 2056383))) (node (node (lf 101715094462601) (lf 79171280338960) (lf 101715094462601) (lf 101715094462601)) (node (lf 614467) (lf 1135012667535917120) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1099000917779185732) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 107759387836458) (lf 3309861) (lf 3309861))) (node (node (lf 1564815) (lf 864776894657396764) (lf 1564815) (lf 1564815)) (node (lf 13758980293) (lf 1135024762163822678) (lf 13758980293) (lf 13758980293)) (node (lf 1974511) (lf 7748299118475156291592) (lf 1974511) (lf 1974511)) (node (lf 3539287) (lf 972885278900027460) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335431) (lf 3342691) (lf 1098993765584830546) (lf 1335431)) (node (lf 1466531) (lf 864776896805077020) (lf 1466531) (lf 1466531)) (node (lf 16107798672) (lf 122604673646600) (lf 16107798672) (lf 16107798672)) (node (lf 16846315731) (lf 7969795155348894924808) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 1597480) (lf 13624369291) (lf 13624369291)) (node (lf 63225878437907) (lf 112155823800360) (lf 63225878437907) (lf 63225878437907)) (node (lf 66526963769369) (lf 882786897200971796) (lf 66526963769369) (lf 66526963769369)) (node (lf 141303956054201) (lf 107759387836428) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 83418980840614172431630340) (lf 117658683703382) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532897432) (lf 119853210615860) (lf 105565532897432) (lf 105565532897432)) (node (lf 13060808272824844976194) (lf 1004418177570586674) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249018049) (lf 972858890620960788) (lf 17249018049) (lf 17249018049))) (node (node (lf 6107144219) (lf 95667712540696) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504854511682) (lf 138552827412566) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136355549880550) (lf 1044957722653294666) (lf 136355549880550) (lf 136355549880550)) (node (lf 3473719) (lf 9002893911361545863218) (lf 3473719) (lf 3473719)))) (node (node (node (lf 172037) (lf 3539313) (lf 172037) (lf 172037)) (node (lf 100617059360903) (lf 9298077833243826683932) (lf 100617059360903) (lf 100617059360903)) (node (lf 5973385299) (lf 105012488142856) (lf 5973385299) (lf 5973385299)) (node (lf 112434676557187076642734132) (lf 9002893888271801679880) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9731956871) (lf 138549404860468) (lf 9731956871) (lf 9731956871)) (node (lf 7852171285) (lf 131948912312360) (lf 7852171285) (lf 7852171285)) (node (lf 138003407855819) (lf 81371108990996) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 1098997064119549964) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893331) (lf 702640709391581200) (lf 10268893331) (lf 10268893331)) (node (lf 2072763) (lf 100062001266742) (lf 2072763) (lf 2072763)) (node (lf 1876069) (lf 972882535221231672) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 9002812839971183280166) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 864774697781821464) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291233317385855918146) (lf 963882476886474828) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429734148749317144652) (lf 122610042896472) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3178821) (lf 882806689282687032) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (node (lf 57728185999369) (lf 100059182432296) (lf 57728185999369) (lf 57728185999369)) (node (lf 7852433477) (lf 122607894986764) (lf 7852433477) (lf 7852433477)) (node (lf 16712130743) (lf 1098953083654602760) (lf 16712130743) (lf 16712130743))) (node (node (lf 1224996691971768328) (lf 963875884313002048) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135801968320663) (lf 95663954755630) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389353549) (lf 972882534013272102) (lf 8389353549) (lf 8389353549)) (node (lf 1056863) (lf 1044916484390076436) (lf 1056863) (lf 1056863))) (node (node (lf 48932092846101) (lf 7527136352371890192400) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581121) (lf 136352327729216) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 945863680263340100) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 9003056034351061729318) (lf 3424537) (lf 3424537))) (node (node (lf 1319067) (lf 83569326850072) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 1135024762163740756) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 828737101985054728) (lf 16040714415) (lf 16040714415)) (node (lf 3293515) (lf 1044936275868319800) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740061028098951421956) (lf 13087473688) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1071961176664227982) (lf 12885426216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 118211661586583) (lf 127556167467020) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445145505848) (lf 1098969576328445964) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10403094675) (lf 16644333688) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 14630469684) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 122608834625578) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 828743702544842772) (lf 1958111) (lf 1958111))) (node (node (lf 101715631349909) (lf 9150548910053085855760) (lf 101715631349909) (lf 101715631349909)) (node (lf 1663171) (lf 13690994764) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 1004421477447696454) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457321) (lf 1044946171204288554) (lf 3457321) (lf 3457321))) (node (node (lf 2214830097) (lf 85767544438812) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339913230) (lf 122605479125012) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2105585) (lf 9002677715489687502856) (lf 2105585) (lf 2105585)) (node (lf 3293529) (lf 1098986069003436100) (lf 3293529) (lf 3293529)))))))
set_option maxRecDepth 524288 in
private def p30934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143428583b4a17b1a2c34e8702a177026c134478f90ae1e3a85cc259049e3d020cdc5510a9a3ffa0cbc19703c2066a85bc10d08790b2e1a982caa16b1cdc3e049d3891a12544e95029869e40a2859c037071142c6167897aa14f0d3c38990a3214e42be3d890ad90c61e2235ec14503311aee35e86bb0a79091e10e824692f708744bd50ab8aaa1a5c2cc50a98b9617ba853c5cb046209da852c7b9101f204440750a386a60bd481450a18286086418b8198834b1ae40d2832e872b01241ca509f8c460434154509d8c2614f432d864aa10f147c84385c2a1270adc23280f30241420e2a3822aa0ff159c02c83a4a0fb093c416c2290f0701e43bdc7710e6f216439b4027804e3f642ab8fbb0aaa3f6c83e8e908e5f1dbc3df882104560e2c318858c8d5b1b0438146a98d5a1ba4354472b8e361b5a394d08b0ee51c9612e8228804f009c7168e9100623dbc8418fdd0a7e3f6c12e85a904521dcc394882d08fb1b3c1fa85c2804f420c7ee85290a4e14942908d3f0e56006c011808f004e146428e86030c0a3f447c990931f763f6c7b78e91007641fc3b787250ef61e0c135872f06563d0c1568251058608f402c8fc3076611fc23e82e6a1270e0c84950998f961efa849d0830afa156a013c0271fb50e4e29385210761009e39590830afa156c0138392a10f20ac42b8814872715f4841855b1fba14fc7e58e9100760e4c7a1872f0f061c943b7907f212e0ad47c9472f8e563dbc2d4808f003614a4290826904de091a1c9c72b1d2200ec7b785a90afa420c2ad801b002614fc29385210aca0944114876f0e4a205428f83751f860ec41e683928e57420c7ee90870a52149c849872f1f76011c016909d21323bec01f8fdb0a7e08b43ba872b108a426a84ec6030c0a3f440868f92a1371b3c231863ca1333dbc8418fdd210e14a429390930e5e3eec023802d02023e4c30280ef0a7e3f6c84c876f0e4a1e3c15082c302063f4440a83790a4216a428f856504923d0a84cce91212f00ec11650958b4e16fa849c5290a4e0afc15a8efb1f260114080802c8e5f1cbc838c3f11d211cbe021837321063f7484980451df641c43e3872f0eee41b2849c043210e420c7ee853f0a52149c01690930f8e1cbc3bb8043045a41b415a8efb02023e4a849c37320e20e3477d844d02063f42848c5a90b7d42261088194a10f421c01d8e90a10f421c844508f8712170c846c7c32117212c416508980c23d0c29f82510451421e00e804d00c63f0c7ed876f0e4a20543bd80611e86158c1ba90831fba14fc294852504a208f41618f6f0b52147c30282a91f25420e7ed9087211215647dd804306e63f6c29f85290a4e148469f8d41045a08a4128825d1e8638b403082471ede09bc13c85a921063bec1598f93211600b40868fd1089e0e2c3df87251d221e0c0498268a11716a41b9853f0a52149400a82ab1d220cac1f9809304d60e2483bd0770f05420e2948527008a420a844c5591f76010c1b98fdb0a7e42141c48fdb011e006c2ac8fbb008614fc29485210f7e1f1c392872f0f061ddc11482511e86091c13790571edd421e3bb872f0f8e15647dd804306e614fc1c4908587e63a42841c02d20c605f40748084a1031cac422863ca0ff155c7ec853f0a52149c29285211a7e350483682291df609741288049020238b47a182ab0552018416c8247066200b406281fb038e05f4094507d80763f7429f85290a4a0dcc1c183f30ab641fc83e906d045a3e4c77d810105560cac7b780930b5209ac3c187250f7e20ac1c686330b8541fe1f983730a7e1ddc39787c708be0e3283ec53f0aaa3f7415a822ca0f719a40a782e4a0f303ac04347d78fae41de42b87be804f3f6c2d383770ab23f7429f8525011e009c0118e9107da1b3c832882b0e4a1f5c1e284b7097210ec7e850758036004c04350738fae215c3b7417182fa05c40fd50718a9e0104232838ca0df114407a8120a0db154415f822ca0d719a40a78484a0d31dd43abc8330ead214e341868f0e0504ce3b1881110a504b635f84ca811b04cc00a812c81170234008808aa0cf1a2434d87028b8b15bc16a8069049117062e285130b8141962d383e90b85418e07f80fd03f5414e28685df08192f0610f8bc0800b001400190528fa7201c3e9504da09a1e0a41ac8631069418642b87d687330dec1cc47cb8e4a1f2a825c37b2095417e42b8782a0bb0dec1c9505b86d20ca282cc00320af16a41345055828a07ea3f6c72b0fd9208e2b183a28e4f1c9c41147918e561e423e6c7270f99414e2d383c2a0a3170c827c7d7209b215c415477d90b21df2825c559073141262fe859aa08f040409847df8e5e1f7a822c37b072d410e42b877aa08315942c6503f820604c281ec80d0e9b20ec3a6503b8292053401650398296051c0164b2d828204fc01649b5816603724bdc06d04910d9e1a783668c9f040415446498c9e1494324497792ee25ec18582f3135d25ee4bb8b2d05e227024bbc30505da0c0c4da497592f625dc2498974a06f40dc21f84531f7140de7dd84471fa12f060808619055127664ec8bc9092a2f0281ac21102860662819c1a9035a0f72818d0311f9a0fcc7db503187da0f9c7df502f88be111c7eb42a3843a14b4151824aa05b40b424c848f17d940b65fc848d17e140ae01a803f00763762814c20f06c9) (ReplayFast.packedGroup 6 0x153c4234af7816a03724dac10d0c460aaa434c011003a04c2397c54f0e5d219e1bf8af690cb0dcc8474863843a442a430c03520f9217610e912e90b33d3488e48578a92426a23ec54908f921461f990e6909700dc758435586aa43b2422c14321a921061a790c890770dcc870483986e642ca411c5af217520461ba8822900f00fc83647e58e2e428a3dec041212509d61aa8274878f0ddc1e343a5841626d21cfc375073d0d4e1ba83a4859b0d4c166427786aa09da1e1c37707850b261a982c8858f0d4c163432d86a20cb21b2c34f06c90d8e1a7836286c30d3c1b0438986e60e221c2c37307090e361b9838c88570de421543a186ea0e821d1c37507450e9e1ba83a6884f0de4213442f86f210ba214c37908510ff628383fc8ecf1ef43b347bb8f7a1eea3d6c7bd0f591e8e3de87a283bb20440ee476590221d923d7c8110fc91d3e408874e8ec720443b1400f8f5e003a3bcc7af0ef11d1e3d787468e771ebc39d472d900e1cb23ffc8070ffd1d1640387448fdf201c3f7405b9076016a419c83b10711dfe41d877e8f2f21443cb47f390a21fca3d4c85d0f51206643188188e63218c39847e390c61f8a3d3c8630f4d1e664318798903f20cc4224805906620123fec8330ff91e9641987a49007212c40147db90961f6a3a0c84b0e811fee42c87fa8edb215c3b6472390ae1c8a3f4c8570fd11b9643486e4903b219c372481b90ca1b9240cc8610dc9184642086108a3f206c28f48179032147a40ac8170a3d1db640a851e8ed7207c28f4769903a147a0eec76b03b91d9e3b681dc8e671da40ee47318ece077202dc73300b5003e398800e8e5b1cb400747238e46003a197c351065d11ae282846a88df1414237446d8a0a11b2238c50508e10ffe28383fe87830ddc1e043c586ee0f121dfc377077d10b61bc842c872f0dec1cb412d8a1204b2882c21d220942c62bc90b0a0531c5c81450e38b5e438a85bc623216d45062a69096834b0d440d2507f86ea41fa1cac37b072944fe2ab9044a227012482e427f86ba09fa206c50d0819131e28484c687230dec1c843df86fe0f7a1ecc37f07b10f5e1bf83d68c9f087c32742e386b60b8a173c35b05cd0ba61ad82e8886b0e0421a433986b20ce2124c21d0491091610e82448497087412542a5843e0a92154c21f055110f61c0843c886f0e0421b4243843a090a1d9c37d076512262858488890f142c24344858a161212170c35b05c10b961ad82e4855b087c15642a7843e0a9a155c21f05550ec61be83b0875b0df41d643af86fa0eba1edc37f07b50f761bf83dc88770e0421d44818a161202241c50b0905133e28484ce8997142426544c98a121322266c509099940ce1bf903281930df406450f9863643e2881c381220514ee29d9112a0d7142c835509f843e427a83dc35b20f5171610e85c4a27b0124825513b8aaa191a89cc80b0ebf21443af4f5b9eb6116c7a95137838a07ea89ac041071544ce29686468f431e843fac8110fe91e76428879c908f18ec1c587c7108d445e07991189d9f3b3c88b51318eb2211a897c065018a091a1dac5770ade1a92064c06d0af20ed2062c0c9018a00b21c5c373071544b62978021048d43e61ad865f02860b927a6cf4d0886117422c8f029e9b3d34228844d1e093d3678b84651fdd0bde7a690f913260bdc53950f9861a43e27a6c9b9164e0bec53f4439870210e2768cf4d1e9e11947684f4d88ba11647664ecfa25a3b3c2328f4ca25b11442268ecca257085c0c8450f8a02143a894c499091e2ae21cbc047072d449e28584aaa24b15bc2ce51238ba2173c29e4a7186b6050c17049af9016213e428884e931f26bc538899105f2263a538c31105fe29c24d7c31305fa0c3c4d751218ade166288fc061008a020a759c3e507e63aca88ecf0b1ff211147f9511b8dd21bc436b511986e6010408f90cf071510e63118438a22f3b5c7ab844f1ea544566618db5089e35da21cc10d0871444e2978021049144460ef81e903211e1e3d78786a21f079c0fa8190a21b00640108082a21744048825109803a020a883c50b095d44160308248a20714242858434a20315dc2b98702a1ff08440c850fd8702040c21c50fb870210e287cc9b105ea26e287bc56300aa163403d8827904e1ce64038738a1eb085c0cc50f3808a061404450f186fa15b41d850ef843a15bc12248358bde1e2641a8788a1db02cc13b50eb935a3a622eec5450b1917662ee85d90a793a7e23484a4870f0dcc1c34e99812609aa574c497092a2eaa1f1cae91d320f8c74f4eb18a8a0e2a74cc3e915d12bde20183de95d33ac41f78e98935b417c39e497792ee26b457b8ae506222ba257bc2f705fe2bda4d6c977135a268417c89a2a1d31bc437386aaa1cf00f487050e583be07a40c950e3813609aa870c54b0719437e1f9854b0b520dcc049803d04d641dc1c647c7900e1f1a86ec1df03d2066286dc0f5007e0afc228906d21b341a408f4759900e1d6286bc5fb0bea1c0a86ac21f02820414124852d0551434e189863aa1a31a640c3808d0c920d1c19450cf8f921d6e3d7875aa19b0fbc1f88de8a19714ac29686ca92f715e44bd42418dee1bcc378824105d207c413f50c98e160d92863c54d0b52024c84b8269218b417c3b750c38c0a1174079811f05421e3c3a850c18d761c6438150bf86fa)) (q (ReplayFast.packedGroup 6 0x44c431d522b8c320a9a861d1a7015941a604980ac99d71d043b94ce786b60d5c0c3869906451e863d082cc99c7047c834908299bf19ac1914cdb8ac601541a94cd1807e333608f9069045533262ab81f303ca48fa648c5630bb9313e23990fc983315b41d94ae58c1e03ec2154ae3820604ba4d0c35906b60d5c91689a119920a9c84f91db2456186466d8c9115ca297c67590db02a20c3491b49a1a45a1bbc1ad86fd06ae2b8c67582b515ca297c6278ccd04b20c3c186825b18322c144d08ce30d4e061491e8ae7192211946684c4f86b648b41ab8ae319d60ad452f8605245e0c7c1908151189e1a8466f8ce70306324401f90c299cf337c3358c19006a4922662c81f0ee9313e37786fd19c61a8c12e818f18312b8e916835b06ae2b8c15982af1922333418f8321030630649188a7295c748b41ad835714be2b8c2ac855519a2338c12d825d199a306418f818f0306337c648845b15cd2b8e1ad922d06ba2b141ac8ae3245e313c6738cc50076450413282630eee1dcc3a2908b24860f841f9839119a1490e1ac83570b8602b436681b9069548de18f8ccca46b48cc190522f8a9a339a916c35b06ae48d491b831f2486337c92281831922493c91685470aa248ba927c45b08ba3344675924b8ab20e5a916c35b06ae48dc18f924503063244925803f02a248b408f87570eea08b2926c6050c75492e1ac835b01de03cc1528cc8a48b490c66f835b06ae48dc18f92350cd648b40f9835903ca30640c9803523b633249228ce30d2e33ac2a8860524931154923c63b10921de41165245806a0d6c1ab9237063e054491a866b245a0d742a3825d21061ddc3b887390e4e01fc2c891b581a246d2921c35b06ae48dc18f815105d648d4335922d0916061c350818f095232446718c19007e151c12e90f714d2195c09e82cd24831e84238523fa08a48f40248190a47b155c1cb5237999a48dc12d825919c6306491dc35d06ae03ac91cc5fd052548de9168a62a46b48b41ad8357160a0c8466682f905fa2982919c6ef06b61bf41ab86a50d46061c18f522da4563324916835906b60d5c5a28a7b05da333418f83212466060c1598c90a4570d641ad922aa4673064918c25d056a48be671869719d548b61ac835b052e3324915c2a723b6186464882bf19d548a61ad835d244f0184121520d892e4832912c7990f6145e638a820b22f1488e02183852443462411444318a5a0ec42188488a33f18848cf51a18176468290fc1450325487603d877b0455486e10481690ebe202c2875219836a1b242655217817a02fc0165215a2a60d92909c19d0d6a0cba3f3c66705d11f8e38b87e70fc61eec404902902c6143a908c717241f083428742cd8cae04f4166520d8272194c237520b8f3a1eaa904c5530715481e2e485eca40b0bfc09b86550599480e9018fdf0cea409a901c6710cee3f8a900c49717352ba64e58ae9173547b68f689cea23b161488e51ff829e122289cc209227147f6104816ca3f747ec5ce849f139147ee2498495139d47e6329867aa3ef127c4ec41078216041c0fd51f5a01e3af41f38ff6a3e713ac27684d314a947c60238088a3df126c5ca51ed8932271a8f5c4eb09da139452651ad86b206ac0fd42a3854646b28e9c13d23a547a60e39062a3cf012409747b38f521eca8a8c20f22a1168630c864a8b3f167c29085a082ab083428080dd0e921d34398880d02aa143a8f1d1e303620a928f2c0530479478e84f82a70c42132a8f0c2e10cc60aaa8efc2970349477614b832ea3b7040415251d9829e121a8ebc145090d47561c0837f0991474e32b82caa3a3007409451cf8ece1f9a3c5c7a90f1547360c3808ca39702a43a387c8a3931c9c3e051c7808a424c01651c5830e12ba8e1c04720b947063af87b506c9458e35f9162a37f050c0ca51bd8a4614cc32540db81b60ff28ddc5550c9546e68a99028a11f03ec84751b7840a01cc06e51b58bc60a4a8d9d189071546c60d381a9005946be30b90fca35b0b64154474b80e604e40b6874b01b946ae2ac864aa353170c8d3c747106146963859178a347198438151a18b9a0ff28cfc61d0e0546762e68274a33716348ccc7270ee1465e3dc880f0a1d43b6391876f0459036e87680daa32b1be413f5193901a20cc3a68809215a02cc2e590a906aa095c06e51918ab2411282ac50b20a9463e09381250059463640d87f308e145168a285eca273143c89c816c8e971d7c3a5518b845646263bc87c8a30f40f42875185a15a1d228c1c1f1032146061b2914302d945fe05d83fea2fb1b24267517b82860b928bcc36722a6036a8bbc5cb22b6451c2f6517583c607c40c9517382860b9a8b8c56f22df0184123516d879213228b5c56f048d45a60c7808aa2cf06b426651658af20eca8b1c3c9099945862a6915fa282457639485c28dbb075c0b245f1836a1b2426645eb8be21b742f5515b8402456638a8366a2af02d41b3915581ba454e3a787b8a2a31c5c1b3514f832e45360a18320a29715542ce5149906617ba8a3c7bb107d4516885850ea2871d8c3dc512fa126021a88ec5c90bdd442e407883ca1db1f8c3a450e781d6022a870c5cd04ed43562b79104a1931fb43e250bb83e20662859d03d01b9428e00a90faa1371e1c3b5509380ba017c0fd508f8e5a1da283ec1d701b941b60ee881c9d63) (ReplayFast.packedGroup 6 0x3dc41a854705320f841fb87f71a52315c68e85a7012a423c1144c298b5211f2602c4b907892cce07b8835134209749149299184118364d080f70c1a1fde94c89a08e531ca42df40f7934203dc1ad835d254d1d9e0088521208903de94488350a8e2684936834d185201c412e82290ede1ddc3b887cb0e721f1c3938b33180a354c63092a906ea158c4bb929b06a601e42c6820502721c8c06980f701f61d9c3fb920c98534a2441a854705320f844d08c332452366c6148389183a1f243e185a901261d1c8459242986730cc4d05289934248a401a803b1819366e9148c0c906b26849149289106a371a599c03505320f841c44835a51231fc61d803505320f842a69293106a366c04a8b33211f1dbc3bb877320c21d148458d67878a02b427185c296674a24949854d134249b46c08055006a0dd40f9835b0dfa0d74114914104b2091494c8d430a5a157469282b50566373465b8ce7090e43f46d6860f211d20d6944929318fe153461d803505320f844d08d09106a450494c8d2507ee2ccc1598cb696674a246b389a1187600d42a6829907c24a4c41a8229253234941ae835b048a14b412c8d4306ae450418f926d1b0207cc37e8187090e36dc87e84531b5a437c2348297166520d6049876f0eee1dcc82f8745211609a405485bf0b86172c383883506a94ac6958803700623182958cc29007a3032957c5630b154aae955882ea55b018404252ab8e8a2042954cc2900aa354a953c2450a42090c0089044a54b1e143a29068a14f02ec85352a3807e00d460952698c2e43ea14cc9a124d20a62950c6950b2d4a7685a838aa537024c67b526f806e0e2c85a8078a46b097c01b87c90f821cec393807b05fe17728dad07707110a669378299222f151c2a98d66853349bc14c89a0810b01140c280849b0b04e48fc8133826605a267ec605103e18ea66fc011025d30be232911692ef015403d484b8ce62c12191c66b12ee0c8c69946478a66191a396c0930e591cbe0a88cde8c53004400e812e8c1b48a461045b986b60d5c91a4299853216e494c860d0c520ad46924629a53249b41ad835d056a4a6a306c2b51a2916e6936835d06ae16e46a98d670ac648a4614805504ba00d411587770ee21ce43938079236a162a2dcc29924da18a4302872f0b723614425825d0c19212e9368d85185e16a467e45b98e5e16e4619804304ba212c22f838a8b731cbc30285b904ba48a461785a918391cbe6e39229187631fc1f99141231220e2314c62925323492314d299253918268d9822a8b73010c2b1837304561cbc3bb87710f8e1c9c1c583891922162c31485b90ed90a661ac835b06ba0a64304929d25420074156852d04894a861ad835d04854a7e02a815b00f54a76936835b06ba345494dcd191a52090c02180611842097406dc0db04514a661ac835b06ba4a5e15382a50a5a0074125529586b20d6c6b9922b1a2918261ac835b1b9a48ac692429986b60d743048d671b8e0dcc9148c3b18fe0fcc41c87bf0f921de48a08299048a15743b692938b523422948c13124430d243264811812602a2304c609102248a46144811902230ce9148c3e9023488402188110f961efc1f78388985f48841b99291102a1f34408d26d06b60d7412182452452013400d852b185e30cc1ed83fb10214886021837325220f942d3922105322c943b45291a4da0d6c1ae855d0ac6092c0308c2ea4430f94021822d0eee2c963e3838885330d641ad829b05322c92304c25d24da18246a9860d1b09420e91083888c1b010c93682290eee1f1c41c83f318cd036e01b87770f8e20e41f983e501b518261ba834d006a18346028d6d0c1233da306c84b0c1a20e2425c0352441183601a83750c1a4884425460d806a18341f983e50452036e2b180550ede1ddc3b887cb0e721c9c408807b00f2162c10280b50bca036a306c0350ac6015430687cb06a6119c11487770ee21ce4393807b0b1a054424e866b095e36ea306c0350ac601541ad83570e6a1dbc410807b210616340a8830b0cd60c8c6a346098ac601542d482290ede1ddc3b887cb0eda1ce4393881106a6183c306860900f6162c2c685c9241a1c343fa881ca4df26841ad835d24de1484122528f806a0ad4841528da332162a945c5a90ed94a2693489a0a50f00441cc52858b5e0f0a941c7230ede08aa4ecc46713b2124c24b89d6a50314ac1ed526fa4de268293fc49f17d9493e2a182b7249d49f62a3919b21052fe624a8bf8a4f7154415a822aa4f31dec1144ce381e60acc671527787f649d606885e30831493e302924ea4e715446e652718fde1dda937c35b06ba0e6400882428e5b1cb43bb526d86b60d74935c57900da092a33ad26b0cea37043398db68ceb19dc33a8dcca4d734fc6a186711a9949a61ad835d21dd499e01f82b902b6338a932c54d045a1ca4832525b8086154c92d52638aae0e52930c09524bf1ddc3a280aca4bb03ac042525ba36608b292cc563073d495e03183b2a4ab026c2d783c4a4a70254056525186ea158c3b6524f8ce2117431d524987e60e2231bc775103e18da322c5550d2a1914296859ca48b155c1c8523f86b20d6c91bc10d0c460ab2918c557245f011c1cc522d809244fa869cceb0151210e1ae835724711e4e30280f3245a0a843c9878f0eb2210c869811ea45b0bec17e9131823e))) (q (q (ReplayFast.packedGroup 6 0x136c4ef4bd189a227924d4c509135626a426889a6940302ec8ce49e985ce0a9a4f3ca010a1614245e889e713d22fb426c8bbf17ba4b646d784b9088e367c1fb8d6a97bb32ec887846308c237449258d6a93d3142c268850909d2293c0f381ef03924b640938daf088e11246b591911ba1279e285850913ce13444f44bd18a1614245ec8bdb09ae29149798349142128065e88a0117b92c96592882e9403142c2848a0117da2f6c26e84db14a20d245fb4a0199060f849798a1125ea135c1a48a00a5eb142c2848b98a5e7142c28484d509ce2f62508c50b0a122f7c2688bf29403372c2f185c1105e1d142858a111402342c1109068a19f433c08e52f189464bbe3fd87c097bb2f441478bdc97eb360c12780c919c92fbe64183f31b952f76286841697ab4b6c6d74bd197a2142c2848bef17ba2fd25e8d2ef25e21424286850b17a2135426b8bd50692290a978c2eb0b921c4c2f7883f0f7640a41b4850b16ad4bbe2858b9aa5db1c542e4820b25d745241b252e9a21617ba5eec4d117b94b9e38a8362a29345243db52e581a21072971d27900fd02260308088a5c3110496c8c76a4bb0184022818324b94b7e167831ea5b3142c28492d8a5bb03cc88c8151220d4b6e30b9102a5b3040c21b52d78d3212ba96ac381216d4b4e15f822a98d731ac0648c52a5a3018c1d752cf89aa291a966c5a71aa7152c6a9516580da4592965c71d0d551ab638d86aca593151420b841d07c2178c1c292c7a392162a962c10721f5301604a83eb18091ea63d4832e9be30ad415f8df0a587147421652c1885e0e4295fc42b00120d4a95dc42125754af635f84c6a577131c25c83eb176d4ade2968248a4ef466411444b182a212ba217c047009215641c78557085e004c017844b09611fbe2d383ed07861fbc86cc09507da02a2258c4b108923c92048c37901f2024439144b1896211246ff5003831a05ec0fd44b18a4614fc258900308923c5412e83db04520fec3b787cb256a1004786509b896a19742565003a0061124793500387da169c04a825d04521dbc3bb877320c21d1484583c301521fbe93b85be89631124738442f802a10bc25890030fdd0f0e04a85a707851fbe29f83791bfa37fc6ec860321b2149429f82b5057637c46f982a905560b3c1958ded1bde15942d4909b24e112c629180130962400c30180f5256e1fbc21684b707ba12e46f152b78fde4adc30180f5085a12dc1ee84b91c994ade15f8603256e450295ac56300aa0e8a938c5a91d313aa6167824899c715948f244b181ea149429f8521005e005400892711bd6097495a8e890c1e0acc671822b02a205743b787711d7e1fa4393842b08ce0ecc2588ea90cd64ae62b1858ca56b03d412e92671d2e097415482c3059e39fc2b2877d80a608f43be8228a4e349c48018e5ea4e30fd45bd501582a212b2801c25d15210f0e1f683c29c870b3c154472d8b762e4a217c5250a4614fc290802f002a004c00883791c8603d421792b5204e408c7618e5d0e5a450493890148e5b00bc00a82b30572400c7d88fe1059e3d7c12780531f161cb4114501581ea00bc00991410eee1d6408f8151095a119c21484b707ba40541f68b08a56b180c95a9021057e201c95bc775103e215a95ac53f25694ace0a892b2a56b180c07a82bf21b6201c0a8876f0eea1fa440f842b0c764ace23390c58cd612c2721cf231e4a37ec73692b3056a0aec7218eed1dfa0aac167832b1da63b7c12785a90452431474c52b38c0643668a08775103e3c4e367863c9c870ad41548eec885f122c210842f0766119c83590d91e26396c7219026a1b33b0c6f38e4382ba390a789c0f521b205747898e5ca1b303d4721900321b24502801c2b305523ec2721c0f50c0610ac3f8875b057e047a217c42f2006390c0ae90da9e27180c21587efa4e2201a217c469091610845bd8b8d090605144e3815d1cb639746f383ed085e1ddc403442f88d2120424186f903e2051421783db138e3c4c0ae8e4a885f1fbc3e983fb081a0e841cf83dd0012146425b842ea3ff19a48ff52a98a46148420083b100360f6a953c0430459414604a85a707da41441e15299807600d46f04aeb81ee0d6c1ab8251049e0c7c19081830d2e30ea131c5530086315c13182af18ba339c63c845315d6319e8d98c558aa6010c1144aeb81ee0d6c1ab824f063e060c60642638aa6010c07b8c55253231cc30b826308a631e46738c4f18ba319c162824d0ace0164115823d0efb1df43b8426386b20d6c5738aeb053a098a94cc44701f6098a565cacb18c14a0e2a8860504560a843c7876e959730cc62b8c4918aa03cc159846104c703dc1ac835b06ba2b9c5758acb04c6154c0218373046208dc941528981f6183c2164315858a0c52936c6990c9121563dd8854a4871c441b246478a46191a8d2c20b2349423e39187508477410c11d4c33852a30cc2a985512529366e29685250b39354e1c6908d0b7d34a61c590c9085530ce63088351892010c91f8c731a3a322c15f8c33100d34761ac835b2455346634b83209867180c22880f50ede1ddc3ba87e90eb2207c216906f1667138c31e49a180a6056c03a483586b20d6c8ed47f7851e166a306c015003a497214cc35d06ae0a4a07bc2990c1a00d459980f7106a151c4d0926d0fee346469480db1a290a6630680351666) (ReplayFast.packedGroup 6 0x180c69d8ca50ac61da269dc50b0a1a0eb42ae87698ed2169c6604d0b802a411261ec7bd1a76342c59992d90dda1bec28486a3187a365425c843f17c5365637a86ed0a1236d422a8be317ce135436b8bea987b14246e28dab089230f2685c7bd1a764b64599850b0a1236546e28db5087e342a6cac0f90dea1bb428486711b56112425c86d7263236fa69dc0f91b5236bc6ca86730ce234ec6cc8db9830e441a6d7c6ed0df62ccc3514d959b524b646ca84491729367e0c290e687fb473c1fe4d8f8a3a145c95f439d884a0e743914d83a30e03723efc50b21891da61bb8c050fbe1da26bfc50b0a1a15942b18cd50192355a6b5c5a71ae1359e02a85630a8a143496480d124dd3516285850d19c203246bf4d2781d6447a685c4b917c2124c5ec4cbb8a16143467780c91b1d30f625c8be2981703ac20e4b338dda1bec9858bd08f7b03e459993130f792f7683087bf07111ef65ee86f507f2302c61e87bc9907142426e8c828f7b4b6c01e854507d60e243e187bd1b65320e2748bc2987b111c95d4c0b87d64b6c37a85091ac212e495d8bc309ce13a45e2834914712fe6285818509592fc601e80ad17df1d1c3e4838897bb4b6c6ca8d5b088e0fc428483f9176e2ee426a84d717760d2451a47bd8fb61d043de4b33a5b6079c0f78cab03922ccc6574bd78ab20e5c98b8bd0966733042a085a7180a1f8483087870ef220ac83286cd192a49c401d82290656096c599834a979b151c84b4b3386d2326a4f9c4b925111ef684587bc9353040415547bd812a169c6b341bd8aa64a9a07cc0f9037a35ac2ac87bd262232ea3dec0f9037a35ac2ac89a90f7a36e40ae839718791ef60de8d6b01f226a40a8850b249612bc61e869902b635120dec0f925b636bc22381bc8ebb01642b383a2837b26a40a8850b095a2e345c884951b7103e607c81bd17de35aa0dec0f9190606f46cf83ed1b9506f61f089ee81f32ccc4d486ed0df627cc6dc86a301f2125c24a8be681f3374407c8d6b1666320c3de89f31b721bec37686a30eba2f346cf89a907ee054428581bc979b02549688d8306ea011c1bd89a902a2142c28484b91b5e42dc96c8d2719760adc0798039038204843a887550e461d0402680a701a2020a4f9c9a902a22f423dec9a902a22f444f98d9f01f235ac4d481510dda142c37d8db90d460fdc3de49f3987a26a40a88bd1135236e43ae815d097227ca599cdd1135205442858bcd197611745994bcd9ba226a40a8850b25b236bc2218b33895a36e207ccdd1263603e401e8c8293b326bc33f40f99352054428580f90cd6441c6dc849f24011ef64ec81bda3ee2efa07ccdd101f2180c2a7838d0f8a207c31a86cf1b9503e607c8dd10a9e0e343e2881f0f92142c2848daf070242dc69392ff0c0a1d6c2a782b716661ef207ccdd10a9e0e343e2881f0f921d6c3df878f06e626a4605850b0a1203e46d78381216e349c30292d919760adc3de80f30c7607f40de82a1179a13bc31e4bcd8a1613fc284850d17da2f5c09e920d01721cce3f987328ebb26a4376850b0df614246dc86a30eba2fe45f8475d8a16142424b927e81f337442a7838d0f7e1fa4301842d01ea03e400589a9084e04e43e2881f0f921d1c0a88c0b0dda13fc37d85090a1a2f845e6930704121254883866b0d4a18d417584ef02d21d743988c83016a029a4d4c9a91ad64c7c6d7844717ba367c25c8dcb07ca169c021883b0f7e41841e2809b1a154c7e6e58bdd1b3e26a46b583e50a1614241c090b71a4e4b6465d804108c203cc41d87c90eb604740e08c82a63b018c85f531b88ca11344f9c9f3197526a65ea8daf135237446e58bdd1b3e1bd437685090dae112425c93198d9e2f925eac50b0a1210dc881801513cf149482249a997aa15644d489e71b720e5c9899317a21e4c5634c9126a627156498849e78ab226a44f381f503ce122c2348d8325a2064c988c04920894b46285850d25a14c3e0f381ef0a1204440e081c90972112c523530d87ce0e32985c18726131a9489353078a122f8437686fb1b721a8c2498be2a60b14b4154530388be14245c75301871a462495352ffa5b232ea97dc50b0a1214341ec83d7004614cc21e4bdd8a1614245ee8daf0a1a4bec1ef8023086d4bee5ee8daf0a66440a5eecbdd190529362848a4d17ca135c5f44bf586560d2a5eecdcb07ea00ec4d48bdd1976372c2a68d0b012616a44f3850b0a1a4bec0dc80ad0e8e1d1441887770b8611f411486cd1ba2192497f8699030636e461e846917e94bfe37686fb1a8a1aac12c818518794bee5ee8cbb1b96153468585a925fe1cf43a3874520be20c43bb92710b86450419592faa5ff00ec5ee8cbb1b96143440880d125fe35ac1fb8416a5ff0de422385a90a9a214486f87c90f860cac3bc908b2282170c97dc6cd06960da46a282bb055e3744693919d8202433e30c82aa97bb372c0e08bdd1ad60fdc4f74bdd807203d41bc844f219e21425e8c50b095927ce96c8dae93df142428683d907ae004c2918398817302dc05c872293b31bb437d8db90d4627624d4c9a90a1227bc2848bdd13d927be26a919c935314244d489ef17a227ca4d4c34925f632ec4d482b31a4e4bf46d7844b25eb142497a52fd8a16142496a52fb8692023297cc3f107194bde080812ea5eb27744ef84d71311467627389dc97bb)) (q (ReplayFast.packedGroup 6 0x29ac21b411f81ea1144215811f085a18ec31e81390cde1acc8c644b184ba08aa0acc563016e35fc088856519822f5c6a240b78ac6159469c80b708ca113c6818cba816f34e402085630aca33046a289eb1802158428885190a36157428584ff0a1a12c465d869907161efc3e487e90eb6301c06490bf25a20134618881b19964bf467480f5085a10ac88c81210e46067c09c847102b22c4405b8732980f34e4020851113d6158c2b28cc11a8a12c465d869907161efc3c785190aba335c2c1881b1a3618641548a6b803a092240dd2dd1a89160e16182cf1a3603cc15044b19a7201042b18565198235144f585610abe144428c855d0a16211c1c5866b0cde160c3e4873b1036335c85f92d1009a30c4258807a903701041c587c5103e18f442382eb1802142c27f850d019229ac40d879d180e346c16482cf14bd301e020838b0f7e1e3c07982a1240a4462535c5090d6629aa600c50b0a1a301c0648c009a73158c2b28cc11a8a27ac28885190afa205c96c8c1f008633a465d844d108e0e2c2c1918a998b33141154d1199ae34360308ea89a074b6c6744cc195f6110e2b185650886340c65d44438ac615942be844308ba33046744d038ac615942be92db19d2111464b49eb8ac615942be89eb192d330696c881693e3346c0648cca93d707d40f38cc1022206542b185651a8a32540af86fb0afa1bb4355867713e2142c4f5848d13c533066608cdf0222443c5e84ce98a16143466e80c91af9337e2b28563198715f464b4cc199822f42588c50d1621330666092fd0ac64b446be8bf917c6330c01f80f50a2215f40a8811f0eae1f14663838b1afd331e37686fb24964c22661c5630aca113c2288d7f249632ea660ccc117a207d437d82e50ac615942ae910f25a2441466b4cc183ea1bec17285650ac63254288855d04b62f440a88185186200d411587770e72329466b807b009a0922652c50b0a1a0eb2618c50b0a1a30c40648c1a992f0e546354c958a16143469c80c9199d324e12e928e98d7142c2868c6a989b05440974c43859e193c296810119be092261ec25104ba306a304c0430c11307e34c8db897ff1cec3ea4a4b80a64872430c06123e1205e1ca8c4c8e8315049454635860618ae8e081688bbb138c2778be0897b47242ee441b87e600f41b985a9102e1db484387410f7e41a427a885087470dcc22f8c29211a21421cac3a301f2292c1ca8cc1097a106c96c8db2897b142c28685650ac612f220dc62b0076151c284850d0836168c1eb83e10c6a310c39287770f8e20e443046358a1214342a3862b0836168c1eb83e107be008c009803b0c6a08a43bb87c7071221861fb8d708c6b096c31a8d488c57024c01d85470a12143439e876f04521c9412d82511886352467480450306447c0688811014a0f840dc83d9004604a220dc37920be1db474c860f0c060cac695919d1bad0e5652583a301f20e5420d862a8ed3014c430462b995e0de45f185a90a8e1da43b6862b0c1e325a3b4c3f50b5200ec2a385090e7a20ac5ff90688c570de45f185a9012600ec2a385090a1a417c3b6927104d21804195826f055603bc011801d0e460f7c29590bf194a01641238c9288370e5452583a301f20dfc2858509216e4bec64b83e108360fdc650441b97c600ec2a38373071216a43df87c920be1db43bc9271053645021caca4b0b520e8c01d80f90a8e1424286862b25f60f641eb80130036008c2958523217e30f464a82290e4a096c1288c1f072a1da42df85e308360e240688cab8f921d1c4084c958b5214343bb87730e8a422c40892750b7d30f61f983950076151c6ab8d7f1ac20dd461e876f04521c9412d82510ed130f62d4905f0eda49c430786030656345c8ce8d76983f024c415882f20be1d14134906904de06e412381291836060c667462b87c2292c1d1803b01f2151c31590690e8e1d143e4877704521c9412d825107120fdc3b4462b8746292c1f085a9007603e42a3850d07ee307c2df85c30bc618ac3bb874525ca2042315c5a90076151c11491410e4a096c12885810ed20dcc1c487bf20be1db493886b1053618ac0ce832f05821e5c3d54c1f8076151c41788310f8e1de4114872504b609441c4876897ff170c27184ef09ea2f825f3c3690525292e1d18c951a1a03e41fa85470a1214345ff92fb07b20f5c681801b0b4614ac291853306f242fc67f856314961dbc3b9876d2116180c5f385c297ff03e41fb803b0a8e33ec52587770f8e4be422392d91a05292e01d85470452096c5258cf497cf1b343268d10949700ec2a382290e4a094460f925d198d290e08081288f7b41841e14769985a34dc92e8cd48e4b151c392466d8a8e08a231ac183025d16ae0229078897b36240648ce888d7060c04143b9831e12ca1d1c0f903ce07bc3de8c3d195607243b48a4b198632840f381ef0392122c1d18cc3260632821d1cbe308be150c01e92f90f8a207c3df87cb06ee2ffc28584ff0a1212e425e8caf070242dc64b86050c6a19b4337876d0b560ee440e87f5148611ac23780570745290e285850d17a6135c5214be38a1614342b285631926032465246358c0a18d43678cc09497330c650845f01f21bb437d8509196a1a8c3388a4b17c51da6661876901f1292e5f384d7149528f651e84d7179134ee51784d717551da62a18bd5195e) (q (ReplayFast.packedGroup 6 0x1794059805720d9147e2a2857d00861acc62f851f07291ace02185450afa307c40b851f86f2319a215c54525b60ee42be8c77072a00e41bc838b0f921de428f8d3d0d321acc2be8395007210ac11546b38d324b6c12e8c370c77063c82d451f8afa0e5401c854506f20e2c3e4877904b600e428dc2b9045510ae159826d1a3d0ee62be86b30856338405b83790a3e1ccc66a854500860e2c3e4873b0a3633bc31d91190572333c1dc8c1b187a25da31dc51b19de0de405b873319aa010c2a2838b0f821c9c2158ce103ea1bec0a8863b220e19ac34c8c91199e0b9c17d8ae68c77146c6778379016e1ccc66a80430a8a0e2c3e08727085633840a891070cd61a646488307199d146e1bc873319aa010c2a2838b0f8a207c28d8cdd0a3e10ac6708603057e446431d81510fbd1e4625c92c318091cce088842b19c22f5c67785430856338405b86ed0a161bec2be8bd102a2314c25580390cd61a940c78c1b187a43da28dc379085633845ea8cd50a8a010c5ea8cd50a1614241c090b7199612ac96d91030cd633bc30082b7108d10ae0fa81e70afa122c28d8cd50d6604441bc842b0886306a28dc57d0a361ace1ca8c528a37010c2a280b70a160de41c587c5103e146c66e858388d22e3228dc50b0a12146a28fc50b0a1203d40798cdd25aa332a28dc381216e4b6c665924f19dd10ae023837909161bb437d857d23221a8c5ca8cef0ce23382136c2cf0779056637686fb0afa0afc15c82b304da35dc6778d511a620b3c0ac86a3077b0da4190426d85660ae4136924b19aa34dc68b82cf0d32063c192426d85660ae41bc80b70a1214341de924b19aa34dc68b8061059e3aa497e861905520a9c121852b1ac20054011832b04de0f7c2158cfb1ab6054404d85af06d209b419087850cd61ffc74f442b80c20b3c0418243050e0c7a1ded24b1ac90de608f837908c24b6c2258d608773142c34c83b886f300fc2a3811f016e0dd4027850b0a1214341bc8cd51aee0afc2288d61070242dc21b91031a2e03bc011852d0c0214cc1ef8d5b077a30b488282c305421e446b5851e86f3151c08f8111016e0dd4027850b0a121434232911519de0e0485b8437220634c40778023003a14b4300853305660f7c6d4837905420b0c12443bd8a8e0dd402a84b10ede1f2c391876d077a4ad21bcc7910a3e169c6eb419f803a4ada08fc11f0a4a440c2ac8378823f044408f819f17ae0de6231844b1b69067e28585091a1610da0a9c7d30eed047e08f92db08c6115c6e2411f88ae112c6d540b78afa325c05b8c31006a097408f8153089633a20a9c51b0a1614241c090b725b610dc881819f1976007429682b5250642fc1618cd7049631ac1378d89218e33fa08fc51b0b06351405b8c31006a09742a386b304561dbc3ba878f0fd2207c9338ccd0e6632540a88153023e067c1bc8ce90f4210ac94192db19751e862858aae88571e8423643798c1e0a8421582cd0cae490208fc2cf0a76047c65d83790fbe18ea28dc0f501e6146c6748623033d1cce66b837d016e30c412e80350a8e08ac3ba881f0a16499c6668c9502a212cc335869919760de431d46b38b06351415f82b919764c5464a466f859e0c822c1c0b71862057412e811103ce07d424581930a1615864cd8999091a265a05bc0eb25a2335c03080b70a5a14ac28585090a1a15f420e84170bc60f840438d89002600540178045008e0f7c21e88171aae35ec674844f2599146e285850901de03d421e8ce886f3142c28486030c0a33a485b819e816f4c7466b857d016e146c64b40b7816e067c2b08c95263a1bb437d857d06f2355c2c18cbb0d4a212a2c1c6ed0df6331c2ac86ab0b410de605b819f0ac2325412d854725fa33a41bc931d0afa010c11587770f8e31ac1ca844f10a2362205bd31d19ae01840fa86fb052a02dc1728248816f4c7466b910522de330c2a382b304de335c67f8c6b007e024c116876f20be1e3c134851d0b05013e2be855d0aca158c0278c31263a02dc64b4561a63a344205bc5650ac6013c61880b70aba335c28dc2b30572067c6868c94809f0974027444382ba064c4e3404f8aca158c027819f016e15f41598c96809f013c221848b00e2158c2b281f50dda079c37d857d0a3632540cc86ab02c619dc4f1451b809e122c03885630aca07d437681e70df615f466f811102ba064c28d8cbb0d4619c44ce451b8c3215942b1855d194a335c238c2cf05520074754404f8ac615942be8c970ac61594027866f1975067e285850d13e1013e2b185651a8a1acc60f8be30d32146c6bf80371802158428885190a1613fc96d84af19d2054422780f507161efc3e487e90eb61cec215842d023a067c12e807f00f607fc028804f0e6611c2359ccdf0ac6159464a80710222443c0ad85630aca1acc65d8d450a3635fc01b85110a124b6c674844f01ea0e2c4ef89dd0f921d6c26b811c8a3702dc2b185650a36325415c8cde8d670aec05b451b8afa146c2ae8ca5016e158c2b2866f19761a642ac864b0c320acc68d466f857e02da08fc50b25ad02de2b185650aba15f44f58cc11a8a02dc6bf8ca519ae0564618811f0a37205c60f8b3282b3063c430411f8ac615940ac8cbb0aba33046528cd713d630042b0855f0a22146428584ff0a1200cc258876f0eee1dd43c787e90eb2207c2c1811f19d2) (ReplayFast.packedGroup 6 0x8ec3b74ce5806a00ec6f44ce38086420a670c82b1062417c3bc90590451337e8098ec107ce3fea66ecec9056a3b5a66bc10918a533568108ebb07e63fd2667c03b10223336675822898471a846114ccb8d42167a663cdf11bfe0acc7114cc3a0e60f120b7c03f045105ae0b781cd02d5330615f8465024532ee0348248994b0c740454c97936a0ba264ac1b50671320e036824698d70d9442a867e88f701ac23d83b298a70cc41554c3d93e247b261ccf0708be3c92618c7050c5e19ea611c6990ab530461078c109837081c24f8c108253418c0944c118e2e30268cb9028980f209c03c4c038ce640924ecc9d90a1d02be34c84b48157195433f4003815e000c0554bf9806e2fe2600c06321e12fe603c8be3a16a20e241bc84f106d2f56847812097a33ffc80b83e71d892ef608282a89667018c1d84b15a58e0e22588c12115cf002c056405781e6015a03ac03500e91e4e96d92c4857b0af43c94ae5892e3612433c5b110cd21962a588648cef082c33b42639866098a20dc54b0835268612989a094d700f492447e3840e1f8a151c0690545294638a917690c748a44314a4f88b2212a091c553024512c62a384b0948300ec114451b807e146a51bc03d261928ce2a291348d5b0d643564a1d807a4be2508d2f3142127c624f91ee933b154c4ce4725806a1c924f5c4f31905278e12b8ce2937b010c94c485186e621421dcc3b919c9267602183889333151441c49378aa6118409148618126415a425c54f0715211e8318130903719a48ec48178ad215ac3814315849a0abc18a47ff8caa0b2a3f5c1ad09951f7e03583ae8fa707a40f081c8886300740a484308f4316c41ef47578ae20ec2399c06703f51ace5cb849b13a119de1b090af06a918ee31d82b505663c3231dcee7057e3e8a305c60b1f620afc776460b856a0acc792460781ee09441268d4280eb093c93c807484c7098c63044ffa33e0aaa221c50d018607ea0b4c20702d110ae100820b040e24da1ffc8030fd50e761ce83ff15e2044c4de43ff823204544d1439d930a282408b8a1c86f30a5c160426d8bae14f20acc0b50b920ffa091c043260102e637586f30dad02de38c86a2811f2cb40c840578c0a0a82027c0b706ea079c0f785090a1a15f402b804f25b602e463e8dab072a00e408881c90382048c0ac826d1b320f640478dbf07ea02b451c8a33073a1cf2136c4b907d628e2091c57d072a4c3c1fb8d98817302dc027850b03ce07bc284857d024611a405c913d039205641368bbf09c22fb2136c50b0a1213b426b8bbc82b3142c2848a37149e134c52840b9887e11a428581e703de056452281c902220e5405c84b907ee31c20acc43f08d2142c05c84d717b5048e02792db00ae0ee40f381ef0afa31dc1ca811106f207241368061024605448f841238afa013c96d8c77072a0de40e0803907060ee409187570eea05645e6426d822207d40f38193186e057497a40b98a161424234843f17b1013e02b857d009e0e5463e80b90afa013c40b92d9072a10ac2a280b718b631dc970860f01f611a40218d2882ab11a457240b98afa013c40b8057072a0ee45e082cf0df615f437686ab18fa02e433b8c5e8173142c5ce8bab091a2e52027c04f01720de4215854500ae055425d8d2282ab02e41dc844300c210ac1bc80570a8a01041c587bf20be142428692fd0c3236ac07a9119057235041678ea904860aa4295826f00460f7c68388231b31013e05c83b908860184215837900ae02dc2a2804107161f0c84587c10e4e1f143fe87bf0fd21f2c088804f03ea079c28680eb0116107420b8087032a178c1f080150b0e0554335826d09fe44641598d1f1a5611a42148d8f094613542e144ff81ea03cc68f44bb81e60acc88c41238246047407780f302aa347c30c82a905720b3c69e443d862e06520aac50b0a12185c21e40b98772110c285850902a202e430b843d002a022205cc42b06f2015c2a2804107161f0439384ff0172054402785870b1619ac189905b1a8102e602b84ff1b56110c2158379016e1514020838b0f7e0dd407a8c0900e204440f381ef0a1214340758c7d039207045208a471492250c05c84bb0e26055227fc3790a16147a221c42b06f2142c22184ff0a3f2e3424a8b9089ff0de402b80b7187209746b344438222015c0f381f503260de44e3442b80ae07d40f38d650a3e04441bc842b088630b2215c42b25b63582215c51f06f2015c6b280b70a1611a40ac8b1480af015c27f8c6500ae13fc05b83750856151c28f837919f600fc96d8d6104521dbc07a850b01261c8c02a8c2d02b24054666451f8afa0e5463244ff89fe15642be9311102d13fe0888bd68857015c12d842b02222f5c12d8d3704ba1a6431d8c2c885715f41ca8817183e317a02bc0570afa10ac28f84ff0c0e10ac02b854506f201041c587c90ef2146a303cbf9102d147e05b85450afa00dc28f839501b6322228fc037016e15141bc929d253d13fe2a2857d18220e5401c851b06f246ca215c25b00af10ac2a283b90afa147c02b8699183e205c1bc80f504da13fc1948151031e446412e82b3184513fe1b480578afa317c1ca8039016e15141bc838b0f86422c3e487470f7e417c21580f518060dd402784ff1a920fcc67a87410b52024c86f881120d2181c30585bf04d21c8c0ce81bf0bce))))) (q (q (q (ReplayFast.packedGroup 6 0x34fe6a08d3f03f54c962e6823106a9302638a820f18114c8e32d86590a79450e1869142a63b082c98e5321863645ca98fc20b00e64c7690a80dca28701cc8fe91432051483e389920ea6371c6436b53198dc617ba98bc54d220d36de32080b69aff03dc1288db688ff3e4c15a8fdc80ff11fc03583b280fb1974243400180fe000403e4d298a4214946bf8d29087600741d85315875a40c4987c5750e054c3687281c8a617087413f5309802e007c0435307a32a0ba2033c067075d4c0e1058366a603465c6759068a5ff0d0c149478d8b9a46843c68276a5fb050c0c852fba2ca09fa33ec20b0cf93fc62258ff0a5af185c21a52a18b9217b241bcb87172a259c5c98b5515221614976479b906e17ba0e6c063010d072e0e681cb0f353fae3da87b10f3a1e9c7f582ca992f053c40d906b1906325a192c66b0649164e2ca85930d75496e0a183288f1b1ebc3c6404f809e03e2668c553089e03d4668520d8ada166a5bcc56925411c26389870916f1347e232925a934300cc4d04a6b8a9629aa151c10505452506102894096eb1c345ba42ff85fe347a8bfc5cd22fd10c63308430949f00dc52744b1806a12c28cbc54d148133be3348cee990715e464143fd8a0e0ff25ced2d7241a2eac2468b9c966f465c68842f985f22cdc17e830f164d4be67ec82511e852cde59b82f516bd1d5e203875697472ea45d184d714594bce12d824d1eb132ae6558388a5cb09447a452e391fe483696b849924194b862b492dd8aae166a96bcb91172a124c5c652d590b23d3422d84411e394b4626b8b58a59b05b48a18360a483018492052c9871a4b1e27c880390061f0a962c4e109da2f82961c09f098206da95fcecd04a23c1a73bce7704a23a7295dc57304890be653f8a9b05f229ca95bca7f15360c444c94ab989222ae23c1c54700aa1e0a6edcde704aa376a953d2a704b2093470652a79c62093c7a3529f9caa09447044e15a18e38528acd1591eba093c72d515984ba094470645ed8bda456294cc5ed06c14a161078203143517b68a385ec8137026c942528f88be111c729528b849e39ea941c259049e3d2293fcddb04a2379a93ec24f1d9d49d67798f01089a3be288cc0f5089e4462937c1bd231346244ce52298a8e409a705d2672452096c1268e0aa45348a4717526784b209741278f44a49f151c2a685531ff549062b98246a453094470251c18aca094493e4fd7a38211942278fd6a3833f042288fb89bef47046fa8df7089a37fa8e0d1c108ca113c72951c19c7e114471b4e17849e470231ec6050c79380670b82511c014876301863ca41b123c5cd407580a601d2902ce2d049e3d0a900c4b50956051424451fb937247e624d8b54a3ef2e6c24889caa3e32a6c894d129152147be53f8c11152d47b654d8a97093e264a8ecca91152e13a44fc51cf95362a4424c8a96a39309741278f2ea383014c3c1491d8a82152c7fa4783806a1e0c115490f923a245c249890ea15f188c85751b3807e37d28d4c553199d441e2d48093235202a280ad1072029465e38992e8a2931c548a4915aa31b135c5db50738322065c0a284aa82670bfc0995015a0e6405233ec7110cfa0d9221bc107086d462e10782071395461e1078207110145de2a38cce93e330f44f889ca99c7154c67145ed8e2a17b28a2c713228944d610787170a1e447e8529150a22b1c542f4910fa28e4562883d073040e08044c547ad83d207c40508b2c87af16c420183d68f371e6c3ff46e586a2195417982970dca1e8c3d691038ffe3fae0e8832e87c70f8c1f583f507e23faa6a2c7af1a8919f642a867ca1e326d48ff47a980b208f2315c4970c551e6e3d4879aa1bf1d6c4144add816a02cc56e50c589ee13842798be4a17f363c21d50b790aa47e24a0c20703fa250285ac20f0a1d2766387865309262762857c10d08750eae1d5806ea12f49e403d49f182a230f44f8849d1721314e01d8e6a8dff1c0437f86f905d207ec62987010dfe0414683508f8e2a0d92846c5310a6a1782843c1030255421630c82a896eb1c3c3888b749ddf0ad47774c6b8e2231aa841c0bf00dd20b601a882ca0e7083c1018209130941b65838b0109aa2bfa82cc4d709d22e3a82bc81b15d140c62b883ac9c9714847254ae9a3f62ba280ac9bf03fa287a315c1390c553a7e3888715175d392e29185e09be313dc2718bc29baf152c5fc4dd182120cc41524dcb80ce0ec26dfc29723a536e62768a9e93e327c45d54a178226045c50b4db385663eba6d7c11514cd36a611882cc9b331ebc3dc4d958ad2166a6c7c52d0a661782099c1370caa04ca0a5c2e505c6052c1234d898ad2165a136c5db04d936167ed90851f7518ae10381130c5535fe2428481029a0ec26bec38106fa1202055c2f9015535ee835831e9aef050c18d90f48d03185c325467d8d021b6c33e4d6b835a07226b3c3f51d3534a62438d290901356e5d98b970c622c1a6abc11713fd35263198b049a8b0edc8d04c1b8622306a33dc79d059504ce099867a9a73053c1744d31841208144a84d2b8426110a694c1490875347e09b87fe9a37133426381b121f53446389850e9a1b00d49714d07821207ea681d0311d2a3a2c1f28e8c99ff396c72583ed1bcd023e2948527011d33ee0da81af087533d601a872500aa1e0a677c14f05cd33a6021822a8477) (ReplayFast.packedGroup 6 0x1c6435550f18c2e10ea86fc6f90dd61aaa7ebc6410c8614f2633c04318cd300e60190208da31c7c3684abb8932123455d4dc188aa3c2a6ddcdbb1e3e11647934dbb88b611948124d7f8cbe0ba26b9c65d090935b63388f529abb02540544d39807a2c562a28565162918262a986088a2700f404980a90e7a1d1c82f87c904d2144c1c44d33936a41ea690d2c120b934660a2865d0952121268ac56f0561341e84c899c9a0b02dc99b8643218133de88590a88563050c65d40098c0a0ac40044cf58cd234e225ec4bd133133ae9529270998b086497e4265852e477c90591d2819309940644cb188021f7a20bc417193b0a3c20a4c7988024cba630c61b08750f6604e840507b130c6127919697df14b4292859695d717f42cf4ac58ade412255fd2a908020e64008801325020ec250ec401076124f62fe841e91c7156432648ada6764ad244bc3e12385224e32f932090b7123c33f484da2a60362420d0f120f5208629185330c99205612e8cf48f4731e46dd8d050126205401d87a30eee1d141fa80ac8f4736ec07b81f303ee07940f6835b06ae1e8c8cb8dc1049a35fc68c8d3e902b36ec63c854d0dee0d5c1ac81b906961bbc36b88150d9a07cc0fb81e503da0d6c1fa81c122be170c658883123b61de46909197055e2bac69f47a38f46450240ac5a91a091e8e1ac835b0f451ffe22f8a1c8ff706e405647f18d9a0d2a3d1c2bf056a32c48ed8d208f3f142c8d146038c0603d4898479984f2091a3cad063025e04c40ba9136839f111c2a98a1c81bf01149a140d981b2073c06f476b8e1a1ed43db884f10664c6433f475583ca07cc0c946e18dc20cba1e7c3cf1a351d4e290852d0c990c9616183248ea30c3c8144749846202cc2e583550dcb461406e46d18632197c35546118b96183e38992e9241d162e7eb927481f703ec307455f8df24904173449fa6623e7c1598f0a885b154c2a38fbc885300ec1168ceb0149000e5f7800286473eec7e8844f1df50a7629885290b310996835897a846f206c6418cee846b0d6c0a38d070467197c172400d801a0c8c67b8c611ada49c482f876f2282465c15982b5055e32746b98aeb1a650036191835906ae318401d800d05660ad41578c9d1ae634cc5758cf71ada15348cb87770ee61d14845823306961b341fa8254846735b467b803b03720fd4834400d801a03dc67b8c611ada4a6c8a090c70ede08cc11b8231112e1c8a119cc611ada45043b78cf7218e4a6c07b835b115a1c8c1198a5e801b0d741ad80f70646003414e829f158a33dc6308d6d04ca15348a0876f0eda08d452f432386b20d6c1ab8d15252a48dc61991db054e357401d8c9d0c02436c22882bf02a20c8c6a4439f880230021a0c54d0e52465a196c5650b150bfe34a914a8543081c105893c84ab16a42e1423d946a2eec2778bb88013159416282550b1a2084821878f047a002415042c9a34e41a211dc0930e45076634a84aa83ab0fdc91841d1a39620e20e5c131068219320d1c551198a48720d0c0f508a2180c216413b8a8e097439291992571016e11d8228801f0bcc14b86550d6a1c143178feb0f32072c3ca884d10b621041bc8c310cf21b4401f84570a8204ec3d59213034a0cbc19681d303a207540d081a30b521ffc372879f0f4617942af81d904ba0944007811d0ea21d543a9908b0ff616fc27584a305fe1db4391861108d2016a007c49f092e0bfc00787d10f9a1fb4164881485ff224c1a188e2801f003c3f8876b059310a4308400f8f0e003c134805b0b9a0e7a0ecc03f251a08a209dc62f0d6a1c1414b82f30f32216c3688655109a19e42a0879506f230c4245803f02223fac0e588410e921e7416482ff0ffe09442b281d7026a076409d86e50bca2afc22b84ef023a437c2c54abf93362afc543821903260a4403880dd12a1072e179829703951e663cc87a722054db690790a5211d4d6e2fe86aa9bbb377415a8dea836706cc9ad536b8422064a42fc85f0da14da63e5839ea6cf28ac4e5811316014d96361853d07a613329b1c28d06954d8630a86170fd5217e42f87bb06cd4d7e2ac83908e5b2e5c3968b7aa6bb0c74149535b836200b28bec5d31b291b1e0da917c8d871b0c363853ca6b30a0c6414cb388aa118c6594bdd807a2f749a345bd8b4e0efc82785bc90030efc40084f8a6af1c7432e86a2a6ab011c0e65353a0a218cc8a0534f82a64962258c2bf09614d1e2838503268d13e62818501269d109e28185050c06109a1ffc5030a0a180c22484f907fe109a27cc5030a021b3c22484f8a6a3007487d534f8d9e13e29a6c3e107214d2e3fe87d0877f141c28185a7077d4966283850524b14d2612d851aa68f02541e05345838213ea400d06110014d0e081802ca6831f2c66d50f580aa0e8204cd05f013209ac0d087228c1f183c1504081810243d299fc5a707894cf60188078a6771f543bc8724a46b159402987bf246a479682191e4a67312a403e478d81761e3299bc6410c8609b299ac35b0cbe1c0a997c06d265d4cce32e86a4a6630afc15a8ee4a65f15e41d8532d8cca121a923c1310325356e8cf82a68c5b356c3168afb0c5e2e526a4c551248d18b63168d488c37187c30d8702a6571984381861f09114ca62b78248a64f270c4b280731519438630a86130e0542de1058711216e0d926a0c0bb21c1)) (q (ReplayFast.packedGroup 6 0x1c0c30d868d0cba43ec87e8015010e064a144c21f0d920ce20e5c31d069505b655989ff09de2ada05dc71525d500ae24484ac803323ec00c8713093a00ac43a88712552483c10688a72326227a015c8750f55006647e8019113e05b401588c510e2104c14488ed114e02ec2e6823104ee42b43d887e511f500ae46b829110e100860758e0a803305b4462801900420344043889f063205b4297824905e223f40158e0504620a14453402b893a006401080d1010e072c2978249068e14dc015869905f64aa44538231055222dc70782b51c050bee06882fb11f50c6644f8319004205b4297824911e20dec1be88fc86f7127403881cb068e0dec1c08699030e49f21bec07111510c6618c828f11f90c6644a887e82db0d1c25c831906fa0e048ff86c711fa0a3c46b820705e2127429387b50ebe22540b6813911e922564388073113d149e46b82070a4d1b1e363887e8ec31d343db83608a4f0bc41b044b991fa12e4363828f068e1d84446912d251a0df41c091ff113e21fc47a81390a4d1d8609a81f124ea227c43f8527840e149c03988708a4f0bc424e816d0ec21d344768af710e112e646b92a90d8e149c297912d09720a34451859b1c151b1e47e83470cbe0c6c87c889306fa0e048ff82f10a6e00ac89685d511f623c4155832b09ce1b1c4818d3d0d5921d624e913485f721c4105849d0e2e143c464880d11da1d3494683a5114d0bc6178834710fe227c43a92a9225a224c17d4875860222da17dc8c505de22da178c87505d614dc01582ab05e222541a3865f0a5e4aa40a542f185f62264178889a85f70c1c17d88ae919302d46c148a98bfa382a450d03d074921d643a8895861a0c0c44c488d8cbe0b9a43ac33b11ad20663188305216d204e01b8be2868f204c1a3833f11a1204e47d890309ce23c2363c8f508461b1a404c05500ed1d468ff84aa8cab2f447598fed07da3a821a3c751068e195444a84e711191d4647d91d50caa1d4426a89148ea3139c32a4347868e240c27a88f08cab240c1a3d2a5068d0eee103908e868f240424e83470caa249c387828f10ea083428788130f760eec3a888a08cab23ec26888f0868f0d1c48d892d09a224a21a3c90512620d1c4938655093a447a32ac34511ad0d1e47d8931115221c420883470b9213444854347926224041be838109a20d1c329865524390d1e35c850306a2127440c84d71012223485a834691531ae428183511202127490788091192194c26888a89193127490788090a0624041be838109a224448ff88c90caa22a640c85c90b9622a44854905920a246448a84e5124d2416482890909a2241a48cc4d309b224621a3c34711ad3a6e76c82b51dc105a609c81689c9f0c1c1898b049b53083485947ab8516235a24ec49d0f5623ea4bbc2ef1b511eae4bb88f48cf719ec3d54e41887e3c0a6bec1e903290e1e977838699d31c2c98e4c4d8e2a17ba4bbc48d11e11276478848b1afa1274245897710fd22a694688a8893b1274480497786fa0e0494a459d83de1c0a29dc55319d1144e32f82e2897303ac886444f8076025487644258aa6488a1ddc28d11ad0dc68fa83711fd20fb474d437187ca0dc21bfc0350a9a1ca4114437187e63ab20e5c37b06e238e40e5889f06f609742128ff483970dec45b8537005623141548f9b056a0acc14b8ff903963c121b8c371008622dc1bf844f07760abc15a889f04ba093c212889f06f63f647ac8369225a235c75d8cd51f0a09bc289837d070247fc47a807310fe0c6c85b8900889f010c1b8837f113e097412c824f084a3f641678f58884b149c297859b0b3a1fdc1428871225a01cc449887e8777149c29783bb084a09741278fa91e72166c142912c884b0df47d0802b0032113a1bfc537005600641be82a906fe3e841dd8425089f113c6268976889f154c93c4425849e14ec79c43bb87023e9c775844f11e10dfe46288b706fe0e0415982970d8e0eec78884b91e2d0eee46288b7052e1b1c15a837f07020eec80884b920310eee46288b7052e072e46885370056149c00c81ca86e322dc29b802b06fe0e047278e4906e223141548e1f052e12e43634371a5d238b42a98043116e14dc015852700320dc470f82b5056639649488df886e30df41c091ff11ea0dfc7248e4f1c8214dc0158371059e0aac704832b00b21b1c212842307161efc3e5872307761d72974c3811c9e22dc29b802b06fa0abc70f82a9055647fc19588f50d8e108c4784eb1856a3ac25f1cbe300f54b5637886e70d4d447e88f90b48f53159c3d452c19e42113c80c528b89164b5284dc4ad2136122247bc2d704911b1e1bf838111a21b1c47b493584ba4a2a498d2c112621c4c49a52c18e1a1c3c49652a98502235a952c37f07024af294dc5c922894a560a284829afb19746be528d8bbe0df41bf80cd081949d61be837f0ba61032852c7172422429498151d5835a4752829c0cd20a5487646491ff12211ece3d981a4a427433c4da81090259482e32f82e3076a052a30fc61f086946fe18d91bea3bf08448d64d6b842235aa8e5cd19136a43e28d1c2311e8929ee27789f8801f29ec0078a9ca333371c1f98c7ea30b41741f14a4789a613b42728a46a2bf1c6425686aaa297027c1ef51378aea197492b4abf87ee2afa633c55318cd44c630b864ca2173c8415a8eeaa207) (ReplayFast.packedGroup 6 0x7c10e80170a6a22941cc9309125116661598ec68a6b007c00b88948733194401d854d00420da42db826f0526178c294801726120e641f09091105e1f1c8228083043a0e242cc4399810614a40128535043a005c1ed839911d60fb41f98f4a8ca300841b485b704de0a4c0418529043a005c2079309073223ac1f985999ea20974703429d843a087c67a802106d20bac041801f0a6a14c4147829d0b32050c10b82e90df2039448c865108224b8c1d98885081a238481988d88ca30a3c010836905d62dd4455802106d2020c2db88e511b635043c4911c8b33416c010c21d004216643284021843e087428988c30106087c294821d002e1e6c0108f331e5639d47a3803b10b61d2e39e874520be1ddc3a5485b90220f841f983991e8100863cd82ef10d6087446880208f370344328c01f002e021c328474ba4e20a5c8a04651843a24b47054083843a087c4368cf501060da417585b710b6237c470874b051e2394389865110f6235c45181392272143c12b8cf68ca3020c1b4885b11c21d2c14788e50e2616dc2e5821d043e21b467a88df05d6050c44982e911ce194424985850f3619fa3a5c08306d2216c470821d043e21b467a88df05d616dc43780b3041a1d2c44988e70e1e124c4ec850f04ae42ca3a5c8e110de08342db80b311be0bac43d88a30e95216e04183690b6e220410e821f10da33d4175887d1126216c43980b3052221c4497487390ee21e443984932269216e436821d043e020c1b4888110fa050c17486f10dd219444498cf505d6095c42d8877041e22ba42dc20b06c21ed442788af125e247c3888c6b10b6243a457c3610f6a213c38b9135115e22f449086790c4e18bc36b8922915f1234487487d843a087c67a82eb11ae0d843dc874f10fa16dc4578073074922be43b8873092a44d2440c86d01060da417585b7051e22bc19488d712220d8409a87b71066231c89a88811256249412b890a918f087410f886d19ea22bc47788f8918304b41a548af851e087410f886d19ea020c175889311574b8c442d135125624bc973876b8b0a1daa436c5b70462230a041c5b70462020c455886d060223041a18345110a233427a88c690db020c2db8231115e0874496926710da16dc1188885115600a400b8131118e0464498c2511df921b62db886d01660d0c1a488c119d22332496c5fd119714a449648af810616dc118828b118222ac180821d00420a2c460828f11961c541b187b7106616dc2e588ae8107087c10e851301061666147829d0041020e10f821d14e2005c00f80831c1614a42898598925b14c42cd4929843a249e8e48e00924b081c966491b86d20c7a48cc0f7077207ea48acf2b04a23dc2489ce7504a23a4a2cec1ed0b39244610f821d1afd242e2e58c4c92130f9c5ee490784a648d2482c20f26d9240e2aa8b7886231c4418849018e2e42d23ffc54f0ffd23f618b8cc491f7151c9a4408182820202150c20f054123d632c8db68e131c5c384462ba6262f5a062c01904de16dc0624311862218aa479c54d19c11e4e30b879291e313cc962478384ba1e0a055c711015523be43e849511e5236644484ed11b123b62e585ec91af461c470820910f5234629485310fed232601e9068914b021c8ac45b7914a0a0c2db45998a621662462c5850bdd22de0a29338915f15f42f745b78b6e0a1445245b7914a16dc20e48a7841602ea451c8e110f6125446f48a1816a4c7236ec6dd236d22467a382511fbd223e447892511422242447c8a3111e134444548a389ae13a448948a189ba245a44fc207061a02ea44dc33906952266105908e912b021c10e887f926a49fa370c1f104fd17a6186931e8b6f03342ef930a8b5b16b42db85e882cb081403981648b3317f42cc42cb8dc20b2a144c1b5051121d629485390c9921c6388931c90b3082424d850e8f57045408b8a0c8d8f228490846c5841e172405d4169892a05a229bc6850d221c0a297cbad1456138c5d045278aca151c128858c899f1be437586a289732e3c5a38b8d04ca2cc224ecf4d10b24a2c960441383c607ac0e441cb8396032c063840f082510be5ab8b2716b209945a244138032078c0f58413231e0722209c8f911d61394477437d808e021a1bdc1f106f5072e0f881cb06f7102499c42918e2e4c720e5c5d30e3a0c6c06580c303ee07c40f1850d0522103c20484050bfa072c1be837b067e104c0c9868d0e061b1434c866b230a0054154838123e6431450a4413810e011c1f1437b83061c7420986f106f5104e0c3871d0d4644f41f1437d8396103c148833f14420df41788bb886fb13a411e437b863607dc0f881e303d61c0c32c868d0326193c19c41cb8ba61c7418e81f70a1a072c38186870dae0d2a0e5c0190a1a07dc18d871d0ba6356c2fe84050812103c14880cd0196090c06381f103d619ac378857b03961b341bd818f0d32061c30f810f06fa005c01790c1184610bc1c0841314ce27d42748a6c8827456420992651c8d104e49a83f515f10e06663860b027618ea1bec019005a4614475437b8032030c0fb81f103c61434682801700524c249234347856a352218cc45508a610fc7f942f189ba13d42748bfa8523101414882f1063a0bee364834a85e310140f584cc8407080c10081ff12c50a462e9871d0186032c0fb81f103c607ac28686bf099e))) (q (q (ReplayFast.packedGroup 6 0x326c0b18c16884705740af8c26872b047c0b492f483b3047c0b4850913fe2acc26b8ab0823f0bc4285811f089610fc211839503b215649888cb4872b0bc4211811f087e112c1ca862b18f9108e08f8447087e112c178816903ea1bec6508d65183e023469b8185185a069407c804f04ae08bc1738bc11a2e0b141578a5e834b108c178411f85e24b6c0b4888f07c2047c6b0846108a632bc6d58c1f011a34f40c28c37034a03e402789071331047e17892db0ab2047c9888cae85e31bb437a86d702d20bc42ee8a4c85e3142417887b309a2136c52b47b38a120bc452a84e714a517760b485090bba4b3c52445dd8a12177235cc1690a122c6458b84d7141d195e3d983608c6b1a9c57444238d2a449a0d2d2d9224e1a549168db508be35820b4c16903ce07bc0e4416986924b6408881690c6a136c0d2850b08462c8c1a18c77072a195c69e86b91b56061c35084ae8d73142c5fb848f08aa2ff434b8db48caf2ddc1808ac28c6b06940b481e703de142419e83430692072458f8b710c6a0c0455e46358a122c7c5fd86330e164b6408886570c6a10fc69e8c771b6a1a5c1ca46358222142458f850b17da07e40fa81e703de18d44f686b918be34fc6a8869507291ae62848b1f16a20c6c0c391db16860a5c6914635840e18d232bc50b0a1240b43248d51238a37120d2c1690a12139c2688657034a0d241a18b728caf142c284834917e506963a581698a122e3c0f381ef117622f41a4833d068607245a78b1d16de05a41808ab682d32dbc2858bdf163a1c5c35c820f0cae2d0408881f50df640a43da87b10ebe1e9c0b481a513ca0a5417282e921f222cc2498bea917b0d245f448bb89aa2e42459c111045e0b3c459804f072a323c15a8c5a9167225445986970c9122560c386a10651108e285850917ee2fec2118be8911f223c1a488948caf195c17682971fd60d9245cc28515b522ce4598dc4916b2aa426a8aa2912b225428488af914e22bc5e148b3856a348a458c9d313aa126c5da48af9796136c5dc48a7914e139c2688bc49157229451f84d51471229e5dd84d5176d229626b84ef1789223e44a8509111e228e45184e92319228e51c84d114692276561862f1581225644a889d19120fac6d1489d87ea0fa4638489593de22546b883f518c922561f783f11911223e284888f149228ec26c8a52911f14244f588f11771222e15582e8872741741c880110725222612d825919fd221e15f8eee910b320c40d46618cc205242414883a4b60ba2440ce97056a3a1243ec2bf1dc521ee35f86d680f71c9401a876f0eee1dc482187390e4e278c161807a8c6b04e431a4017802e227243cc255209e495203dc58d0e5e01ea43bc083032521ce0d6885a90df1554326473395fa2c042468afa80d701ac399486d860a229a435c37b0391217633b81c890b7084c0e441d383a6075c00f47e5819600a23d6c50910a6446c38146618902206c33082a880df14c42b7856d00de00a219ac33506951e6e2a680748f131be437586a48e97123489a459180922b8a2c7c56f0b3514462c885110b1d15c62b8930e803300647eb40df8032037a361c01926c91aee00c86c2836700640d94677803246c22c9c0190b25194600c93228bb3006499b453d80321eb2136c01904d914d600c9216877300648c74399803217621bdc019238d0de600c885c859b006489142cb80324302163c0192139088600c86ba8237006481c408380322cb2016c019207500a600c802c8043006429e401f8f6a1ec43ce87a70595005e10e808300420bac1b4801f0586088419086870d2e1a4c1dc811b10ea03dc2db8539043e00a4294821d002e1b3419f86d325221c0c76a8ec91cc23b1c2e383f50b521d2c01d916110220a5c33b88ce8237046c1638875067e22c408c88d2858f21d419f8349110d046e10e869707721a4c34382eb01ee16dc10f82c7059a21d436683490da6220c4458703052e046c2e38e731e7a0fd47948677262d0b363c48888858f0cac07b81b906961b4c38185c7058e22cc08c88dc858f16dc10083610f6a1ec43ce90ad04ee075c16382971169088600f82c300420da4190801f058600841b482eb010614a410e801704420de40888535123622cc45d888304020d843da879d059a22f425490451da23d6a1bcc22101060de4014821d002e04c476a8ed71cc23b1c8a08773211630a21bcc029002e04c41cc4221803e0084041834906f214d411043798586246c108836905d603dc2db8539005222cc45f870b06c61ed43d8879d215a0b346a088bd1172346421d81ad06f64152110c021003e0d2419e83690106087c10e865106f2088479e82b51ec10de610f821d11d2233c1bc88dc8ca3087c10e891711aa24cc1bcc2970c663cfa110c08307320714010801f0586246c0b98211069206e407b85b70fca1ed43d887970f3a42b44bb8d4104421b3c5088923121a0dec0fd4221803e00841758083043a39fc1bc8f3104420fd4675401f803e0084328831b11850d1e30283468ca3007c010891b0a7214a445a8651244214e4294864d122207a410e821f19ea14e401486d321f6132c44747898a7214a49104651810600a400b8535025e0e6229ac21f043a0afc1598f3e8733087c10e8cdc853b00a400b812e803f23fc010836906420a7400f802106d216dc1379238803f) (ReplayFast.packedGroup 6 0x37a2768c3f307ce3932647d1eb191d12e625c8afa91d7041c4754a23970e13a45114ebf8cba440a074c4b50f45038e07480e303f51e7e3cf87029d670ccc1534ead9222091a750c33309fd3826072891e9c0f237c8dd4e0386020c3c5824e01a53e09741278f589b8b4aac84843638e220d8a6dcc91f19ae29c26dbc0f7049a03dc1278c249b6b42e47124dab9fb2097471647b380761eca6d1c3f51d2d360e12c824d1c1135fe1178245119b03dc4664d658fbe35926b8ccf5190647fa6b2cc830fce0eb2442c88519e9292e0f68a4a9ac307a4050811a84c7098c5654d5d972e2e445dcc4ef1449279654e8a9713bf139c54849dd93ba277c26a89e496c72d8c89a8bb8846308c46a04d5b8d4a063c05b4bc391462f0c5dc84dd1475228e52388a29a7b34f44fd84e513fd34f62748db893832df469e8b828627393c189830106122702189c313160915ee332857a9aa33d041288fbc9a9309347af431386260c3c4d14433886604b269fc5d5248134f62498b7e92470d640fd452f8a5e248c82c8a309a77492c3524d378a4244ca699c25d1519020e041802911860652691ca9709ca2a4268fca6314fe0bb45394d1786022d52549ca931522123454b4d05958644d45454cff964e4ccc46e4cf7975a338689a8b6099bb122c63548e195de44d458644c382860d6c33491ff11c21c0c08584c2999b33d4997881a998b2ba45f6932f19e932be1228caf0485330e2458cb594fe44d454b4caf8a424a1a261c1e90912130c21d4ca1954a44d45404c9b951a2a5c27689f8992b2dfc647cb8509de2882644cb5518222e4263eca8d18ef2a742758a9698e3282c2768b0098d72d4c6088b7e98cb2dbc8bd4c618b8a064a62fc5b50041316e0f281f3032119fe386867e989b1be437586a6986f1944351424b876a1a9432f824a985f1b2464a41af835e07ec0828338985b186c87d4c2796c22bb43178b5e984734cc8354c1f809e0eca60bc9110485302e68d843498072dbc3814bfd8de20ccc1724bf780ca092253dca9d14f62a5a5f9c71911b12fb6245905697d723341244be385ae1c0a330d09f0cc12f7623088fe8f3f1e7c332802097af3e741598f0897a3119475f4bc5896a4ccc2564bbb841224e2596c0190f11057e5968dfd02be395a5d2d20318052de674a83e91d192dde30d8b75820e43ea5b9c21103912dc623084631f812dbe333866300412d4636987028b6716cc3814b4f9b763fda5a2c6870d261c0a35cc6b916b52d0e346869f0e0511e623c870296832e4482c8a248ce705d40c081fa801319cc2a1800891ef15dc47b4b2d82c6056c78f4b278de21b9c3524b13a5a2286a588c18902ee07ea57ec179031607ea33bc67703f52b062ac9130957743ac4084ab9842606ac0e442218e32088436b4ab79626285459085c922912ac604190889553070452a8776836706cc2654a5f83da07940e44a5580721d643a28b10949b497c1124597911a0b9c2b5859694971bdc2664a3f8aa200fc9694a398a9a15447934a3580763334508c03b1ab928369a584a093df1bf437786a693db169c66149eb813e02740b849d9857e3c3a4eac8d50551274e26289c88beb17d46ca49c98b660f7a49ac4c30b3924ce35f81b687a306cc1e880a0925f0c7438f86a6925b1c0c36b8359069524ae88582bf05663eb2494c2b305723e4a491c4ef09aa28a2490c1e32305247e1ad814303f524668e1911303250e162a98384922f031413f491180d201940fd490f821a188c72144bb8a86410215bc5530975015e15b8056921b008c09746fb86ba0d6c37d80f6920f197425486a691ff23fc78e845f1e0523fe22384491e15212615f8d1e857b1544159803f249a0af442487790a3501ae0fd86770251013e027806a8ae3013c2b8486b809e21aa29bc04f0a6d23be0278d5a8253013c09448eb809e3182474c04f23bd1e56027879491cf013c83348e5809e400a11ac04f046910de027843691c3013c99544ff809e13fa30dc04f0c35237e02790e091bb013c98a48db809e44ba46cc04f2669211e027884682e3013c0b84817809e205a46bc04f21ad1ab602786ac91ab013c8cf48d3809e47a2468c04f2359041e027810686f7013c1bd48cf809e424a466c04f2201218e0278862918f013c85e42cb809e0b2a429c04f10a5230e02790628e07013c38141fb809e07ea45fc2110fa606522b0c561117e2acc24a8aae917f126c55c446b808a11aa45ed23707ee17c245dc6510d4d22ce027806b076122ae8f988aa82d303ac0b4488f82a2439a3c6c2310f191ece8698bcc8f2314b4292859a8df72cd41188ad68deb1dc439392ae8ddb47dc246849b13911ae65ab8495137118f601a824f14950bc62a782f08c5719ac82d45dda2d60a14890450d8a5a192a285c3f319c514260248130887f00448e84423a2522aec5604395808a04c2178c2b7185d07e683087e90f2103ee3c780fa83eb07d41838301137107d64c9830314fd03e65d680f913a107be69d8ba483cf1a5c82d41d988d241fa0d2c6a1030e0c9a0b4c1830115047e2a882b50c7903e624a8b9e809f0764178811f009e094407c411f83b210fc211811f05e205a40fc81f503ce07bc35c81a50729108e2fe850d18150e560cc808d072a108c1838d3e887f0bc434b85550c960bc434b8d9a8847142c57486970846)) (q (ReplayFast.packedGroup 6 0x23c645188f1178547c626a8b8ea3d7271c548807312cd47a62e5929898bf2f0c26c84f314a52a0e5418209253508f662f823ca3bf38fc1278f52963f139426c8b1e8217193c154813f0325036608592c28147028c06c51d581d60a4a426c0a310991e7e37886f90dfa1e7a084c1090551474631c897b20a53fbe2248fee964b2c942df4933848a23343608932a38f1484295852d13523192499c22f01ee09141218c17119a006c00e8932a19b433471e83f51bc147160e29110a36f2c0489a8aec813b02741dc48a9a26a2c4a06dc8a9051a330c06d51b1891647ba8d6c21122220722869d0d305fd22ce02781fb1166031c0144b6f96de45ca446c10109fd10c621888b30762006c0db46e18dc22232826d04d212139ae00e80cf0209173e2e786ac965b43ec2c545d18da614da2e7c0170b9e17445964df99c1632d242fc70b10bd29ce32d8a72875705341d547298b521ca2232cdf908ca39625e8cbd11cd5467e4a58c1112a10eae06583aaa3372dc4779845f1e013d067a08ddea31f16a46a94d6183e2358269ccac318222a2a4bec97d123b0fc41f78e9481b734e42fe8285051a463c3768d39050a320c2fe919b1fb238b47ed8fbb1f8600dc48e8dab01b5466e2fe8d39050a463c11b8b9ca3273ef412e8e24a31f1c7486f90e911b235fa8c3c285190534e62fe828d230e1c7486f90e911b234e47058d1ea31b2a4c65a4d39a30e1c742fe86ab0cba178c69c8e0b1525461e14686ed0bfa178c69c8aa39c16473a4fdca9713f2260626b8a9492ff2a944fd84d7154525f67df83f51d15144e28982f68e531534394822c92eb38cc15f8df2891f25d44bf897d091e26028c2c2bb055e388a8c1cf8d056a3f02893c01107651bb68938a7f14c60c161828a9a8a3f1bb428f497f893212344bf514599c63eea795cf2b049e3842890c01d224115d69978574a273041415451338092211a533ca75150a0bb453351318bbe4bec829512fa3e232d2550c14510364cb41244a9f954a2a842468a9ea25b07940f9819894e71bc432c8aa685e72a6c53982f314c542ee0f190baa25315b460f51279c062d7c1848aec9cab39546ef5123a5aa4c6a72ac25d1d25376e9378fba9b0723ac0fd47df9b0648122baccef075a1f7c2ba82e68c73177c31c4d399b0a38b47a18fd91d223eec12b8d389b5736ac12d8e548c73033413f42538c72376c12f82531cf5448600d81b712210e1e1c384a49ceb052c8774077806e01da31fc6a913e118e67498ddf04ae39d228ac63f0a2a18e272ac2591ca9447e7f182bf056a3bfc3278f96a23b3b2c1278df285971a3c34182caa21b07144884cbba2ca120e835897b0902120c2bb8cbaa217197496542cb8596237c43751098cbe4b2a4e7c5550b1d08de11b8243190609140a6932c8617273c1854e4f8b9645124e7ce4f134a393c18489ce86170c2c54d51018d9e38c2876c557241943ae4c98a9709362a42530ca6d226a2982870c10505553a6e74d82b3057e3da2720c45308ae39027d5c69311be4382782cf05088e3c5a5efc74f15ed1fae90c87ea93bb277424a8bde9e7b2d7c2c28b5c9e3f2d845ad84d516b12e9e26884e7174d2f3e1288ed505663cf259fcf1f05663eaa524c2511ec123c64788a4895bf2acc59f8adf0f1a2f3a870c6cb1689435e168833103f52f7e5ef84d517b1434e3698816a18b1bf437786a29e970aac6c784fe820b04147a550c1918604ba5eecfe1056a3e52007ca73001e2a6a47fc8ff08c62f7285ec65f0d4542e637e86ef0d490c2e531830b132542de77e82b31f2942d62a3919b045142ce5308c1114d941065808c1115d927264e483f8926b3d648ff48eb926a23aa2f8c5f11369248e8428619021304240828923054d3fb62d883dc8fd71fac1a54c39987241047f649a795e2269c1868a66a13b271c57d81131449424e32685b39b1e237a2d8c5b10b65147e28f89c68f4327243d088d882d7044c0b550898a8e49da7cdcf8503ea3e6c576506797e60c7a831c6d3202122c64588b7ea0af0c1c4e3504f98ba0fcc6a34e678086399a820c461187140f62009281166540ee0f1840c98070d6c60150398cce45ba819c3f7151940b629585230b3528c627484e71461399e01d803f1ccd404637886e70d45189637c86f30c4a09b2801c44720313fd65428c11156526265248a45092a26227f9ca8d170616145c0431386264ada7f6c4631ff93fae86588cc9fd300548844edf9ece0acc76f488b8286222a40cc48f103116b638385ac9e7313b479c4fd78a9a0952452c4ed11493ace3108eb29f4f010c90448cd845e2332301c5770e05074601b81d0889f0ddc227445188a2180a7d0c0eb1c01325e3348c969f3b08449864dc189e2295a62fcc8f1e722922532ca6508ae3702532cff908c63c12222ca651de611147dc4aa7802e317a532c44108b63be24cac01511b50c464ca8a81154e2a844fd831114c93e6e18689a496d33e6c5b483051c062a9a5b4ca8106122da27cdca651c062bba5eec44b17ba3fca7c2c1f514c53d6e24e8a909eb3188c67d89b49e9b2a946088a809e9704240fd4c8587de0fc46424f419c4a0fcc7184f3989e613dc5f44f11854a10c415347058e0a18bc33c46fb8df62a5a781cbad145613d45c84eef96be12645aa4c5f859a317a76cc20913753b467688de307ca) (q (ReplayFast.packedGroup 6 0x444426488a889272bb489a84928ecf03ac141828b042e0bc43b38cc291e3347c8f747679c1636dc60b82452222148498846fb85060a2c07580e505e2085c83980490df60d6c42346fb85e2085c83993110a420a3c2cf848b048a382c17c91ee8b671a7c346840d1686027c88642f181ca0bc418e86990d3e1a340bd82eb0916085c14787670b6610541fd86fb11e207ec38086f7263647ca478c18f030e40ac178869906361a840a88dd111e11bee203840123e625fc0fd86fb18d613b4818497f8b3a1afc3cdc3e317851d9e0c7818720560394178869906361a84254821702a20a3c2d9841520ba0e441fd80110a4214941d9810911e116ce072828305e20c7434c831b0d3e1a3410b828f082216cc8018eb30e0224b22d9c2f1063a0bac24591ef0d321a840c3818f208210c6663825d0c150eae1d7876707590bc614582f1042e382419042f185160a0c17883ab042e12ac0f681eb26be0bac24583210c9214342188cf5067e320c8fa91ff18d613041f1443183da37821d5c28b05061044178828f064219241ad86d50da612ac2d986691c9616741d542f185e20eae145828f0b3e063c175848b02a203440728e5911ca03dc61d879b1b8d0bc655b82f105160c84169866f1eb210c40f5821703da041410f8187031e122c255920107560cc420082ab0a4a18841c8804b036628241f1897e956f3274218c1eb031e085c141828b09560bc41988187205610441f081ed020a0a3c2cf80d106423d64155866f1e9647fc296872108621b3495e83f71ff223fc548887f22b2441c49342f1a4462adc147818709160544145859f05d6396430582f11872387c5845223956e41741c882830516004429084ab048e33d41904ab7831e0a2c20883e1030e122c147859f05d647bc55b8be91822182c576522189ba2e82767c24d1d9d18de31b8a90910f221c7d982b31e4d066e2a9819a9b73127c6638db90c75487612e8dfca42b0a3c2cf52059c9636528e4cb5d226a2ea28a1c6950b3d131626283dca27333bc44984aa8f3f23fc3cf450d8a421432886c4c51fd940c68188a2a926b24d483d5031a26a286a811c04b0a792f8e13d8be28f3f0f8c5b144898f3e1222801c105200536e602a80769963050465883b30a6214f230ec31714e245cc30e8db880ef01dc01b929ca00744e46c789d4944f289c5d44bd397a62a5a7a8c24d1ea13fee036857908220ec27d4cc21068e311274ec52d19ad39768b2827f0c7240c2178ce9d1cda3b0c1788e869cb32fa48f74e359c3e3a741f78ec09c3f0fd41f88ffa9bc3041419890ce918348644604bff8aa220b25f0ce21056a397a5d1c8c70b3d2bbe81182b51f5122a64548a271745282614782eb17d20a0c815859f01a228243058b0d0cde0cc48e4887f22b20d2c1fa8be09413124c6088aef09da2822249cacd15e62c842498a1497d32f4c6088f3c956f40ac147859f01a22f4c55b860b161a19bc19891c910fe45641a58be18d9a088c8834ab7956e2bca5e9cbab177716145d44b99840202ea586ce5d057e37ea478c0d111e2331c305863b10122ffc95a4809998e202431d4a2794562b5c5ad84938b9645220f7c1ef0926289c26b8b9885430a84586496385422eec1028962821f07c408780c697770a8458689be964721fc1fa9158963b3b541f98e60961f38f471a83ed1bc1198640d8660961b08345dd49d5a40a275252bcbe909be2f824c2c357221910ae215898494a7112c7dc4a3b9cb20ad470f48ab8a0214142838bd289c313844558a3b14ae137c52940d78416485406b4603848a4aec8658602895f41ec63284ae89e32c3c58c8b2309e22c32587cb1d1612139c5874b1d89ca13ac58e4df78272450a6adc2591bed2fee2a3807a97cb134c2758be4914b139426c84f117f5138645284e088671b9c6ad41b1836210ca750c5fd1995274e04f89d280f7095c03d47ad8e321eb267fd0b919fd356e3798ea0974b1c646ad4b1785d62e924d6c09320d226b41344a4d80762932585d02f1f812bd65858b1716312b1e8018ac715ea2bca3cfc6e90f3d485e8c983f11ca9484606282929be3041415244e19be21382050c1a9014137666ec82bf1bd512565158a27092a261a904c06106f92b464bd905315a126566e8899505494316198834a9d530d6c86283209c87390c2968ea89b07071c0e288ce88eb11dc23a8d82a40b0d6415251f780c61d5a8f9c34b06b247ca31bcb930b0a2e52113c605056a18dc113436b86d61c828fad121048d47ce0fd83350e05359667a8d6497970c742cf44e1979613845fd510d86b60c7a279c4f309ca28aa727d1f1172d2bd67278af498e30b3c94b4c5f84ba338a478cc7115f116ce2d9864a9147228c62f88f0921b08bc12180f7221a21a208dc90d025e046c08082e8a3d30b4416983370b3a07ea7afce5d049e3d7a8f2c25d04a2383a568cc8304864aec032840c8fcb2b4438140c7818e1f928e8c28b0651400e6088b2123d22b325b5c56523c9220e4418320965738048f7490d80262432568c8cd0bc11e365688b2b0f1a2daa6b6cd6d1ea1016e2b2805a866f07ec19b90e09ff3154c2a885471ff93fae7f582469fdf0a9447782a7020a102c6c74e37a51e38dc2248e3e963f47441494b17962e134c584431986322c7c22f8fee963f0c648018ff896172c7c58584d11619) (ReplayFast.packedGroup 6 0x20403a912d091636dc1ab8cb480eb020407b822f06ae02f437e835906b6476c441866b00ea06943d1815101a248b4006819b00ed01d605e808106b60d5c2dc923305f2350c6a68543010203dc612815101a201d205ec081021607b442d408181d60a3c0bd859f0f22232c0858217084635dc05e80bf032e066404086bd05060d0c1a4833d024e48b44d4932916ea21bc29e8319076e0bf42088a9115be1e345c38b3115aa429c5c942fd842e1af414780d105fa1cb495340bf842e042c147817b1196108c05e83391f3a042a05ec10b017a02fc1dc9174884705ec085828f0b3e1a848e280e50ce6216a17ec15109e20bf454f8ca085fb25f40cd8d0d230905ee07582fd021605ec0928127042e1114211848d206a437435e82830516305c705918c88470a3c06080c3217614d42948539211a21d4325906316890bf6222810b02f6085c14780e5091a40d486e86bd0d520a0c1458c1705f20bf41a4862d1c16108c7ee448d8216085c19cc17306711116085817b024e085c072879482f7042c7ce828b0506122c10b817b22224bf460b8df882f7042c1a4817b05160a0c19e848b042e0a3c175831b0d3e1a647f78d6b23de10c4836417b842e05ec0c9819706d245320bdc21720e605ec0858217051e0cf4141834306920c8439080e503f6069c0d6844508223d2c2558cf50cd23fec90090bf0985111608581ad034e06a419e828306920a3c1a187210c92122c25586691fda11141c8905d0a4214940088247111511161f18ff318722d8a19cc1c503f50bf65488b9516620bf419c4323888a0c8a19cca9115aa18dc8d18b3085c30b8481c917a85e3156c61b41f78a9a45748cb410b81d607dc178810b0f4607cc10b8151051e03443aa8835245a00341ea819b0b3e19ac03bc07708b20ce203bc00d008603dc03b8fa887ab06641a9c6970a1a42aa19cc0f70ed231120fbc0eb02161bdc0f686fd05e203443aa81f70672012482e9045157e10441d584cd1a510ce60069117256203dc1178357190a1fc48ec430f86ae3aa20fbc10b05e21d5437b86ef0dfa475c0fb804920ba411498983f70a4a346c36b852e83ef085c08582f10dfa475c06892b103e606643aa9117001a0d5c75491af01ee08bc0f9870103ee1bbc0f686fd06ae47cc0968c850fe227ea085c0eb021504fe35491030c99042e178810b042e066409f828f061e1e440a182a921ba0a2c147859f06a64b5419c931b06950d4e2cf87910d061554347886f1b2a2d42187c21705e2042c040819902860a0c1218e0b05161af48c6410b85e2085c147830f021615f491e85570f224c441c890450b36167c5e5921f22ea43941fb80150aba15b46bb869716ea0aa4264821705060bc490f828f07aa1ccc141902b02a20a3c0688cc70c76015451388090e6a1f2c1a9848d16810f564958492821703ac145830f05e2085c08581eb22664392085c21701ca07ec0a08283123e090c190830f226640ac17883d50216427c6f8852511ea0cac1c88a7b1e060f84460887f22b2249c82c8cea87ab085c0fd8141123e090c82a830f22660bc481580d123b23e848ac873308624d7c1f0854d0fe10ec62b883b2861f03ac147830f0b3e085c1ea886905061a743458697205a2f2c2be8173076210440618443013e1d9c14187568ecf101c60c88eb1a311d5e20880c3081a1bcc1478a272636323a1d8c28f0b3e05cc20a9205118e085c07281fb13a60fe2187c21707aa0394423802f02e607ec1458283051e0bac17880d1076210443ab8d7712fe326c5ce830f17d233523abc8690486493c64d887f22b20fd43f843b181ca085c1ea8847005e05cc0fd828b051e493c434828305d60bc4068841507c21d9c6bb82430fe221dc03e8d190cba1d5c1d888eb0a5a1c6467d834a90ef2a4c59547f1924e21fc8ac85a91576441c19587f08ecf0bac190897f173a39643b38c8887ab0bc410b819322ea0a2c0a183210282012c90f828f02a20344658801710ee1bec4d787910d2e042c5ba819b093a2adc20883d51b722bd255bc41507a22d024d7c2f1042e064c02580170df621dc4d7841107aa228a4d7c28f05e2085c0c9921f0096005c43b81430506439460b917505160504175841516560f4421b8e41168125fe8358f59110922a65f791ba8df705cc811407780a601da33fced1161d16764d7867e89e748f469d42f189160a2c1788cb50b3a13cc51284ed172116766358b5306022be2262c25b04b238ea04fc403013e13142ce4509a42e0964866430f97062b4c7f98b53170228842e5830f17310bc607282170a12247c07582f10df6224c87c92fd050621a474e82468ecf316c51345098ece1bec254850905060a2c07582f1051e25fc3c8869521de43f424588f1165a22a455b8c5b89d240c2596cdb5205e32224bfc76705060a2c07582f1091625fa55bcb5b05ea2cd2504cb3105ea2d524bfc8690486382c47847678df6142407580e505060bc4888821718b6305c254912b027e0a2c147848b11e2382c3c8869516ea1d9c6ad88a99a2e2bea3b3cb2d19111bee20880e505e2085c25586fb0aea24d448f46fb851e085c17880eb05060a2c839859f10d20be41218e0b2361142607280eb05e2085c37d876725fa08d428447678df612a41fb8283051603ac07282f10916085c14787670afa1e449168cc916ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fe0898dae81932a245418a8681431bc437488cd0771024637482d313a901e61278f6080af078c0f88194800303ac70980911e5a01e47bc805700020bac03a8c83050e01ee87591ee80f301e402bc00101223cb412e805680f3015401a800100ea034403c873b105203247bf85470c564ae2000c00101923dfa000cf6d01423b7403d8f7501223cb406880e70002384a073c06101c3011c83c40a19eda03247bf80a11c2601ec7ba804901223cb403a80d11a02479c04692f701fe03f410988d31eca110c15787831ef215e46e540a180f63dd402480911e5a087403a8d0100c2039c07088c30052028409540c980f63dd40488f2d051e1fc203dc07b01223cb4064825904ba3db402bc0571efd03260648f7900aa154c068882c81930244796806d265e1044064815b1efe03ac6998e1282b70244796828322d5032674183f31f01000612e88fb02b60002048c0eb045e03446808e13006a093c0648f6d03ce3e0c16b8f750aa60c9439d87370f921dc429d8091055e3b7407280ed1eca3a0c461908519de073c8d78f7a864b014c2d242d785ae1ddc39c89a126263b7216bc24f0649032616b80c8864b3a0c8cb8f808193384c127805301923e0a16bce13049e00d4029807501a20b5c7bf80790e6a1cec821882913c60c9429342d7851e0d4a064c0d117fd01ee0758e1280af01d4147856f21563e0c14190ef05860b3c7b280eb1c2603243b7878f00ae01ec76e42278b3e449406d41e781a23db415d85511c2e3cb2064c551006a08b440382b51dba310c7b240018ef6000203dce8300760da403d8f2d25be0ca47b2866b01923dfc0f388951f063df422a834681930da403d8f2d065219ac18f82d505ae4b7c7b290e71c263a0c7c0825d02763de46418279044e142c7ba85910192121489842278a9a43447c186cf044d01ee8738e131d0600ec7c0854d06d2014c12782290eee1f1c2198f7f0aca01ea219cd0109223d94080843321ce384c1b481e7063e0ca444a8f830cbe1a7446c8f7d11ae293c9708f7489230a5411790e71c260da401a824f09923dfc0f3831f065222547c18cf50cd63df42a882b524f626345348775092233f22d2c0d100f113262b2854721ce384c029836900f5073607581cc8123093428d406f80de3cfc048824d049e09447cc8e231f623a84075808b0bfa3eb47d98183179648f42a68ef105263e7c01f845b04de0e2c3df905f123e3a22048c0911f3e3ecc2858e88892f0fec20c40919d12125c04891c31c45125e7d983f50a9a125c3b9908b0ede41841fb8fa5012a41943ab84e3267d024624b876f20c200ec3bb87450ee6422c7d9854d0fde3e9455f8fa31a5e34b404892451f61024604886f4892f3a248cb8fb288df01140c29086827301b4264406f9f6604e4711806f1d1103562cf90f9011501be06a8fb107ea01ba06acfb30272388c06a87250ede417c4bf8e8882733ecc06a82831ed209bc9048f9f1d120fcc4ce907710c103564d789ef143a268c7d88d2f1a5a3a244d580918e4a1dbc3e5825d006a151c1ba856300aa205409d8a09256a336c06a80d30e1a172432984970272024441e881d240e16941fa876d0d6207da048c7f503ba02442374a1d93463ec450e8e230dea26aa50ec9af21cd1bd62a3825d0dea1c924d7c9a31f62151c10e815100ea320c7d18a091c4601848b792270a4214ac2bb8c65135e0c5c7788fb3052600fc2f18f691d1216a41fa8b2506fa3e7a0b7c5470dea05ba504c54704ba015424649efa1ce388a4d7c18322f526ae6418fa293473a248b88e2300de0fd47d9406f8ade268c122916b00de01a41198aea93473ecc4bf87850f8e17f44ce87f11f3d01be0378369247101be2e28fb30a9a0874141916b00de024c7b4406f803a006c00880d103a201bc7cf497f84de247e4308f6892170c848ff88f5936a33d2445c9b523fe3c42163c7030a6e46f4163488399de320c420487794f2304453e487581b60a4a423ca0914cd2026142916a8cf31c4433c48038722417429091268fe3155c2c74479a0a618e42ef847922c91e561fb91128f1b200c1c64767964e1b5a3abc03b24c229023aad069234e095218cd0fb06310a8e0da8c2f054607ea399c075063d1cb67278b908d7b18e420e4697a3d20422238c5250a4211c233ad09f2432478a2fcc075083d033e87082ab0046033a29ac28f011501be29a828f01d601bc96e426b8b5209aa289c5130625120e6268d888903120c8ca8480860f0c1c8fe45b9a21e242a2bdc90b228e4542107c20f16ca081c4eb420f841e3b622b8c00d18ba46a467945398a72359c7fb453987e20fbc75e44c98ada2872261c69d0bf2167a249c70305a623ba246c035212d11160c790e6810f005400e8086819f0174067442388e615ea1eac3a9090d043e0f5810e87730b5c12242fd92f6305c0f4807c842f097433f4209990635920d2c079104e4ae20ccc075051e2b1c05ec0bd1356081c579417b9372486c5ad410b80ea023205fc075095902f6104820f1345020603a84b480ef301c2c6407581d601d4040828f017a44b48a1808100ee01d205ec08100ea02f46738081051e085c0f9807507aa01de05e810b03720344989800d2562445c1318c85000501d6040835906b602f48ed8357051e01d40c1818513de167c17c86751a26353415a8b0480eb) (ReplayFast.packedGroup 6 0xad4004863d23821cbc62e4077859601d4068800d0156445c1ae837d00ed0b2e00680ab222e0d7403882cb06fb03dc2b2805306ae2fea1aec0f7049e290468491991b8e1ddc3b98425050f1d14845857080ef01c407b8607001a0d6c1ab8077131e0a1a165c0f7045e0d741ab887480ef014c01b85450aca01da0c9c075247102ae0068553008602ac2fe82cb06fa36dc1148775103e064c3b487f58a1600323b4c835001a098c6458c57056a18143fa457187e6232427a825486fb0d741ab91d485970d6c48d80750531064e00685fd0aa648ec07b829901a21da461f40aba47600341658acb06b60d741ab80ab1b6e064c1be85e3052601d448d437d81ee093c60e837d187d02ae2b880ab0327034442140ab8afa07cc0f2835b06ae0bac4c280750326252c4a4848b0d42254c1b18855015515c61ab835d0bfa0a4c03a80d106b60bdc006904f0ae121762b78e7490af0afc15a8e650c9e3a12413c8170d5512ee4988eca84af014c338933d104e095a08ecae70239095e12b84ba905b161454e481d88ae118c22590189027080492141a580aa06923fac54908be3c4a3e0c2d5182d0c2e3cc88a684ef01d4185423b8b9609da0dfc70d118906ee88d80b681e3007400a907880a3024c2a583730b5206fc0dd803110ca1e3c41c81d10e0e1efc069905f10c2172c2f7883d03ba03c4028823a87b70f841ed91131cd90f6e3d68abf1d4a0f848e18de700aa4d7c690905d07223b0c75a8013002a148c29282bf07b643ec1fd8467100e14663b787750f96207c1d3851910ad1eb61f483f51d5d0f462fb841e804b07b41e8401b804a006a243c54d090d06be1ac81ae8c3b086430e479989ca2f9219bc6f7066d024637c80908ccb01943cc43d58cca0f52165c3831ccd0a861508962853b1554165411b853a046a3d2c6d521a51e3e2a58b2487a3077c475401b80360f42310c6bf0f590cde31083368a6314c48e347879c823c123c1cce31d15006600c931a8ef715d440d475b8676003a39cc049207d003e0078a628e6f07f40ff820112711cd621d8fd08e1f122c8c045e7842221722d2c5a50e1e1c445ad45a597561c5c5af44bd857e3ff21bfc6cf0ea90cb687490df0b69002e01c83890f921d6c5f8800b02390c56793837f1e1639c4285832d1e4a0c5425e8dfe865b3c9c1bf8f0b1ce2142c196825d04b637fc78085e721ce0da42d245e786fe3c2c2f38f270a9639c41f983890f7e417c39c45e786fe010c78544bd849e096476b877b1e0104ce02980370a96266412b85650f7e2c545fc8813097a410c2f382050266278a26fc40116650dfe1bf83f71e2a3c9c73884df1472121a1bfd24506fd137e1bf83151bfe155c196824f0b1e3b5a1bfce7106fe37fc26f8f150dd30fdc8e144df9e4e137c8cb876f20c23c942a386e889bf0dfc6ff80eb09bd121e1f68095232e121c4f644df86fe37fc792825124123b5a243c5a707da1d5c27181f686ff3c9c79285411ce201c41bf8f0104be1c943b787cb20c2121c39a8f0d09be04ec9598cda890f3c94392876f20c239c41bf8f0104be15040388f2102c61cd426f437f8a820974392876f20c20dfc39a8f0c86ff150439b437d87e6152c6e2432d9e4e3b842d484871e160df41968dff0bc60dfc1f98e70890f3b847388f270bfa3c942d4837d1e4e0cb46ff85e306fe1bd41f687871e190df63c1832d04ba37fa196c3151e4a0df40308ed70bc609442a3832d10521de45208e7086fb0df478680e1090d0df6147878f0f4a0df478547a599c60c547928251230e3b5a3c7c8970f1d121e7858043062a3c942a385e3090e422495744878bc60c547928f0b0ac60e6c2a3828f04b609447808ed700c223dc3c7899d0f821c9c2c3866b011645a40bb8487173a3c823c7cf0b1ce20fcc7934787957e3c523c1c5fd1e491dee3c185fd0ef51e0e79385fd1dc239c4049854d06d20c546ff858f0526155c0688f0b07e607423bdcee11e4e09bc18a8dff1ce228e443087850fe21f1c78583f310711cee03a91d08e6f0bac246c25d00aa00d42468229105a04ec37a82050ede1c3457293408b07018483c4315862a48f478543158bfa03ac2c191690e6e3c048b88ed71e4e0c5473845838bfa167c3c880eb0116021c79085831e4e1cec738458387063c3445b90fb1e3a4a2c2c1473784de17f42cf879101d6022c0438383095243ec7938e7111fe21443df905f0e6d1cee075935501163c2c3bd8f250bfa2bac600839f07f63c541e191370fc224bc3c3873a8ef70fcc285899d04a21efc76b9061265e31e41fd83c31e291cee149873984de1cde4308ee0862b09348cb87750f4a08bc075808b02a2021c3c8859f0cd6224c18a82a900dd1cd655f8f150dd30fb42d380950eae07dc27183c48d630abc037469787ee4912033d1650c72019c72e46258c4a1032329cb0b205e11247dc462b8e3a1a9a2d2c075052515e69498dc68a4f2c84147895889bf37fc5048f0c84cb2edc5a68b3b04ca2ed2269c07526b913263a9910485db0c041768a7689230ae41578ee508823ba2219c4331586137c552443389a622d21dcd095012a430a1dac75307690d1e12d8d50864b06ac5b942d7810e0aaa143c0f7184a445c3b441e780ea0ca2064c075051e03244c841cf9c660ad470e415b91aa1a5a095c03b102103fe07f8d5713e9)) (q (ReplayFast.packedGroup 6 0xa2c5aa40f791521c6c07b49118bfa0d4a477c6d30acd2076477881d08aa0c5243ec87d062a23ee159806e90fb0ad443e48f79bfa07046f4432f833a0cba42bc8571d2d195e5aa8b8f0cae2d1a477c81d062a112478b48eb859e3aca473c8dd12250d1e1a38d5091cb0f8422288e511ce470c1a3c3471ea1239e47283e1088a470c6a848e5888a236a46fc24d04b63d7246ec24d04b639ea46dc8db11220fcc48948db849a096c73d83f31eb91f0673082511cd9002600487c0904f002441348d780122c4246ac0091a55234e00490c0919f00244f548c78012360a163c009058d038e00480e2819f002406742a380120a8a23cc00908f1124e0048492876300241d8415b8012056a462c00921ad0bf600482fc8b6700242d9433980120ce2461c009226522d60048be2916700246f848a780123ab244bc0091745180e004860288eb002423a4895801247d2446c00913291f9600487e490eb002444645d1801217423d2c0090f4921ae00488b290cb00247d5429d80120a72429c0091859210e00490e0906b002489448298012448240bc0091fd9041600481048fef00245ba47f580123d2a2d8c0090b61020e00480828f47002460f4673801219ca3c9c00915f91da60048bea8e6f00245a2472f80122d0a381c009182d1c06004891080d70024035462180121882027c009009d1bf6004886a8a6f002429b46f7801223ba094c00902511bbe00488e68cef00244724437801210da27fc00909fd192e00488de8c7b002446e46358012236a221c0090885186e004905482e300240b846078012205a2e1c0090f25041e004810686f700241bd45898012233a2bcc009118d15c600488528acf002438141fb801207ea29dc27b248112164b38b9116aa271c5c6851f1bee2a42227c00916ed10ce1e490528857002438d86bf102d0ff66cd913a86ff2f4c4ef8a9c81d31184074437da1f60d760048d8f0c350d6e15782b91dd90d6615c8ee486af0ae478341b1804646f432581b107bd0d3615d8314861f00247a580231cd50c2e022904685970c2c2198abc85333cf453f428783fe08044dd807512bd09ce00482110ced09c6004909284c7011c0e6422b801201d40c588da844b0f2420641f388b2116c18a400b87e2070400541ed80123eac32441e58bfa1fc2091c497256904862a583e5236a208a07bc0091c0d03a622f8314815709ec8b540998092290a02dc211042a0c7a015c98302322632004c09914be0264015805b0c0e00240f983590dde07941ad86fd06ae02ac69d90b9032215648228a7b002a190415682f71a26350c64c8121184902ae055809900b600240f981e5249606444f880e881330264004931301571bbc37b86d70056016c3038a7a8133002488983e1262214fc02d802b262642e41ad835703720be462e8d4d1a8e33cc01d837e80b7026402d8d1d00124c4c015924b26be0a1c61d92a31826308460683e10a8e0acc11587770e8a3074004931318260704834409980b63474004935f01ee093c98980990156048c65e409980124d7c04c87250eee1d141f080350242315c0e0906919e10486392876f0fd200249af812107ee00242ac9045002a1bdc0f68c6d099a43c4639844b13e5048607982b30e4a1ddc3ac854700121564822801526be00d407b80530dee07b422780ab099a070487881210896364204cc3e1006a03dc1278009262600ac65b8d2518fe0acc11287770e8a07048348d0880b7098c18780f700563734128805b188a439c0b48075062a073414c8d8b0bc605ba02dcdd300b616a4687405b9916026402d8d0e813300ac6e680f704a2121a02dc0f7059600ac6e6803504a2014c02d827304e21c943b7904313c61f2c004834d1b4a2afc6c583751412205495a8099026e08141fe430f8596098c015830f06ba0a1c61d80351b8e15e411482cb001241743b9908b07c21b3c2e1435d805603dc873816902a232dc0e690db100e36046d6876f06ea159c2bc923f0eda1814692430f80560d74873818f061d0d7607b825106fa30342158c1306ba28fa215c03b01ee094441a8c2124f60d763b9908b187e30a460e412382463122165c02b0a8e49ca143c02b01ee09441278c3a84c71c04377800900921bdc0f281ed0dfa0d5c0e4892c8057210c03a89850056098c91d884300ea07cc37e8db7050e1e8c2428560850f1a54165402b805600242ab87f7108500ae1438263108601d40f986fd0ada00aa165c08110850a1e131884300ea07cc37786fd0f46121431a426390860a3c0048557208a1a5c00a8a4b0f2210ea091c487194d02ae1fb800880ef1b3427389dc806f1cdc4a0842a801b154c01e82290eee1f1c42882870ee50026055803718fe02ac00480371876445c0068077196e20d40b48d250c0e350c157853b0eee1dcc3a2908b2332371c09185711a1101de0068037015646646608dcd1a3a34941598936806f003401b807704c60b2c22287a301ee09442858c6708b632f2165c0770012003407b82510a1630fa131c037001205a461f80f704a21fd403bc03700122b2c0b48c0c806f00dc62e80370156181c006850b1a8d00de0558607006e01d4006829900ee20a43bc8c5480ef178c07b8565001a15141ad83570b1219ac17c403786b60d5c17b4009801a00dc05580f706b60d5c88b80771866098c63f8c8b18ae) (ReplayFast.packedGroup 6 0x1404515404d80820e9c042804d262610046ac8d6f0076141c2a681d5077e41441e387e10e8e13d4929404d810a01349898d54809b04cc09c804d0faa1de40a98d6e809b141c2828661074230ac02685aa82a702142aa813302a630ac0b48d350a9a290412685fd126d054e09980850bfa15345208259049e34d4669856f215504e60998d6924b21f543bc8d6f02721c9461541399ad249643ea87790a8200ec0a98a4119a6096c92e8d3482674c4c0424041810a010462581332626318a099c3c708a6321c1f78c7b026606ac607413398f6021402081390c8a32046438627133204cc3df8c510f96418433083e518d231e463741ab8082367c62541398d9a04e42818501258e0e1209cc08507fe06ac2aa813919010ffe042861707fd06ae1c180411896021409c8c810d2a43440d5413982720ffe2238c7482731b34643854b0082312c2818501189e31a492c87d10f9620143df84fd107206e42378c0e808302141ff8139190219143668c870082318c9af869707c231bc2a685bd0bc6450a020c5030a021184020854b07de4b2209cc42718d21134631846102711136042850724964d7c60783e107ee4ad46438c6f0f9e1f6c1df442787fe02141e3844b08c231d4631861708e6428c8c843ff98f6115c1e3413988d628ca042c08507fe312c64384270272141c2828463089a31bc1fb8abf0d2e470c6348c81181e015425882bf0a310ffe042845918ea321c213813907fe444a22cc08508be1164607445f88be109c0428c870272470c1fb844d18dd117e2138085190e04e4281850108b2303c8e183e107ee31bc22a86cf077e31ec3ee846f100a06e427e4459810a109c9168c810092321c09c85030a0211641f083f718de0efc36787e10fba1de44028c9309fa31640dc904688b3444c213c085084e318a226c3e91001109e09c845f008604e42a78085190e0fbc3c684f887ff0f841ff4085810a0f1a1e1c3c30fc21de42a49352878314045bf43a78a0e14045c441d587da0fcc6ac4085827202142a485070d9e117c2248463074e07546af8cad0f2a41446c943a788aa117c36785490a0e32cc6b1911307ee41446cb41d5810a0fd409c86cf0a92141c0ea83a7084e328c55f83c0884f141c3ca93110a4a313c8288d78874f14142808d55089a11cc1fc8bbe83ab1b3c2a483a7193e0fd436785070a0a07546b48ea11a6a0aec8a091610ede145c9b441d580761524282815319a6109c66d81d51855109e3e7908b1fae33e21d3c507074e0fdc3ca8697238632e44568c14874f141c1d383c1a0a232a21d3d22d0a0e00ec8288d9d02a633640ea88ad1869075607592ac810b04e428385030a0a02146b781d51b7a0f1c22484631b6232fc9888795245a444c2928da11b920f8462780950782361c3ec85630f9a0e9c66d804d21e631021e3c501172107560428d6f027213ec22c8d87078e31042508dc903aa155c2138da0894314142808671141a49621e3c0851ade13ec22c8d870272141c282850100aa0f1c1d08da10fa20fdc3fe84a1094619c40ae8dc924c632fa27dc455027111660428d6f157e36841e382631881109e04a80851ade141c281922f07c20f043ee880512124c4465f43c7810a35bc04a81390a0e140c2828501084e14fc2ab8dc90ce2097425087f90ffa418441283c70a2e1632213c5050a024c4465f815d09461fe4830934d268d021609c854f007a02146de84590fae368427d84271b0d13ee09c84590a0a140442587bf0f8a1f2c3fe86610946223c62044278a0e10045c340858272153c0428d87084e36c42268da108be1f5a226c473080222aa213c139089a109c3f687c50ffd021609c85070a06141428087ff07e2117c3df87c50f96201433083a109f6310402681c101d6021465f49378b1e334a484c5030a020fac9a247d787ce4d1c3eb8a3688d7426492c4139827237520dec54b249104e60de846b1aea32341f981391b1a341c3304139991a11ac6ba81bd0a9a142c484824f04ba369c67681391b9d1986283850521e90f961f283be88d732342358dcf0aae198434b8da68cc306f428383c30fc217f42c78779186233b2235c1bd0a0e1c943b787cb20c24ad41e18d8d157e369a0decc4701d6311c0de846b1b9e48f46ba83e1191a141428090e702a219846e1845325e229aa330c4451b3e353c18a82b9126d11ae646846b1aea0fdc4a98da688d70f848c48c8d0a9a465c128825b19da353c873925d02a20c54074800a837b06f449e8dce837b311c64689591aea0fcc0ed86df0a0a46248cb81bd04a2096c6768d4f00c211ac2228369062a2d4c159931d00de25bc858866092b3323401d854d2462373c4ac8da7157e36340a9920919d9054e2b185070a0a094402c822902a60e9a4acd2311b9e32344a9c50707861f843bc9209232e094467643378de20cdc172494b85ee08cc189494980ea0a2c17b4941851601d47cd40018126025400049298cde09ec2bc463d99c6389207bc0f70c9106ae6cf8226809f013c1d6863d0356432a44cd14f26d5056644c8d9902b107b641081ec89230c8c24882af12523baa027c04f075d236e46d834692730ed4158462b8f22196431546838d0621bc2aa868f0c2a45f42b340df919e037a498c28315a924be2459134925b081c4e3491f9eb207ea132c2651611244e38087689153))) (q (q (ReplayFast.packedGroup 6 0x10c2a982c900de3b242288f368593154c873810502a20b2418a91191ead0b26575866b082904b61649090823f047c006839f01d6482491e88e71d1e112c096924b0065047e006839f01d6482492580331d2a201c3ba881f08c61b3c08f8e85215e10e48e18cef11790e7e925803323860f8400682bf100e1ddc0d0846314a906860e0800c82df42141ec4123807207040d04033806638cc006923d01d648241f2803f1fc63a5c6d18f7303824c02019c00d0066048c7f085571d2e070434b8fcf07d6494c3a388311fc615342439095087a4a0a091c00d0a8e097420c8fc9073e1c940b788151f9e1dbc2f180d107ee1f2c0914419957e3f3c1cfce97038207561f58756801b075420c8ef50836108c0068df3073e0fe4213400d8846075400644239cca075477983f11dfa108c62f8df28847106477a8e6503aa3bcc1f8844d18f2108c25d8efb08a61092226c0eb083607541fc841e8847108c63c84bb0849106e20c8ef51cca075477983f10076178c2fe841b1dfd108e63c84228837338c3c784bb0b4e31e477b44199cca075477983f108b237cc0758eff010e267493787bf0832417c2268efd0ac63b6c938841b06560a6c8678ee2889b39940ea8ef307e226743df87cb0aaa113222ccef308b2338a213c0eb083d07567328eff03aa121c77b8abf1dea109c1fb845e884f178c2fe8efd084e1bd46f9445f9dfe39940ea84871dee2afc77a91970ede1f2c9228efd084e37cc40a92b501a2125a0eac1d50bfa117a0eacefd084e075222fc5570b1e48f488e445984ba003477e444d8bfa163c2cd8ecb0ada3bd43ae83fb083910f62f1858e8833106476d4423a3ee018c20084df075e108c2238ef8884f3bfc8e183f71dee03ac90484bb090d0036779800d1cca3b6c77f83f3083100362fe85551de6399476d8eff001a093c2c78eca8833466c18a8ef3070a1f0c84586cf1fad105630280431d61102e7598dd112250dc60828974822b0dc408a898687ff077c6be43e5a5ca3f821eccf3304a23e521e0c43919de427a1d8c04b084e02321bacb2711b1045608a811913490dc608a811714150c3e03085aa841f08640a1843c81531fdc24e400181a2000405440bd817a0a2c14786f30dd6171c37c857d00ea0c3c57592e107aa100c20884070d4e083c1a683e311610d3640d8732841f0dc41074311938a272c4e686c5137102f6187841108063a84147890309160a2c2e3857d00ea4b84107834d0caa340c15d80bc841f01d4147820f19420c445b28bc7113e275a1a6c3e1082e177c245828b0b8e15f41a68b3716b615f488a85b9229216ec503834915c10d36147848b05164722188cb37226a2d9a187c28f0506481216ec6a5164e0b4e32f8d7e859b1bc432e83b0858f492c354427d846e382a115c05d0819087e1b983751fc907e67ed83f51d2106c63ba851d2101068e01a91b2825b00fc09641a183f21cf4929412d947e1ddc3ac876f0fd20afc0d181a109c641ba082c2b90699038e6f28e49090e395a011c6190daa1b4c10f80230c860ffc46c82cd04da0cfc15581b1002a41141fc841480470ffc30c8cd7045616842aa8023074e0b741698105067e0d148ce82ab01c604b40438196825b2ba4189802681c701d4574807501c636ac18991ee804708ac1f283490c32335c21c812d067e1864155802310ce0fe43cd422b820a41ac19f89b4820b04141ee833f219d041630c833f05560f04909834507ca0d241ff86d50da6087c115821b020a0f641f18fe904fa23641d384930b6a19a416d86670042382c188427d8bee102c13e830e8457186419f82ab002a0f0400e802324260d141f28cd70daa1b4c10f822b058e11341498479083111362fb828509260f1c06d44278ce61e4c02543dd81da039408242c787ba0f5c29182c687830f041ffc33f24550f061e0864307ca0fe430c8cd707fe458c20090af0ea10ffe1f283f9067e06c636a86190556484c0d843c187ca0fe436a86d30c32087c1ff83c10b422364166841c87ff0f941fc86190daa1b4c10f82a90cea008c43382c687cf3f6c74884871f950f9630c833f055600548c843d58aaa181c2cd43c7919a091a0d8c02307be1e8429181b0878309b41e58c02877f005c1664399a0960054934405184de16dc1cc4041808201420eec04103b90ea60208730874f1b544774273824e09ca1d0d0d518c103a60748a64842b122c31f41e39e06076e5188bb9172d075612e8df280431554325802082a71a54113404d8f4a1912020c04d0082054c0ed83c102a607520edc3e707e636820eac04d07060fe20a9c50102a6141c5c441aba65e47fa0a9c1530a0206ac1e48b7e8357140c2808ba082a701341f880408273467419e90468267071c0fd40858da61cda026c5050a022e6c04285010266013464f8a2b172204645804085826601042838501010a2e242008d5907d60fe45bf40858266355402687d300820214283850303b61b7c2808ba1171223e49b081ad1ad623540e489cb12d2078c10a8b5b0bd204e42aa8d6f1ad24d3c8cb41398d8609b429583d5081a122425a84bf0a6d04ce02680850a0e140c28285010ab204cc09c8ba117122e6c47c9361035a1b0c13681c9075240ea09cc3f7027104ce020813902a60704099415387ee141c65f8ca902660f1c27a854d20a104e69af80848267) (ReplayFast.packedGroup 6 0x111c78c446f88c23fc2235c1e103e2210a22fc4231101116e19f8c2288b305744c9445182ba0032226ca8d23864914225ce0b20ba0e440088521087b0a14123443993820a1411b44339f8a19c47e442efa48a470c215935f222600fc0ea839120ba14fc00a8b270f1219ac5bf8b7b15f20dc421988d9178a2cbc4ea815110fa182c31d82ef21ed10ce38c84e7170910ae92283fda6be1aa2166c2cd0d450f9e013845b00190f1e5388663135108f679c8dc104790eee36986d50ed222d41e343a19352108a154c6f117fa21d4172408b85521a6c15e871901d6022c34e88bf03c50b265a78dbb1e1211747ff42a98bfa03ac20e82a907aa1b4c34142a98bfa03ac20e82a901160af4164829f03120e8431c935c85930af42fe80eb083a107c154902d0116005c02b88bb25aa31343538521226e10341e488bf003214ba15ec0eb010e011483c88c702610aa62fe879101d6022c043923d0916061434a86a102f20b2420e83fd0bbe157c8b882a907ce45c491e80eb0afa2b541dd887d057a253c559861115690ff637783fd0d921b0419e852e87fb03ac04585fd083a021c3c882c90d421a540c2848b055643e486a863921aa03ac91e857d073a0eec2c582bd14c50eee1dd8ad487cf162c15e83c58846298a1ddc9571632184458d439d820a21f2097c1b526c5001601f812f137a4c4c097803b000a00d46f54005806a00ec01f83fb025e26f42a891130f2a37a41f08de3000a1b3c830882b20c90e360b9817f03f504be0788017007e00bc063812f02e20714098435d8a4214b432d813e842701d4046821311a500fe1ae838d007e0e74733902b249648f459391c307ee0e5c29284a91a36047c29485230a420064082906c873b439c815438d9cce40ac91e835d0916399c163902a807f00fc629435da05603ac1c6835d08390e361c68e67205648f4017839d002e021c063826307761ba420643bba496133a1cec0eb20550e36222902a86bb40ac73391c32056399c91e828f005e439c0c4907900ba4d5445b916907ee411429285590fee404440e872b098e1cb21a0c2b304c23872083c10706ba10ea17fc0ed088500b601681fa85bf06748ee42b189162c644ab90a515e10ab689f86a8853f0c6c873422b80c608aa14ec07501060a6e20e841f079a1032130c61900461932116c69505fe0ff4878842b0b3d087e34a82ff0ada15ac900421d8ada11ea0aac15521923e9a102c143177907e6046800d022b045484e41bd811a0e7400640fba50a080c50f40ef8a3e009a02ac08d0019009e748803b00aa38b40138f6f01d6005c0778fd90bfa439c91e8087083e163c2cd8791205a2dbc9068fbb07c23d0c2ae8fc3043e154c02c8fdb01f61dbc3df882b22820e1412a86330d9a21bc7ee40fb8b52024c82f876d0e4649c414f832b055a3e4a077c0551c5a03ac7b7857d01de3a4402a8e2d004e3f6c0de83e101f506f62d4803b00aa38b41a092f900c203843c78fba81df151c2be8e911ede024c01d80551c5a178c20f83e11fb6179407792f904a2160403080e11f76376c1b981bd17e21efc3e4905f0e821d1c938886105361adc09583550f160cba077c3e101de451207dd071245e3eea07bc087072902b643485aa80ab02b47ec807100aa01c407b87df015a3f640138ac481ef36148a240ad83f215f40388dab015a4512077c3f707cd02b66d581f920660f9a02ace2d004e17f48768fc300aa491434b859f0f22166c74883e11f9615ac0188fdb0b4e02b47ee92d50d4e1b3c98d871f175a30445b040ad812a0ddc989800d038202b439e90610e460f1460280ef096e1cd2034c46114a50086034880901ee2bec01080fb1a2a07c40f08205029e12b43f880a90a4a163a102c06926510086010806922d60a143f8402180d24ca403480ab0aaa01a4010868f0bb9008616f856f043a00842d88d6101f63454873804a81f701a48b58285139e15bc034916b050a092416c814f0586345469380f70b8a48b40cd89bd0f2243f407d922d12f903ee116926f0ede3e3407d8fb882cb1074219841e81ef15bc034824905b2051c0a782b122d617140f881e104f603dc43e88d30092460c0b2865308a6214c23f85fb040903de2b7821d053a03da0b2c06922d615bc158855300860e0c2e281650eee1f1c4be838c82cb0a0c117857d050a059462a4205a28608142118652840b43f4429869b17dd04ce0e2813282cb10e48f5828304c21e043bf87630e9e1edc0b2893b07760a044b041658222271c0b2820520f910e6314916b050608bc088857d156a27844bc9057040a01cc13087810ec61d3c36e43e9a196181a1e1c28f21d900ce15f810500650dae34f836a8727159c19984fe83ab491488983c307264d7c690901f203607548e18e5083ab09742a88eb71e36070455f81d520110f0e23988028727470c9af8d21248a0e4c1fd83910a42417400883b308e610f48898abf07d210e41e190071c8e3c3c4ec872508c62aa221cc3e908710f0e1f683c316f510f680e8eb91ca61c9455f876f0f7a402a21cceb91cd20afc57c43e987d20fd455f8eaa884f419c194442385761ac220dc2ab129504763a2875903820fd408e4419862a07cc15b43d9905209221cfc703035a180a164c4a921f50af6767824d15d619ac1648f351d9a0af47a942c995d619ac08290e702a2)) (q (ReplayFast.packedGroup 6 0x348c177408181020bfa1f7ce0b050632ba17fc0eb248a01d417f842b23da2ba4141827c85ff49141fe8277004d04369af81d5082e030c922807520f6053c8ff810d0c4612d421d8789081a130417f43d98336054c9274217842e0f563d68cde8273012409c41b38d7606ca1e2c51b25ed0b96024851a85c70b9417143a19fc238cc37a8fc886332bcc29388ed15990ac603a828f175e2d7460d89cc855317f4816422d878a3952113c9a720ae265c1818a84810705f40228183030a005c46784050105087e24f81f31255080621b881c82a72bac2fe815283b340dc5bd41939cae38546f241538d1e15542cd83d50da61d4a091c67910aa490a034c069001903d61058201128d00a65d584e9145d0086010924501ea048c0148b7a82470084718924507de389207ac021248a03d2014ce2508a6009a010c0211bbe00a41fc40f58aaa054a010c3f71c52013401040d9a322087c00a822c8043009c9899245001a0f846ef8e3108ae00e40e0809524a6008439e8e2b20c24cfc89f84b7002a43c2014c6970bfa38c47128a6b0f7e1f2c2aa858f1c0a089c2fa859b0d2a15c42b680271c4e076483f8e2b08ce12fc30f402181ea048a00ec021003a0d1401483290b2a0a4c05e8021068a00a4194801d069243bc19f8595052615bc5f986bf01da2252014c01d068a064a00ec0210ade00743328283050a09ec44b8021068a0cfc2ab83490b3e0c6c20f83f9011a03642818484803b00841a285570a4a0d2418f8321265225ec2ca801d0d4222dc13d889706321afc5a040218bfa167c29f871900520d1419f85570a4a15bc1a480b922364c6c35386bf0506008415383d9043606048cd839d15f500862cf8021055208cc8cd829517224a1432b4029868a0d2419f85fd15d614fc13d82830e32022c2b786650aae149420f841d0c4214ac01482b107420412158c719120e10d428e82b11c6e13a412c8a6c80530bdc10d823f046a00a229fc5250e3245ac877920b003a0cfc15540d9829e167c8e5821b03f60cdc06c8ccb1ae514f600b85930ae10b9601082e48387034c0e142df85be0d0c51242df85be0d145cb452ba2361a9a16fc4ef172104de0ff884d06c1007e0ce8303040204dc14b801f06ca1b6436d867b05bd14a603690fe8a4701d44e3893116aa17f42be8b930b96227c548451d942a283c2688a128a3701b482345198b2201b439c43ad88e60eb2289cacf18222b5a1e6c8291fd50ec6074893080531fc41fc83cd0116005c0db83b10051141e19b88d88a0b01b47ce450399960d4c07444998e3e22ea1cac06d0729106603688be87e312645cb42c580da4daa07bc06d00ea03da0b4c2e1244d018e03180e102d2439c0c2818f062a3f8c08282c51ffe118430442c582d2439c0c78fe304b6140a031c3f100c23d84031900502d2439c0a8818f1fc6093408284191fc60414126831503363ffc28d8cd10ede407c82187a905860b1484f806e8833470c1fb83f1062a3b140e091c307c2405c04a8a4c87e3367c0b4c3f10832011483c80611ec209340b48fe288331064281c4fb204d10662818fff07e24094128825b1ec23f8c03090e720f2054400a84191c8601ba281c3f1008e48f483c902700c229221f8c3f1247a0f6c8738183062a409422b8a9087e33b147ff83f119c63ffa27dc5fd01150f6e27d86a915350ebe2a6922881ff09ec935402b81fe00aa1d6c3ad075e14b49a843c584b609646f343b987b63b02098c10123ce01b409843798de61c6c01186d6867326d4666429d859e3acc494423d991e08f464a4127a44e11e4170412582320032063c8410955031673982511d0d0276317825480a71594029406d868608440938125067a031c04e806d03d603141bc85310e0501b603680c7050a08440998143121901b6063806d013a0494093821100ea005c908829304f604cc0ba8141053902760638125024e0274822852106f20ce204ec173018e084400b83b907f20f14380809d07190f160f5813287730ce40928127002e1412063c1270a0e178c03a8211038a18d40dc80c70bfa21fc8ac83f50772411429f803b0a050ee692789bd0a05031e1e2818705d6005c09281270a0e144c06381f1016217f409381250a0e13e42f18349038a0cf410881b900ea005c1dc91cf152622dc9ab875310d50ee66828ff510ee467c85986b50c66139c5438a5d1556082c1b0885f234a33a463b87b90a9a00c43d783b923410f1603a8125024e141c28981f10422071431a833d01b642ec2809313227e122c8ed8e0b078a47ba289c0750422049c0e28635002e04cc19c853d0f2a036a283c0750d7a0a4a282c0c7082d140e493887f025a4562045c08b0b3d14068f09172878f0f1c17344fd80621d52139c40107f101b68b28145024a049c00b806d265e031c13944fba4062c5c01344f98baa245a23fcc270c5e11066088baa850f108c23f415588820552004c1e90011009632d8826803707ac01240138026006a0d1c043034507f60fe828689bf17cc97044bb8ab21a02258c28b1949014e0298bfa894705dc37d44a183d616ca24bc4232305124e46f889081ab03ac06a448985d6144a23ac7190ecd027e2d8809e85c3050c170444f88ea113a23dc1f317a10ce60bf833888f3275416d839287cb0f9412d8d4888df296c5428ab30d8e253a223c46f1e0e) (q (ReplayFast.packedGroup 6 0x172c05d86b9166e2db2000c031051601d418f8035010202541c7803108220a3c00086490d260a0c1384001806a0254017808100020fdc20880eb00ea03443668023199a0eac28f854d00fa419441788310e8a1de486c8de50e4a3aea01ac081006201d401a828b0e66104407280ed014e147a01ac03105161ccc04a80490e7619ac03c892b006a0b3c03540a7a0d633340a7891e812b029c04a8081208a00c48c883f7082240442928521051601d4399865f0186302c40e86290236084c0608246818741ac66685f11a51025604090450a4a1484018919107ee1044498826f012a4cbc12280a11036029c80880b71a361cb2053c73b0061025601880eb05160bac03a809513e238047fa4095810246441fb90112636078c8b3872c80fb403480088151c9101ae03a808100620a2c18f82c3000215341fb83e101d6034470080e3232e28d43b7900d16d63d5201ac0010a9a0204018828b07ee1044075807501a2379475d825d006a0694035932f1cf2159418f82c30ef901e60868031851601d40408031004e104403c877b0a3d01e60188081082201e41418b5b00ea272c10383610f6242b456b8b89166a08c454b40798062009c040841100f201f424d828f12622e4c5988b87214e2a4203ec0790062009c040841100ea0a3c14189cd138a26c44cf90a721d501e60188075137247e40134031929202041fb8411051e1dec13b828b0062155c3f8859703d207840f8815325aa133403c80490402148a03cd13f006101ae7518487200100c604082770d524c4c03a865f08221dec8af90e905160fdc07280ed046a49a4263803100b31f4c2974031846a1aa411981fb0c320cc420d400180020164018808107ee0f8403a80d1096a27c4810900f1d7a151c51a400180b20004175807500fa1aa4989807900d6216c3e98873034e43c46b9851e80d701ac075800105d601f41458075202a020402c86a926261044141815f051e267c51185cd139a17b44dc406b80fa03ac00082eb05060164354931302be0a2c03a898b00d626fa03ec48b00f300c40408411051601d41478a99019244d44cd8aab040e4a82035c28f1752294456b40598afa00041758075051e0a2c3f8805919de0bda02cc031051e2a642f5883d101e020420880750ac203244808a968063000417580eb051e00c43f892a680630004075803104b2396a018c25b0003020420880eb00ea0a3c000866b00b2167c035828b064e45641678cc517d200c2035c28f000219ac02c859f1fbe0a2c5dd85850561016614580010cd601d414791ed1cb200c614780010cd6167c03a84b520410006018800101020a2c1478a99082201d44c9805914fe4a642e48a8e80b3081c0b080c880630004040825707c203ac0688e5f1bd215446678e188003030c040828b04ae0fdc1f080eb01a200048ac80311cb637a472680950f662f84167873280630204061800100b200c4075915904ae0fdc1f080d104ba409c8098551012a01ac0dc80a70e7a417c7c484291046438c15a826f065631c47d7406b81020fdc000825d2026095c813805907c201d40688a110e8a1ddc403808d1e45016612e8ec0800303ac14787f1000237a41278e7c8003095c061807701020a3c46590ed0fe248542ab84c3199602f41fb80eb00ea000472b8e5f1c9a3914706845519ca0ddc04a805901ca03b4035931111ee37f424a82bf17aa206c0a480f313aa3882035c0eb1cae01d403e9083092a23dc024806a8003030c00080778aae0a3c2cd84c326222ae4439834907d1000612b828f0fe201e404080c3051601d480a80350aae0a3c2cd88cb21da1fc42618ccb017a095c1fb841107c20344399881b01ca03b4141815b0fce07a40a380011ac21d0c024881f06fa221c40e88c10632066403b8514818703ac14780c31fbe1fc4953808101863f7c0758e9507ee3f3412b83e101a238c4018922d0251030e07580811c623a5401882571fc61044068857d0a860bbc54d80c307b606947e383ad19fe3f5438f84491fe90bbe075825d1c61095e07582571c62054c7ef825d04ae054c7ef80811d2a03ac718803107c20344989800d03820fdc7e68095014e1d143bb866c84af4c4c0758075051e0d4c12b82ef1cde3b046f4825d08b10bbe040828f06a6095c98980eb205601d4057828b07ee10441f080d105de456499782ff0622396c47b8e4d1c8a151c04a8563014e1cf439f891b20be1c9c40d8e190b0e1ae4411918b11d90c46040841100ea0a3c0ae825d06210bfe90e8f2285df0a3c1a9825700ea43aa12bc075015e03ac72b902104ba01d404080af122240841f08ebd01a245dc7c34129812a3f8c00681c1014e1d143bb8a3e818700c42a18257034a3d1c9978fc681034d7c17f807501020a2c92282ef2022133c213823d00ea105c061808105160bbc18f80ed07de147c09443ef829e23441418c968253020414582eb051e04a454c8d2307dd04a604080750516491417780eb063e0bac20b80c31c020b5416780ed088641044958049038a04a21f7caa518122a0217fc73b01010bbe177808109160a2c17591ee85df01d4040828b01d64d7c18f91130916491408682ef110e0b3c8ac42efa48a0204245935f22260a2c075810d05d631ac1fa83b904ba3762086c28b05d64102040d24501d601d417f808107de043425640818102) (ReplayFast.packedGroup 6 0x2ee2a883ae814f1f0415980c4814b065c91e82c681032c9c6054035833a0772017cb9d0956009a016c0010525007e00f8e3f1bea117471c402b888a03a200fc1f308c900561268e0e802700f46554007965244d459e4003910612b2000c007082e000c076801f051e004c1b580e5002a113c175800709160a2c000840307c631aa00ac0750516004c18f801f00060a3c1b5828301da039400a84ad23fe35c4203815a802b001c20b4013851601d47cd80070006122c1458c6b000225f2003c007050603b40728013002a042c09981c5029e1c0a00ac01301ca042c099828b00ea001c00a8cef05ee000c0008477006a054c3298522802b001c20880030506007c1458075051e0052009c0070822000c141801f051601d4147802b002600561b5831f005e33d2009c013002a00b401580358516000c24580eb1bf100b6001801f051e2bac3c8902d017a1b2c377402b8516007c00a834b0026001c2088003050603b40008075051e4d64445802b063e0bdc1cf800d0e421a445b8872c8057001c2088003050603b4072801f051e41ec0d5836b020d005619e8013003e14ba009c0eb0002012c00380ed01ca007c145887300260d2c0da82890059001e05f8003850603b4072801f051603ac03a800702a6005401a81ad03f6000c18f814f005621ca001c0810006007c63e40818006001c0a98283000203ac03a8941004e09f490b88b0800700540dc800702a6000407580d107c20f6404089410005020600083f9076e10441f08283051603ac03a8f9b14fe2a3c31e8a59152e264c3f191a0806b00d400f89e4806b00d41418081000e054c075827c810300d414580751f3603ba015c2eb0ea618a4123802a806b00d42088015000e0a0c00f828f067a1d4c41085e103d900d601a801f115d00d603a828b0652001c3438693002a007c01a83d70b620cf44324015800e054c14180ed01ca007c14580eb002a0d2c53d852f0d9230bc15181af210a0b4470540158516007c1a580ed01ca07ec0da852e800f01d414580a7063e020407581e70cbe030405d814f014a001c8ac8014818301d414580a701020a0c07680e5003e4b7c0048133015f0d2c617852e814b029403a828b014e0c7c14180ed01ca02bc00ac0750516001c00a856123dd02ee07680e5003e0a2c05d40a5814a001c7d040a581d60a2c05381e700ea0c7c32f80072022020414180ed01ca007c00080d1137a21fc05780f9124e024c05d81e905a2226c0dc80a50e8e1b3c3e48a6b23bd02ee0fd8133218a0ba2057c885029e325c19881fa814f01d41458007002a0854013401585d61aa4189400785060a2c03a828f0b3e029c00382eb05ee122432f885c800f0a2c0758283014e0054442873301da0a3c2cf82fd0f2200041ec857d01a2001c5818b0115da15ec564400790ae460c0e7911f12fa074400380931e56375a00ac28f010215f4088828301ca007c1458075015e144c67b91c90e0e42a441f80150f7604cc973813502f502be03a851e814f0a3c3c8808101da039403a864f10860cc40fd814f05a225040774081800203a41458075051e2e4c49882270b9622a449680bb003e020419e8d5c81030a2c00f834b0afa020414180ed01ca0a2c03a828f0c6e1aa418f8c9710e610da040c001093a020400f885b035a1cb2040c28b003e0d2c90c852e80ef14b42b789e8803f01dc39d828300ea02041a4808d00ee1a64320828b00020cfc00f83e307f22dec4e187ab014d007e19f808100ee1a1c1d386d300ea0d2404686990c821c6401182eb0516000414785b108061f9408a801f014f1e1c07280ed0fee325c18f401f96aa289457d89c719122d1c28f801f19ea2cc203bc28b00ea01dc1898349051601d403e81bd012b27c4608407781021904321809500a21be403a83490516054c03b802305ee1be40a585730911025604086410e3201d41a4828b000203ac07280ed0506054c04a85670d82210c03b82f720f6457a03bc7190d56122c03b8c1100f9025604686410e32197c342865d05ee24cc3fb8027001a0c8c2b089890382094a040c07501020a2c189871901020bac1458075051e446c35384ad05ee11d4677801d0b1d020614580750102029c2088349012a079c98d86bf1145029e1458081082e0d2403a809503ce1c6443d8b1300ea02340008c112052122c51187b907f235141d84095837a304424591231879020603a834900fa0a2c1a481e70e3221ec5c89221145501f60469367001901e657484b3004d01de1a481bc80d729ac41c8dde806b00041f1403189ce2e4a015c51f1655005680a9031107a20fc40787bb1a22456c5ad4003937a464c001822c8003000402480e504250006141802b000200c439d869f0cd602041478ccb00ea0a2c00a831f01d610440178209070100be07680e5051e0f7446287f4805700c400a8001051e0e741ee802b017a167c34d8689072500ae0188015073a03b4072828b000202042088075095a00bc6e8885b03f60534015403181da039414580010102104403a828f0ab202bc8c880d9002212d4256869104e20d24015802f8aea053c49a81fa8057000424580eb00ea090c17b8e0b001a00ac7fa40158516000424591b6800300c4145800107860d34018828b00ea00044888077202a130c89f8015245a02f42be82eb051e214c40e89311726))))) (q (q (q (ReplayFast.packedGroup 6 0x2eac04382eb1456204c3dc874f01460d7c2d28a97103218c426e8b9b174219a435f825d0ace19f42e9848b02162e2204ac0870036000404a831b17562c044b480b70ba6103c5bf80b9175a1c6c5c88819173619a42b386bf09b22e8205bc001003602544b4835f010e0c6c2d2814305d62e244508071058a122c05b80b98d9a02fa05bc35f0b4a2eb407080e2812b006c54b800112d2272c039808705d60d245d680b919d1021e00d80b70e22021c04a8001152e25a44e585e9017302cc086408786be02dc33586ed010e006c00080b922e645ec4b4822f052a082c92187b1215a1e9c51580d11712350408640d18ba6103c5bf84f7175a1c6c356856716921abc19740a395ee28ac5c480a3081e2dfa05bc01b000225a4043801b041602dc04a8a971756272c1a4830d00e617f45d68ce925961c2c0eb870e816f021c00d80b70173006c580835f03ea07e205bcbab152e2c0405b8301145602e40928b90817345ec38e9173030217f43528285233a173c19883b5114d02de38e935a812b050c087408786be197c3768669005d006e043801b0245021e0798c110916006c08d8086803703cc608848b01a2006c18d80b70a3d006e0798c11091603440008129003602542ea80b9004622145ce409589161c6c35685670d7e291c0f78bc320d6103c19c408781e6025200dc71b0bee27c42458017028608441629075010e2e7437e801b20d504a60798c11000204a2091c0f31822122c06880010236048c094c66901c6123a091c48b023645ec09183790d59048e2458c231739046e2fe910881e70d7c17586ed0bfa197c079410f81b214a2068c0e506be0344376809481a3197c06882eb0bfa03ce49792ca81a3000438b80b509ce13ac2f18b7b081e03cc0688b8681cb043c07240b5816a25b2087c08f03c5034606888a109ce47aa05bc3490bfa197405b92cb0bee1cdc35f905916821344514410b86be1bb41058365152e042c086c28515ad042e3d890ad0f721ebc8bf93250736206c59a40e184160d7c37683650f6242b43dc87af18222e2407086ed050a144c8bf93251a820e6c59a822f19de0cfc48540e386be1bb45ce8c1117562e6c5c88819208102d605a8b85175a13945cb40b5953a103c5c580b50bd227445d6810b01c62e7c3a58b9681c72e2c45b814509522e5c997889316720bd40718071058a28c2085cbb306be1bb45d683f1182104261b18361041625aa083c20d16b503e62738b5481e700c4147896681df1b8c09140ed8002107a072cba71c9d010604983f30a9601045f840d981b2039429a806d023e25f2072c0d907c2031419e8535051e0394142816922de14b416b40e58a6a0a3c0728143010e1402072c28d05f10366147808701b20cf407240d981b20a3c1a480c5010e41d429a8211002e1bf4047840f01da492c410914b07f103b629a834900da023c1ce906c81b3036429a828d05f20a1417040e58a6a0a9415581430a0214b4030843c81b3036407680e5051e021c83a853500da047c2078535042201b400b833d06921bf404783f913a6219c1ef853305560e7429b864681db0394245853500da03b408f919b01d503b629a806d01ca122c1a4828f010e492c0758649095201a2075cb1918220a3457840e5883214d206cc535042201b406280e507fe015c06c40e5851a3372071c20d23722bda070c6ed23dd02f605e8baa81b31e4c30d89c1004d03162fe91c3018a14d414780870729031629a80c508324b2c32c90e922160a3c1ff808721f6132c45140c5818a14d45bd84a9030a1c7414783d1082e021c4298069088e23fc34280d904b603840f5840d24ae17443a940e1954a021c83a818b002e1bf469e40d9880a027c3c940c58a6a1c7414783d1082e01c41468285010e0f8c2008405116e031424581850f26214c04f86f10cbe1a1443188ff11ca11ba062c71d12fa0a3496590e90cbe218c0624069a33649a403440cb851a2da2064c06916f5031646d8d1e8187413443040c1809204c2018cba9018228b41a48031176103065d484e9172502fe0f1808f017e2e4426d8ba0817f139c8f840bd89de28ba052c06d2359023e0368d6a8103454c57b4059803205fc0c0805880eb4b84267401980320c7405e90f900ea107c060841c803301d420f83f7003201b4989805909524c449168525164e11d468d852e80b34c4c02482ac8033029403a841f07ee107405e80810032492c05f4019895200648b28075083a101c05e81910fa6087470580590d2214dc36980c280b30e7423a80c4803302f403a841d083e0fdc04084a9002e103437985d70bb60064047924b0b86064488884cb00b103164fa8a6d09de29ba047c075083e0fdc20e80bd0102103437984a9002e023c05f86252222133421b40818952005c4908047072e492c91e810f0a4a0202061c64b11c502f617280bc81830fdc58f40bd802e02f406091bf0186042445986750a5a149419e82210a5d030e8df8922818303042ac8260818317e41fb8075083a030418e831b163d030605e85f900ea107405f83f70952064488880c1106a137c206403380660032060c075083a05043c4840d076614b4102408f8bf201d420e80bf222212a42908557071e1e8c3c4829b011d02fe1fb84a9031e0e5c91e87890a42103411583b2817b01d420e80cb019a07c426980e10321) (ReplayFast.packedGroup 6 0x847a0803d1c1618f205ccddf1c220e8c712403d9e82377c01e80b8834b2184863878520be1f1c41583850c663f5a01ec22f1c4a00f42a583890f7e1f2482f87471c22218409588c9016608ec0ff86e481733d046ef8e251c2200f42a58093212204b48c78729105606e408c905f001a2184135808d10d209bc19580b90485056657b92ed141205620adce491bca0fb472b414d8f5a0ee41f59012827f00943544129889a036a092c60f1a221b8c2ce40c98a1a45bc0928649051a1c6c37680c9004e473c46d834707ce2dea064c18b089e25f40644125811a03dc434850d262610f406d4085804a11d2034c349004a1c645058b0109ae1b5c35f8afe80a3058407683f720a500960a9802502c206ac2e881ab004a190c38c86d30e6e159c0d7832d079603b2012c6410c860efc04280690a7a1c6483180510e6e00941fb8aa6810b190c1c8805180d2190432183bf0a7a0144831873701a2036a034c6410c860efc2e8405180a217443218641034a0efc0b0405180d2049403486410c860efc02884d321cd01f60c4801880d3054c042807d0c82190c1a4813f1d7e0d7432f8023220a04a4146924b015a03c493480691c821244530834708a64bca094c6430c8204fc0d7816101da0f2c10d412582a6437a03ec6d30e32049416f88d9108e190c36981250e6e14dc38c85670cb60d2416f8afb11b21974013807d0252190487e8869029a132c0d9804521b905361a48b4082530d2416f8afb0da61c6409288d90e6e159c32e85370046009c03e865b032e003409492d705663e440a6846924ae3e3a0a6cbdb17b2135c522412986920b7c57d86d30e32049446c87370ace197429b802700fa0ffc3208643034e132c5bd839912f901f604681bd00fa262400690290226056c3da89db0f3a36fc19f814c824b190c32081a505be01441df8b9315aa171c37c83490d9a03ec5c88713035204a41b388ed0b7204943dc87b10a8202cc8bc874f215a037413a83f509f904a689a848b09ae13b48ad914914a21ee43d8857d0a821ebc856813f036204a48d08879140106c68ad87b1215a1ee43a79149074a014c1aa41a985be2d520d3c65d079e06ba0adca17136505364db8113143105060a18500826301b40ee41078416041a010c911004100260f0800880c7018c72f400b88c2002a08ed185039d042e3158d9a81df15348a081b122c1022e0a68b91120a2d52025c03f042201b42cf8ccb0032022c162804b028207d2075c06d1131038e01f82eb01c60d240758a9901de2a7426a808f152903be54d8b5b044e046c536886d041603ba075c34906fd038e1a4803f05d603b4071803f02c2084400c8a9304e622da071cd391fea139c26d808f1579013e14b81d2807f00fc18d80a2807f01b41b4803f088a122c10881c90352069c04784130bfa042c1de82a50e3a1a3434c84a9086e013c2e9840f0942205c0e8404f842201b4047871d0cd60d24027838120d900fe047834902160da417580eb0a0a0c6c1428071007e098c8e1840f023a038c576411d916e103c21780e381ca2eb40988add19d100fe08585fd00da08440e480eb0e3a0a14282808f06360d2430181ed05d605442fb815b09e200fc4328206807f00fc41080e8807f168c01f871d0cd6178c07184670cba16c41f182cb023a354c1c38b3e823b493c73b92bf17ae16fc08e882e81c7038c132415b8e3a0bac20783f92296274c2d887370cba03a425c40eb8bfe023c036841304220da4190810b050a325c1a482eb0c922e7410080eb125617dc0ad41d183aa1e7a085c06d064903ee0e89285021603ea129c36f0725071e1b7823482bf06041b681c702bd08d613d84788137026c74042339b52483a118c615164d089e44e8a6c833f02e41e3410d854a067c1534081953202040a78a0313fa27dc38491568103089c545810d155a02048ad4227844e13bc5434227a2b613bc3dc8aab17be046a110cf2304a23b5210ec9d1153a01cc0a4421ba4960fe20dfc3090b0a06fc3718704842b09ec016410b8416042a05ac7ad2041000600080b4821300040844017802e12ba07ac00101e906ce00b81b28427005c24c420980022f9a103c01705e103ee00080fa81bf005c06f416580020592101c00125fd07e600091ea83eb005c2f340cf8002033a0f9c017094507be00082a083db000444641e980024c9a0f3c00120e9077600b8ab083a3000410141c5800220da0d7c0170ca106ae00b85d8834b005c1364199800234c20bdc01706f50586000841c82bf000410d414f800224fa0a6c00112cd052e000895c829300044b64147800225320a2c00112b504d60008964826300044b44129800225ca092c0011285048e0008970823700044a8410f800225aa086c00112a9042e00089448137026c746410384ba3f8207cc2bf1f8100762c78153003901ae2a5806a806b0d4401a40159c16054c94180151c6503ce1fa8b7881c722943cc8a5681c3040c022839515c5034638e92cb21d20a1416940bf9fc60ad47cb40b990d214c412340b786020c12051c01b07790256376802e8037006c04a828d16b60d2407c8b60812b0a3400d8087943600de5ad84e916a9006e000835f0036021c1758095016e00dc54b8969139601cc3b080a2816f006c05b80bf175902de043831b00362c045c8871b0036025400089690416)) (q (ReplayFast.packedGroup 6 0xfc067917521ca103406983bd138219a42fb80b3091608f435691870241034e04f803f0bfe02cc24585fd000a404436b84cd09c1033e04f85ff019e028c2fe855b0166122c0028a730d45033e04f817302fe02cc24589188187039418f40b58146027a059c09f0146027c05a80c3000a105c2fb80b3039610340ea83e2816702cc04f80cb80360c7a05ac0c30bfa001405a801102b6097469140b386d2027e0028011013e02cc094409f800a03cc002809f0022036c059c41700362b4204fd245000a053404f825f1a45027e00880050cfe49144448d22800b17f40028011013e122c14680cb0166033c0028011013e122c06580db01a210e2067c00512f9032e002844d1a460014008844a8193047c530409f800a004404f80070a12030e14680c916a5027e003809f000a00446d58417000a004470585d3014a17fc0618285195d030e9af83750969027e002844d0022444c003822d07ea0bfc0e0828d2061001e1468cb4800b006c00380050bfa0a140088caf1646348a003c005051a006c18f803f193617f400890cd04ba38d2002c5fd082e174c051871d051a0a142028007249e2a3400280090142027c2b381fb00360c7c02d867720c63252002cb53069e105c05180050bfa100417580110bc621fc8ac8927012604b4061909103fa20ac417836120be1d143dc87b104d620443a7819d074a034c0f483a9063622dc597813d16f9001e20b828d16a6028c142840105d6032c18f803f116e03ec1b087b50f3a033c60888e1000e3d3456d8977177d033e05184170bfa174c24580cf0e6e4c6c64a40cfa6be4042065c4170bfa0a345a980a3000a0a14175831b03de270c0f48361151a1ed43af80cb059e033c24588851161033e1b087b90e9e3044492907d0245032e38e80110bc621fc8ac892726be42f42a6848b025a05ac47040c58aee45ba059c0db01a21bb2021c1f92199004606c8043008e0044059897d051a004406286ec819344d45bf40b380220364021804501660034038803b08c22dea059c011018a032a054c3e70075004687381e701b2010c0228047088a105c064801101520da451082eb00e2033c05940a983121c740e588d7207a027c45b86590d0e02a45bd4011882e174c8738369088a03640218011026204bc38e81cb0bfa0b3489b856711ae009419a412f86d203241758071026a02ce5a98123025e02cc45c4135819203640678a208263439c1b480c916a6105c2e982eb00e2103405881cb025e0a4409a412f979221c409140c981b2010c02383e30bfa439c20b840511ae079c81e844501b2010c02385ff013e14e406483d309824a545ce8687040d032606c81e701e206dc19f84e0808717f41468131018a1bb483c805d21ce03240b8813120ba493c0a880710076002e006800b00850326064833f036a1382064d079082e04bc2e9805d0bfe027c03080f109f204c4062905d21ce4d8c064911a826341e420b812f00ba17fc87388d7013e04c434380a28263105c83c805d0bfe439c09788d7013e446c11e412f8ba608aa06cd0e7007e0362090c8f520d5047e7018aec81e703cc5bc83eb1f9903be01f80a481bf4c4c0cb40cf89d22dea05ccfbd1fbe142c74940ada1ce008204dc26f05022fd413340899d16010e05680891d023a342d780431d2615141c183731d2a340c09083890f061e3c13787bf045a16042f1802d20be41843b690e70432438c04d860102d20cac1fd80ce815b0e0c4be80b88113010c1c18e8101123a542d480ed0bc624743c740899d260f843c1825d01070084873815100760fdc92783e101120f2404180b900160af40064083880a0084873815101e200ec0308083001a002c23082b719823a1474b90cf00462114474852e8113058401090e702a200ec1fb924f07c2022405c800b001a01140be80ac8173239c3c140ad87c200ec207802101b2010c1fb924f20f2162403081e707121f0c84585e319c6124c3c785c10b461b3409783de8113008400d8285244d00ee01084fb007a00ec74581a1007a00842168fbf007606e47458045017225f47b580ad068e07346cf806101122a840ec80271f7a037c8d78fb71f821aa433886cf147a21e205cc03d004200ec1f08045085a3efc7458f6b015a160c1a340ad8b5229040fb876f09ea1b3c271905f0fd23f0474c832b01c246747dc92891f1900ee01e8e8b007a00844be803b1f7e10b47b585a920d21d544d687450d9a1b3c13787771f82465c1a3875322dd00f6010811f1b3e008408f90e7008e079c09880ac80730afc00640219c62384405c803d1c4a0084989800c804302e40108e2f007a38946ef80391c520fdc0778bcd0eee1dcc3a2908b035d00e605c80211c5e377c01c80ef807a38942ac834080730fb45e687770e8a00e205ccddf1c6602e400688070ee6422c6148e10817300f471280491c66377c077854d245a02e47178e0b179a1dbc1e28e1d1c2218142d490c704de320c9288e2681df377c2a6803d1c4a00ec8cb81a90ede1ddc3b990610e8a422c0d5904b01de069a0d7c5a9007a38941fa847d007238cc89e800c8357465c3bb87451c2200f47128049001a0fd401c41a9807a38941fb84871c5103be719803d1c4a1e54880800d06e20fd407741a78fde38a2077c46301dd00e60e0803920d102e61e2811c807b38c41c180b91c66) (ReplayFast.packedGroup 6 0x2baa024c56b08d601da021c36915d60aa4109402d8036382c1e48ad0805300b40988028805b00a4024801b0812021c0af88d2805300a40468029005a14648f380fd213500b6090802921ce06e403c80891d4200c44de819b05d6122c08883430692416c05a802d01be19ac13792e70f6a1edc3cb883300860b0414a80ab024a040c6ee808b1c3504964de819b1d86022c7c54103891a09746718fe6815738d486685bb091a4012021c66b0062439c4de86330206010c05541038d9e3b04753813b1bd102ae04586cf1eee386462f8f888117024c4d68bf10a2e16a42d68e3d04ba42d2044c0790052022c575868900d20d240cd81b90242037c044833d12fa26a424b82e308be2fc488f80930d9e3dca045c02921ce0d2403c812101be0224010808f0c6607e2044c3431f3501e60dc80290c4e054c86883431f36439c010924f022225f40448079232609745f880931ee101e692780b919c612347da4029830a061c0149311245a030402c80870a4201e47058a7119860d143ad4079830e2fdc83d84aa805306040ba818700da040c014856f01562baa014c103030e01b4014807901160214092828106950496434824b0e3e0022045c06d067e078a03cc06d10d200943a9824921f2467419886650ce500a60c3810300da21a401486490a1a12ac124833f108100a60188103030a061c0368121091601e4092833f0956210417c808f011618c40144125820601e40c281870c5a1bb4047407980da21a41408079048502ae332869b10d24ca40558506820704bc0c3818500da0484004834505be037c319801514f503762048dca811f008474b8fe31f82040c285408780da0604461407982860c5c140833b033d018e03182bf1bf900ce0828032809f13148c9403796aa2d6c2688087006e023c5ac4037805a47ec5ad402d805a0d2450d8b5b09ae01e40168b59004a1afc98d402d9e3e2d6c53f802d029601cc4dc808f009e286c27a8b54805b00dc50d80050036052c5ad802d041a143c406874d011e439c00481ad01ba075c058880b0fe61d7c53f85df22da0894210839b08da26e45ab830708e604d203ccb5b16be052c106812114fe0c2403c80311dde049209ac00904de064a098c01b04e6001205fc423017d00e608280391fc504be31c801a825b0e74090412980360f24002412387c20012090cafb1602139c090804f0692282a090c4e91601047e10c831d0321045e012887a821f07c433282e6821b18e400340f58c72002206cc0232456433c16c860d01b2083c1a540f39e8a0ae476940ef897a3c1a076c20b22aa0d82072c27b04f2441432d91f281bf2eb4027c04f043a013c4e880310292083406f8d110466202c0eb875f02ce2e5c08b8b0681bf013c35940358eca06740e18034809f078c1a1804f09163382027c1e3083203b403880e51672037c018871302920bac25881db16c22c1c19e9029263a013c5a540ed8a0a078a072c0df02860c6c06c81e281bf2ecc1f8814900622ecc10680df105a049206fcbb3153a0c2458340db8b0a043a06cc21100da065206ac27f001101f607890848003000403e40d380020852040c001010101460008050803b000400e4031800200c203ac00100e9016600080588033000400c40cf800203d2064c0011531031e00081648187000426940b58002080a059c00106fd028e0008e9e812b000424140838002035203cc001053101a6000879080cb00040e2402d80021c2200dc00102c10046000872080130004016400780020822002c0ed0003006c1428001001212d40008005001208dc14680108003006c146800900f219242fe806500f20a140028c83000e122c00485e300d21bb4000847f074101a6034904080f30a142ff80c3000e122c0028009067e01e417c89331afe04340af86d3073a410203cc007050a0cfc0028c830012031a034c009019101962ff800501e234fc1428126800f0a341428005046e002404a4005800a006c2fe8e0b000e006c00280090bfa2a8a002c5fd00120a34376801b00e200ec1c18005007f020c1fc401b8012028a008c31300f100261468011001203641a480b30bfa1c7401f85291272382a008c0090e3a17f400d828501b20d24059831f1c160b743a9824480130a1400880cf0bfa17dc38e806905ba1a34004801b04860c7c032818d126647ca034c011019e1c74012869900360ed41224011819e02cc2fe85f7003600440348e0b0e5e382c175848b20824734759843080d3004406785fd0bee1c7487380f1088a12a44498853164e01a43f5852e80d301a44ea80b48023033c05985f70bfa004438e80050d3214dc3428e0b09e6079c4e48537004a0bea068cd191af5033e2fe81e3019700940dd40c381b203ba05ac13f004a2e940c28685073902ce05a80d9016629ea05ac5fd016a030c00d88f08187122c354910b01a2158406f80da816b02cc00d80c3152d02ce38e8025069221ec4fd40a1a3ca3d7a04fc9e70dfd0046207800480032ecc5b087110001001604f8369013e032c050935f000a02cc05a85fd0022085a059c011013e02cc2458005019e07cc16240cf813e02840518025192902d65468011000a17f41ea924f0bc626f405a866b24ee1442050c09f0146033c0088d230e3a02cc24585fd0d46027c59182850141033e20b85f70022027c059848b000a))) (q (q (ReplayFast.packedGroup 6 0xfc022805304ba011a029c03d009f048c67140458002048c586804519c5012e00080631bb221443df905f10c237bc15f8e1a808f01e415f80a0808b02841288cc11bd900f601c803d008d00fe1b48044807b0da4090803d04ba093c00480ef053a00fa023c03906d2048401e8047001603bc029803f121e3d6a005c36905d62bac00980370636012c02a92250015011e01c8369024200f475080ef00a600fc022c0d30cde23ac397403f9ea60afc766403d800237d415f8e3e807300040908371020a003401c82bf01f23a5c6a5800d0a1609740208f7280770004027403589760094560402d857e23ea015c47b0a160b22005c013052a427c68c88ff14ea474c55740018056011c873812100e200049898183007a0f1421140018056039c873800b005a00040648a9b0e1a051c175807106d203d401b88a1151d00b6015812100e200f49258104801f0d14140833b0092003a015d0e701ee439c0058071006a00ac0a382eb06d200dc071813713f100ae01a8e67005a002c0158aeb249e338c114876f208600ec0a382eb00e20da401b810702121ee43a78af7151e018407a403b80162a6c064812101de127c2bf836900120c84337826f058608e46b68f4e805700d4873800b096200ec349802501c612c487380c3053e002c0bb818900e20394086802a807700d427d812121ce002c01d8ce3093d00ee25880e3053e03c4048909f174a23fc0b64035824600d4091800b21ce00b427d803f0d5204fc032803b008a002c87c8d1e808b036419e8a7a807f04fc1a18a7a8077439c016805709f6437c06a402d824600b4873818f006b439c005807119c600ec17980350dd900b609190e7031e13ec01f8281005a011201fc04521ce062c0bc818f09160484038853b001200dc13c9135007e041417683370a6d0116733800b249e08a43bb87c70e8a439c0c79139008a01d403e805e80eb12a4012875324ae399c005924f04521dc4393866b031e048415782b900fa01747728c911dcd01960058071007602a4212405f8242002c038803b001a109415981191d0a23247b1405d86b642da022c12100e204b40828039078200ec2c5883a805703ec040400b89f60114004800b061e04ba005c02b00be01c401d805d085a439c0a8800a807f048c245803f18d5017e022803706020482015c05f008a439c03a805f008a439c02e866f00ca03d4015406580be03c4867833f0c9100ae0c182eb0056019203ac009053e374446b806f819a006a02fc121008a0024873817703060bac038805f00de054c04180a7260e02c403d8037001201dc13780ed00e9020e8738189031e060c02f91bf024201bc030c0610776192203bcedf00ee09442cc407b84422f3c6d9407590c21e143a283f5025501be8738189031e060c8df8223008a0024137805d1cce0bac01b802b093e221c1c58e9b0f7e16a482f886104d2025c0388083014600c430580d701b5017e0908223008a0024137805d21ce060c733818f05d600dc0a88071064219ac02f802b093e221c4958e9b0b5200c41c5871525ce1efc3e287b520be1ff43ce886104ce09a425280971b7e035c0a2405f808a0c8401284c9008a03d400d404586d203c409090e7008a15f4128825b01ee003415f82b3006a017c0b78f4880bf439c01a80f100be4c14882405fa1ce0a040b4404581e2079c09090e7043201bc022817b061e07340f5861d1ba213ec03a824d00bd01d608880710076009c7ca8fc502aa03847e9406f824201d400682bf056601ec7ca815300dd01ee07884fb1fc20cec867407581e20484873824d055e0ae4082815306de3b4c776853b038e049a02fc2af0846054c79d405d8242017403880e700860e0c1b4803b04b6093415d82af01e60f9409c8f3a80bb011c021838321ce01c401b907901ce017c02e800904fe09bc03a803b0312000404f832080ef3ca41288f6680eb0bac18088dd11be431c03a405586c24b9c067403585020122009c035002629ea01ac3431f0a01ea009c3450692264c09080370606032438a8199211e1ee44078013065200d402a885913fd015638c8117130100d638c811714062af426e8b9080270d1419f8993024200dc18181990192423c3dc8349015a004c08d8a0314fa044c01a8157004d004e4c98121068a00dc18180ad06920324009815d022624140a74013868a0d244c98121006e0c0c02a40038686000c140802d010e01d4049807706da01c41a290e70032012492788db068e037c0188bf1002607fc3a484ef166900b6913804921cd000e19d83450e3e0a041b68e0b079a08f401686d10092000a043c36911cd009e0138029001901e6769824f1bf501de004834506862b5c56c84ef140901d648a825b049a3cba024c143009223f4170855f01e201d4062825280eb0cec0a040498052428417083430615010e0a9804315d601dc345869d0092155c03a808680872bac03b869d008601240f2922d0aae48f4003904900ea09fc303917504820c7a03bcaeb009248b409692d5189a01dc06f8719067e2fcc37b4077a45a012491e819700f2022403b89cb09ce271a044d22d247a0dc4090407995d648b402480790d3a155c03a868b024224ac043cd0b072501e60138105024101de0b18450808701242ab8153008501262ab90491d4248b4026812d0a5a15a402483330dde) (ReplayFast.packedGroup 5 0x11e1b4803d0056032c00580ae80570da401b82eb000200f401892e70f6e20cc3da884f02420c8419480eb0056037c0188a7b037e02f2015c81b000e0da400d912f021a08fc1dd8b9d0055011602880068057002c0008a3b04ba00aa020c97b025d00fe01880370026051c5478151020e056201ec48b06d200dc00382eb07c200a401c8699021200c48f7876b088100e6090826f06d2002c0008cc70c1602ec74d888704ba1c9447982550b52004c071876f0d9a417c04d4033801600040168cc70c1602ec18a8e9b110e0e0412e88f3013900be4308f70801b003400583591f1900ae0058aee804b002c1ce815300b9005e005842317b9003615782b3001900560058121073a008c3098533006a156432483a7002e03fc900400b804a0054090800b06d200cc1a182810676026402491da802b0054012c6190016008e47180252355005601180150016427c190831f1ba23acc00c84cb00b64c6c29740238242002c0608032803f42843814011800210fc0098e0b19062fb4121400b801600441b48009003e374448d806f0719007e008801586d20024167812e8023002c0148101000200441b7833b05020d0c8ce89a923b613fc024852d0a4a0254009843f048e382a008c00b006e00445e0864f23b60cfc01481210002042c35480b70c5a023a008c009001600a4080801504f209ec11a82d90dce04cc0088bf303c5004601b8121016e004422d802e802b002400a815315d63134370401599de00047058013112644ba005c01506d2002c337810d0035002e00a83690012002c00f8eb30e6e177c00d401f802a0da4004826f001624440118001059e0c6c009887f22b2249c04988610f0a1d143e38a6b0002068c95f803101be04542dd87fa802b002c0a98001003e065c30c8cd70046189c015836d0026000c14080151a6e229a015c00b02a6000400f8197024200dc009822d005600ea00fc00b004649b400f402b800200e200fc01f0016013430c8cd70242008c31380010056005401e836d06de102c16c82db03f6043c0018d36807b0004116803700730d3c1808021001a09747ef80411ee100ae027801f80160484026803b003e122c30c80230002004c1028cb5023e02ca00fc03b06ae02e2005c03906d200f4090802b0afa3a8400480370016007c137834f049e00fc2388ac4807f00fc18a8b1d1cc23b540d28ec6807f0afc73f8f6100823cc2015c03100720da401e812105d60a5401f801f00560974074824f001200dc97387b50f3a011448782cf216209e42408b3123a62e32022c00101422124769402b8056319a00fc001003e0024137804a807f00e401e81210002)) (q (ReplayFast.packedGroup 4 0xe00b8223000226f401d822d00060e2401b80090f7e0c04137905f002500460908017004a00a41118001137a2bac01d8e0b045a36ac1c487bf20be005414080190686004200cc00121ba086400f401595d60024376826f002700bc7ef400d8026001c090800f07c2338c006806d07f204a44fd400f800e048400a80170026006400740178002096c12e8020802b010c0129313002d003e009800f0026054454d8031000200dc00486ed25ce1ee43a7803f0c72006c9898015032d006e000802100860484005812d002e00b401485191412009c65d84328033010c090800b0002006402c8085014a077c1b6839d113608c4011400786d200ac575866b1d422444021800704de0f8409080350066001c0158aeb06d200dc175803125ce1edc419871500d20aa42be85ef0b8e15e400d8349067a031c365401b8056001c063801b0a5e00740864035801600b424f8e9b110e087c18a81a5082a398a019c56d00ce0374068807f026600e4046402b807a001c1f0802b00ce00cc01a81308067001c0158067007a0da41f0832120d600cc0984039801643e40204035806a246c83580338a3200ca01ac0591a3200ce01a80388057048401e800704de0f8400080450056032c023833d018e006c1fc8505021a03342ef83cb12360b5443281330065) (q (ReplayFast.packedGroup 1 0xa4008866b0006054c211811d017e117c24b828700d61f243e287c30e8e1ff4845800920d204ac12a84ef00e613d425340098016108c7b982b51ec5) (ReplayFast.packedGroup 0 0x14000800f137a048400383e1001600341118017004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30934 : (runProg 6 (evenMask 217) (s30934,get4 s30934 0) p30934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h46 h84 h86 h88 h90 h94 h100 h104 h106 h112
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s30934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3742,Z7771,(R u1 Z3 1)⟩,⟨(R u15 Z761 15),(R Z5067 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z2004 104),Z5890,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2912,(R Z6764 u85 85),Z2912,Z2912⟩⟩,⟨⟨Z172,(R Z4106 u112 112),Z172,Z172⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5259 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2236,(R Z6091 u70 70),Z2236,Z2236⟩,⟨Z3097,(R (R Z6934 u70 70) u85 85),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4584 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1405,(R (R (R (R Z5547 u36 36) u90 90) u100 100) u112 112),Z1405,Z1405⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6318 u85 85),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),Z7117,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z604,(R Z4899 u112 112),Z604,Z604⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5758 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2654,Z6590,Z2654,Z2654⟩,⟨Z3514,(R (R Z7466 u85 85) u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3793,(R Z7846 u118 118),(R u65 Z27 65)⟩,⟨(R u18 Z878 18),(R (R Z5148 u36 36) u100 100),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6816 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4236 u84 84),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1259 u17 17),(R Z5279 u84 84),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2263 u36 36),Z6132,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3117,(R Z7000 u70 70),Z3117,Z3117⟩⟩,⟨⟨Z484,Z4686,Z484,Z484⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5581 u90 90) u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2525 113),Z6430,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3316 u112 112),Z7166,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4966 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1787 u36 36),(R (R (R Z5779 u36 36) u100 100) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6623 u118 118),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3578,Z7600,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3841,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z961,(R Z5165 u106 106),Z961,Z961⟩,⟨Z2138,(R Z6023 u118 118),Z2138,Z2138⟩,⟨Z2992,Z6851,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z334 79),Z4426,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1311 u30 30),(R (R Z5308 u84 84) u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2339,(R Z6164 u118 118),Z2339,Z2339⟩,⟨(R u127 Z3154 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4757,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1536 94),(R Z5637 u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2542 49),Z6476,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,Z7333,Z3375,Z3375⟩⟩,⟨⟨(R u46 Z689 46),Z5010,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1893,Z5805,Z1893,Z1893⟩,⟨(R Z2777 u22 22),Z6686,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3633,Z7651,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z995 u24 24),(R (R Z5224 u84 84) u90 90),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u46 Z2154 46),(R Z6062 u70 70),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u127 Z3056 127),(R Z6885 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4538 u112 112),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1388,(R Z5505 u112 112),Z1388,Z1388⟩,⟨(R u46 Z2357 46),Z6276,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u63 Z3237 63),(R Z7081 u85 85),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z583,(R Z4852 u106 106),Z583,Z583⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5716 u36 36) u100 100),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2596 49),Z6548,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3436,(R Z7397 u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z743 79),(R Z5039 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1924,(R (R Z5843 u106 106) u112 112),Z1924,Z1924⟩,⟨Z2855,(R Z6721 u70 70),Z2855,Z2855⟩,⟨Z3670,Z7686,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R Z7806 u118 118),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R Z5104 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2010 104),Z5934,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2927 49),Z6774,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4146,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u88 Z1218 88),(R Z5265 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2241,(R (R Z6096 u70 70) u118 118),Z2241,Z2241⟩,⟨Z3105,(R Z6970 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z449 65),(R Z4608 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1409,(R (R Z5552 u90 90) u106 106),Z1409,Z1409⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6338 u85 85),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7135 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z608,(R Z4914 u106 106),Z608,Z608⟩,⟨(R Z1735 u36 36),(R (R (R Z5764 u36 36) u100 100) u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2669,(R Z6596 u118 118),Z2669,Z2669⟩,⟨Z3536,(R (R Z7486 u85 85) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z5152 u36 36) u100 100),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z2105,Z5990,Z2105,Z2105⟩,⟨Z2968,Z6821,Z2968,Z2968⟩⟩,⟨⟨(R Z270 u22 22),(R Z4344 u106 106),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1285 u90 90),(R Z5284 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2278,Z6139,Z2278,Z2278⟩,⟨Z3121,(R Z7008 u70 70),Z3121,Z3121⟩⟩,⟨⟨(R Z506 u90 90),Z4700,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5599,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u113 Z2529 113),(R Z6442 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3322,(R Z7294 u85 85),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z646 79),(R Z4974 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1808,(R (R (R Z5783 u36 36) u100 100) u112 112),Z1808,Z1808⟩,⟨(R u49 Z2707 49),Z6628,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,Z7624,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3849,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R (R Z5174 u106 106) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u46 Z2142 46),(R Z6030 u70 70),(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6858,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4444 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1363,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1363,Z1363⟩,⟨(R Z2343 u110 110),Z6242,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3166 127),Z7055,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4771 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R (R Z5668 u36 36) u100 100) u112 112),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2546 49),(R Z6488 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,Z7342,Z3392,Z3392⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R (R Z5015 u36 36) u100 100),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z1899,(R Z5812 u112 112),Z1899,Z1899⟩,⟨(R u63 Z2814 63),(R Z6703 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3641,Z7659,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5229 u84 84) u90 90),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2191,(R Z6067 u70 70),Z2191,Z2191⟩,⟨(R u127 Z3063 127),(R Z6895 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4550,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1393,(R Z5519 u90 90),Z1393,Z1393⟩,⟨(R u46 Z2361 46),(R Z6288 u118 118),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R u127 Z3249 127),Z7101,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z588,(R (R (R Z4864 u36 36) u100 100) u112 112),Z588,Z588⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5723,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2621 113),Z6559,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3463,(R Z7422 u85 85),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z747 79),(R Z5043 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u46 Z1932 46),(R (R Z5849 u106 106) u112 112),(R u46 Z1932 46),(R u46 Z1932 46)⟩,⟨(R Z2881 u24 24),(R (R Z6729 u70 70) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3697,Z7743,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,Z7811,(R u65 Z19 65)⟩,⟨(R u79 Z785 79),(R Z5109 u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2060 104),(R Z5956 u70 70),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨Z2935,(R Z6781 u85 85),Z2935,Z2935⟩⟩,⟨⟨(R u1 Z199 1),(R Z4174 u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1228 88),(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2246,Z6106,Z2246,Z2246⟩,⟨Z3109,(R Z6977 u70 70),Z3109,Z3109⟩⟩,⟨⟨Z459,(R Z4652 u106 106),Z459,Z459⟩,⟨Z1413,(R (R Z5559 u90 90) u106 106),Z1413,Z1413⟩,⟨(R u49 Z2509 49),(R Z6348 u85 85),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),Z7147,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z612,(R Z4926 u84 84),Z612,Z612⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R (R Z5770 u36 36) u100 100) u106 106) u112 112),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R Z2673 u36 36),Z6606,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3559,Z7572,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,(R (R Z5156 u36 36) u100 100),Z922,Z922⟩,⟨Z2125,Z5996,Z2125,Z2125⟩,⟨Z2981,(R Z6827 u118 118),Z2981,Z2981⟩⟩,⟨⟨Z300,(R Z4374 u90 90),Z300,Z300⟩,⟨Z1292,(R (R Z5293 u84 84) u106 106),Z1292,Z1292⟩,⟨(R (R Z2292 u100 100) u106 106),Z6150,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨(R u63 Z3125 63),(R (R Z7014 u70 70) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4716 u112 112),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 Z1479 94),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2533 113),Z6448,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3327,(R Z7306 u85 85),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4981 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1814 u100 100),(R (R Z5787 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2738 113),(R Z6667 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,Z7631,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 Z974 18),(R Z5179 u112 112),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2146,(R Z6039 u70 70),Z2146,Z2146⟩,⟨Z3018,(R Z6872 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z353,(R (R Z4476 u36 36) u100 100),Z353,Z353⟩,⟨Z1370,(R Z5457 u106 106),Z1370,Z1370⟩,⟨(R u46 Z2349 46),Z6254,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R Z3199 u30 30),Z7063,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z565,(R (R Z4780 u84 84) u112 112),Z565,Z565⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5698 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6492,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3412,Z7359,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5020 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1906,Z5823,Z1906,Z1906⟩,⟨(R u127 Z2837 127),Z6708,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3647,Z7673,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4012 u36 36) u100 100),Z141,Z141⟩,⟨Z1141,(R Z5236 u84 84),Z1141,Z1141⟩,⟨Z2214,(R Z6072 u70 70),Z2214,Z2214⟩,⟨Z3085,(R Z6900 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4564 u36 36) u100 100) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1397,(R (R Z5535 u90 90) u106 106),Z1397,Z1397⟩,⟨(R u46 Z2365 46),(R Z6298 u85 85),(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u127 Z3253 127),Z7106,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z593,(R Z4872 u112 112),Z593,Z593⟩,⟨Z1659,(R Z5743 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2632 113),(R Z6564 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3489,(R Z7431 u85 85),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z751 79),(R Z5052 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u46 Z1942 46),Z5855,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6735,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3706,Z7756,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,Z7836,(R u65 Z23 65)⟩,⟨(R u79 Z790 79),(R Z5131 u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z5966,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u113 Z2947 113),(R (R Z6791 u85 85) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4200 u84 84) u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1239,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1239,Z1239⟩,⟨Z2254,Z6122,Z2254,Z2254⟩,⟨Z3113,(R Z6993 u70 70),Z3113,Z3113⟩⟩,⟨⟨Z478,(R (R Z4660 u106 106) u112 112),Z478,Z478⟩,⟨Z1427,(R (R (R Z5568 u90 90) u106 106) u112 112),Z1427,Z1427⟩,⟨(R u49 Z2515 49),Z6414,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),Z7160,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z616,(R Z4931 u84 84),Z616,Z616⟩,⟨(R Z1763 u106 106),(R (R Z5774 u36 36) u100 100),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2695 u84 84),Z6612,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3572,Z7577,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z939 u17 17),Z5160,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R Z2133 u106 106),Z6012,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2988,Z6843,Z2988,Z2988⟩⟩,⟨⟨(R u15 Z318 15),(R Z4390 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u18 Z1302 18),(R (R Z5299 u84 84) u112 112),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u46 Z2300 46),Z6159,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u63 Z3140 63),(R Z7026 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4740,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1499 u85 85),(R (R Z5616 u36 36) u100 100),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u113 Z2538 113),Z6460,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,Z7327,Z3357,Z3357⟩⟩,⟨⟨Z671,(R (R Z5002 u36 36) u100 100),Z671,Z671⟩,⟨Z1885,(R (R Z5798 u106 106) u112 112),Z1885,Z1885⟩,⟨Z2756,Z6680,Z2756,Z2756⟩,⟨Z3618,Z7646,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z984 18),(R (R (R Z5212 u36 36) u84 84) u100 100),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2150,(R Z6051 u70 70),Z2150,Z2150⟩,⟨(R u127 Z3045 127),Z6877,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4518,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1381,(R (R Z5472 u36 36) u100 100),Z1381,Z1381⟩,⟨(R u46 Z2353 46),Z6263,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u63 Z3232 63),(R Z7069 u85 85),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z576,(R (R Z4822 u90 90) u112 112),Z576,Z576⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5712 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),Z6539,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,Z7389,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z737 15),Z5027,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1919,(R Z5838 u106 106),Z1919,Z1919⟩,⟨(R u127 Z2847 127),(R Z6713 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3663,Z7679,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4042,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 Z1161 88),(R Z5247 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2223,(R Z6082 u70 70),Z2223,Z2223⟩,⟨Z3093,(R Z6927 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4574 u36 36) u100 100) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1401,(R (R (R Z5542 u36 36) u90 90) u100 100),Z1401,Z1401⟩,⟨(R u46 Z2369 46),(R Z6311 u85 85),(R u46 Z2369 46),(R u46 Z2369 46)⟩,⟨(R u127 Z3257 127),Z7112,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z600,(R Z4886 u106 106),Z600,Z600⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5751,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6571,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3496,(R Z7453 u85 85),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),(R Z5864 u112 112),(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨(R u104 Z2902 104),Z6743,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3725,Z7762,Z3725,Z3725⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3745,Z7795,(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R (R Z5069 u84 84) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2006 104),Z5906,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2920 49),Z6766,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4134 u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5260 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2237,(R Z6092 u70 70),Z2237,Z2237⟩,⟨Z3099,(R (R Z6938 u70 70) u85 85),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4588 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,(R (R (R Z5548 u36 36) u90 90) u100 100),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6328 u85 85),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),Z7131,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z605,(R Z4904 u84 84),Z605,Z605⟩,⟨Z1712,(R (R Z5759 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2656,Z6592,Z2656,Z2656⟩,⟨Z3517,(R Z7467 u85 85),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,Z7847,(R u65 Z28 65)⟩,⟨(R u18 Z879 18),(R (R Z5149 u36 36) u100 100),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z2084,Z5980,Z2084,Z2084⟩,⟨(R u113 Z2958 113),Z6817,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z262,(R Z4244 u84 84),Z262,Z262⟩,⟨Z1274,(R Z5280 u84 84),Z1274,Z1274⟩,⟨(R Z2264 u36 36),Z6135,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3118,(R Z7004 u70 70),Z3118,Z3118⟩⟩,⟨⟨Z485,Z4690,Z485,Z485⟩,⟨(R Z1443 u90 90),(R (R Z5583 u90 90) u112 112),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2526 113),Z6432,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R Z7170 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z632 15),(R Z4968 u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1788 u36 36),(R (R Z5780 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,(R Z6624 u118 118),Z2700,Z2700⟩,⟨Z3579,Z7604,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3842,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z964 u84 84),Z5166,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2139,(R Z6024 u118 118),Z2139,Z2139⟩,⟨Z3002,Z6853,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4430 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1341,(R (R Z5309 u84 84) u112 112),Z1341,Z1341⟩,⟨Z2340,Z6168,Z2340,Z2340⟩,⟨(R u127 Z3162 127),(R Z7035 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4761 u106 106),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5643 u112 112),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2543 49),Z6482,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3376,Z7338,Z3376,Z3376⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z5012 u36 36) u100 100),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1894,(R Z5807 u112 112),Z1894,Z1894⟩,⟨(R Z2778 u22 22),Z6687,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3635,Z7655,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1037,(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),Z1037,Z1037⟩,⟨(R u46 Z2155 46),(R Z6063 u70 70),(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u127 Z3057 127),(R Z6888 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4539 u112 112),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1389,(R Z5509 u90 90),Z1389,Z1389⟩,⟨(R u46 Z2358 46),Z6282,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u63 Z3241 63),Z7095,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z585,(R Z4855 u112 112),Z585,Z585⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5718 u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2597 49),Z6551,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3437,(R Z7411 u85 85),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z744 79),(R Z5040 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u46 Z1929 46),(R Z5845 u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2859,(R Z6723 u70 70),Z2859,Z2859⟩,⟨Z3680,(R Z7687 u118 118),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,Z7807,(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2013 104),Z5942,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2929 49),Z6776,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4162 u106 106),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5267 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2242,(R Z6098 u70 70),Z2242,Z2242⟩,⟨Z3106,(R Z6972 u70 70),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z450 65),(R Z4624 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1410,(R Z5554 u90 90),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6340 u85 85),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),Z7136,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z609,(R Z4917 u112 112),Z609,Z609⟩,⟨(R Z1736 u36 36),(R (R Z5767 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2670 u36 36),Z6598,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3538,(R Z7487 u85 85),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R (R (R Z5153 u36 36) u100 100) u112 112),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z2107,Z5991,Z2107,Z2107⟩,⟨Z2972,Z6823,Z2972,Z2972⟩⟩,⟨⟨(R Z271 u22 22),(R Z4370 u90 90),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1286 u90 90),(R (R Z5288 u84 84) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6140,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3122,(R Z7010 u70 70),Z3122,Z3122⟩⟩,⟨⟨(R Z507 u106 106),(R Z4710 u112 112),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1447,(R Z5601 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R Z6444 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R Z7295 u85 85),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4975 u90 90) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1809,(R (R (R Z5784 u36 36) u100 100) u112 112),Z1809,Z1809⟩,⟨(R u49 Z2712 49),Z6656,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3593,(R Z7625 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3854,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z969,(R Z5176 u106 106),Z969,Z969⟩,⟨(R u46 Z2143 46),(R Z6031 u70 70),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6860,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z344 79),Z4458,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,(R (R Z5424 u90 90) u106 106),Z1364,Z1364⟩,⟨(R Z2344 u110 110),Z6244,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3175,Z7056,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),(R Z4773 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R Z5671 u36 36) u100 100),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2547 49),Z6489,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3394,Z7354,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5017 u36 36) u100 100) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1900,(R Z5813 u112 112),Z1900,Z1900⟩,⟨(R u63 Z2815 63),(R Z6704 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3642,Z7662,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3994 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5230 u84 84) u90 90),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2210,(R Z6068 u70 70),Z2210,Z2210⟩,⟨Z3071,(R Z6896 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4554 u36 36) u100 100),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1394,(R (R Z5525 u90 90) u106 106),Z1394,Z1394⟩,⟨(R u46 Z2362 46),Z6290,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u127 Z3250 127),Z7102,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z589,(R (R Z4866 u36 36) u100 100),Z589,Z589⟩,⟨(R u94 Z1645 94),(R Z5725 u106 106),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2622 113),Z6560,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3465,(R Z7424 u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),Z5045,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u46 Z1933 46),(R Z5852 u106 106),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6730 u70 70),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3701,(R Z7746 u118 118),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R Z7815 u118 118),(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R Z5110 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2066 104),Z5958,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2940 113),(R Z6785 u85 85),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4175 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2248,Z6108,Z2248,Z2248⟩,⟨Z3110,(R Z6979 u70 70),Z3110,Z3110⟩⟩,⟨⟨Z471,(R Z4654 u106 106),Z471,Z471⟩,⟨Z1414,(R (R Z5562 u90 90) u112 112),Z1414,Z1414⟩,⟨(R u49 Z2510 49),Z6402,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),Z7149,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z613,(R (R (R Z4927 u36 36) u84 84) u100 100),Z613,Z613⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R (R Z5771 u36 36) u100 100) u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2678,Z6607,Z2678,Z2678⟩,⟨Z3560,Z7573,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z923,Z5157,Z923,Z923⟩,⟨Z2128,Z5998,Z2128,Z2128⟩,⟨Z2984,Z6828,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z308 15),(R Z4378 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1296 18),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R Z2293 u100 100) u112 112),Z6151,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R u63 Z3127 63),(R Z7015 u70 70),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4718 u112 112),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u94 Z1480 94),(R (R Z5611 u36 36) u100 100),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2534 113),Z6454,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3345,Z7320,Z3345,Z3345⟩⟩,⟨⟨(R u79 Z659 79),(R Z4984 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1815 u100 100),(R (R Z5788 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2743 113),(R Z6668 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3615,(R Z7632 u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z978,(R Z5183 u112 112),Z978,Z978⟩,⟨(R u46 Z2147 46),(R Z6040 u70 70),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u63 Z3024 63),Z6873,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z354,(R Z4486 u106 106),Z354,Z354⟩,⟨Z1371,(R (R Z5464 u36 36) u100 100),Z1371,Z1371⟩,⟨(R u46 Z2350 46),Z6255,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u94 Z3210 94),Z7065,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z567,(R Z4782 u84 84),Z567,Z567⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5708 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6534,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3413,Z7361,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z732 15),(R Z5022 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1911,(R Z5824 u112 112),Z1911,Z1911⟩,⟨(R u127 Z2840 127),(R Z6710 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3649,Z7675,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z158,Z4026,Z158,Z158⟩,⟨Z1142,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1142,Z1142⟩,⟨Z2217,(R Z6078 u70 70),Z2217,Z2217⟩,⟨Z3086,(R Z6919 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4566 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1398,(R (R Z5538 u90 90) u112 112),Z1398,Z1398⟩,⟨(R u46 Z2366 46),(R Z6302 u85 85),(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨(R u127 Z3254 127),Z7108,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z594,(R Z4876 u106 106),Z594,Z594⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5746,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),Z6566,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3491,(R Z7433 u85 85),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z752 79),(R Z5053 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1943,Z5856,Z1943,Z1943⟩,⟨(R u104 Z2891 104),Z6736,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3719,Z7758,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3771,(R Z7840 u118 118),(R u65 Z24 65)⟩,⟨(R Z810 u112 112),(R (R Z5138 u36 36) u100 100),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R (R u104 Z2080 104) u112 112),Z5968,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,⟨(R u113 Z2952 113),(R Z6792 u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4204 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1242,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1242,Z1242⟩,⟨Z2255,Z6124,Z2255,Z2255⟩,⟨Z3114,(R Z6996 u70 70),Z3114,Z3114⟩⟩,⟨⟨Z479,(R Z4664 u106 106),Z479,Z479⟩,⟨Z1430,(R (R Z5569 u90 90) u106 106),Z1430,Z1430⟩,⟨(R u49 Z2516 49),Z6416,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3292 127),(R Z7161 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z617,(R (R Z4933 u84 84) u112 112),Z617,Z617⟩,⟨Z1765,(R (R (R Z5775 u36 36) u100 100) u112 112),Z1765,Z1765⟩,⟨(R (R Z2696 u84 84) u100 100),Z6618,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3574,Z7592,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3830,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z940 u17 17),(R Z5161 u112 112),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R Z2134 u106 106),Z6018,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2989,Z6845,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4394 u90 90) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u18 Z1303 18),(R Z5301 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u46 Z2302 46),Z6160,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u127 Z3151 127),(R Z7028 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4744 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5618 u106 106),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2539 113),Z6464,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3359,Z7329,Z3359,Z3359⟩⟩,⟨⟨Z676,Z5003,Z676,Z676⟩,⟨Z1886,(R Z5801 u106 106),Z1886,Z1886⟩,⟨Z2767,(R Z6682 u118 118),Z2767,Z2767⟩,⟨Z3619,Z7647,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z113,Z3873,Z113,Z113⟩,⟨(R u18 Z985 18),(R (R Z5215 u84 84) u106 106),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2151,(R Z6052 u70 70),Z2151,Z2151⟩,⟨(R u127 Z3049 127),(R Z6881 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4522,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1382,(R Z5477 u112 112),Z1382,Z1382⟩,⟨(R u46 Z2354 46),Z6270,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u63 Z3233 63),(R Z7070 u85 85),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z579,(R (R Z4828 u36 36) u100 100),Z579,Z579⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5713 u36 36) u100 100) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6540,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3420,Z7391,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z739 15),(R Z5036 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1920,(R (R Z5839 u106 106) u112 112),Z1920,Z1920⟩,⟨(R u127 Z2849 127),(R Z6715 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3665,(R Z7680 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4078,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u88 Z1162 88),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2224,(R Z6083 u70 70),Z2224,Z2224⟩,⟨Z3094,(R Z6929 u70 70),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1402,(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),Z1402,Z1402⟩,⟨(R u46 Z2370 46),(R Z6312 u85 85),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨(R u127 Z3258 127),Z7113,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z601,(R Z4887 u106 106),Z601,Z601⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5754 u36 36) u100 100) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,Z6572,Z2645,Z2645⟩,⟨Z3498,(R Z7462 u85 85),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z757 79),(R Z5064 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1977,(R Z5865 u112 112),Z1977,Z1977⟩,⟨(R u88 Z2903 88),Z6745,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3726,(R Z7766 u118 118),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3746,(R Z7796 u118 118),(R u1 Z7 1)⟩,⟨(R u15 Z763 15),(R (R Z5092 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2007 104),Z5915,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2921 49),Z6767,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z189 u100 100),Z4138,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5261 u84 84) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2238,(R (R Z6094 u70 70) u118 118),Z2238,Z2238⟩,⟨Z3100,(R Z6959 u70 70),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z446 65),(R Z4596 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,(R (R (R Z5549 u36 36) u90 90) u100 100),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6330 u85 85),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3265 63),Z7132,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z606,Z4910,Z606,Z606⟩,⟨(R Z1733 u36 36),(R (R Z5760 u36 36) u100 100),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2665,(R Z6594 u118 118),Z2665,Z2665⟩,⟨Z3524,(R Z7480 u85 85),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3797,(R Z7848 u118 118),(R u65 Z29 65)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R (R Z5150 u36 36) u100 100) u106 106),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z2096,Z5982,Z2096,Z2096⟩,⟨Z2961,Z6819,Z2961,Z2961⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4330 u36 36) u100 100),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1282 u90 90),(R (R Z5281 u84 84) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2266 u36 36),Z6136,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3119,(R Z7006 u70 70),Z3119,Z3119⟩⟩,⟨⟨Z486,(R Z4694 u112 112),Z486,Z486⟩,⟨(R (R Z1444 u84 84) u90 90),Z5589,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2527 113),Z6438,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,Z7171,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4969 u36 36) u90 90) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1789 u36 36),(R (R Z5781 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2705 49),Z6626,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3585,Z7611,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3847,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z965 u84 84),(R Z5172 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2140,Z6026,Z2140,Z2140⟩,⟨(R Z3012 u106 106),(R Z6854 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4432 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1343,(R Z5418 u90 90),Z1343,Z1343⟩,⟨Z2341,(R Z6234 u85 85),Z2341,Z2341⟩,⟨(R u127 Z3163 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4764 u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R Z5653 u36 36) u100 100),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2544 49),Z6484,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,Z7340,Z3378,Z3378⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z5013 u36 36) u100 100),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1896,Z5810,Z1896,Z1896⟩,⟨(R Z2779 u22 22),Z6688,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3637,Z7657,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1038,(R (R Z5226 u84 84) u90 90),Z1038,Z1038⟩,⟨Z2156,(R Z6064 u70 70),Z2156,Z2156⟩,⟨(R u127 Z3061 127),(R Z6889 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4542,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1390,(R Z5510 u90 90),Z1390,Z1390⟩,⟨(R u46 Z2359 46),Z6284,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u63 Z3247 63),Z7097,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z586,(R (R Z4859 u36 36) u100 100),Z586,Z586⟩,⟨(R Z1629 u30 30),(R Z5721 u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2598 49),Z6552,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3456,(R Z7415 u85 85),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z745 79),(R Z5041 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1930,(R Z5846 u106 106),Z1930,Z1930⟩,⟨Z2860,(R Z6726 u70 70),Z2860,Z2860⟩,⟨Z3686,Z7736,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3761,Z7809,(R u1 Z16 1)⟩,⟨(R u15 Z767 15),(R Z5106 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2029,(R Z5954 u70 70),Z2029,Z2029⟩,⟨(R u49 Z2930 49),(R Z6777 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z4164 u106 106),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5268 u36 36) u84 84) u100 100),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2243,(R Z6099 u70 70),Z2243,Z2243⟩,⟨Z3107,(R Z6974 u70 70),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z452 65),Z4646,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1411,(R (R Z5555 u90 90) u112 112),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6344 u85 85) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),Z7144,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z610,(R (R Z4923 u84 84) u90 90),Z610,Z610⟩,⟨Z1737,(R (R (R Z5768 u36 36) u100 100) u106 106),Z1737,Z1737⟩,⟨(R Z2671 u36 36),Z6599,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3542,Z7568,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3813,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R Z5154 u36 36) u100 100),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z2108,Z5992,Z2108,Z2108⟩,⟨Z2977,Z6824,Z2977,Z2977⟩⟩,⟨⟨(R Z272 u22 22),(R Z4371 u90 90),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1287,(R Z5291 u84 84),Z1287,Z1287⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),Z6147,(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨Z3123,(R Z7011 u70 70),Z3123,Z3123⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4712 u112 112),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1469 u30 30),Z5606,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2531 113),Z6445,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R Z7299 u85 85),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z648 79),(R Z4977 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1812 u100 100),(R (R (R Z5785 u36 36) u100 100) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2713 49),Z6662,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3596,Z7626,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3858,Z88,Z88⟩,⟨(R u18 Z972 18),(R Z5177 u106 106),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2144,(R Z6032 u70 70),Z2144,Z2144⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6861 u118 118),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z346 79),Z4466,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1366,(R (R Z5427 u90 90) u112 112),Z1366,Z1366⟩,⟨(R Z2345 u110 110),Z6246,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3177,Z7058,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4774 u36 36) u84 84) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1553,(R Z5673 u106 106),Z1553,Z1553⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6490,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3395,Z7356,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5018 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1901,(R Z5818 u106 106),Z1901,Z1901⟩,⟨(R u63 Z2826 63),Z6706,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3644,(R Z7665 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1049 u17 17),(R (R (R Z5231 u84 84) u90 90) u112 112),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2211,(R Z6070 u70 70),Z2211,Z2211⟩,⟨Z3073,(R Z6898 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4560 u36 36) u100 100),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1395,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1395,Z1395⟩,⟨(R u46 Z2363 46),Z6291,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R u127 Z3251 127),Z7104,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z590,(R (R Z4867 u36 36) u100 100),Z590,Z590⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5734 u106 106) u112 112),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2623 113),(R Z6562 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3467,(R Z7426 u85 85),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z749 79),(R Z5047 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1934,(R Z5853 u112 112),Z1934,Z1934⟩,⟨(R (R Z2883 u24 24) u40 40),Z6732,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3703,Z7747,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,Z7816,(R u65 Z21 65)⟩,⟨(R u79 Z787 79),(R (R Z5111 u90 90) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),Z5959,(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨(R u113 Z2943 113),(R Z6788 u85 85),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4176 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1235,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1235,Z1235⟩,⟨Z2249,(R Z6112 u85 85),Z2249,Z2249⟩,⟨Z3111,(R (R Z6980 u70 70) u118 118),Z3111,Z3111⟩⟩,⟨⟨Z472,(R Z4656 u106 106),Z472,Z472⟩,⟨Z1418,(R (R Z5566 u90 90) u106 106),Z1418,Z1418⟩,⟨(R u49 Z2511 49),Z6410,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),Z7151,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z614,(R Z4928 u84 84),Z614,Z614⟩,⟨(R Z1761 u100 100),(R (R (R Z5772 u36 36) u100 100) u106 106),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2684,Z6608,Z2684,Z2684⟩,⟨Z3563,Z7575,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3826,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z924,(R Z5158 u106 106),Z924,Z924⟩,⟨(R Z2130 u106 106),Z5999,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2986,Z6840,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4382 u36 36) u90 90) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u18 Z1297 18),(R (R Z5295 u84 84) u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),Z6152,(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨(R u63 Z3128 63),(R Z7024 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,Z4724,Z512,Z512⟩,⟨(R u94 Z1483 94),(R (R (R Z5613 u36 36) u100 100) u112 112),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2536 113),Z6455,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,Z7322,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z660 79),Z4989,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1817,(R Z5796 u106 106),Z1817,Z1817⟩,⟨(R (R Z2750 u85 85) u118 118),Z6672,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3616,Z7643,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,Z5186,Z979,Z979⟩,⟨(R u46 Z2148 46),(R (R Z6042 u70 70) u85 85),(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u63 Z3025 63),Z6875,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z364,(R Z4498 u112 112),Z364,Z364⟩,⟨Z1375,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1375,Z1375⟩,⟨(R u46 Z2351 46),Z6256,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u94 Z3216 94),(R Z7066 u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z569,(R Z4783 u84 84),Z569,Z569⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),Z6535,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3415,Z7372,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z734 15),Z5023,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1912,Z5827,Z1912,Z1912⟩,⟨(R u127 Z2841 127),(R Z6711 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3651,(R Z7676 u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z162,Z4032,Z162,Z162⟩,⟨(R Z1153 u24 24),(R (R Z5240 u84 84) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2218,(R Z6079 u70 70),Z2218,Z2218⟩,⟨Z3087,(R Z6920 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4568 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1399,(R Z5539 u90 90),Z1399,Z1399⟩,⟨(R u46 Z2367 46),(R Z6304 u85 85),(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u127 Z3255 127),Z7109,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z595,(R Z4883 u106 106),Z595,Z595⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5747 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),Z6567,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3493,(R Z7445 u85 85),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5059 u84 84) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u46 Z1944 46),(R Z5857 u112 112),(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u88 Z2892 88),Z6738,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3722,Z7760,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,Z7841,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5141 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5970 u85 85),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u113 Z2953 113),Z6806,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1247,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1247,Z1247⟩,⟨Z2258,Z6130,Z2258,Z2258⟩,⟨Z3115,(R Z6998 u70 70),Z3115,Z3115⟩⟩,⟨⟨Z481,(R Z4666 u106 106),Z481,Z481⟩,⟨Z1439,(R (R Z5571 u90 90) u106 106),Z1439,Z1439⟩,⟨(R u49 Z2518 49),Z6418,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),Z7162,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4935 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1783,(R (R Z5777 u36 36) u100 100),Z1783,Z1783⟩,⟨(R (R Z2697 u84 84) u100 100),Z6619,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3575,(R Z7595 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3831,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u17 17),Z5163,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2135,Z6020,Z2135,Z2135⟩,⟨Z2990,(R Z6846 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z328 79),(R Z4398 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1304,(R (R Z5303 u84 84) u112 112),Z1304,Z1304⟩,⟨(R u46 Z2303 46),(R Z6162 u118 118),(R u46 Z2303 46),(R u46 Z2303 46)⟩,⟨(R u127 Z3152 127),(R (R Z7029 u70 70) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4747 u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5621 u112 112),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2540 113),Z6472,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3372,(R Z7330 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u46 Z678 46),(R Z5005 u106 106),(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1887,Z5802,Z1887,Z1887⟩,⟨Z2774,(R Z6683 u118 118),Z2774,Z2774⟩,⟨Z3620,Z7649,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u18 Z986 18),(R (R Z5218 u84 84) u112 112),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2152,(R Z6054 u70 70),Z2152,Z2152⟩,⟨(R u127 Z3050 127),Z6882,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4526 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1383,(R Z5484 u112 112),Z1383,Z1383⟩,⟨(R u46 Z2355 46),Z6272,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R u63 Z3234 63),(R Z7074 u85 85),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z580,(R (R Z4849 u36 36) u100 100),Z580,Z580⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5714 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2594,Z6546,Z2594,Z2594⟩,⟨Z3432,(R Z7395 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z741 15),(R Z5037 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1922,(R Z5840 u106 106),Z1922,Z1922⟩,⟨(R u127 Z2850 127),(R Z6718 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3666,Z7681,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4082 u36 36) u100 100),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u88 Z1165 88),(R (R Z5254 u84 84) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2229,(R Z6084 u70 70),Z2229,Z2229⟩,⟨Z3095,(R (R Z6930 u70 70) u118 118),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4580 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1403,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1403,Z1403⟩,⟨(R u46 Z2372 46),(R Z6314 u85 85),(R u46 Z2372 46),(R u46 Z2372 46)⟩,⟨(R u127 Z3259 127),Z7115,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z602,(R Z4890 u112 112),Z602,Z602⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5755 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,Z6580,Z2647,Z2647⟩,⟨Z3500,(R Z7463 u85 85),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z759 15),(R Z5065 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2001 u40 40),(R Z5871 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6746 u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3729,Z7767,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,Z7805,(R u1 Z8 1)⟩,⟨(R u15 Z764 15),(R Z5098 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2009 104),Z5918,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2926 49),Z6769,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4142,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1216 88),(R (R Z5264 u84 84) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2240,(R (R Z6095 u70 70) u118 118),Z2240,Z2240⟩,⟨Z3101,(R Z6968 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z447 65),Z4604,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1408,(R (R (R Z5550 u36 36) u90 90) u100 100),Z1408,Z1408⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6332 u85 85),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3266 63),Z7134,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z607,(R (R Z4911 u36 36) u100 100),Z607,Z607⟩,⟨(R Z1734 u36 36),(R (R (R Z5761 u36 36) u100 100) u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2668 u36 36),(R Z6595 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3525,(R (R Z7481 u85 85) u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R Z7852 u118 118),(R u65 Z30 65)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R Z5151 u36 36) u100 100),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z2104,Z5984,Z2104,Z2104⟩,⟨Z2965,Z6820,Z2965,Z2965⟩⟩,⟨⟨Z269,(R (R Z4332 u36 36) u100 100),Z269,Z269⟩,⟨(R Z1283 u90 90),(R Z5283 u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2268 u36 36),Z6138,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3120,(R (R Z7007 u70 70) u118 118),Z3120,Z3120⟩⟩,⟨⟨Z496,(R Z4696 u112 112),Z496,Z496⟩,⟨(R Z1445 u84 84),(R (R Z5598 u36 36) u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2528 113),Z6440,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R Z7172 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4972 u90 90) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1791,(R (R Z5782 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u49 Z2706 49),Z6627,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,Z7618,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R Z5173 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u46 Z2141 46),Z6027,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R Z3013 u90 90),Z6857,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4442 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1362,(R Z5420 u90 90),Z1362,Z1362⟩,⟨(R Z2342 u110 110),(R Z6236 u85 85),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3164 127),(R Z7053 u85 85),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4765,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1542 94),(R (R (R Z5665 u36 36) u100 100) u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6486 u118 118),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3380,(R Z7341 u118 118),Z3380,Z3380⟩⟩,⟨⟨(R u94 Z709 94),(R (R (R Z5014 u36 36) u100 100) u106 106),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1897,(R Z5811 u112 112),Z1897,Z1897⟩,⟨Z2806,(R Z6702 u118 118),Z2806,Z2806⟩,⟨Z3639,(R Z7658 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R (R Z5228 u84 84) u90 90) u106 106),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2189,(R Z6066 u70 70),Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R Z6891 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4546,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1392,(R (R Z5514 u90 90) u106 106),Z1392,Z1392⟩,⟨(R u46 Z2360 46),(R Z6286 u118 118),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u127 Z3248 127),Z7098,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z587,(R (R (R Z4861 u36 36) u100 100) u106 106),Z587,Z587⟩,⟨(R (R Z1630 u24 24) u30 30),Z5722,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2610 49),Z6558,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,(R Z7420 u85 85),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z746 79),Z5042,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1931,(R (R Z5848 u106 106) u112 112),Z1931,Z1931⟩,⟨Z2870,(R Z6728 u70 70),Z2870,Z2870⟩,⟨Z3688,Z7740,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3762,(R Z7810 u118 118),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z768 15),(R (R Z5108 u90 90) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2059 104),(R Z5955 u70 70),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u49 Z2932 49),Z6778,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z194,Z4170,Z194,Z194⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2245,(R Z6100 u70 70),Z2245,Z2245⟩,⟨Z3108,(R Z6976 u70 70),Z3108,Z3108⟩⟩,⟨⟨Z455,(R Z4650 u106 106),Z455,Z455⟩,⟨Z1412,(R Z5558 u90 90),Z1412,Z1412⟩,⟨(R Z2479 u40 40),(R Z6346 u85 85),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3270 63),Z7146,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z611,(R Z4924 u84 84),Z611,Z611⟩,⟨Z1757,(R (R (R Z5769 u36 36) u100 100) u106 106),Z1757,Z1757⟩,⟨(R Z2672 u36 36),Z6600,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3553,Z7569,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,Z3816,Z35,Z35⟩,⟨Z917,(R (R Z5155 u36 36) u100 100),Z917,Z917⟩,⟨Z2109,Z5994,Z2109,Z2109⟩,⟨Z2978,Z6826,Z2978,Z2978⟩⟩,⟨⟨(R Z273 u22 22),(R Z4372 u90 90),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u18 Z1290 18),(R (R Z5292 u84 84) u106 106),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6148,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3124,(R Z7013 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4714 u112 112),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1470 u30 30),(R (R Z5608 u36 36) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2532 113),Z6447,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,(R Z7304 u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z656 79),Z4980,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1813 u100 100),(R (R Z5786 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2719 49),Z6664,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,(R Z7630 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z973 18),Z5178,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2145,(R Z6038 u70 70),Z2145,Z2145⟩,⟨(R (R Z3017 u90 90) u106 106),Z6869,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z349,Z4470,Z349,Z349⟩,⟨Z1369,(R (R Z5454 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2347,Z6248,Z2347,Z2347⟩,⟨(R u46 Z3194 46),Z7062,(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4777 u84 84) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5692 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2549 49),Z6491,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,Z7357,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5019 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1905,(R (R Z5819 u106 106) u112 112),Z1905,Z1905⟩,⟨(R u127 Z2834 127),Z6707,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3645,Z7666,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z139,Z4006,Z139,Z139⟩,⟨Z1129,(R (R Z5234 u84 84) u90 90),Z1129,Z1129⟩,⟨Z2212,(R Z6071 u70 70),Z2212,Z2212⟩,⟨Z3082,(R (R Z6899 u70 70) u118 118),Z3082,Z3082⟩⟩,⟨⟨Z406,(R (R (R Z4562 u36 36) u100 100) u106 106),Z406,Z406⟩,⟨Z1396,(R Z5533 u90 90),Z1396,Z1396⟩,⟨(R u46 Z2364 46),Z6292,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u127 Z3252 127),(R Z7105 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z591,Z4870,Z591,Z591⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5737 u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2624 113),(R Z6563 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3488,(R Z7429 u85 85),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z750 79),Z5050,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u46 Z1941 46),Z5854,(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6733 u85 85),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3704,Z7754,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R Z7817 u118 118),(R u65 Z22 65)⟩,⟨(R u79 Z789 79),(R Z5120 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),Z5960,(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨(R u113 Z2946 113),(R Z6790 u85 85),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4199 u84 84) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1236,(R (R (R (R Z5273 u36 36) u84 84) u100 100) u112 112),Z1236,Z1236⟩,⟨Z2252,Z6120,Z2252,Z2252⟩,⟨Z3112,(R Z6981 u70 70),Z3112,Z3112⟩⟩,⟨⟨Z475,(R (R Z4658 u106 106) u112 112),Z475,Z475⟩,⟨Z1426,(R (R Z5567 u90 90) u106 106),Z1426,Z1426⟩,⟨(R u49 Z2514 49),Z6412,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),Z7158,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z615,(R (R Z4930 u84 84) u106 106),Z615,Z615⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5773 u36 36) u100 100) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2694 u100 100),Z6611,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3566,(R Z7576 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,Z5159,Z934,Z934⟩,⟨(R Z2131 u106 106),Z6008,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2987,Z6842,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z315 15),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1298,(R (R Z5297 u84 84) u106 106),Z1298,Z1298⟩,⟨Z2295,Z6158,Z2295,Z2295⟩,⟨(R u63 Z3137 63),(R (R Z7025 u70 70) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4733,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1492,(R (R Z5615 u36 36) u100 100),Z1492,Z1492⟩,⟨(R u113 Z2537 113),Z6456,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,Z7326,Z3352,Z3352⟩⟩,⟨⟨Z669,(R Z4995 u106 106),Z669,Z669⟩,⟨Z1871,(R Z5797 u106 106),Z1871,Z1871⟩,⟨Z2755,Z6678,Z2755,Z2755⟩,⟨Z3617,Z7644,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z980,(R Z5189 u112 112),Z980,Z980⟩,⟨(R u46 Z2149 46),(R Z6050 u70 70),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u63 Z3037 63),(R Z6876 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4516 u36 36) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1376,(R (R (R Z5469 u36 36) u100 100) u112 112),Z1376,Z1376⟩,⟨(R u46 Z2352 46),Z6260,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R (R Z3224 u110 110) u118 118),Z7067,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z574,(R (R Z4819 u90 90) u106 106),Z574,Z574⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5711 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2570 113),Z6536,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3417,Z7387,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z735 15),(R Z5025 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1918,(R Z5828 u112 112),Z1918,Z1918⟩,⟨(R u127 Z2846 127),(R Z6712 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3661,Z7677,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4034 u112 112),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1154 u24 24),(R (R Z5243 u84 84) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2219,(R Z6080 u70 70),Z2219,Z2219⟩,⟨Z3091,(R Z6922 u70 70),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4572 u36 36) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1400,(R Z5540 u90 90),Z1400,Z1400⟩,⟨(R u46 Z2368 46),(R Z6310 u85 85),(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u127 Z3256 127),Z7110,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z599,(R (R Z4885 u106 106) u112 112),Z599,Z599⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5749 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6568,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3495,(R (R Z7451 u85 85) u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z754 79),(R Z5062 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z1951 104),(R Z5859 u112 112),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6742,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3724,(R Z7761 u118 118),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3774,(R Z7842 u118 118),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5144 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u112 112),(R Z5972 u85 85),(R (R u104 (R Z2082 u100 100) 104) u112 112),(R (R u104 (R Z2082 u100 100) 104) u112 112)⟩,⟨(R u113 Z2955 113),Z6813,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1254,(R (R Z5278 u84 84) u106 106),Z1254,Z1254⟩,⟨Z2261,Z6131,Z2261,Z2261⟩,⟨Z3116,(R (R Z6999 u70 70) u118 118),Z3116,Z3116⟩⟩,⟨⟨Z483,(R Z4678 u112 112),Z483,Z483⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5577 u90 90) u112 112),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6428,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3297 127),(R Z7165 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4956 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1786 u36 36),(R (R Z5778 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6620,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3577,Z7596,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3832,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z960,Z5164,Z960,Z960⟩,⟨(R u46 Z2137 46),(R Z6022 u118 118),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨Z2991,Z6847,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z331 79),(R Z4418 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u18 Z1308 18),(R (R Z5307 u84 84) u112 112),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2338,(R Z6163 u118 118),Z2338,Z2338⟩,⟨(R u127 Z3153 127),(R Z7030 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4751 u84 84),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z5634 u106 106) u112 112),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2541,Z6474,Z2541,Z2541⟩,⟨Z3373,Z7331,Z3373,Z3373⟩⟩,⟨⟨Z682,(R Z5008 u112 112),Z682,Z682⟩,⟨Z1892,(R Z5803 u112 112),Z1892,Z1892⟩,⟨(R Z2776 u22 22),(R Z6684 u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3632,(R Z7650 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,(R (R Z5222 u84 84) u90 90),Z990,Z990⟩,⟨(R u46 Z2153 46),(R Z6056 u70 70),(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R u127 Z3051 127),(R Z6883 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4530,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1387,(R (R Z5490 u106 106) u112 112),Z1387,Z1387⟩,⟨(R u46 Z2356 46),Z6274,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u63 Z3235 63),(R Z7079 u85 85),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z581,Z4850,Z581,Z581⟩,⟨Z1606,(R (R Z5715 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2595 49),Z6547,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3434,Z7396,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5038 u106 106) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,(R Z5842 u106 106),Z1923,Z1923⟩,⟨(R u127 Z2852 127),(R Z6719 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3668,(R Z7685 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4084 u36 36) u100 100),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1181 u85 85),(R (R (R Z5258 u36 36) u84 84) u100 100),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2230,(R Z6090 u70 70),Z2230,Z2230⟩,⟨Z3096,(R Z6931 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4582 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1404,Z1404⟩,⟨Z2401,(R Z6316 u85 85),Z2401,Z2401⟩,⟨(R u127 Z3260 127),(R Z7116 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z603,Z4892,Z603,Z603⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5757 u36 36) u100 100) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2652,Z6584,Z2652,Z2652⟩,⟨Z3512,(R Z7465 u85 85),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5066 u84 84) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2002 u40 40),Z5882,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6747,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3730,(R Z7768 u118 118),Z3730,Z3730⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30934 ok30934)
