import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s25075 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109964249595944) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 8855301945472603127860) (lf 57727112241161) (lf 57727112241161)) (node (lf 1089990970954113218) (lf 972892981051457618) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896681) (lf 7748515317645549535288) (lf 16577896681) (lf 16577896681))) (node (node (lf 5033271307) (lf 1080981571400237142) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407757334) (lf 9298086860234290741312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855771) (lf 891787500258377736) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105567) (lf 120959433146436) (lf 2105567) (lf 2105567))) (node (node (lf 10182981059645083369476) (lf 7600869292068403839004) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 581699) (lf 105014500835340) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 884748) (lf 7315726437) (lf 7315726437)) (lf 3326247)) (node (node (lf 51129237020685) (lf 1080966172666970152) (lf 51129237020685) (lf 51129237020685)) (node (lf 1044953874296258696) (lf 118760074313770) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175194347) (lf 1044926379994873894) (lf 16175194347) (lf 16175194347)) (lf 3211609))) (node (node (node (lf 1204363) (lf 1135006070465789987) (lf 1204363) (lf 1204363)) (node (lf 1433745) (lf 9298122882434240004148) (lf 1433745) (lf 1433745)) (node (lf 64327672078421) (lf 990866690986311688) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153056760913527000) (lf 9002956965054864048184) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1140973575) (lf 7084360451406527102992) (lf 1140973575) (lf 1140973575)) (node (lf 1405158271937314856) (lf 9298086864632337252424) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 51133398229021) (lf 9002983960264349253640) (lf 51133398229021) (lf 51133398229021)) (node (lf 8657969217) (lf 1044942872938086468) (lf 8657969217) (lf 8657969217))) (node (node (lf 12282159251) (lf 837755298235498524) (lf 12282159251) (lf 12282159251)) (node (lf 8412634141899923931268) (lf 118760074313740) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6912794663) (lf 828743699323617300) (lf 6912794663) (lf 6912794663)) (lf 3359031)) (node (node (lf 221199) (lf 1080976068271767592) (lf 221199) (lf 221199)) (node (lf 120410416439435) (lf 1099000916571226162) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194345) (lf 12348489770) (lf 16175194345) (lf 16175194345)) (lf 3309923))) (node (node (node (lf 1006706695) (lf 927847081589628992) (lf 1006706695) (lf 1006706695)) (node (lf 133602945179827) (lf 7527136375461634375738) (lf 133602945179827) (lf 133602945179827)) (node (lf 12618104419557713788998) (lf 801715504489578504) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980598971) (lf 972888576092618812) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035172900632860393480) (lf 7527172381168909221904) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35738222026805) (lf 9298140910026889052236) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510666272924) (lf 344076) (lf 121510666272924) (lf 121510666272924)) (node (lf 3326211) (lf 7969939306820854759498) (lf 3326211) (lf 3326211))) (node (node (lf 12416458889) (lf 7600977378459460927516) (lf 12416458889) (lf 12416458889)) (node (lf 7896134315035445444742) (lf 12819005460) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807456308923179341512744) (lf 8560172037099036901396) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506497)) (node (node (lf 8191210140627507527822) (lf 6863008546213539004462) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59929625468941) (lf 118760074313788) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315699) (lf 828760191998033970) (lf 16846315699) (lf 16846315699)) (lf 3539313))) (node (node (node (lf 22541129293831) (lf 109964249694280) (lf 22541129293831) (lf 22541129293831)) (node (lf 64325524332597) (lf 7600959383852160712768) (lf 64325524332597) (lf 64325524332597)) (node (lf 1549287205854937160) (lf 990866690986704904) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 141304224719069) (lf 1098999263142838332) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12013707411) (lf 927827290380107804) (lf 12013707411) (lf 12013707411)) (node (lf 1581247) (lf 860288693024784392) (lf 1581247) (lf 1581247)) (node (lf 827427) (lf 13153894412) (lf 827427) (lf 827427)) (node (lf 3522833) (lf 15570141288) (lf 3522833) (lf 3522833))) (node (node (lf 6107389979) (lf 837768490630152232) (lf 6107389979) (lf 6107389979)) (node (lf 12101532535098123534344) (lf 1004418176765280294) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 137454927306954) (lf 9002956945263654748180) (lf 137454927306954) (lf 137454927306954)) (lf 3162443)) (node (node (lf 1482885) (lf 981880382318870574) (lf 1482885) (lf 1482885)) (node (lf 1071978770998050958) (lf 14966898758) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980549813) (lf 120958225186866) (lf 16980549813) (lf 16980549813)) (lf 3473791)))) (node (node (node (node (lf 548869) (lf 131948912074792) (lf 548869) (lf 548869)) (node (lf 10994736874783047434250) (lf 7896107282434980642868) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929206034056095482002) (lf 1099000918718709842) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577798329) (lf 9002893914660080746552) (lf 16577798329) (lf 16577798329))) (node (node (lf 111061010333835) (lf 6862891436130552741904) (lf 111061010333835) (lf 111061010333835)) (node (lf 101717107859607) (lf 1135012667535818816) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 115457848393736) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 7969939303522319876164) (lf 2056415) (lf 2056415))) (node (node (lf 12147925139) (lf 8855247889082935050268) (lf 12147925139) (lf 12147925139)) (node (lf 1630403) (lf 105015306240012) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 120953527566348) (lf 7315693637) (lf 7315693637)) (lf 3195179)) (node (node (lf 85837127663781805736280084) (lf 927847081589604392) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 58829979639883) (lf 860288695843356722) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943823) (lf 7969876236634862157862) (lf 16040943823) (lf 16040943823)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 963877534855512118) (lf 1409359877) (lf 1409359877)) (node (lf 1974465) (lf 9297996782744185028662) (lf 1974465) (lf 1974465)) (node (lf 64327403610133) (lf 7305577260705321746440) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153056760108089528) (lf 13153894460) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 9731956875) (lf 7527091316375616405520) (lf 9731956875) (lf 9731956875)) (node (lf 12953526453) (lf 1135017065582329928) (lf 12953526453) (lf 12953526453)) (node (lf 6241820701) (lf 9003056017858387312648) (lf 6241820701) (lf 6241820701)) (node (lf 17249050817) (lf 120959567364166) (lf 17249050817) (lf 17249050817))) (node (node (lf 10134659209) (lf 7527136358968959959068) (lf 10134659209) (lf 10134659209)) (node (lf 47834058006599) (lf 1004393986301149204) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 8117396136133673811988) (lf 16040911047) (lf 16040911047)) (lf 3326265)) (node (node (lf 1319063) (lf 1135020364117164072) (lf 1319063) (lf 1319063)) (node (lf 8634058123378647646346) (lf 1004411580903374904) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7852679251) (lf 972885277557686314) (lf 7852679251) (lf 7852679251)) (lf 3309929))) (node (node (node (lf 4765048839) (lf 107215269298240) (lf 4765048839) (lf 4765048839)) (node (lf 1089973376620331187) (lf 8855301948771138011194) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12618104419007622332438) (lf 8560090965708674318344) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16846250171) (lf 14764703804) (lf 16846250171) (lf 16846250171))) (node (node (lf 1224996691971768328) (lf 918813494458548240) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 68723570860085) (lf 1135026961187029076) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553297830044) (lf 101159096745996) (lf 138553297830044) (lf 138553297830044)) (node (lf 3227913) (lf 1098989367538319434) (lf 3227913) (lf 3227913))) (node (node (lf 828750302433935496) (lf 8855355975473992138780) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1646665) (lf 1044940126843371540) (lf 1646665) (lf 1646665)) (node (lf 16175145189) (lf 8560181044298291658772) (lf 16175145189) (lf 16175145189)) (lf 3195205)) (node (node (lf 270365) (lf 7527136368864564609070) (lf 270365) (lf 270365)) (node (lf 120960038027460) (lf 134153237332028) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727329415253) (lf 11945869362) (lf 68727329415253) (lf 68727329415253)) (lf 3277173))) (node (node (node (lf 9740205138888510980100) (lf 1135017070347386952) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101716973740181) (lf 8855337980866691924032) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777865) (lf 7305793433487435923464) (lf 1777865) (lf 1777865)) (node (lf 140754468946140) (lf 7969885260326791331908) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12013756563) (lf 1080949679992406044) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 1004410478170505224) (lf 1581121) (lf 1581121)) (node (lf 942115) (lf 107759387836428) (lf 942115) (lf 942115)) (node (lf 3326229) (lf 972892975481421906) (lf 3326229) (lf 3326229))) (node (node (lf 14698127515) (lf 98961684070440) (lf 14698127515) (lf 14698127515)) (node (lf 110514274869385) (lf 105014501408806) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314408036) (lf 8560280123490093989908) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3391821)) (node (node (lf 30239724216359) (lf 819754093865517108) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033618231379) (lf 122608834936902) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896951) (lf 945853785531105330) (lf 7986896951) (lf 7986896951)) (lf 864770297789153296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971124630487086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 25841409253391) (lf 918833285667848244) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972369429) (lf 1099005865245966440) (lf 48933972369429) (lf 48933972369429)) (node (lf 17248985273) (lf 7969903268128231079992) (lf 17248985273) (lf 17248985273))) (node (node (lf 42333143965709) (lf 9297861653864642740240) (lf 42333143965709) (lf 42333143965709)) (node (lf 9076653869361651826838) (lf 8855419045659984740416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869909) (lf 9127690248) (lf 6241869909) (lf 6241869909)) (node (lf 2023615) (lf 9002956971651933814852) (lf 2023615) (lf 2023615))) (node (node (lf 810733704834072708) (lf 7527091322972686172188) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 46734412161093) (lf 12818284556) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908965) (lf 7748380189865518874644) (lf 1908965) (lf 1908965)) (lf 3326251)) (node (node (lf 87971467575444) (lf 1080969471201902632) (lf 87971467575444) (lf 87971467575444)) (node (lf 99740291233317385788735498) (lf 1004410480989077554) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 120957419880486) (lf 16040714415) (lf 16040714415)) (lf 3473761))) (node (node (node (lf 4630683653) (lf 963877535123947578) (lf 4630683653) (lf 4630683653)) (node (lf 32439284441139) (lf 9298023804341949300790) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 8117233999950018412552) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615675) (lf 1044942872669356092) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706443) (lf 7379562399781945344016) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487979) (lf 9298239987019668127816) (lf 33539064487979) (lf 33539064487979)) (node (lf 51132995575837) (lf 882786895388639244) (lf 51132995575837) (lf 51132995575837)) (node (lf 3187075) (lf 8560262136579375169606) (lf 3187075) (lf 3187075))) (node (node (lf 14563860617) (lf 8043645193033766928412) (lf 14563860617) (lf 14563860617)) (node (lf 98531217821732469624815622) (lf 1004400583371014164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15503777959) (lf 945837291111677972) (lf 15503777959) (lf 15503777959)) (lf 3506491)) (node (node (lf 1269911) (lf 138546787287080) (lf 1269911) (lf 1269911)) (node (lf 59928551710789) (lf 105015709368376) (lf 59928551710789) (lf 59928551710789)) (node (lf 7718199347) (lf 14496235562) (lf 7718199347) (lf 7718199347)) (lf 3244397))) (node (node (node (lf 13355786375) (lf 981891934036115520) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 9298059835337991585850) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 7305739390291907379208) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366109) (lf 990907372917112892) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1543675923) (lf 9298077826646756917264) (lf 1543675923) (lf 1543675923)) (node (lf 68723839311901) (lf 122604673400840) (lf 68723839311901) (lf 68723839311901)) (node (lf 193522637176920) (lf 111055640952844) (lf 193522637176920) (lf 193522637176920)) (node (lf 3178765) (lf 134154512400466) (lf 3178765) (lf 3178765))) (node (node (lf 972878685320429704) (lf 1134992876326518812) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 57730333745223) (lf 860285396503117862) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 120956211920916) (lf 1925227) (lf 1925227)) (lf 3342661)) (node (node (lf 1319069) (lf 8855301942174068244526) (lf 1319069) (lf 1319069)) (node (lf 14765629636) (lf 14966882372) (lf 14765629636) (lf 14765629636)) (node (lf 13724936101522781798452) (lf 107764085456946) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3449251))) (node (node (node (lf 9731907719) (lf 113262784577614) (lf 9731907719) (lf 9731907719)) (node (lf 134702322573461) (lf 7896125303430559924288) (lf 134702322573461) (lf 134702322573461)) (node (lf 12765561280206010400794) (lf 8117450172732132589576) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1056879) (lf 9002902928456405270596) (lf 1056879) (lf 1056879))) (node (node (lf 1220629) (lf 7084333436405832597532) (lf 1220629) (lf 1220629)) (node (lf 11806492703664705601592) (lf 14966390792) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990885) (lf 972888576092618764) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 9003056058540317540434) (lf 3408159) (lf 3408159))) (node (node (lf 14698111115) (lf 864791188308672552) (lf 14698111115) (lf 14698111115)) (node (lf 128107668906181) (lf 105015306240042) (lf 128107668906181) (lf 128107668906181)) (node (lf 13429788193594314358860) (lf 11140415526) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3539279)) (node (node (lf 100617059360903) (lf 837768492375031860) (lf 100617059360903) (lf 100617059360903)) (node (lf 63227623530515) (lf 14966997074) (lf 63227623530515) (lf 63227623530515)) (node (lf 2023667) (lf 882806686598266936) (lf 2023667) (lf 2023667)) (lf 878307490923020316)))) (node (node (node (node (lf 1597573) (lf 98961684070435) (lf 1597573) (lf 1597573)) (node (lf 11745419407) (lf 981883680853753908) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158341) (lf 828737101985054728) (lf 64327135158341) (lf 64327135158341)) (node (lf 17248887001) (lf 127555697705016) (lf 17248887001) (lf 17248887001))) (node (node (lf 9887797112474035109892) (lf 1134986279256391696) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339772813353) (lf 918844280784126024) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398294605) (lf 945830695786921992) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067569) (lf 9002983993249698086980) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237139) (lf 7084387479601361141788) (lf 1237139) (lf 1237139)) (node (lf 97926681115941660810297348) (lf 122608834625548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892455) (lf 801722101559345172) (lf 1892455) (lf 1892455)) (lf 3195187)) (node (node (lf 120957017759892) (lf 963880277192015912) (lf 120957017759892) (lf 120957017759892)) (node (lf 129207314784459) (lf 972882534818578482) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657386792662171752) (lf 9002956955159259398182) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3162467))) (node (node (node (lf 1220741) (lf 918839882200645667) (lf 1220741) (lf 1220741)) (node (lf 92487031301390908245950482) (lf 918834385179476022) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106587207) (lf 747672308961034248) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255135803) (lf 13288128572) (lf 8255135803) (lf 8255135803))) (node (node (lf 7600842263877932630150) (lf 7896071233846752313360) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 104466155454618) (lf 981896874993287244) (lf 104466155454618) (lf 104466155454618)) (node (lf 121510733389981) (lf 882796790993436684) (lf 121510733389981) (lf 121510733389981)) (node (lf 3252619) (lf 118760812511306) (lf 3252619) (lf 3252619))) (node (node (lf 14563942549) (lf 900805693018800156) (lf 14563942549) (lf 14563942549)) (node (lf 113812943986823) (lf 122605479100436) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129454227497) (lf 107762072190996) (lf 62129454227497) (lf 62129454227497)) (lf 3375425)) (node (node (lf 1237135) (lf 7084360467899201519662) (lf 1237135) (lf 1237135)) (node (lf 59928551710733) (lf 122608834625596) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662515) (lf 16375513130) (lf 16443662515) (lf 16443662515)) (lf 3375473))) (node (node (node (lf 13355901063) (lf 1135012667535654947) (lf 13355901063) (lf 13355901063)) (node (lf 33538661834773) (lf 981886979388637242) (lf 33538661834773) (lf 33538661834773)) (node (lf 1777753) (lf 891787497708158984) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419804) (lf 1044953867785797692) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3422773267) (lf 837755296490520604) (lf 3422773267) (lf 3422773267)) (node (lf 532543) (lf 1004393985495842824) (lf 532543) (lf 532543)) (node (lf 193522637144096) (lf 127550328635404) (lf 193522637144096) (lf 193522637144096)) (node (lf 3326221) (lf 134154915053656) (lf 3326221) (lf 3326221))) (node (node (lf 3959660571) (lf 837765192095219752) (lf 3959660571) (lf 3959660571)) (node (lf 48933166948361) (lf 882810541465698342) (lf 48933166948361) (lf 48933166948361)) (node (lf 8255266891) (lf 7969939277134040809492) (lf 8255266891) (lf 8255266891)) (lf 3293511)) (node (node (lf 1581217) (lf 9298059828740921819182) (lf 1581217) (lf 1581217)) (node (lf 1504262753983447054) (lf 107764958199876) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 13724936101521842143284) (lf 7969903264829696196658) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 3416479))) (node (node (node (lf 13490069641) (lf 119859854393428) (lf 13490069641) (lf 13490069641)) (node (lf 1098979476296319124) (lf 927847081992372288) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003542139091) (lf 108860778528776) (lf 138003542139091) (lf 138003542139091)) (node (lf 14093889000144529899582) (lf 909834884116725828) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 46732801187861) (lf 6862999529118679597084) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526433) (lf 105012488142856) (lf 12953526433) (lf 12953526433)) (node (lf 1892547) (lf 14093533196) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 1098997064119713880) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 864793387331960872) (lf 15944730714125) (lf 15944730714125)) (node (lf 1044953874296258756) (lf 14965768234) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584211023) (lf 882796790993616934) (lf 7584211023) (lf 7584211023)) (lf 3391829)) (node (node (lf 126455515504774) (lf 7527136372163099492404) (lf 126455515504774) (lf 126455515504774)) (node (lf 102158438002440724053245970) (lf 15571083368) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880247) (lf 101162318004280) (lf 16577880247) (lf 16577880247)) (lf 107212853379100))))) (node (node (node (node (node (lf 90117) (lf 113262784528424) (lf 90117) (lf 90117)) (node (lf 57728185999369) (lf 9298023803242437673012) (lf 57728185999369) (lf 57728185999369)) (node (lf 981902380672499858) (lf 1004421478253002834) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577896665) (lf 7969876246530466807864) (lf 16577896665) (lf 16577896665))) (node (node (lf 5033517067) (lf 1135024766928781398) (lf 5033517067) (lf 5033517067)) (node (lf 101717107957927) (lf 963875879145603136) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407790235) (lf 9002902895471056437256) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105535) (lf 127556503011396) (lf 2105535) (lf 2105535))) (node (node (lf 83418980840616371454885892) (lf 810733700471226396) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 614467) (lf 122606686879756) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 16375513100) (lf 7852597349) (lf 7852597349)) (lf 3424553)) (node (node (lf 51131384569877) (lf 1135009369000722472) (lf 51131384569877) (lf 51131384569877)) (node (lf 1044953874296242312) (lf 127556167467050) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175194343) (lf 91266713354278) (lf 16175194343) (lf 16175194343)) (lf 3359067))) (node (node (node (lf 873778601320824964) (lf 1135006070465912884) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1974447) (lf 9298140896832749518900) (lf 1974447) (lf 1974447)) (node (lf 51133264076821) (lf 74774038544392) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153056760913526968) (lf 9003002001051137835064) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 3154255887) (lf 810727103401459728) (lf 3154255887) (lf 3154255887)) (node (lf 12416639157) (lf 963880277192114248) (lf 12416639157) (lf 12416639157)) (node (lf 68725718605853) (lf 8560280116893024223240) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056833) (lf 9003056050843736145988) (lf 1056833) (lf 1056833))) (node (node (lf 14429642899) (lf 8855274910680699322396) (lf 14429642899) (lf 14429642899)) (node (lf 1026930679425286276) (lf 127556167467020) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 7231952420594004721684) (lf 16040927463) (lf 16040927463)) (lf 3424567)) (node (node (lf 188431) (lf 1135019264605519912) (lf 188431) (lf 188431)) (node (lf 8634058124478226456770) (lf 122607895019576) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 17248952553) (lf 111055640952874) (lf 17248952553) (lf 17248952553)) (lf 3342691))) (node (node (node (lf 1543577607) (lf 927848738507571264) (lf 1543577607) (lf 1543577607)) (node (lf 102816485367955) (lf 7600923351756606799930) (lf 102816485367955) (lf 102816485367955)) (node (lf 12617969311018801217558) (lf 7231925392399170682888) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16846315739) (lf 111057922768956) (lf 16846315739) (lf 16846315739))) (node (node (lf 1224988445433233416) (lf 900799095949033488) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35738222026781) (lf 1080977167783460942) (lf 35738222026781) (lf 35738222026781)) (node (lf 138553297944732) (lf 882803388063301644) (lf 138553297944732) (lf 138553297944732)) (node (lf 3350935) (lf 972888577434910794) (lf 3350935) (lf 3350935))) (node (node (lf 14563942537) (lf 918820091528314908) (lf 14563942537) (lf 14563942537)) (node (lf 8486430125394151096454) (lf 14966489108) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282128667113555558440) (lf 882786898073387028) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3522881)) (node (node (lf 1318945) (lf 819750795330633774) (lf 1318945) (lf 1318945)) (node (lf 12249124504285601153036) (lf 127556167467068) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16309182643) (lf 101167015591986) (lf 16309182643) (lf 16309182643)) (lf 3178869))) (node (node (node (lf 22541129293829) (lf 963880284506996808) (lf 22541129293829) (lf 22541129293829)) (node (lf 64325255864341) (lf 900825484228100160) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564384969) (lf 1044909887320457224) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606975708) (lf 127550597431356) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161191059) (lf 85767544438812) (lf 14161191059) (lf 14161191059)) (node (lf 1564859) (lf 105012487749640) (lf 1564859) (lf 1564859)) (node (lf 876647) (lf 972885277557686284) (lf 876647) (lf 876647)) (node (lf 3178773) (lf 134155988795496) (lf 3178773) (lf 3178773))) (node (node (lf 10537361555) (lf 864790088797028392) (lf 10537361555) (lf 10537361555)) (node (lf 12101532535098123517960) (lf 1004421475300212774) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 68727060930667) (lf 8117540251321749930004) (lf 68727060930667) (lf 68727060930667)) (lf 3244363)) (node (node (lf 1876149) (lf 1080959575597416494) (lf 1876149) (lf 1876149)) (node (lf 1071978770998018190) (lf 1004418178912763974) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443547829) (lf 127555295051826) (lf 16443547829) (lf 16443547829)) (lf 3506559)))) (node (node (node (node (lf 90119) (lf 131954482479144) (lf 90119) (lf 90119)) (node (lf 10994736881380117200906) (lf 8043681235024925491252) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51133264076883) (lf 118760074477656) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577667257) (lf 108863999754296) (lf 16577667257) (lf 16577667257))) (node (node (lf 15944059559947) (lf 7084252365015470014480) (lf 15944059559947) (lf 15944059559947)) (node (lf 7010591510958326464662) (lf 8043744292016778559552) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 118756383326216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 8117513256112264724548) (lf 2056383) (lf 2056383))) (node (node (lf 10537312389) (lf 9297969746852769595420) (lf 10537312389) (lf 10537312389)) (node (lf 1663171) (lf 122607492284428) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 134148204101644) (lf 7852564549) (lf 7852564549)) (lf 3244331)) (node (node (lf 85837127663781805736280076) (lf 105558753935400) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 50033081278475) (lf 1004403883919212594) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943791) (lf 9002893904764476096550) (lf 16040943791) (lf 16040943791)) (lf 3375457))) (node (node (node (lf 4630585349) (lf 1080971125167358006) (lf 4630585349) (lf 4630585349)) (node (lf 1974417) (lf 7379562420672666271798) (lf 1974417) (lf 1974417)) (node (lf 64327672045637) (lf 81372987424776) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153055660596461752) (lf 945863679390810172) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 9731956871) (lf 7084387473004291375120) (lf 9731956871) (lf 9731956871)) (node (lf 1515701) (lf 8855401035659521736776) (lf 1515701) (lf 1515701)) (node (lf 8389369933) (lf 1098953083654602760) (lf 8389369933) (lf 8389369933)) (node (lf 2105585) (lf 127556637229126) (lf 2105585) (lf 2105585))) (node (node (lf 12416376981) (lf 7600923335263932383260) (lf 12416376981) (lf 12416376981)) (node (lf 47833655336967) (lf 105013292908564) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040911015) (lf 9002839851673342902292) (lf 16040911015) (lf 16040911015)) (lf 3359035)) (node (node (lf 1319055) (lf 117653516222504) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 12819300408) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679219) (lf 1044942872669356074) (lf 7852679219) (lf 7852679219)) (lf 3342697))) (node (node (node (lf 9597689991) (lf 963875879145439267) (lf 9597689991) (lf 9597689991)) (node (lf 1089971177462849682) (lf 9298023806540972556346) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 119311441748167) (lf 801715507710803976) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 15570108476) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956873) (lf 7896125277042280857616) (lf 9731956873) (lf 9731956873)) (node (lf 68723570860061) (lf 1135039055815114836) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827035) (lf 882806686598234124) (lf 1827035) (lf 1827035)) (node (lf 3260681) (lf 118761349382226) (lf 3260681) (lf 3260681))) (node (node (lf 972865490509791368) (lf 9298077833243826683932) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 48933166964805) (lf 122605479493652) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241481) (lf 111060607123476) (lf 15638241481) (lf 15638241481)) (lf 3227973)) (node (node (lf 4362346513) (lf 864786791604420654) (lf 4362346513) (lf 4362346513)) (node (lf 13758972100) (lf 134155384815676) (lf 13758972100) (lf 13758972100)) (node (lf 68727329415221) (lf 972875381952970802) (lf 68727329415221) (lf 68727329415221)) (lf 3309941))) (node (node (node (lf 79791760605864921497911300) (lf 927853686511222860) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134702591025331) (lf 9298059838636526469184) (lf 134702591025331) (lf 134702591025331)) (node (lf 1794139) (lf 107761266884616) (lf 1794139) (lf 1794139)) (node (lf 139105000128732) (lf 8117459212916736180292) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14161240211) (lf 1134992876326158364) (lf 14161240211) (lf 14161240211)) (node (lf 35738222010401) (lf 891817738707189768) (lf 35738222010401) (lf 35738222010401)) (node (lf 106994141370981130044981282) (lf 1098986069003108364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 9002984000946279481426) (lf 3391773) (lf 3391773))) (node (node (lf 12550627475) (lf 1080962874132037672) (lf 12550627475) (lf 12550627475)) (node (lf 128107668906183) (lf 122606687453222) (lf 128107668906183) (lf 128107668906183)) (node (lf 13429734148749317144652) (lf 9003001981259928535060) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3359055)) (node (node (lf 56628003266567) (lf 7084387492795500675124) (lf 56628003266567) (lf 56628003266567)) (node (lf 47834460741651) (lf 1099000917913403462) (lf 47834460741651) (lf 47834460741651)) (node (lf 7986798679) (lf 972875383295377458) (lf 7986798679) (lf 7986798679)) (lf 878307490117713936)))) (node (node (node (node (lf 1106053) (lf 864790088797028387) (lf 1106053) (lf 1106053)) (node (lf 61026049810471) (lf 9298077846437966217268) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995625029) (lf 134153237332076) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443580633) (lf 115461069619256) (lf 16443580633) (lf 16443580633))) (node (node (lf 9887580933094851559428) (lf 864770297587630096) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653868811560468630) (lf 9298140903429819285568) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869901) (lf 134149546344456) (lf 6241869901) (lf 6241869901)) (node (lf 1958079) (lf 8117540277710028996676) (lf 1958079) (lf 1958079))) (node (node (lf 3691175955) (lf 819740899725983772) (lf 3691175955) (lf 3691175955)) (node (lf 97926681115943860034904130) (lf 14965768204) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547845) (lf 9002758786880050085908) (lf 16443547845) (lf 16443547845)) (lf 3359023)) (node (node (lf 990879889489084564) (lf 1135012667535654952) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 120410416455883) (lf 1004411580500721714) (lf 120410416455883) (lf 120410416455883)) (node (lf 1974385) (lf 127554489745446) (lf 1974385) (lf 1974385)) (lf 3490145))) (node (node (node (lf 10000343173) (lf 900825483422728227) (lf 10000343173) (lf 10000343173)) (node (lf 63225878437907) (lf 7527172402059630149686) (lf 63225878437907) (lf 63225878437907)) (node (lf 102762974726248130400632900) (lf 8559955857719852957704) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8255332443) (lf 107759387836476) (lf 8255332443) (lf 8255332443))) (node (node (lf 11745222791) (lf 7527136352371890192400) (lf 11745222791) (lf 11745222791)) (node (lf 94905178124558541550665754) (lf 927853679062138956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 9932275724) (lf 68725718556701) (lf 68725718556701)) (node (lf 3195139) (lf 972886378411655238) (lf 3195139) (lf 3195139))) (node (node (lf 14564139159) (lf 8855301932278463594524) (lf 14564139159) (lf 14564139159)) (node (lf 98531217821735768159698950) (lf 860288693830090772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266164902) (lf 972858889278554132) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522875)) (node (node (lf 1269903) (lf 1080981565829988392) (lf 1269903) (lf 1269903)) (node (lf 42336231399437) (lf 1099000916973879352) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577896691) (lf 14764703786) (lf 16577896691) (lf 16577896691)) (lf 3309933))) (node (node (node (lf 11208351879) (lf 1080969471201902627) (lf 11208351879) (lf 11208351879)) (node (lf 33538930286643) (lf 918836584202731578) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061571222) (lf 101164197019656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366077) (lf 1044950569250865212) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3422724115) (lf 1080943082922999824) (lf 3422724115) (lf 3422724115)) (node (lf 68723570810909) (lf 860268901815189512) (lf 68723570810909) (lf 68723570810909)) (node (lf 193520221224992) (lf 491532) (lf 193520221224992) (lf 193520221224992)) (node (lf 3244301) (lf 120960775323736) (lf 3244301) (lf 3244301))) (node (node (lf 972878685320413320) (lf 9298140883638609985564) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 48933166964745) (lf 1004400584578973734) (lf 48933166964745) (lf 48933166964745)) (node (lf 8255283307) (lf 127553281785876) (lf 8255283307) (lf 8255283307)) (lf 3162439)) (node (node (lf 10805813393) (lf 9298023799943902789678) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 945863686705791044) (lf 1695823) (lf 1695823)) (node (lf 13724936101522781667380) (lf 8560172053591711318066) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 3187075))) (node (node (node (lf 13490004103) (lf 963883583041880142) (lf 13490004103) (lf 13490004103)) (node (lf 12416622741) (lf 8043699256020504772672) (lf 12416622741) (lf 12416622741)) (node (lf 12765696388745191374874) (lf 8560172030501967134728) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1007735) (lf 111063828348996) (lf 1007735) (lf 1007735))) (node (node (lf 29139004465171) (lf 7527055294175667142684) (lf 29139004465171) (lf 29139004465171)) (node (lf 96718788228421268288241696) (lf 945860934235734024) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876163) (lf 990902974870536204) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 8560280160873489334360) (lf 3440927) (lf 3440927))) (node (node (lf 14698373275) (lf 900819985864507432) (lf 14698373275) (lf 14698373275)) (node (lf 119310502109321) (lf 122607492284458) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 97867675353126) (lf 1957999) (lf 1957999)) (lf 3162451)) (node (node (lf 127005338427527) (lf 8855274923874838855732) (lf 127005338427527) (lf 127005338427527)) (node (lf 50033618214931) (lf 14967046232) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023655) (lf 891813885987225656) (lf 2023655) (lf 2023655)) (lf 900827138327379996)))) (node (node (node (node (lf 1138823) (lf 98961684193332) (lf 1138823) (lf 1138823)) (node (lf 16040452263) (lf 1080962874132299828) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 74770817318920) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248886969) (lf 12348915768) (lf 17248886969) (lf 17248886969))) (node (node (lf 9887797112474236461060) (lf 6641611572038928285712) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 35737953558569) (lf 8043699260418551283784) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605909) (lf 9002956938666584981512) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056893) (lf 8560280149878373056580) (lf 1056893) (lf 1056893))) (node (node (lf 1237127) (lf 7379535384781250838556) (lf 1237127) (lf 1237127)) (node (lf 97926681115943859833552900) (lf 1564684) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 7231925398996240449556) (lf 7986815079) (lf 7986815079)) (lf 3227955)) (node (node (lf 270363) (lf 1080973869248479272) (lf 270363) (lf 270363)) (node (lf 120410282221707) (lf 1044940128856637490) (lf 120410282221707) (lf 120410282221707)) (node (lf 1657395039200723052) (lf 972868786225610790) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3195235))) (node (node (node (lf 13221666949) (lf 918839882200670272) (lf 13221666949) (lf 13221666949)) (node (lf 92487031319405306755432466) (lf 981884780365381686) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106587159) (lf 91268592222216) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599027) (lf 972886377069330492) (lf 16980599027) (lf 16980599027))) (node (node (lf 1187857) (lf 8043645186436697161744) (lf 1187857) (lf 1187857)) (node (lf 137451705688242) (lf 1080976068271833164) (lf 137451705688242) (lf 137451705688242)) (node (lf 139103053766813) (lf 11140382732) (lf 139103053766813) (lf 139103053766813)) (node (lf 3285391) (lf 127556905664586) (lf 3285391) (lf 3285391))) (node (node (lf 12416360585) (lf 8043681221830785957916) (lf 12416360585) (lf 12416360585)) (node (lf 127008023060679) (lf 882810540257738772) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731139051561) (lf 7748515297854340235284) (lf 57731139051561) (lf 57731139051561)) (lf 3408193)) (node (node (lf 1564823) (lf 7600869301964008489006) (lf 1564823) (lf 1564823)) (node (lf 59929625468997) (lf 516156) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880275) (lf 990907372917112874) (lf 16577880275) (lf 16577880275)) (lf 3457393))) (node (node (node (lf 13356032135) (lf 1135012667535679552) (lf 13356032135) (lf 13356032135)) (node (lf 64325524299827) (lf 1135009369000935482) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973401685) (lf 9127297032) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 118754504278076) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570453523) (lf 864776894657396764) (lf 5570453523) (lf 5570453523)) (node (lf 516155) (lf 105012487602184) (lf 516155) (lf 516155)) (node (lf 843877) (lf 7248248844) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 127558113624156) (lf 3375377) (lf 3375377))) (node (node (lf 6107144219) (lf 864786790262095912) (lf 6107144219) (lf 6107144219)) (node (lf 57729259970569) (lf 1004410480183771174) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 8117513229723985657876) (lf 7181262891) (lf 7181262891)) (lf 3342663)) (node (node (lf 319523) (lf 918829987132964910) (lf 319523) (lf 319523)) (node (lf 113813078204559) (lf 122608700719172) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549875) (lf 909824988512075826) (lf 16980549875) (lf 16980549875)) (lf 3539325))) (node (node (node (lf 900799099506311300) (lf 131954482479188) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1499191) (lf 7896134310629814681664) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 7969885227341442498568) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 9002920942854914785348) (lf 2105595) (lf 2105595))) (node (node (lf 10182836931262867980292) (lf 7084360458003596869660) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1153027620231119008) (lf 1098983321566609416) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990891) (lf 14496235532) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 9003056064037875679324) (lf 3211559) (lf 3211559))) (node (node (lf 51129237069837) (lf 900822184887795752) (lf 51129237069837) (lf 51129237069837)) (node (lf 972888033719779464) (lf 107764957872170) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584210991) (lf 891803990382575654) (lf 7584210991) (lf 7584210991)) (lf 3424597)) (node (node (lf 126456052375686) (lf 7600923348458071916596) (lf 126456052375686) (lf 126456052375686)) (node (lf 102158438020455122562727954) (lf 884799) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577781975) (lf 1098979471933276216) (lf 16577781975) (lf 16577781975)) (lf 963877533110681628))))) (node (node (node (node (node (lf 155653) (lf 117660831105064) (lf 155653) (lf 155653)) (node (lf 1333122668064743432) (lf 7527172400960118521908) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1089988771729391762) (lf 1004423677276291154) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896633) (lf 8117450199120411656248) (lf 16577896633) (lf 16577896633))) (node (node (lf 13624270987) (lf 702640709391581200) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957911) (lf 981890277923520576) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 111059801817096) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 13154222148) (lf 2056439) (lf 2056439))) (node (node (lf 10182981059645553156100) (lf 7896017197248293535772) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 680003) (lf 12818137100) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 990910671452045324) (lf 7047258181) (lf 7047258181)) (lf 3457321)) (node (node (lf 51131384569869) (lf 900825483422728232) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663051) (lf 12818677802) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 107763280150566) (lf 16175194319) (lf 16175194319)) (lf 3391835))) (node (node (node (lf 1089541) (lf 900827140072210486) (lf 1089541) (lf 1089541)) (node (lf 16174669969) (lf 9298239976024551850036) (lf 16174669969) (lf 16174669969)) (node (lf 64327403610181) (lf 666607515668217864) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153056760913395896) (lf 891820483057057852) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 5301739535) (lf 7896017190651223769104) (lf 5301739535) (lf 5301739535)) (node (lf 12416639157) (lf 981894675970031688) (lf 12416639157) (lf 12416639157)) (node (lf 6241820749) (lf 990866692060708872) (lf 6241820749) (lf 6241820749)) (node (lf 2105597) (lf 1098986069003436100) (lf 2105597) (lf 2105597))) (node (node (lf 12282159239) (lf 9297996768450533867548) (lf 12282159239) (lf 12282159239)) (node (lf 1026932878448541828) (lf 134155384815628) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257863) (lf 101165002326036) (lf 15638257863) (lf 15638257863)) (lf 3506487)) (node (node (lf 10551816850932691550222) (lf 113255335444520) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 8043708269824413548682) (lf 882810542673657912) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140753663541480) (lf 491562) (lf 140753663541480) (lf 140753663541480)) (lf 3178857))) (node (node (node (lf 2617319431) (lf 105558753935395) (lf 2617319431) (lf 2617319431)) (node (lf 133603213615283) (lf 864793388674187322) (lf 133603213615283) (lf 133603213615283)) (node (lf 12618104419557713788950) (lf 7305712368694143107080) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16846315707) (lf 14093533244) (lf 16846315707) (lf 16846315707))) (node (node (lf 1224996691971784716) (lf 9298059812248247402512) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 68723839311931) (lf 1080981565829988436) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616763637916) (lf 11945787404) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3178761) (lf 9002983996548232970314) (lf 3178761) (lf 3178761))) (node (node (lf 14564139169) (lf 7896125283639350624284) (lf 14564139169) (lf 14564139169)) (node (lf 8486466154191170060422) (lf 1004418175557320724) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145191) (lf 9002893894868871446548) (lf 16175145191) (lf 16175145191)) (lf 3547567)) (node (node (lf 2214830097) (lf 7084387489496965791790) (lf 2214830097) (lf 2214830097)) (node (lf 12249124504285601103884) (lf 12818677820) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9224480056519836713138) (lf 9002839868166017318962) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3195253))) (node (node (node (lf 40133315338245) (lf 1135017065582231587) (lf 40133315338245) (lf 40133315338245)) (node (lf 64325524299797) (lf 7896107289032050409536) (lf 64325524299797) (lf 64325524299797)) (node (lf 14564384969) (lf 74774038937608) (lf 14564384969) (lf 14564384969)) (node (lf 140754468946164) (lf 1099005860212703292) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12013723795) (lf 963856087935942684) (lf 12013723795) (lf 12013723795)) (node (lf 1564855) (lf 122604673794056) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 990899676335603724) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 16375513196) (lf 3277077) (lf 3277077))) (node (node (lf 10537361547) (lf 900818886352863272) (lf 10537361547) (lf 10537361547)) (node (lf 119310502125765) (lf 1004423674323501094) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930661) (lf 972858890620960788) (lf 68727060930661) (lf 68727060930661)) (lf 3293515)) (node (node (lf 15302295684) (lf 1135002771931168814) (lf 15302295684) (lf 15302295684)) (node (lf 8781650092016033906830) (lf 1004421477447696454) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135041812513980596) (lf 11946262578) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 112163272884259)))) (node (node (node (node (lf 155655) (lf 878301994572759086) (lf 155655) (lf 155655)) (node (lf 90068884532267569981440010) (lf 8855337974269622157364) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972369477) (lf 1098997069152944216) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248985321) (lf 8560181064089500958776) (lf 17248985321) (lf 17248985321))) (node (node (lf 42332338626571) (lf 7526974222785304559632) (lf 42332338626571) (lf 42332338626571)) (node (lf 9076653869361651925158) (lf 8855401031261475225664) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 120955406614536) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 8560235113882099269700) (lf 2023663) (lf 2023663))) (node (node (lf 12147990677) (lf 6863008536317934354460) (lf 12147990677) (lf 12147990677)) (node (lf 1728707) (lf 105015708942348) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 7231871355800711905300) (lf 16443580645) (lf 16443580645)) (lf 3260715)) (node (node (lf 121506572230805) (lf 963875879145439272) (lf 121506572230805) (lf 121506572230805)) (node (lf 99740291179273090748661770) (lf 122607492366386) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 7969903258232626429990) (lf 16040911055) (lf 16040911055)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 900827140340645946) (lf 1409392645) (lf 1409392645)) (node (lf 131954281660560) (lf 7527136373262611120182) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995510293) (lf 7748299118475156291592) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 972885277557686332) (lf 2056315) (lf 2056315))) (node (node (lf 13892722831) (lf 7527109330774125920272) (lf 13892722831) (lf 13892722831)) (node (lf 1581241) (lf 9298122893429356281928) (lf 1581241) (lf 1581241)) (node (lf 6241755165) (lf 81366679191564) (lf 6241755165) (lf 6241755165)) (node (lf 2105537) (lf 13288439878) (lf 2105537) (lf 2105537))) (node (node (lf 14563860629) (lf 864776895999770652) (lf 14563860629) (lf 14563860629)) (node (lf 47834057990151) (lf 122605478952980) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 882786895388966932) (lf 16577781959) (lf 16577781959)) (lf 3391803)) (node (node (lf 1564833) (lf 119852807913512) (lf 1564833) (lf 1564833)) (node (lf 1679437) (lf 14966784056) (lf 1679437) (lf 1679437)) (node (lf 7986896947) (lf 13288128554) (lf 7986896947) (lf 7986896947)) (lf 3178861))) (node (node (node (lf 10134560903) (lf 981890277923356707) (lf 10134560903) (lf 10134560903)) (node (lf 1089973376486105234) (lf 900822185693216826) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 135804250415315) (lf 828737102253850632) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298289549712696230074) (lf 884796) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 87970662170760) (lf 8043699229632225706000) (lf 87970662170760) (lf 87970662170760)) (node (lf 35738221977629) (lf 122606687084582) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827031) (lf 12348489740) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 120960372670546) (lf 3293449) (lf 3293449))) (node (node (lf 972878685320429716) (lf 981870486714220572) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 57729259987013) (lf 1099000914557960212) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145161) (lf 7969903248337021779988) (lf 16175145161) (lf 16175145161)) (lf 3260741)) (node (node (lf 270353) (lf 7896071250339426730030) (lf 270353) (lf 270353)) (node (lf 14765629642) (lf 891820491177246788) (lf 14765629642) (lf 14765629642)) (node (lf 68727329169461) (lf 1098976173398392882) (lf 68727329169461) (lf 68727329169461)) (lf 3342709))) (node (node (node (lf 9740205152082650513412) (lf 112163272949836) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12148170901) (lf 7600977398250670227520) (lf 12148170901) (lf 12148170901)) (node (lf 51133398278219) (lf 7748515291257270468616) (lf 51133398278219) (lf 51133398278219)) (node (lf 140754468896988) (lf 8560181070686570725444) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 14161436819) (lf 6641611578635998052380) (lf 14161436819) (lf 14161436819)) (node (lf 70922862567481) (lf 1004411577682149384) (lf 70922862567481) (lf 70922862567481)) (node (lf 1892581) (lf 13288128524) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 8560280157574954451026) (lf 3522845) (lf 3522845))) (node (node (lf 14698111123) (lf 1135006070465789992) (lf 14698111123) (lf 14698111123)) (node (lf 119310502125705) (lf 1098983323579875366) (lf 119310502125705) (lf 119310502125705)) (node (lf 13429788193594314408012) (lf 9003056024455457079316) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3457359)) (node (node (lf 88859811084653856798556166) (lf 7379535397975390371892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 63228026200147) (lf 1099000918181838922) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986798647) (lf 9002983983354093436978) (lf 7986798647) (lf 7986798647)) (lf 107212048072720)))) (node (node (node (node (lf 1138821) (lf 864790088998453300) (lf 1138821) (lf 1138821)) (node (lf 11142328850567594852366) (lf 7896134304032744914996) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045651) (lf 134155384815724) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443580601) (lf 118759604551736) (lf 16443580601) (lf 16443580601))) (node (node (lf 9887797105876965343236) (lf 79170474672144) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1515577) (lf 9298239982621621616704) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 7969939270536971042824) (lf 8389369947) (lf 8389369947)) (node (lf 9445859000902036996286) (lf 8560262135479863541828) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5838659603) (lf 7896026204447548293148) (lf 5838659603) (lf 5838659603)) (node (lf 97926090784102505085681668) (lf 107764957872140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2007269) (lf 9932455956) (lf 2007269) (lf 2007269)) (lf 3522863)) (node (node (lf 120957017759898) (lf 918844280247222312) (lf 120957017759898) (lf 120957017759898)) (node (lf 129206509478091) (lf 14966734898) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856946281) (lf 11140956198) (lf 62129856946281) (lf 62129856946281)) (lf 3514795))) (node (node (node (lf 1122437) (lf 900825483422752832) (lf 1122437) (lf 1122437)) (node (lf 92484965266054652776169490) (lf 900819986669961270) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974726248130400632852) (lf 666607518889443336) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8255332411) (lf 1098986069003108412) (lf 8255332411) (lf 8255332411))) (node (node (lf 13892706439) (lf 7600923328666862616592) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550600218) (lf 7896134317226884448332) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718491165) (lf 972858889278226444) (lf 68725718491165) (lf 68725718491165)) (node (lf 3219847) (lf 8560280150977884684358) (lf 3219847) (lf 3219847))) (node (node (lf 10805747849) (lf 9298023790048298139676) (lf 10805747849) (lf 10805747849)) (node (lf 118211393167559) (lf 1004403881905946644) (lf 118211393167559) (lf 118211393167559)) (node (lf 1908841) (lf 1098959680723976212) (lf 1908841) (lf 1908841)) (lf 3277117)) (node (node (lf 1564827) (lf 1080983764853276712) (lf 1564827) (lf 1564827)) (node (lf 59929625469003) (lf 107764957872188) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846332147) (lf 15570108458) (lf 16846332147) (lf 16846332147)) (lf 3342701))) (node (node (node (lf 13355835527) (lf 1080969471201927232) (lf 13355835527) (lf 13355835527)) (node (lf 31339638579221) (lf 9298077849736501100602) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061472918) (lf 8560117987306438590472) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329235005) (lf 115455969345596) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5570207763) (lf 810733698323644444) (lf 5570207763) (lf 5570207763)) (node (lf 11658900734477227950108) (lf 1004384089891045384) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1585337443753328672) (lf 118753161871372) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3260685) (lf 127557845188696) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 9298239962830412316700) (lf 1269787) (lf 1269787)) (node (lf 57729259986953) (lf 860288695038050342) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 9932996628) (lf 7315742795) (lf 7315742795)) (lf 3211591)) (node (node (lf 12953329821) (lf 7527172397661583638574) (lf 12953329821) (lf 12953329821)) (node (lf 1504262753983479878) (lf 1004418178778546244) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 13724904574675183108148) (lf 108863597101106) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 3219847))) (node (node (node (lf 9731907717) (lf 1080977173353726030) (lf 9731907717) (lf 9731907717)) (node (lf 16443187381) (lf 8855355995265201438784) (lf 16443187381) (lf 16443187381)) (node (lf 12765696388745191309338) (lf 882780301003620360) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1007727) (lf 7969903274725300846660) (lf 1007727) (lf 1007727))) (node (node (lf 46731190509587) (lf 783712102706954268) (lf 46731190509587) (lf 46731190509587)) (node (lf 11806492703664705601568) (lf 1004418174752014344) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925351) (lf 111057922768908) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 990910672525819992) (lf 3490079) (lf 3490079))) (node (node (lf 8043618171440365453450) (lf 100061195714600) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128106595131529) (lf 105015708942378) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211051) (lf 828753594928267302) (lf 7584211051) (lf 7584211051)) (lf 3277139)) (node (node (lf 100067236438150) (lf 9297996781644673400884) (lf 100067236438150) (lf 100067236438150)) (node (lf 63227757748243) (lf 14967079004) (lf 63227757748243) (lf 63227757748243)) (node (lf 2023639) (lf 12348522552) (lf 2023639) (lf 2023639)) (lf 85767544397852)))) (node (node (node (node (lf 1204359) (lf 107214463991860) (lf 1204359) (lf 1204359)) (node (lf 1071961176664227982) (lf 1135006070466052148) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 882780298318807048) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248755897) (lf 134152767569976) (lf 17248755897) (lf 17248755897))) (node (node (lf 1171471) (lf 7084333429808762830864) (lf 1171471) (lf 1171471)) (node (lf 35737953542185) (lf 8855355999663247949896) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398294557) (lf 8560262102494514708488) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067521) (lf 990899677409542212) (lf 8658067521) (lf 8658067521))) (node (node (lf 1499287) (lf 7527109337371195686940) (lf 1499287) (lf 1499287)) (node (lf 125907840344261) (lf 1826828) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274567) (lf 97866467393556) (lf 7047274567) (lf 7047274567)) (lf 3277107)) (node (node (lf 270351) (lf 1135017065582231592) (lf 270351) (lf 270351)) (node (lf 129206375243915) (lf 105015306715186) (lf 129206375243915) (lf 129206375243915)) (node (lf 1657395039200723048) (lf 11945787434) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3228003))) (node (node (node (lf 1613957) (lf 918841539252813888) (lf 1613957) (lf 1613957)) (node (lf 102816619602099) (lf 1080963973643927606) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426915254343) (lf 9127149576) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980599019) (lf 1044943972181000252) (lf 16980599019) (lf 16980599019))) (node (node (lf 9346855575561) (lf 8855301925681393827856) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126004372998078618) (lf 1135019264605585484) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053652125) (lf 101158828195852) (lf 139103053652125) (lf 139103053652125)) (node (lf 3293443) (lf 13556875338) (lf 3293443) (lf 3293443))) (node (node (lf 14563844233) (lf 8855337961075482624028) (lf 14563844233) (lf 14563844233)) (node (lf 118211393151111) (lf 1004410478975811604) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129453998121) (lf 7969876226739257507860) (lf 62129453998121) (lf 62129453998121)) (lf 3440961)) (node (node (lf 1826967) (lf 810743596075876398) (lf 1826967) (lf 1826967)) (node (lf 51132458639373) (lf 1564732) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880243) (lf 118754504278058) (lf 16577880243) (lf 16577880243)) (lf 3482023))) (node (node (node (lf 7305658333200028598407) (lf 1135014321366990912) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987412501) (lf 9298239979323086733370) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401673) (lf 945830694041911304) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672121417788) (lf 1098997064119550012) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10134659219) (lf 900805692213231644) (lf 10134659219) (lf 10134659219)) (node (lf 516151) (lf 860285394489851912) (lf 516151) (lf 516151)) (node (lf 876645) (lf 891820483057057804) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 14764834908) (lf 3457297) (lf 3457297))) (node (node (lf 3959644179) (lf 900815587817930792) (lf 3959644179) (lf 3959644179)) (node (lf 57730333745161) (lf 1004411579695415334) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 8560235087493820203028) (lf 16040943819) (lf 16040943819)) (lf 3424585)) (node (node (lf 352291) (lf 927837186387722286) (lf 352291) (lf 352291)) (node (lf 1071978770998051014) (lf 1098986074036666436) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662517) (lf 115460666966066) (lf 16443662517) (lf 16443662517)) (lf 3359103))) (node (node (node (lf 1812045835) (lf 138551552344148) (lf 1812045835) (lf 1812045835)) (node (lf 31339772796967) (lf 8043708263219759530048) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 8117459179931387346952) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 115461874925636) (lf 2105591) (lf 2105591))) (node (node (lf 10182981046450943836164) (lf 7379508363183486566428) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1597507) (lf 1099000913752653832) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 14764703756) (lf 1990851) (lf 1990851)) (node (lf 3227943) (lf 1099005860212736104) (lf 3227943) (lf 3227943))) (node (node (lf 18143888187405) (lf 918836583665713192) (lf 18143888187405) (lf 18143888187405)) (node (lf 1044945627757707400) (lf 122608700391466) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449927727) (lf 11140562982) (lf 7449927727) (lf 7449927727)) (lf 3408215)) (node (node (lf 31338833174537) (lf 864790090139303988) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605361377491) (lf 16376127604) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 7305793459875714990136) (lf 16577781943) (lf 16577781943)) (lf 107214061027368))))) (node (node (node (node (node (lf 286725) (lf 131948911853603) (lf 286725) (lf 286725)) (node (lf 10994736881380318601250) (lf 900818887158333492) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1089990970752647314) (lf 122609640243282) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577798361) (lf 8560172056890246201400) (lf 16577798361) (lf 16577798361))) (node (node (lf 13624369291) (lf 6641530507245635469328) (lf 13624369291) (lf 13624369291)) (node (lf 135802102669491) (lf 1080969471202066496) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191345281055680184474) (lf 909801898767892488) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 134153572876356) (lf 2056431) (lf 2056431))) (node (node (lf 10537312403) (lf 8043591149838238384156) (lf 10537312403) (lf 10537312403)) (node (lf 1614019) (lf 14965620748) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 118754504278028) (lf 7852630117) (lf 7852630117)) (lf 3162411)) (node (node (lf 85837127537679366701088780) (lf 918839882200645672) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 50033081294923) (lf 134155384815658) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194287) (lf 7748515307749944885286) (lf 16175194287) (lf 16175194287)) (lf 3490139))) (node (node (node (lf 872488965) (lf 927848737836482614) (lf 872488965) (lf 872488965)) (node (lf 1581201) (lf 7084387493895012302902) (lf 1581201) (lf 1581201)) (node (lf 48933972254741) (lf 7231790284410349322248) (lf 48933972254741) (lf 48933972254741)) (node (lf 1108019664322756792) (lf 909834881834975292) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 5301985295) (lf 9297969740255699828752) (lf 5301985295) (lf 5301985295)) (node (lf 1515703) (lf 1080973869248577608) (lf 1515703) (lf 1515703)) (node (lf 8389369941) (lf 9003001974662858768392) (lf 8389369941) (lf 8389369941)) (node (lf 17249050865) (lf 118760544075846) (lf 17249050865) (lf 17249050865))) (node (node (lf 14429905047) (lf 7379562406379015110684) (lf 14429905047) (lf 14429905047)) (node (lf 1630279) (lf 860278798225293332) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 7748461254658811691028) (lf 15638257831) (lf 15638257831)) (lf 3277113)) (node (node (lf 1319067) (lf 1080977167783411752) (lf 1319067) (lf 1319067)) (node (lf 8634004080183119200394) (lf 1004410481391730744) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990771) (lf 13153894442) (lf 1990771) (lf 1990771)) (lf 3211625))) (node (node (node (lf 4764803079) (lf 105558753960000) (lf 4764803079) (lf 4764803079)) (node (lf 837769598330101906) (lf 7896071256936496496698) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 12618104419557713690646) (lf 97865662087176) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16846250203) (lf 14496235580) (lf 16846250203) (lf 16846250203))) (node (node (lf 1224996691971784712) (lf 7600977371862391160848) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 33539064504349) (lf 1080983764853276756) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135028616763637916) (lf 97863783038988) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3211529) (lf 990902975944425546) (lf 3211529) (lf 3211529))) (node (node (lf 14564139145) (lf 8043699236229295472668) (lf 14564139145) (lf 14564139145)) (node (lf 8486466157489704943750) (lf 972882532805312532) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257865) (lf 108861583835156) (lf 15638257865) (lf 15638257865)) (lf 3178821)) (node (node (lf 4362346525) (lf 837765193840148526) (lf 4362346525) (lf 4362346525)) (node (lf 121509793849541) (lf 14966161468) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007157) (lf 882803388063383602) (lf 2007157) (lf 2007157)) (lf 3228021))) (node (node (node (lf 40134926016521) (lf 1135017065582231619) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416622771) (lf 8043681241621995257920) (lf 12416622771) (lf 12416622771)) (node (lf 1777879) (lf 1098953083654209544) (lf 1777879) (lf 1777879)) (node (lf 1153060609606975708) (lf 108864805060676) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161207443) (lf 981870486713860124) (lf 14161207443) (lf 14161207443)) (node (lf 1564847) (lf 882810539452432392) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 1044942872669356044) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 8117540285406610391122) (lf 3293461) (lf 3293461))) (node (node (lf 12550643867) (lf 918833285130780712) (lf 12550643867) (lf 12550643867)) (node (lf 128106595147973) (lf 1044940128051331110) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930637) (lf 9002983966861419020308) (lf 68727060930637) (lf 68727060930637)) (lf 3342667)) (node (node (lf 1368103) (lf 7084369478396991160372) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 1004423676470984774) (lf 1728595) (lf 1728595)) (node (lf 7986896983) (lf 134152364916786) (lf 7986896983) (lf 7986896983)) (lf 864770297587589136)))) (node (node (node (node (lf 155659) (lf 927848737299611694) (lf 155659) (lf 155659)) (node (lf 1433647) (lf 9298059832039456702516) (lf 1433647) (lf 1433647)) (node (lf 64327403610195) (lf 127556167499880) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248985305) (lf 111063023042616) (lf 17248985305) (lf 17248985305))) (node (node (lf 15944059559941) (lf 702640712344371216) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653869361651925142) (lf 9298122889031309770816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 127552476479496) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 945863681135755332) (lf 2023647) (lf 2023647))) (node (node (lf 12147925125) (lf 7379517370382741323804) (lf 12147925125) (lf 12147925125)) (node (lf 1613893) (lf 122607894986764) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 91269397528596) (lf 15638241477) (lf 15638241477)) (lf 3309867)) (node (node (lf 121506840682645) (lf 981890277923356712) (lf 121506840682645) (lf 121506840682645)) (node (lf 99740291233316286277107722) (lf 882810542271004722) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911023) (lf 115459861659686) (lf 16040911023) (lf 16040911023)) (lf 3440993))) (node (node (node (lf 4630618117) (lf 107214866645050) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 864791189650931766) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 7969660047360073564168) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615707) (lf 990899676335603772) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745222795) (lf 9297996761853464100880) (lf 11745222795) (lf 11745222795)) (node (lf 1531963) (lf 9298140907827865796680) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 81367887151116) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 134153707094086) (lf 3162371) (lf 3162371))) (node (node (lf 12416376969) (lf 7896071240443822080028) (lf 12416376969) (lf 12416376969)) (node (lf 98531217785703672605851654) (lf 860285395295158292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 9932603412) (lf 16577781927) (lf 16577781927)) (lf 3440955)) (node (node (lf 1826977) (lf 131948912214056) (lf 1826977) (lf 1826977)) (node (lf 51132458688581) (lf 1004418177973239864) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255332403) (lf 13556596778) (lf 8255332403) (lf 8255332403)) (lf 3195245))) (node (node (node (lf 11208302727) (lf 981890277923381312) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376620322962) (lf 8855337977568157040698) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9076798002144061571270) (lf 7231952413996934955016) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 16375513148) (lf 2072701) (lf 2072701))) (node (node (lf 1204243) (lf 8855355968876922372112) (lf 1204243) (lf 1204243)) (node (lf 68723839311925) (lf 122608834625599) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827023) (lf 107756703416332) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 127557442535506) (lf 3326217) (lf 3326217))) (node (node (lf 972878684649324680) (lf 1080949679992766492) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 40136939708425) (lf 105014500868134) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080992019110461640) (lf 118757188632596) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3293509)) (node (node (lf 532513) (lf 8043645202929371578414) (lf 532513) (lf 532513)) (node (lf 120960038027460) (lf 1004411581708681284) (lf 120960038027460) (lf 120960038027460)) (node (lf 13724936101522781798484) (lf 7305793456577180106802) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3252619))) (node (node (node (lf 9740205152083120300036) (lf 963882483530252364) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16443154611) (lf 918839882737614912) (lf 16443154611) (lf 16443154611)) (node (lf 12765696388745191374922) (lf 7969876220142187741192) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1056891) (lf 891820485607211076) (lf 1056891) (lf 1056891))) (node (node (lf 7748434236364146507923) (lf 6862972507520915324956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11806208975238779568160) (lf 12818907144) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925349) (lf 13556596748) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 9003002015344788996178) (lf 3359007) (lf 3359007))) (node (node (lf 12550627467) (lf 837769590141796392) (lf 12550627467) (lf 12550627467)) (node (lf 128106595147913) (lf 1099000915765919782) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429788191944845590604) (lf 1098959680724369428) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3490127)) (node (node (lf 88859811120682653817520134) (lf 7527109350565335220276) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033483997203) (lf 14094426194) (lf 50033483997203) (lf 50033483997203)) (node (lf 7986667575) (lf 990889781804892210) (lf 7986667575) (lf 7986667575)) (lf 864776894657355804)))) (node (node (node (node (lf 1204357) (lf 900827139937992756) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594819598) (lf 9298086853637220974644) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995624981) (lf 666607512983797768) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443449529) (lf 120958627840056) (lf 16443449529) (lf 16443449529))) (node (node (lf 9887797112474236461066) (lf 1080943082922639376) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 35737953558581) (lf 7600977402648716738632) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241869853) (lf 8117513223126915891208) (lf 6241869853) (lf 6241869853)) (node (lf 2105473) (lf 972885278900027460) (lf 2105473) (lf 2105473))) (node (node (lf 5838921751) (lf 9297978754052024352796) (lf 5838921751) (lf 5838921751)) (node (lf 97926681079912863791333380) (lf 122608700391436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876165) (lf 6789203541226405904404) (lf 1876165) (lf 1876165)) (lf 3162419)) (node (node (lf 120956816408724) (lf 109956800512040) (lf 120956816408724) (lf 120956816408724)) (node (lf 113813212455051) (lf 1004418177570586674) (lf 113813212455051) (lf 113813212455051)) (node (lf 70926084186217) (lf 134151559610406) (lf 70926084186217) (lf 70926084186217)) (lf 3539297))) (node (node (node (lf 13221568645) (lf 900827140743299136) (lf 13221568645) (lf 13221568645)) (node (lf 92487031319406406334308386) (lf 9298059833138968330294) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1761367) (lf 9002677715489687502856) (lf 1761367) (lf 1761367)) (node (lf 8255266907) (lf 909835981346619452) (lf 8255266907) (lf 8255266907))) (node (node (lf 13892968591) (lf 864770298930003984) (lf 13892968591) (lf 13892968591)) (node (lf 138001260109979) (lf 963882476215369804) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053766861) (lf 91263491948556) (lf 139103053766861) (lf 139103053766861)) (node (lf 3227907) (lf 9003056051943247773766) (lf 3227907) (lf 3227907))) (node (node (lf 12416458901) (lf 7527172387765978988572) (lf 12416458901) (lf 12416458901)) (node (lf 127007486189767) (lf 105013293056020) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454243881) (lf 7305793440084505690132) (lf 62129454243881) (lf 62129454243881)) (lf 3350935)) (node (node (lf 1826971) (lf 1135039055815114792) (lf 1826971) (lf 1826971)) (node (lf 51132458688525) (lf 122608700391484) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443662547) (lf 884778) (lf 16443662547) (lf 16443662547)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 1080971125838446656) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864371) (lf 9298086856935755857978) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 882780298319200264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68726792364093) (lf 990910671452045372) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3422740499) (lf 819740897712603164) (lf 3422740499) (lf 3422740499)) (node (lf 1564735) (lf 860278797419986952) (lf 1564735) (lf 1564735)) (node (lf 193522637176864) (lf 120952453562380) (lf 193522637176864) (lf 193522637176864)) (node (lf 3293453) (lf 14496399448) (lf 3293453) (lf 3293453))) (node (node (lf 1946378259) (lf 810743593928343592) (lf 1946378259) (lf 1946378259)) (node (lf 57730333745221) (lf 105014501015590) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742763) (lf 134150351650836) (lf 7315742763) (lf 7315742763)) (lf 3260743)) (node (node (lf 1319057) (lf 900815588623450158) (lf 1319057) (lf 1319057)) (node (lf 1504262753983479822) (lf 1004421477313478724) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 112434676543674628493180980) (lf 8560181060790966075442) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3391869))) (node (node (node (lf 13490004101) (lf 117660831105108) (lf 13490004101) (lf 13490004101)) (node (lf 16443154581) (lf 9298077853035035983936) (lf 16443154581) (lf 16443154581)) (node (lf 121510733439179) (lf 9002893888271801679880) (lf 121510733439179) (lf 121510733439179)) (node (lf 974959) (lf 8117477227315245695044) (lf 974959) (lf 974959))) (node (node (lf 29139004465157) (lf 9297942725255005323292) (lf 29139004465157) (lf 29139004465157)) (node (lf 11806492703664705568800) (lf 1044940126038065160) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990887) (lf 1098989367538040844) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 9003002018643323879512) (lf 3522847) (lf 3522847))) (node (node (lf 1286173) (lf 1080963973643681832) (lf 1286173) (lf 1286173)) (node (lf 128107668906121) (lf 12818284586) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584211047) (lf 101166210285606) (lf 7584211047) (lf 7584211047)) (lf 3342675)) (node (node (lf 126456052433063) (lf 7379562419573154644020) (lf 126456052433063) (lf 126456052433063)) (node (lf 63228026183699) (lf 15570821224) (lf 63228026183699) (lf 63228026183699)) (node (lf 2023607) (lf 945857082320977976) (lf 2023607) (lf 2023607)) (lf 85767544659996)))) (node (node (node (node (lf 1597575) (lf 963877534721294388) (lf 1597575) (lf 1597575)) (node (lf 1581231) (lf 8855401024664405458996) (lf 1581231) (lf 1581231)) (node (lf 51133264076869) (lf 9126903816) (lf 51133264076869) (lf 51133264076869)) (node (lf 15638143161) (lf 8117513249515194957880) (lf 15638143161) (lf 15638143161))) (node (node (lf 1140973579) (lf 783705505637187600) (lf 1140973579) (lf 1140973579)) (node (lf 1405154423445291048) (lf 9298077857433082495048) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 68725718605901) (lf 972852293551194120) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056881) (lf 9003002007648207601732) (lf 1056881) (lf 1056881))) (node (node (lf 1761431) (lf 7600896313666168111132) (lf 1761431) (lf 1761431)) (node (lf 918844288368394372) (lf 122609640030220) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274535) (lf 7969795161945964691476) (lf 7047274535) (lf 7047274535)) (lf 3309875)) (node (node (lf 221207) (lf 112155823800360) (lf 221207) (lf 221207)) (node (lf 129207314800843) (lf 122607492759602) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200706664) (lf 101159096746026) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3260771))) (node (node (node (lf 1105927) (lf 927847081589604387) (lf 1105927) (lf 1105927)) (node (lf 100617462112403) (lf 7379562422871689527354) (lf 100617462112403) (lf 100617462112403)) (node (lf 48934106488855) (lf 74774038790152) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980599003) (lf 13556596796) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143082815497) (lf 9298023783451228373008) (lf 18143082815497) (lf 18143082815497)) (node (lf 137451705688218) (lf 8855401037858544992332) (lf 137451705688218) (lf 137451705688218)) (node (lf 138553297944780) (lf 107756703268876) (lf 138553297944780) (lf 138553297944780)) (node (lf 3318163) (lf 134153975529546) (lf 3318163) (lf 3318163))) (node (node (lf 14564139157) (lf 9298059818845317169180) (lf 14564139157) (lf 14564139157)) (node (lf 8486466157489772093634) (lf 1004411578487455764) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282160193960349040712) (lf 8117450179329202356244) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3473729)) (node (node (lf 1564815) (lf 9297969756748374245422) (lf 1564815) (lf 1564815)) (node (lf 59928551661581) (lf 122609640030268) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315731) (lf 134148204101674) (lf 16846315731) (lf 16846315731)) (lf 3506545))) (node (node (node (lf 1122313) (lf 918844288233209928) (lf 1122313) (lf 1122313)) (node (lf 33538930286613) (lf 7527172407557188288576) (lf 33538930286613) (lf 33538930286613)) (node (lf 5973385289) (lf 972852292208787464) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245789) (lf 120953527566396) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10403094675) (lf 918820090991149084) (lf 10403094675) (lf 10403094675)) (node (lf 516143) (lf 1004400582565707784) (lf 516143) (lf 516143)) (node (lf 942181) (lf 909834881834975244) (lf 942181) (lf 942181)) (node (lf 3490065) (lf 134155183489116) (lf 3490065) (lf 3490065))) (node (node (lf 6107127827) (lf 95663149137960) (lf 6107127827) (lf 6107127827)) (node (lf 12101460469257547055112) (lf 14966636582) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16846250187) (lf 945837292856688660) (lf 16846250187) (lf 16846250187)) (lf 3457353)) (node (node (lf 417827) (lf 963865983540953134) (lf 417827) (lf 417827)) (node (lf 999912930287337614) (lf 1099000917779185732) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549861) (lf 118759201898546) (lf 16980549861) (lf 16980549861)) (lf 3383707))) (node (node (node (lf 2885787659) (lf 981902379597906006) (lf 2885787659) (lf 2885787659)) (node (lf 93696104730989123407855638) (lf 8855365002464456196160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 8560181037701221892104) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 118760409858116) (lf 2105583) (lf 2105583))) (node (node (lf 10182981059645553156114) (lf 7527082315773431414812) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 565315) (lf 122605478772748) (lf 565315) (lf 565315)) (node (lf 1089999768121016514) (lf 15570108428) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3309863)) (node (node (lf 33537050976269) (lf 102260219002920) (lf 33537050976269) (lf 33537050976269)) (node (lf 8560262138234951729288) (lf 122609640030250) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449731119) (lf 972868784883204134) (lf 7449731119) (lf 7449731119)) (lf 3424599)) (node (node (lf 57728185999399) (lf 7896071253637961613364) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410953375891) (lf 16376389748) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577650871) (lf 107764488110136) (lf 16577650871) (lf 16577650871)) (lf 107215269134376))))))
set_option maxRecDepth 524288 in
private def p25075 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c2a1806d0f521b363c486cc9f8304741484fbf8a4e07da7dec2e103b20bea7ddc0a3042d0afe17182be9f730b8c32082be9d63059c0ca4e698a0a150a684c58f0b1613fa679c1dd00fe082a66fccdf1d2a0d547344cdf86b60d3c75843af99be0ebc67283b11a110ebe66f8cf3075e33a267ac35b0a0a0c62679c3b519bf33d467983bb19bd3ede7a686d09f6b1a1433d86289f671a6432d4f3b823e114a74ec3030ab63cec7d543b7876e0ecc74e4fb1805e3ea27d7c1a70362052a7d6c2e30b6a16e415d4fab83ba020c1054fa98a120c6a789c3bf0a12155c17f81dd00fe00bc105870706351d3e3c4874e994f069c0d88150992f145c3cec03d03c91b9e3c486e68e27168c2d086948e171d44374c7370dd11bf664b8ca7083231c236ec3bb077a308a326c4f509ee19322f4c5311e2507ce07c818882ab1a2c34381f30439044e0e6869f0af60b7c05182af0f161e443ef87bd0dde1c4c3ee86dd0f76085410b80c5018e166c2ce851f008a01fc01385570a02082c387870b0f121f3c35e879d0dfa004427581ef022617a40d2867902aa18b415f42158af60b7c051821485e71a741794fa78d3e135a7d2c2771f2d3e8e28386530add3e8638b86e29f3f3dcc35286949f3b0c2426784cd068d186e304861b0d293e6e04182088e2f1f4c38b4f9984e63e5e01c81e49f2b075c7c9c0ad0199054e0a98e850a163b920a9c5070a123a1a0a7c14f0352054a7c8c0ed081109fe16e827e9f1f1b1c3a44f5f85b23d7a7c6c02b062d3e2e0ee81df1b393e261418f129f0f39fc1df8cfa9f0b1ce47c1c7df0e253e060d68f7f837e03320c3c4d7030e3df63c68f7b8fb21baa7bcc11f02a13dde34f857907b23dd62ce86b58d6a1daa7b9c63d0c7613fa7b8cf731d0a3dc47394f739ee60ecc1d88d009ee73af41df8cee9ee30ee41d88ce09edf15ec2ce43e1899e02dc1f04f6d98d632441df8c1e9ed73dac74283bd1a013dae1dd83c119c13da667e8edd077e3a027b3c1cf1ebe3d9626b8f638e821e4e3ca87929ec30b7414d8f5f839e0bda7aec2dd03d215ec10b81a305013d6e31c816105653d6617186491eaf160434a41998b8603b41254197832e069c0cc4f4389d63d0c2b74f5584ba10c47a9c0d302053d46290804906611b1e3ea86c69e9f011c036462b8c821a52313c62b0cfa189a7a4c651078215ba7a1c7ad0fa61e627a0c5570ad53cce329856c9e6307440a64f2b862e3c362b78ce78e961ec63e787b099bb194c2eb470799ba1c1a35dc6bb0f92175a66ec7d30e8d330e00d801500f532fe09a8129038132e6285803108620c6a657c41d01aa040a656c1c9034a135437787df0f151b963db86e48ec31d843e986d08c1b180430686948eb318fc24447558c0e186434a42898a4e0a242b8c05703f515b62b884dd0ad91d4e09b812b03811c6e183837106451bee32482ba800f001c00286fa81bb037c06e81c0800300040138d0087c316441f0466d899e16441f2431f860e0c7a335c66b0cf619b2380c2711e191bee2d582388d87133c1f040658d861c02004c7890eb1000605180a5013a009c0148001001232cc0138517004a079413b8d0280130274052806300ca028c7a08001075a009c014850719ce00246568caf0aae3d24329856f0d733ccc38340098012330235ac7df0f7113f63e987608003000427e46b1860e0c9227ec02b004e00a40128cb119d609dc106c51503c907b6358875280130834669400180ca018c01580270052009458b8b15196232fc6678f490e121c2c35a86b90df61d5438d8f4319863cc47a78f2b001233740e880011972016c2988f1309fa04740e04001800e000428f81ec9e9f00a4013802b196232fc667870b0d721c6c7a18cc301c23cc401281109e87001c002825b1e853d060128f41060e145c1924f2d860e3cb27a6c7d30e0d3d2e01081109e93001c001855704113d1e08f81c08e531b0c39447758d761dd2004c00900023c9e28e832e841b145c012850303ca09441368f27041a331a793c503060e009400380030aae194c10487070d621eb42b783ad064908361588f27041a3d162a187a78d6a1e9a673c0a319cd3d0e15885ab0475339e0138cc1004a009c0158ce703ca09440148007000a000c6598d0119a609dc13685571a06331410485ab05621c3411d871d8d761c727a0c0270056338279fc6b50ea93cf618383229e770e3479cc6bf0e1d3cde2b78f358ec23cce3e987ac9e6332c41368cc29e5f1f5437d4f2d8a260c92795cce703c93ca61b38cec8ecb038408846bf8d7e1d9238cc6fb0faa1c22106c7190e12001c00280030476139c10646f98fa61be2793c4e509c6001c002800304760834792c71b1e471f3c3854f218a3e150a78fc0e30221339e288851719cd3c760648f1b8f223c663de86dc9e2f049409080228237046c08c80229e2b028c0634f1380b607ea788c4cb07260f8217ac2d905e909a61348f0f81c2092a786c0e11e1716e41254f0983a204740a84f07877e389a27ec16702ca13f2782cf051e0e370c12d8e1c9e0f09841298de69e0b37246fa82571c9d397e21584131c41335e66b8cdb077a397a66bc3bf0776335a63dc34d06b60d5c63d4f038d0619ec15f44fd81c2008c27e824c9e03103420f8d5a862b0bfc21383149dff3bfc68383bd1de93bfe1df83bb1a09) (q (ReplayFast.packedGroup 6 0x135a82fc1c720bb1a8417a505b814a0bd406390598dbe1d0282bc6a305e9415601a81e4a0a73df40c550518d463d9417a504f814a0f5a826c7bb0b39412e0c58f7d09ad41262bc832907b11f063a187c0a08f1abc3a35045806a3eea821d03b09b141067d4807aa07f056c3178ff0a07b135c81dc7930f7d40e63b586daa06f149c7eb5035818e3e342ce50338c5e11ca818c1b902a140be32e902d8f6e1e327fbcfab1fdf3c6c0634fc38e9e1bd27e0c0391f7714440f24fb187a20f2c1c984c29f53012c02681c09f371af437a4f1d9e3a3eaa3cfc1a50f3d3e3637087c09ed7142c80944eb8f4213aa7b4c5850b493d9e19a84549ec302940634f578d3612bc26a4f558f76166a399c7330f2d3d2607685c304993cae009801d02213c9e32d85070cb9044e17181128e2307743884f1585fe3caa74ec2e51f8133d61aa8fc2830f07240c347e39a223fba3f0c5071e911f7e16c8f668fbb3dac7b447d989963fda1dbc3b9076d1f5e1df8fb08fab00ac67a47d38c7a3d5a3e8c0831d390c9618583248f9f0b7c7dd42f385b20bca3e4c2ff1f511ef617f8f8c8f2b156c7cd478986023c9a3c3c6a31ec108d60188f5483bf077c11a42f785b20bda103c1dd040d082e0ee820a84130774104439186060e423a2c1cb1e290cc6180833085030b7414041ef83b607ba10bc2df042d0e36181838c8477077c11d423783be08da178c2d905e10bbe16c82ee862f0bfc18b431580620c52189c2ff06250c6e17f831a87f30c141fc432f86020cba199c30106651bce3a286f28e871d143a147338e8a1cca38ac7450e291b863a286e0834b1e540d2476f8f2a1dba39bc7950f0d1b7e3ca86de80231cdc00846d98e6e1b62367c7370d9d1af63c486bc8daf1e2436b47bb8f7a1eea3b6c7bd0ed91d7e3de875e8e0b1ef4382477b8fa21dea3bfc7d10efd1d763e8875c8f6f1f643eb47858fb21e123bcc7d90ef11da63ec87688e5b1f64396479b8fbe1e6a360c7df0d811e0e3ef87828ed71f7c3b5472b8fbe1caa390c7df0e411e863db87c88e6b1edc39a47278f6e1c9a3b1c7cf0ec51b4e3e786d28f031f543c046f78fa61bda357c7d30d5d1dce3e987728cf31f8433c479f8fc619e23cdc7dd0cf113ae3cf84ea8f331e6c27546f78f3213aa37ac7a109d5069637a81a48de71bdc0d246ef8de60692360c6ef0349004636080108d7b1af400846b78d6e0042359c6b300211abe35780108dd7072426b878d0fb21bac0ac81890fae18c432d878b0fbe1cac12e82b2a0570f441d4500380761ac2159c2db05650ad616d82b4871f0c0c1c743fb860a0fea780c4271e013f7e0e7900286470c1c191475989961d627e3c2e11f8d3f761838fde9e77133479d4fcb85c63f2a7dec30d1fb90aa61548fbc9f1314c47c44fab839a3e9a7afc6a31ebd05562ad8faa816702cc0aa4f918b863e4265cc2ff19713d6e16d8f5a9ea30c047a850298a1e1c6a37dc2e30df50876173821c87cb133c1f24321860e0c82242c4cb09090eae18583aa874b0c2c1d243a386160e8a1efc4cf07bd0f7626783dc87c7133c1f1428d85ca0a32148c2e505210a4e172829288030c3420042bb85c60aea15cc2e305711026186840888070c34201434586120d1222bc4cd08ad1156266845488a71334229428f85ca0a3a1a3c309068d0d0e1848342867f0c2419f434186120d021d3c30b074d0ea618583a8880f0c34203444f899a113a228c4cd08a10bee17082fa891b132c246448989961222243c4cb090d122e265848aa0170c248055027854e40126c5c4651b153f561868fd49f4b14547d2502580763cb2811c5e903f6149c1bf46f18de20692810c0310631407e01880d5020640763858318a03703547f447038fa21c0a391c7d10e4540660fa81f7002613b40f2501783a240560b38190a0271754808c319201f1d3c3e54d1381a63fa2686cd0d1a25403637387ca8a5f14bc2938622a017016c2988346a01302cc057802286330bfc18c500789f2007c0fc500585ca17dc08e828ea0071a8c26a4f0382de3c0a6c3cc310b493446688840f0852109469d4d3d85864002688cd11083a106469e4d119ab210c47444405861a1012686cd0d1a2210c46c34d0d883a1064686500189523f8a6c5c11f1b153ffe0e382c31ffb05640c44ffb883a3a2a7fcc431083a3a327fbc171015207027fac1c90f2e0624376c7450dd93f8e0e78fe29fe7058431c8ff187d211ca630c1d702910c8e01b83229863160c2c084fe85170b9408e828a984b2a1c54683e91521305e6128c310306061460b4c31986205fc6104c25984a306c0c08c6099ef0ec41df8cf69fdf351474c84111d213fb66b58e9f08363bba7f5c67d0d0a198a7f4c2ff006204043858318880b170c2024fe782ca06426ccc6a70cc9362e26685fb06761152689cd131b32106c6c54fe5969a302420d8bde880b03b42024fe38d4613547b182f488e3056c1f48470857b0b8c15e47a3834e06c40a447118aae01fc27582090f461cdc3884325878e0c927f0c1af037a05227efc03d06493f7607184069fb7093c0118fd982de0afa7ebc04f03f53f5626584cd08013f4e297852b0d2908e60ef82389fa3104420d8c6e9f9f07440a44fcd861a038c2024fcb8c820af27e4c55703ba3d0a7abc6a71ead3f1e35482fa9f8b0c342024fc38a3a) (ReplayFast.packedGroup 6 0x135a8bac0d301f545ce007823a8e3f034c018871e80cb01943a85171859629128b7c6af0dc545b60ab8794a2d71f0c2e8516985c60b948b4512184ce448286fc2e305ca09b486f51698b7209bc12451678636339c2b551658aae15bc165815499bb10742d48cdc8fc3155c3f0516387023cf28b0c0810719457e2ab8b82a2bb0b9c1708f81179b16941164ae795ce0d545e65147a282447638786d722852b5e8a386930d06169456b911d22b70b9c1708f81045945662db8fc4a2af0ac45bd51559f1e0c62004c0090de9454e101802b0ea21b3c03647078e0e0c5a575c34d06b62baa8a8c6cd1e9d453e23b8400a29b10c4689514b8d9a01b23ccc7990a8545262ab86f6a28f451c56b4b5589ea0e9a3bac50304ba2d523abc7750ead3cfe79f86b296ab16ac5aa514785ca0b9c7df502986d20c8a806c50f20052db602883448107020c2ad838e96d3020404c4b5785860b4452d4b55885217525a8c2e305ca2d3e07685c3049d0c861ba803706412c9e01d90289603040480685d495af451c5938b0115ae1a2c1718683035a06d45b48b5703222d3c0bf914b22922d5413a826716da19945a88653056224928a5cb5716d22b5c34582e30d060b8448c82b116a209bc5b686650ca624d28a4cb5715ae1a2c171868322960a6c46c82b1058a2d448a488eaa2972d5c56b868b05c61a0c172890d05620b145a88917229309bc332514795ae1a2c171868305ca0b8413b827304da2db45aa8b5116ae2da43328b4f0ca60ac451489830536292a8a2c5b9049127d616189f4a28701fc04c5141856244fe2ab8cf2a27b23ec47c82c5121544ee1aa851d008e0cc289cc44b1f9944de225836b226b14941a251338b62036c1fc51318a2644b61b983228e3f08e438f86e7020144961ba9124a25716ac2ea512792d20a6c4fe51258a1e0c8a5b3c5b71f792b5e0dd81ad15ae3e9428a81e5006a05245acc1bb035a449256bcc9716b2449c341869116da44ac5938431225a44c45b38621028e11a456b835b140d44c60dd81ad225f187c2889055029544b689581bb0d0606b434886230a22079401a8148a25700e40f291298a221a0c34891290c45449e341869122422d448938b6d04ba095c5938b551f321444894c13f0c41449e8908b51037606b47d28515164e079412a803516aa449630b814aa24700d4106512185c60b94124824709e2447e00b81e4a23b0b94173911b809e07d288cc57b0b350bce16782f2a22f445c4fb82c513d9445e16482cf147d1c8616281170bde08c414b827f05e61c8439c509b8b82426a32ec6310cb944560d080c6a22702141e550e5839a029487284d8a22305cc3258488a1b71a6c86d510f815202ac011510d80ea01c4011510ba0b20bda884c1590c620aca883c69b092a135a882c6a32201440e0e690aea203073426c50ff8bde045c140472f8e461cba829c4af136108fe78b8023047e0a3a763d05309a932d60c181851969058e0b181909cef0ebc1db8e77077e3b1a073c0eb01ce070287ecec31a0e0ecc74b50fb8a7a0d8287cc4ab095a124c4a94eff9dfe3a4a87bc4ab095a12944a850f585c6059c0e050f382ce0afa86ac591016e0f8a847c11721a91cb6396873aa0af073c82b4f5582ce3f2a25ac4b50ace1a640e4908f1eaa40ba84fc699039a129c84f50ed812243b2878c1c50d3e12a484f50ef814a43b60e2908f21d73c6c06250e9808a07ba873c1c9211d40b6253902ca1cb0f5c3b6c76d0f21438e1188f5aa1c308c415950df81c2091a86ec12708a940b67d9902d1f55436e26a90d9a05a196a817c69b205d435e186830b090d43562f7827ea1a705b40e050d1a072031a245c48b03661b0a7aac7910cea3d52375c4af0dd5433e08f8f668f331e9c3cc415d82ba0aca866c09521971b643a841578d7a1c3a079c0f302ad43263d38748a13b0b8c84e50c780663ea401150c59cba34cc2188e2ca18740b426a50c1806e0c7a85fc173057d10ee39b815b0c5e069421d8472a17b04740a650bb82e60af285cc77f0f1d42de0e88eb0a16b05a485850b38f0a1e32858c1d1032942be05280c4a11b056484650ad82c60594011508d85964232855c5b71f9942a629e80672069429e0b38fb8a14b0c9c1ec50a38cfa1a1433447b58db21ed2850c1971f4a19aa84fcf6f1f55427632282bd213716f434a50998e821e4c26c5097805e026284ac649057d41c61689070a1271e3c3ae836085b70b2c16d509181460312847c4af0d36135a7b7c7910f763c643c58f83014615ec7b787cf0402031a83ec2d120f9423631882b4a117144c79e4f47899a3d1a844c69d05ea1974843c7b70e751d7e3af8790a0f7042c83d5085839e4142821d0430b351ebe3d387aea1073c6c26c50818372052283fc0a707b141f60e384af20a117b6325848c82af055c0c4457d8bde045c22342db8c62056416d84af0d3607243c5878d0e563dec3db82b5056606240c5865d0cb63c9c03f85570b56034c048856b0f5a3d3438b86f7041208e42f6857d0f35413e08e828e8fb715e482746ed8dda1f6a83dc107004541e60d581b9029541de2939075809e07e2817d02f09ad41ce29381f8a0e31a7417a506f82d2122a836c57907ad41ae03380c6a0d314c41a2506783660332832c15b0946418e31784748b3f0e4c1f045998b3e19c42cc50618392))) (q (ReplayFast.packedGroup 6 0xc643a886cf0dd22d741018af496bb00b47a78af595ea448c9008251177e2e5c0bf8f528b9f14542e74b5b84d60a0e34481b70b720a0c594c2bf049127a689389e8959b2b345948b5d01e213342658b6116b610c47f28b6316dd2d6e26684cb16b62f545b1c4031faa005c00e84f709e247d40f24b61837a133434784cb16c22d6c5ea830d1f22100c7ea828f003a463a5b0c0f1037a133434784cb08623f945b7830d1f223f547f0828f09ee3f5a5aecb29235e2fc2594cacd0836107406a841117be2f5c5a9861716512d4e9009123176e2e4412885b116fa2c5c8f18bda959b145c566912d01e22d4c0de81af172605325a9cacd225a2ffc2148bf2959b2b340788b0397263f82567c0291e9d2b360788acf17fe10745818c05159a2d92581c0f10d121a040d781b70996064456cc66509852b3e078842f082e2dbc6048acd9faa13dc8fb8fe08ddf145c01e91628b9f09d40f2451b837a06bc0a544db8a2e00f48f744c597c21334267900b16bd0fee1a48f3c820309d489140418a32147c28e804115b23e748fc40418082116402f81bd035e46fc078814a80df0a0c125801d2311010629a83f30a3a147c03791df159e2f3c1ad802b02022b3428d84db09ca138c265843104ba0c643a387510e9a1d2c3b986e90d9e1e843d886ef238a2d8406a83f901fa0fec0bb815b008214dc2e7864f09462f9c26283ad0ad62daa377c4cd099e2f8a037c51d0a3e2d8c30b8b02808301bc03681c5008601043778446960714d41f9805f16512b3e080879d84a2325a080c51d0a3e14d4080879d16c6051c56c83f30052147428f8b5323be14643ce8b63159e2f3c8098b5d02022ee48fb8b611a261ecc3738caf160547de64b84cd0996100c00e91f5854607ea689cb531a25404e26684cf06ca0cfa689cacf179e00f428b851d0a3e477c3ce8b6309c63f7479e83ad06ca2ee47d18b6a972709d464b4b538a3a147c3ce8b630c2e0402567c51d0a3e46fc5678431083647dc8ef4acfa37e147428f84db099a133c5788acf2016344c5a991c520362d82567d1bf0062136c080851d0a3e2b3c8ef8af106321d1c38b84e50a322d748098d13172616e4135824b003a07ea809c27b05062e4c0698238959f147428f879d16c60404567835b028e2b62567d1bf0062136c2729012959b13342678acf20162b323cec51d0a3e1e748ef845923e91e7628e851f0f3a47de8d78b608f3b47ec8fb85130f3947ee13a8100a3ef2f3c1ab91f709b614d480d83f2a3ef147428f91fb23ee477a8fdc53508520fca8fbc51d0a3e14d48d78b6108220fca080c53502020fca5f1cb9320162d4a080c1bd035e0404078814c96c313342678b6120162f8a8dfc53507e5040629a83f302022ca60788fe0820347dc8e2851d237e2f8c09e8b2923fa47ec06a851f02021b9c3e591ff23be480628a826f20a947fe26d84e50ba947f628e851f083610745e7913123bd47ee28f851d0a6a0fcc0168b02a3f314745f051f7a3ee06f4347828f0a3a147c28c8fe1237e3f5c5ae51f78a6a2bb607883f295b313342678aed20162b628fac5c723e71a0434785350c412c0e26684cf160547c61a8834d17ad47be1b28f3c9e3b073478e514983ba14048a451ed81c209b412684f103c947ae0c28098a1930afc8ea4e69a19239a28f4d0c9062d479e28b8f9896d71334267851f0a3a2daa865c31b219602628ecd1d90e9147961ad87bc87e72d0c7d283f31685478e158919a97d305dc2614b6b97d2402c5b551e18cca0434261515386b6454a578c35b069a0d5c5f08af1237e2fca8edc1cf0d460bdc7b18fde97cb432c18b43f78d5e0fdc37b4b29899a133c28f851d1652402c59f43f397ca1a043478620865b0fcc19686aea37f133426791bea10702940e69083018d2f3e26684cf0a3e14745ad900b179d2f96340868f23b52d8e26684cf16c6402c5f251df899a133c5b7900b17d54776070824ca3b704fc3114be7899a133c28f851d16ca402c5f351d98f4e14fa8ebc2b102a947562dc80e104e209328e9d14321961f223b1c6b70ec60e32377c77f0ddd3e760288f9c8d771aec3a651d187660c6a8c0d1810ea1473e2658951092e2b228e6c6890d0219a28e5c5b90499472601680d5060a106c8dd87d6a38f1c0415e51c5899a132c58c51c38b7217928e0c1af036e06528dfc36d235546f60e491b509ad46ee38580fc8f031e043a451b9a09a0bda8dbc69f1f5646d681d859ca10f1b4c35b504da09a1cfa179c1cf0d4618bc24a82cf05e6421c32d51b38ea21b3c7a751b1899a132c8d651af8b6e3f528d6c0e308052c661868f9096072c648058b02a35701441a051a992a2469e24a894ca17f192c85f40078a161f0c3e587170e9e001c18c51678a12459a834c05b20d1469635586288c571a9c31551a381a616ac12e81011f433e8411d51a1a19215028cfc3570a0a07fc2a15067834e419a8cec5272311466e11d8f25227d46662928342a32f1b9436a51958d5618848c9c68d0b4932be132817f195d464631f8484a31f13dc0fd409581020ee404a518d897e05a4264438d810215541c6518b84ca33740bf87cb0dce32ba8c4c28303f5461e28f90e8a30b14741aa8542871b0ee41c651838506092a8c0c6e9020145fe1df8316a2fb021c15f517b867e0d1c0288382a2f305bc15c51778d46) (q (ReplayFast.packedGroup 6 0x40ee81d8598a13342647af50438d3e410a913c1cf244b1a8c26c8f6320ad488e2f08622a4431784312521f835206e4066508d86120c1c1bd50518c5e056c25184728e67439c399908ca0970afc82882ba9cf312ac26b4e77911222fa1dbc1cd20950ebe1d78e77076e0f041de8e78a0970244256904aa43b22fc16988a0809301240f75215859e4852444c88911160b2c455521b858e0b2449a4889858a0b444445219892a24c290bc1cf09b148561648a488cb31edc32c40c18182135a867c465219d484e0768406a42304347e7520fa41e0b3c1688886a41f224416688a6a41b0b1c51f465d895e19723afc75f06c1482e24b8a728d8f1b1c4a59209858a2472363c6c70586295252bc2c314ad481e162891aa05f159c8175205815a0f7a901ca0f092a282a8ffd1ff06ae0d7462b51ff9c620d6463151fd9cb238b41ad8c5e9917322c73f834f1d4d3b566458e7f06b63b528fdc529067d371612c8dc4a3f32a5449982cb149134866fd8d2104ba37026a5cd4b1aaa0ec469c51f7926a125c549492585820b341678924a3eb15741d34eb59d6a0d3c74d51f180aa0d0a8f7c231211d47ae256899ea3cb11941a351b3823646cc01151e386160c1c1e44cad892e056c65651df895a061a8bdd17b06f147460f490fea0ff0ca483f84d8a37f148c2a7507f8eda41fa8d9c10902913e3e2538f8ea177091485d4125851e0a3409281f88ddb12cc37651a182b20b1c0f950d3847a0af25aec58d16b9390e12282bc9c67390c8698e329abf357c2068d4281370a5c04d444f861a0c24227519f861a170c27f5199861e0f2a0b0c63902c211ca8c7c169080d462e0e4888aa30f173407c8434a2df0f04671412388aa048c22751639f8a1232861ced51cfe0d3475346ed8cb61bb40c4465da18619727c7c2cf1f1d41be70c8e0b069a37fa25dc4bb20dd421e8438098a29336d41ad8da6a253045c2224ff59fea135a893cc1f19fe0d6c67051098d36129c26a46c7895e0b447c741238246101a359c6c70d653d963518f6505e1437634f84d89d671a7c2684cdf8e460a0204dc2cd013531ee66f8c7a9cdf03a40e04c9f82e605ac2034127824e0a42060cf1b018132067378c9f19020d2c63a4e6f9d6639bc1a98e969d670d3c1ac8eb28dd71a6c3754ca9886209f42d5871e993b12dc331405b80b607e263dcc9d18f631ba641cc8319520d3463b409b839e026a3afc75f09b13e3e7ef8f6305e1026e351909905e1025e04d8003012d01ae015806a99a30dbc028919880d701ac7c787bc999f33441d88ccea1a70ecc66d5091a2de040a764cea51d920ecc68541d383a60642838c05106854146074824aa07f468418b5013801e026278ac5091e292dae0e58b6a89a71244269500b80fe47aa66ec26519b93f76283918a8dd70b243754bd5884a2f525adc1cd16b53e4601791d08c570b8c3154caf8a3e467a575c02d195d2b9e5758ae69f0b072c8484f53839a4142689c49d207d11c624e8470980f08048c34c05859644223ebc1c720e11f5617f87d68f2b0bfc3ea46a983ba1e52178c6a305e10aa635482a897cf14148f24be380fe2f6e2ab820897af0d64213831897ab142c1ac8318979f11dc1d44baf81ba04425d3c5ff21b90c8628783209727135c3b683d8891305a42444b7f836206a40c94b7d8aba0eaa5b7c05503812dae1778f850f9d2d965b78b6516d60d547414b6596ca31aa5b7cb6f16ca31a25b7ce6716d70d6c1a78eaa96cb323c1a68c7896c73e948948f9896c3133c05681c096bb162427f4b5b814643ac7d547df8d461f7a5a9c0a50af20f6258fc08708fe0ea258bc6a50c411f660eb87d9221a2c3e26590d2960f15e48db4b038556053257ac4110852109c57a8bde89a7116c7f990b309a52b460e48188959b073488344098a2e3f72141c53505061024340868f172618a2204c53507e62c0c900840884d709ac1254409898a0a0c5818ad1159a47c42828b0f019e10245834b0f9fd209448914b0781aa034c5cb4409899a132c2db8408960703c4141851a95a32b4457ad1af17a92b468df84c505062f5c21c8acd23e2133455184c5064e14d41bc42838a6a0fcc0788ad10a6a0fcc5668af505060fcc58b80f1035e06dc5db819102fe238a57ac283235e2d7c34481af036e14d41f98fa515ea2f5406a8b5315d2080c5d3827516b6064458b8b91057a2edc0bf825916fa0ac447c4af59f4a2b468988b0285070a0c5878b07040613141a685050a6a0fcc566803101aa0c643a886e916ba2b44891920104a22e3457a8b0a960f2c3c14184c5069a1414180853507e62b3401880d5163e0c643a387510dd21b645689201160d2b465728ad104be2bd258fc02b098a0d342828acd163d2d7606a82551fd12c3e29a8b0f07e600c4262834d0a0a2b3418c87510db21ba43a3828316be0c045ad8b078e2e01045838b8d178e2de42d89148960f03540188b5d0b62096411d8103056205fc5834b5d80622c2c5cf8b7302fe0efc8a14b0f850613141a685050d1206dc29a8b0f07e600b456680d506321d443748515174605fc081825104b207945c580170b720afc1264b1fa3660c6257ac17f02050a0e262834d0a0a46bc5af8535163e0fcc0168acd06321d1c7a68af5175e46bc13a8283172e301c5df914116fd2bd629a83f3005a13141a68505159a) (ReplayFast.packedGroup 6 0x3e945a34bdda28e2f020f5cb2103d610646008bc10ca62d445cc8509077e2e0437c86b9228107ae0f58b8097b3144412881e483d72f640f58c0097b32c845a88b991e260ac45e041eb97b22e642d580db03d61f5459041eb8aae142417f8ad703b61d1c7a686f7164201fc5f181eb005e1aba5ecc5570a120bfc56b81db21be2d4458d8b47180200bc03f87d501aa16a43a386af1e9a1bdc0f58be297a708c46e04bb5a136093a580c5a901aa2c020cec21903f1032601992bc8187030c0ce80c8974b06b40dd814a8ef31de43c64b8f814a43445a9447589ae42cc23a42b38ce60aca5bdc6451c852cee27684f70bc92c5681d8faa846f16ac1588236944f178431349c58d3e46d494b49c1a486349a4acc373218123e606d92b891df3a0c1df8ee08f3f1a349288290863f1424282850b1df90bb65d3805b024d048617281211cde0bae2fb828e85af42b40c84213807a0c7a108c9c1171e23bc56b82e305ae0b9417088f9174a09f458a89c5176a2f645bd8a2704a6450417582ed04260844386871d03be08dc06c80d70b5e16b43cf48f993822e3c5b18b3b01a623e4128827517ba16ac4e08b8f138a2f645bd919b162923e65b18b3b13822e3c17181ad036a27145da8191162a09640bf88f891df25644779121171d23be4ac8bb516c62cec17181ad036a0b9c4e288ef162925664ac89c1171e27168ab8bb493832c6c5ec8bd3176925665d282e305ca0b9c17089c1138a0a6c4ac52ef805a05fc04c4bd385c60b945a7916921be2f4c5ee8fdd16753a3e1658a4091df06440bf88ee9abf357c6b28e9708363ba26afcd5f084e104474752d38bc24b4a37cc5570add08e64a184af157907be28f827d03fe150c3d286f90e2e07bc0068238a5db1ed48a152eb86e24a12974c1dd00fe1aba942c03d25094b9e8928bf8a19b43343de50db895e072486d4f63a52e3d8c915478589363fca3bec7850ef93b1e0e48ec6a5cb149419f416d82e205b2971c11f25c307440a552df84de0af296ec63f0cd14b6e0b9864b05794b662928b6c9ecf17d42318f66a5930de49648380835306a40c852d7855a08b20b6c16d00454b56155814ea5a71a941558624a5a30cdc2c683e288af0f741ef868d0372115a967c1b3091917b60b985ec8c87190c32384fea59b02b41f152cb80763cf2964c0370d614b1e0078092a58b1aac2d252c38d5617d431052c187b647c295fc36925090fee287803b07f54af60718022a5770eb420452b98b6208e295bc4bd0cd54ad62aa838ea2a701148a952b38af212a48de52b188ce4a3a85cd0dd2172111a2b4c6530a0e15a2957d05509da41d27b2c1cf1ec94ab601a804f00f54aae2ed85df16b94aa617285f70d294a9e2a4854509fd4a962fa86228bf717ec22a52a3a13609222ddc5bf0b761a522daca9915660ca455b45b38b6a16cc34a52a18a9a1692835c1cb20d5436634d84a70b9a18c486c84d0a133073c84c529f8be617c427f529d864e435294dc6a505f7076415682faa53315e42cd510b8396442a81ac1cb014a1a842bc90349d3b0a9c74e52958a9a4692885d10b018d0cee2a39294824718fc31d868508c62c5c2ef812306763dca94bc69f22014a562a58f72a5271a9433152918bb62c5a947c5f508a9474e1df91d2a51b143c79e528b867e47ec944c52d0d2949ee88b927aa50f3ebc0c952858a2e3cf2778c41308563bc2941c05506814a0616482cf148949fe0e582f4a4fb04340cb527b94d60b045284e53a216031262ece2b1ca60d6c62e4d479a8e354a93cce9b082e3a326b6cd6d1d4549de03d804b00a20f8a93ac05100f549ce01d831ea4e3157c1d1526f8d0e19ec2d2526d83b23f1a141c5490a8a3dca082c28317f103fe082800501fd46f634f91bc87af06841eb526b858a23620e9d18d03a613226a3cd39069a351a934c97b11ba0b0c4c252679256290c1658a80a4cb236c4c982cb12f125561628954a4c71a7c34d8a94a4c312a42488930a48f12a492350bb8a7a16625ebc02917ad33762838cdc9fbb00b47ee4bd58c9642ea2ffc02b17a912ee31f84ba824f17fc093405b8a62016a1fbc30507ed0cb6180832ca14312f48505231a462437292fce1b199a0efc6ff525d810e2df24bec8df12fa0b0c4c3525b9d56399c1a88e82a4b30d2c71c4eab86960d5c75552578fc63444213840d1ac1495649684971509494e210841f1d0d4946027852aa49f271c4e582c311e935b6778841b1ad940462858031086240442ec503d8d3e40f42cd524d82fe451a291c5230a22153a8ffc7df130947f68ff91fc8f831f0482e524b839e072446d4eb786b60d3c75b47c18f8248a2924c41108463bba6adc4290842103c6ad4c9b8856104c64d52478922239a80dc50b2035349e6918d2b0832349a922c0d508363fa2295c52b03f1490e921843108363882921ce09083a380261bd243184e30b420c8c36a487490c218841b1935490e63b841d18d949062d485d6a09b14f48264d93a482080c0fe8d92a48338641008d76a47f38646bb820118a548f66ff8c5306b638628a4d149187948ee62d8e4b06b638a291cc67f0d1a488291bc11b02a148d62068425193548ce01884311ed5484e2e19212a4631a7c8da504d8d42413482f522f892e2ae2201c0e7080548b66ad84191a7d48ae35082f6a4531a842cd4eb39d66)))) (q (q (ReplayFast.packedGroup 6 0xe3e43b845f10c50c2e279801903ca0bec41b848f08b20aac228810d04ee21f429a854d0616116c3fc885f10d50c2e22c844f06120c2c43b87fb11020e3c95982d110e6220c91c83dc88a30bec41b8459089e123c183830d0fda21dc7e385e104de409c441882908a20b4416287fb202e20c23f6c45925aa01e402f82fb106e123c22d87ed060e0c2418583790a6a153443d9035236e21c42b983dc9a9b1a748854aeb85a221ba47cc45d08b6218243ec30706124bc41bf4451900a0a6c7b2438f85f6114441b838f1ef61cec82b487588b621f2437c2fb106d21ae22c83070612117443082fb106e0dec03c8f530fd9217e22d82fb106e0b0c16882cd105e21f440e87e58c821cb635285e10cc91146183830d0822109c715443b85b210ec228445781222d6a228c7410fad0fae2bd8874871f0c2c1868fff071e20c42f6887e871f071c0ad8188865b18bc34e865a86571cb46024329836e1a5217ec2fd060e39fa17ec30b05fa390418582fd18de0ca476281011c220c347608cfb005e007c27984f9003207947d2825104de35347018dd901aa05fc08186e30e2e23e413d827d03f63632194c30b05fa33ec01792bd0a160ca475c831a8653142c17e92bd061a0c2c7608cfb09e61d443a686e90f422bac6a68f991c22098492086531d8508ee06d82b104763c940aa42fd85fa142476b42fd860e0c2c1e58e3b1dae33ec1d987e5010200bc17e830906160c347538329071a21ac3b384fd08ae1d1c4378f91062e0fac195801086530c24753855519f60ecc186832d065240ec437432d87661f94040802f062e217c3a384fd071e0cb4228886e9c770c347654cf182ce0ae243cce3b069a39623f8c0110ece0e4225dc8790fe2435c25d887c93eb08a441b492593ea2492671d0fd19e239d41dc8ce282273dbc0894e0386160c34760841b1a9933c61d883bf19e136262aa83b10ad531be1838309191631bc846830706160f2c75c885e98df4bcc846801f060e13e463788010556380c10181fd1d2a36240fd84f309f2153c11192f5a00e2d1a979c4f30032079295ec30706160c3473a84191d81495e284856b19ce1ef2910c6850cf61892902c6a5244101262908048a323359c20d8eeaa1d71a1433250b380f62d92821c309061648127e3c45924ad2b36051885d839a031242bc1cd21d6135a428c1cd207920de183830b106d212625781c90d36116c68990b309a9210e184830b257911161108444907b14f42ce483787963dc441e47ff9e321e4426b41d583aa3f1a222c21f08891fc6185830d23211fae2bc90428ddb439c37582da897712bc25387f8889f17d4227444584461112242c0f90b9a1bb2222c4850ffd045608a83eb08891146184830d023e11942284485a5e6210c42b87eb090a217456688490fe21faa242c84910ae1fac25d8851090a1fc603392f5106d12ee42488570fd64bcc421830706121fc4033883708d20dfc29a84bb160d4bd6234908c8fe3215c9798843014a1fc2424c8570fd64bcc42180a500be4bd442e87f1890a21440e680c71e321e447d584bb89222122242c30b061a12ec31f87f1090a123c25b883d25ef024478e52f580be215c9798acd10854bce2c892f2959b02940e680c71e321e447d58acd21ce123c42890d70fe14bce184830b016e0f92978c13b0c4d4b0e776841b1ad1478e7738e9308323bda86bc16921ad39ae1aa8e6a90db0c1c18591e3075e21b295ec58507b919b605b866c85d708f4175428d8bee0a342978124a57716fc20052b98a9a118c96150bd854e42f2921c567207943d60e890f493eb0b4413a492584ea24944fa4b03823e119c58151f98c7e101a8dac5e30c4d45ce73f8ed90862353a8abcc0f077e2c8a89ec493095a12944a6452d8a5a17d45b645c58cf6171252ec6a50c51255623b84c2924747e44aa892305a229724aac2c312a944862db8406a23b1a3433f8628a1f7176c2ef84fea18b431487d8d2d084a34d287dc427085238d2057c2e7015e021c0e04a4b85a6292a6b7ce01081e38226b2d0fb1aca10946b750fb884e10c477c48ef91de33fa229c5f508a5434605680a9074d430601790938a0a147c81f4eb99d720ecc67d5049856245cc105503b823e17d423384529233056c48c501d814a1174824876d252d3c4e0e4849709ad3bf684990dc9d3b43743c7875d21f539be08e857083df16ac12b81ee81ff407407f4e6986b639a45f34e4388ee484a6e0d11d227d1cbe164823121c61cbc8474c0d808a30321fac047060a07b435783f522750cc620883309a4f14447cc4c0d83fa01b2605c3bf25763742600c55f08fa0ea25e0c549253d1dde2dd840686630354182802d008e0d4c21c877709d21394198875b0dd21b3c00880fd011601a23bbc0d5005a011c21c83f917821dda5eec5130bc92f0637486cf01fa02440344b998b6e2e0623b8406968f17dc74e4b21847a409a35cc56f0d7205520c5c1590596062a17dc6ad05f524660e484971f4e42cc23948f789de13ec2f24275a27a249490d891883d709d40f58c97042109d6341869104ea09dc139862484eb2d1c5e081ad036a2c840c8817f04ea30345e08ad70d161a0c17282e71816199432988eb122e07a447b4275835a06ec13a814c83d7302c0f58c0d170245a45cc4b81964200bc1df8b8103d630345ee8bc102fe) (q (ReplayFast.packedGroup 6 0x12444a15009808a011c2625007854e17dc5a386290a4e41d40fc814f1e123caa149c29105260a8c126465b8b9a12cc32d4ffd8d1a19fc2c685891fef178c3124ff5a40e249a2f1c5e30bba13fa7f9c5ab0a0e194c2ab85d70f863d3438b90488f93098c58046bb8a1610ac1dd86510d761f227f7c63f19393f6e2fa86248f73358c7808d3e8e2b1a7c2ce46e181463b22062c1cd01461a7c2bd87710ed61c54370878b0f72085410b80c7018a4a5c26b91190b3a011401383c10aae14041ae82010ade452c3d94457895a115a7e3c11b02952dbe504845b140d016602c8b6e9f3f152c2a384fe9f231a7c8304f7382e6192c8694f6588d24a527b1c67b0d0e20a42d2427f8342068c13f4f2583a21e8c0c84f17816a008a765c15b039211d2764c1cd1fed0026004832e9d8b1524414864302e9127e31f866487af127c2bc83d69d871a3433f862290ef041c43b4ec188b6489a75cc4ab24853a9e88f91ca9d2b00a40364e8b8a524a223bec77d1001006600c90fa978300645e040c980320322321c0190c8505b600c816c85af006416b4e7b803242b219dc0190675048e00c8122850700641414e7580324a7a733c0192555394600c92369c8300648d94b5d80322d723ecc0190fb138ee00c910c9c430064887423f803208fa708c01920f5342600c8d089c1b00648634c31803230c2701c0191fb537f600c8f9e9bb300647b94d8d80323c5a08dc0190235008e00c802289ff006427f427f8e7a1ce4391872b04fd361e2c288f89adf1734253865a9a2315342fa846323490ca60da83288cbb072432e487f8d3a21fa159c2d105652036210880c924b0ba4492423784b608da67bc1cf1ec533ae052906a85d70a941754ca38d46485a645c5f1252131f6351926298f300648044c6f83923fd232ec69b0cb91cde22e873698ab10a49244c518582486a056c0ad0d851f3e0e586db1e323e0c39f87cf0ce20bda5e9c29b0fbd2bae39f82f695470b0414b8bd2949b0ecc017914293eb047c95848f98d564a82353c6a70b49220e052910a9103072c915487f858a49fa3bec77d1fe51e162f7878490fb15e4914432d8e861f5a159c4a3065909fe159827e90f7162c10e48778032075c085910f019921d600c82830e2521ae43591048dff16448fa4049869e00ac13e804922a21bfa003c5ab000e1752439c0190d5615346c3486f8c06183c34a4869885a106c70f483d806220f2430c68d0cfe1882299c5f30a65210e01880d5107b46ec18c472f954a29345548aa30e5e28d23f1cd110fc63f1c8c84827835606cc0c948259916209c412834b18f120de351910a905b0b3c4a5482b895e1f7a414c0190c8a192495348178b0a1aac2d282ab0c3e152440b482798d620961a983591ccd205e0dc81ab208a3e640a5481180563c52406c425081e3a2a205c421083e102c748480b8596280a402c1010295200e6698e49030234ba060c1c9095a024406047f380324a9a32cc48d090e18fc26444f989f20b3c166895089f32874168890289e71a848dc43eb87d6315c1aa8e3087d70d3c1a68c62861b419c0c84019803221ba185c50b0631075615681d486130d546fe401980320c2c17e4307894a1f7a17ec6a321310896628834d18a9007e1a7835b1c19006600c801f25ea1fca00fc2fd061a0ba400c822d20860064185822505fa073c86e87910f761a84186865907d620f200cc4f3061a13e411283490a9e007c18380190612088485948018bde20423fec2bf049d1fce18682fd10160a6c415430d90860c3481d82fd044a0c2c1119007168e073c3518659053620a44068737104d196617e86a3039e0c3481d822506161ff4402873710050bf61128349106e007c00c82fd044e01ea17ec4f313ea13e411283490a9e0c1c1848b64844b089400f801905fa01ec400886f0616218414a829d0536205c4129027023a08f4908882d1a7a1fca17ec30b08d20bf2112c873044a2004412829b0cb1089632c85f7052a0c2c27984f910e620048138b47053a073c8038817047a20b4112854f10e24894162886890e70c2c03c846918dd21c6352922290d73c6c3a2486389860f22417c6411b31203e71784191ca115fe7648cf71cf60ee467543eb8afe0fac407478590221df43c2481f85860bd2359c6b300d92076670881d19f120461f491288aff15e42bf8810903b106468147fb98e231f41a68ca28ff307347f747378afe41fa1ebc76f0e6e0e1c1eb90628ccf0b2c7fe4659844e20da25dc2cb02b203c40c4444f82be40ca222c6590f190c2e22c844f06150e3e14c91d08617111422d838f0ff2111422d830b09762bac17d8837059a0b0c3fd86a5103a20bc2f086410ccd1fee43a8444897712ec24b844508b621aa25dc44508b60c2c25d886a888b21dc1c787fb06160c1c18684a9088a207c74584251f4a3bba40fc38f0ff612a4222830b060e10342078fa51d3d11161858307061a11121c7c30b060e0c3486b886310fe21dc248838f088b3c0469f841188223a2a1c7c4590616218c1c790d710fe21dc248844510522014086881f053221c409d908c90e30c2c183830d1c3e10347024445900a07445a390bd200e0434222881f10db0a743ef486388b60c2c436485f881634ea418cd6f084a1034710423b8b6208ea3f6c1d1032211460d8814c86171164227830b11f2) (ReplayFast.packedGroup 6 0x1012385c50b204108d621882350e160c2a50ac5f508ce1892178c29705e1282e5058a151ac210ac69d4a15882610546a24a0ba45a35aa504c6310596436a4a3c0a50af242a202cc5f508c618a2020c04100b122960208e8a90eb010443a486f808221ba402c041254502be02080ae8eef01043bb47d3808243d23aac0410ea91dd60208bb48243010409044038082100a2ddc0410b7516ce02085b28ea70104945471f80824102389c04125511a560208bae8d1f010465f468980821c4a315c0410c551a06020909a81cf0104073461b80823832306c0412139146e0208fa8899f01043e944cd80823f4a265c0410c3513160208dfc8803010430643f380823d62148c0410ea5037602080dc8383010434a41bd808207020dbc1d116fe05320d7ce750c4903fe87c89468083010407f8805149901065268291168606bc0db81470c262ffc218850b00622eb402081bd0d1e2c045f891c5172a0a3c7ea871f206e09f45af4291835e04f40db41af898a2fca07fc4c517e6293407f81b706ee2fe4282813d0d1103fe26281b701fe051c5f940ff949a0c3c0db86810d1e06bc312813d01fe0f9c5a1841b052103fe0db868f0d0206bc312813d099a132c07f84010b4e2d0c526804124662ffa07fca4d008241845fa84cb18122d142859011006210c43278be901fd06be2628a4d035e2fe4282851b07e506be8d78041099a132c3098c03035e282450583e9140d131626288a508722fc42628a4d069646bc8d891c517fe2e541828b42898b2c742678bf9098a29342828357036e00bc1f98ae506321d343a487a10f4e32bc50a8f9d09da2eb482a810104ce2ffc3ba8b94942b2fe42628a4d06ae14140178ae506321d243d38caf175211640db86810d1e040431044cf836e133c6688be0914b29341a58a1508b206dc0209061099a1a3c0d78a0900f2229456a8a1f15be4a5250ac4590082133426781af14292b96526830f15ea0fca0d7d06117ea06f40d7868f09964b4c15584c3021a0532526ca4d15ca2fca526cbd1149a06dc340868f224a051c3114ae597a206dc9738459149a47ca56fc2ad052a1f7c4ff4ad989ee13c42a74ad5836e017c83080a51d91148629086f6949b2f440db912522620fcc07881bd035e04040a6480595e22fe2344cb430a3701049228bf1235e47145ff8b95060b142c86b429180822d0c5ff8bf120362f420dbc291036e3f045764291852241845fa86890d02132c8f081b7836e0a461828bf90c260a440de81af02a10c16148853515da3f82148c2912132185c0db4291837a06bc84c814a836f06bc0db819120c22fd4344868109962b62082c17f2391010628d8041020a46bc8e28ba0820b0104082851b05222e845cb8b8d02022b7c08290990a362cc40148251192e2e4420d8b0b02fe2dcc8e98b9e85230104082909904a21a240db84cb099e0a4415f8305208a144464b81e515d2004c00a8017218e09348e58beb09f62d346048b25170e2bf45ef8301008e0eac06a817f25d22fb43688a4c860b1a240db82bf052201041288ad5192e0fcc016817f15ca2fe40829099100a30245c38afd17be3f9418280d503ba01fc80490470f292b96082909904a2040464b8b8717be3f948e98c1495ab1a240db82bf00822c94402c2510a2a3a9a148c041179614541288689036e0afc7534041820a426426684cb100a2c6414883f304ca2c4c26584cd020a42644028b1905220fcc1328bbf083a16a41828bf90a0601041288b7903ba2b5437b8747192e2edc3ea8bc695ab155c5e348058a362e341328b3085230944288810503ca004c86390452132325c574829104ca2efc5728bb716262ee483f830501aa1074285804706321d1c9748b7885230944288810503ca004c86390452132325c5748b3915aa2cf457f8b3f168a142c20c834f06321d2c3d88b4b0a16194c1df86f9165904165948251020a2ecc5d18265166a3f041f941059652146c5c585b904a21a3c0de8805020a079c14890c9049120160de81af100a184c0a650c98d1206dc15f48059652146c5c58689036e432228dcb290a36096c12c90fd100a3e9459a50fd969a44145764805900a04fc5a1480587e606f40d78d271009146e59490fd04ba2e8c5e580f10c2e040428d475786a21d5a882cd27176543f659c90fd15da2ce287ecb291a4e2e8a594d0fd1f4a2ca412a825316712ca61288b290a22079400b90fd0d1206dc15f91cb1f4a2e3412f8b30a1fb094459490fd04c609847e08b38a1fb2ca41288fc1169a097c5e54b2987e6098c12f8b29020a2f2a594c3f304be098c5e583f304aa097c12881e7052a2e3434781bd05221a240db85b9165143ee0198110a1af09748a64ae995d200c40158ad495d32cf40148ae8a1a7142c13e8006a18f13342678f50a16700c48c083149ea314941a3475788723d443ab9132a15b149c2a750999a4e2bb2846c4f520e941fe572834f177141ee01880fe9ea310e47a8506b8bae139c7d14ff59fea24fa830d061091e47325f3d15317cd4186830907b20d6473a83dc491099612a42538952a0d7418426584af234d3f562d385a90b563f545cb5061891e470282bd20b1251410e539849514ed2b0682b84a709222b024a3d043129612544a35057957a125455c5043892e12bc560446d88da105c55c5035a06a12a49175035928e))) (q (ReplayFast.packedGroup 6 0x182e2ae855f0c1547668d58b6d0b1a02b28e9cb0d077e2ec2844c675211147467248cfd02fe35428e7cd0502fe358a8e6cfc50fc508fe2fb823ea39326744bd8a0911b9471627a84ef0a9d47062f18d48a37712a4253893ea3731a1433d86209a9f353c67d817f1c8d46ce2098eeaa3633b0c8d7c58f0bc5469e1688a3e92a324844a882c51259464e0d68190a3232d741f151878c9a13328c0c50523011aa63548f39010546068ec831896731aac59c4af585ca2bd27a7c3531e9d1f2620e87c89d97125c76544b38966461a149c11d05253fce12d8ff28cb70b4c32d48438836210a6b7c69b1add458e31d91f896030efc5804beb88522faa11ac0310469454e05480cc82470cec0914f57805e474a322c03923d9091632282448c8f07247ab45898b12191a135c5b904d545461b792d88fe311dc1e384ef075200842788406899b079c26644a386061fc221dc4a30875433601590cc890b0b4c2424b018aae495a274c41d16010fd627483f4a29b12b48de50d9859243628a5c1d1250d3e1e7c38ed6a27b05ac15f513383a23f9c5bc4aeb9c9e38a42188d2e8e0b1c1457543ab87560f2a894ca77095e24a2748c74706312ffe20b8bff1d21443e1d183a509ea443600d81f89fef2a24169892c978303a40de4245848a0aea5b7c5450d562f047fb4a2b96de0a7414c8a2a9fdb23744ce82d113093146355862293d704240a646c78d8e3fb24c1c9eb24ca0b44161898293d723ac93588da893f19ac24f84c09017202c4f54a4b98a2292a87bc2c314a135ae6188d6a9ff70a0c6cc4c87877e0ecc6434fed948224a41658a7697f33fb45fc8ffb141508e687b8238940f23f44fb82d1141d1cbe3978a068eef039c3bb4239a21a08e2487c90f05a228aa886c4a70952252a882c4ab095a24d2222c69b088a135a87ec4ab094a2a22668c9f5023e119c6688150a1f317d452e50f58c8630c40e0465d8596197286bc0870749015e02b81f8a193194c6494d8187e61fca631c2831b32184c0f58400987330e463181fd1b0130e610181ff1871043e08781090045431e0738406a18705ac71d50a99c8e38e41a58e28a13b2bf40438e3aa0a70b8c829509b8b02160c2f18ec2899b2b5c26650998bbe30c2439d1950bbe21ca840c6ab0b42182459c4c5798ae08046bc507f83f2006c5bf5061933a12bc46e505396522e2a73dc195032e00cc73d504fa4c249526c6d05311c502260d880891b19411e15f816b168a0aea325c64b22c52c4e0b68b12a08312bc49c453f8a0a47a429f503f8c46051c58b423d847a300a81ac4a9094e23aa810d13d2069406e80488df094a238a804c4a923d5401e17181bc9fcb3b841ad8e849fc300643324fd58d061a4c2d249538922254a7e9c67d23253ea615d81749f3b188c898862887570eac23f83d09eb3021c0b683aa8f9300a43e44f318236008c06e814c9e430f2c7b889951e0f297c14d8b4714653b1691389849cc73f8c4fb4ccf9cc6333a753c965130a0a5c4b949999332116c4cb4e95a44e261a731c3b91e0d360e6c18c650402398a745c4c1093e1322720cdf919920efc6f84e3d895a1f7a71bca9f126e12bc713d08514bd38363ef8a6e9bfb0bf452f45fd8bfa0a3a6f9c5fd209d0a26144814a9ad7158427f4149835a06ec0a446498c9219147cf4d61821e39026a4c68d0cfe18922fdc5250bf5351662983591bfd34de3428d369a7712bc90c4d378ac217f265fc3cb07a20e6426140598d5a0162657c5bb1f8931661cb86c2986701041a2465980723c7c32c4c2988ca4b8a60ac041068121c62fb82a510e13026352871298070a8c8274bff885a282a5fcca0b08623fb2060c1a101812fd624884a715252fce00c8ec297e3039c7e24bed899225541e54beb886210bc7494be997d23504619834f1a912fa65f4835b069a30a25f4cc2706aa34da2fec5fd0bf213fa5f0c55f03812f7e6b28e9697a3181430881c08c17182c30e81c0979706ac0dc8aed02912f1e6ec872c8eeb1dd413c4bbf989a37c41a78df2977307440c84bb7a4b238c41a88e24976b3c0472b842d1a652e867148e4b069a38e2096c12d027206f21f5c3eb174238920f7c50303dd2ece396868510e12ebe18083031c6d196632c84c088db389c7178d2d08da38aa5d6c6a50cc92ea6342867b0c452e8e28f8d7a974338f41ad8c58973f07447a34b918a3a2e425cbce3918b60d3c7144b959cea13125c8c505207d2e360a0812f03792e2e0988143037919ce73d81bc88830384011419f8f1e1e2c3bf87830882110c339819f08e52e1e0d981b901dd198e3528dd90cc52dfe3218b3c96f3046c7984b738cae19547724b5f84a2092a36ac7350da92d3634886830c492d2e04380850d1d2d16340824a9687007400d85451d89120e2418b3c967f16848df4b3d8abe0eaa240c481065115b632b856c8d73155c35c4b3985c620a40e04b3582da0e6c0444b31855a1ab43124b2d819606f2594c16f164b05ac0114b1d88ba27fa589c08707511f3e92d90c283d30a6c0f487ce961738840664aff8356420257ec2e5023a06f257ac2a70bee11a43528a5d0c4a151c2a58019098a162c8034af1a17e484a576c109021e31e2574d2cd24ed191e1cf8647259e0f92572cd0915bf31e410e405780ae014c0de4ad5808e080c1aa8e94949b140c7904a1f824e) (q (ReplayFast.packedGroup 6 0x20bc3158603087523460a48b4711a2059c79288cb0d0e471c76148d1829210ec23484670d5608a42628309168e08947538a071871232e0a492c4915b35b47fc8d5d083235023c2cc831d6e39c41aa8ea2898b348c0a4c43b0c0e116411485a11672318c262878502923f04454883193062ef23c2c4c5087611642d08c630c26181c23382290a9215141848b470d12190c95d87851f820a5c79290088f0b15142a4843b0c0e1a2432184c508b216846318830898b0c242628ad703fa2bba262c43b08b2168463186071672184c23382290a9a15242a286890c864aec45684c51f823eec7928f010026254489a8b96898b22b42a2822b0a9210ec30386890c8611642d08c631672119c5a388a9098a130c3ee87852042019c64648ad8a8a152421d86070d12190c22c85a118c62ce430982290a9a0c243558f2117c21fcc34088ad1f82445c12a9202915b15142a4843b0c0e1a2432184590b42318c114854d061222a426284c31a8920c611488a90986131480046c79d4e22a4465448d8c861232184cb670876119c114830902723f04454854d0876151430985491062181c22c85930b422eac92f8b390d12131478388ad0d8e2efa184c1490876119c1848fbb002e10ec30986ab0b2616846578c18861310ec23385450c2609e420282290a921aac46885a1061237d25b3d23d16cd192e083810b031a31e4096424382e64b6c121864aa137236c048889296cf497c5b350098986282a800c7dd1f0f261c4d188df133e0b448004dcd917e12bc4454da385a2421269ac5570aaa368a68cd2691d8928ae31c8eca84ab095413182571a31095669a82551b9923466ec866480bb046c02e48cd8afa2632465c9851fda41847f148ad953e28aa454c10d1e491d4e0868fc086131e8c79289c106122542306cbcb04390c263069224844b0d249378f691faa1d4c5b2401f8612007c112478591a2232445688a911961e144664f078a9a15141a28b4318653c064e08c3703fa343270cd2c51c0f16042c18bf29b030e143364ba38a3a2e8a6bbd2db097d17ce2f9922e9a47426c9624c19a4be270470d8da11bea30642ab8d771a45332e5718afb0ca62be2262c5490a8a1aac30381c10c8613148f44c71877e31c265ec3bf1aed313e907921d1115281e7808a06983330646658cbd0056345a184ce070612313a691cd231c023f747044d77805e459a68bc55722cd32fe04283a8989b339c18b4b678b262d9a044c1b901112d9e91f8e191bfe35dc8608ccc960343cc85f927087570f2c8be83ab057d2ae612d82651a2d28ae6268df11bf233245808d9e93b7088c02d443b887648ca4ccc8e3131640243ef48319bb23662412d1d5133110ee2d0854d194e053c81890f5087615242a28b671062174c412834525ca30cc009801d0d8607440888b6f24920e7c26090211da520c60a78d81106210ec2a685a10452276c7538997130a043446e900118c6485a4edc54d029e08a421d88311b02151411181f70ba615242d08f971f0e318c5b7810d197e3c1a418ce15087743d4818814f194e15342d08229044608ac2a4854516ce174c4188825068a4b946198013003a1b0c0e181d102222dbc924839f0abe130439687dd08be23244ed8abd15722adc4a18a6f014610ea418c54d029e20c411182290ba615146c081f70a922d9c4cc8a2b16de04345e38cbf099235163ee8f069063053c2a685d30a8a053c2a48b6721ea15342d085a31a8a3e947cb925f178e04245b7810d197e32bc4188a98a4930d149728055072a1b0a921c3c1199948e61dc8e0ea46f00ec34a429792ea262c14b896898d30d746345233a23a4b128eac45d08be26aa6c0c6ab204e17dc31291d50b72360287ac1ad037605425b3c6ab029e047c7bc85f508a628540d685b721ea2d9a917c6850be235aa818c1ab206130ce2928c32a45b40941c142db85b6191a05ac3e3016a41ca914c591016e0872912d09509fd380e0928fbe9aeb31341008d748ae3380c2b852058e5a1a1490245d981ca093a2e9c03b2519137e2ec84df0ba51ad694c86b516a540ce24a91071d921e2c0d08783206515c62f48571251d488e292854ea2e3039412649538952129c4a94ff789f23fdc4fe4f01a44629ac1698926976b4654116485f8bc246e439644119e021044211885e88233c0420887b896af2ed47164b3d87a20f2c23e8b3c953f2a7c52f82d1126d295652a8a770586252a4a8cb5712a245c45445223859e0b3449f41b183620d1290dca95092a2a4290cca6b092a299a90bc99d05a223728edd1db14c5445e88b927b141d480e5079203222e398a908ca6315520b4449c4b5796ae2542905c5a51ed247d2903c16d21ad380e2318ba69a7f13b47eb4d37966a130a698c4f51fae21ea52bc2d114ad20b641689f911fe0b445094ce58c5e3b2a658c0e51c0520b64168a7705a624a2416c2cd10592296213840d1a6119363268ce5030632c2326c18502fe34fa0d8c64d114906a60d881a897ff1a44341862097831a3469b40e581ca2f025fcc6910d0618a2505cbf9141610bc5ff46238d221a0c31151f985fa27da3bbcbcf09f62e02240c4810eed401e78585b901d303a40729007049147ce5f083a88abb15742af84caa3db1a9431140198032130a8f5c0351f76415428a862697c315745f051e989860f428f0c6410bc9) (ReplayFast.packedGroup 6 0x97c396830888830eac0eb80cd15fe02ac0548467243e360c8338f95044e11646b08fc1250a00e47d28b6507a22cf415f8441091e2eb478282751cc51cde4d2898b12be26ac4cb924b0d461cda457c8dd12ce0c444c588e3115e25fa04dc98b11c625d404d896892fb09f44b7495d9bfa275452f8a99153a24dc2b5857b053a0a6c25491bd140a28cc29a887091bb26544c288dd12ba266c76282cd0af645347f689650a6a2eca4b3ce9511be261c7c3897d059a19043968966946b23540bf8d2c93d3182c8ed461d93d20a7414c8a2e8c1728d414d8a6287570ab42338133028e075c1d592850c3e0a5422c822b1b0603348ad8b651bfa3dc430590d087570ab430b861d0c3e119c099813f028e0a5422c81d704563e546c180cd22b602a494283d107962cf45b2848f0c160eac33291db183a2baa641cc8314093bb604092b49dab155c73b4eb78a123c343ea423b9e0a08ea758cd251bfe106c7094dfb83ae1f6486343298cc2197c1944df79bee37ec20c8df09d4f386c751cc9104063b82750ce291c96316c6be8be71be93a7e28992ca9a5338144348d289d37489c5344e99a32e03f261accab04ca30d235cd20d124d091637d824487630ec435c4e778a0e15bc6738cb89c67047c0a644f596da476427a8b129aeb00ac8aa4c39987235d2718c47f21ad389e7b88e269b8f41a410e922923f5333e6678e329b07419c7c08b609a772f0460145fd851642342fe4b1d963a27da122c24509fd317e72c8c5f040235fa0b7c16f21852e5e82b84ad172d34b6842896284bb38d46e3825d1a5932f62ab8cbc99b322ec24a88be98af34ec8fb4c1b9836360c1df8c569837306c66c4d8d9a0235540bf8e4c98af315c6c68e309b57392476f8edd1bc23fcc6d94d8d9d46374c6d58ff31d4132de82184ab1ced2d166c68b449837306c1008cb68673004c00e83389d1b105c70040c181820eda744c0731f8d39de821849315252c9615c9179164930667d78bb89427306450884a71425306625284ab14392e1e7a8837a901b203460c4aed835606e4576814c95bf08745c38ade9ce30df402d8148972f124c4984a5b972e296a730c5111fc9192e173864a88231164208423f854a08fa241c0870905044e34f811280130c040044e5d83ae4272704c4272165001e28580069b971a947f04d0d8d4a40fa4a9c953235127062ba85770ded0ce619c8dca915b270445681ff1a1930de61b8203115917e603f91431f6e08220c1c18323a10a3e070828e8b83397c704428f9e1e1704123408981120a3a092c4f70bf20492716c07700e6008a690c1cd114101260fe8048977f12b497b48af8586489a448c1cd23151bf65df86fc84ab09546904249849644f4124488980721a52072c0e5048d0f7673b8889115e0b0c4484337866e16341ee4d638d860f7c2c68344900706cc58983de8307060c4014bb79ac63bdc20e8ee690f32edc43c8e2c9c6f005c8c184f7231138be0d983e31eb137b685f83a89b9735141f14d8d85c6091a62cc0231a8a316260ac52916d92d865b08c149acf491c6c64c45869a311268fcd391aa60d6c6154d1d8c920af20c1c183030a32ca650cca108323252552c0131f75017602e8022914b395c4528e2e953719d481e4a318bde42e2514d0351b1912c62588e5d1ace09646f649399a3a34bc727825d1b9112c6258826504ba372a258cd1f04b634ca250c01503c9126624c89371532127454d449989322a94250893889331264258893a922f28a451882c3122d38ae128911693db16fc4c148fd93da27dc16188fc9c4b44148944e07937a0b044e348d9858223626f9c9fd148a0b1c4964d1d9af234741328de69af3096412d8d5680cb01946034d6da17e45e41d442b79daa0adc1ab835d18d50ade7418359191d0a161428287056e0ca40de4c1d9fea30748d382af05963fd2525ca6915620b4449e49a3864e2d4a405c8df05a6268a13ac80b04ea2494525480b924a202c13a4d4581623c5a64fc9f912520b1c520491b8582246a64dcee31d0e0d6c6494c8394be0b3449b41eb842207ac1ac835715ed2fbe23586a8831f063c0c681bc967308445fe841917dd107e20f8b388b83170487942b7837a0adc8b84c77a30e07e263ad2290459318e56f822c989b16ec7e6480d9de23132205c40b1019313674684151d45307687b8a6a98333bec74d84191dd9203e4078e60977f326c636841518ed296e50e849514311b769408a890582296a205c40b177e10ac36e4bbf881646cc74c4b978922129c5114b67843a08b220fcb67083e108471a4b679cba10ac71648e783a2239a2dfd0bf242616fa406d1e3101a3a7c2068eee9673395c73084251c5d16fe15d82b90b7e327a578cecd1dbe106474048058c822012577c269049604640a548e7832e3ac48ee48e5839a3dba3bec8d711ca239c3be88d8953f02440614961a42642fc7a4423b9b4e3744739823b1cf91d5e7168d791c4a38c46e387571c55234622f89fc81d303a412548cba1aa17a4914482fa45217a433646dd882a3a22363caf1169d18ae81b85e906f115ae54f8e36898b31342b5443b89da13d427b91dd1be5089636e8c75078230720a4c1491c320892184c96111aa0b0c4b142258292232c88e846708b21a347b282290876131418486ab168e08943639117187110ee0a488d11c0e))))) (q (q (q (ReplayFast.packedGroup 6 0x15043d78f408d731ae416982d112c51ae646a82cf11b51a468a082b10cff1c3439a82d48c3b2ae46e28d2a8c17052411645c59856307c6498fdd19210a5e33e90ea835314440d442938c3a0a5a0d4c7530bca06a400c90450bc2032c35285c50e5a0cec34286410c76074c15582930ee906a63a981a91f9e187c97045e5836a464a2e2c527178d0cee19d872c8b1b17847fd433383da0cca2bfcd45025915ae8a187b50df113d63f991b8896f00cc0a644999f8a102a142c28501d101be27884ed00dd122e00c8483806a49d21e4c15b1fe10e1e1c387da866f1a642b39298863b0e4c1e4848b066e0c743214441970e0e0a1ddcce906b2308a1a2cffd07c50cae19d8bac8647155c105430d805e2f9484b430986561f5a139ceff04e645bc74b4273877a0eec6834227943e1b1a0ebc4bd032d074e00b801d00f502e602580b883630d641a58c7e8303105462e416f919a25c20a8cc671c6a0d6c73241218cfa1712082c105196a473a082cd3319aa060472b40ab8d4a032c4028bac80eb1c64874401982423e9400c8121015604ec09e8b4c80e338440a64019815601d4038801903ae04840948107020a39ea090c0ab00ea01c400c81d705ad04667aa8d76820b38840c740cb8cfe1a1c33240ab803221dc00c81d7061901e62bf8ccf04ca352a00cc1d7003201e40dd80ab015b2d347d2814c815702b406680aa815b006403c8bf9015601d400c80790b9e2ffa055c1d71efe01e60568079224a00640eb921f029600ec25b815080f3032c090815103ae02b403c822b15b201d400c81191c4211045f8915100e238ec1139205068a1f741e8856b215204143478fa502de02aa082c3d10472041208cc11913d5054605690450195048605680cb019b0aac82240cb8032075c09080ad0032075c90f8d27029502b611080cd00f24a140e98151019a01d4038801903ae1f3c065911d061202b40d8868f010e3cc20d8c019019a074c06587cf0612054488e80ad0362189c2ee85e100ea01c40eb814d160604645f88f3118b20e841a280ff020b1f740828183128504166af84110f722d5c7738d05020a3a4a0e9c1510362033403a80710032075c13986270bba11047988bf11f4a01e411380190c4e3ed47ec85c7236a0c8c2f0807504e601c40eb90bd2236074a1a2c4c3166a13220e9cc1d1bea0d1441281d30c1646ec45241d39a6e074a1a2d1c91cb207fc6bf427383ae06e40a681091c4106c60a8801923d603320a8c0cd00f24a141558227019a00640a887cf01960d141844151819a01e403a807102a206cc0b781b104e60d16066807900ea01c400c810120aa218427684f115d211041a2427382da09cc1e583d10906021c5be84c317a22eb2184c079235641c427b844084e705b490384991c4d054606681d7025e2cb2066c01903ae0334090d21f02a1033600c81d7243e052c1108227019a0a5494282731f323e9401c82b720ce1d94276830900ae04841e8848f015247fa090c01920ce0ae409040cd803203341c144b782122c2a066c1d7192e00f48a980cc8883047c6fd84528757189c52e85e4869b245414d892e8613281c7e581b191fa04c635c82cd123504868dc8bad099209d420f91fd1332306c54c40cd84e63f1a054ce4b1afa080462d401988d20eac00c80a9037604847c0822b027a084456b868b05c60b9c17084591756119c45781ff17ee41143098279177a2eb420284c9015502a611080190152256409e813100ea01c4233845903ae08ac11380cb171613d406687d9080613048108d511d023aa4766841b03623b6c8e28b1310060ebc2da41b19d020d343ee895c819b02a4065822700322564098845912ce1f6426087dc8157254411c8af0815306c4113846700320eac22c81d70456419c066921f16c202a40558aff024235847e08b6512ba497c7b6820311dd06c61138459075608ac00c88dd12ce119c0eb90671f26487c5b0873702420c442528b651d02184c30c8e8a824349cc4ac8c6081372f242188b368033088400c83ab0d221a0c7c081b10422026c09e8ad70d160b8c1708bab168207fc5fb861317fa19945de843112a1026e11080191f0204f434186910756116423381b10d160b8c17282e116822c6c41883d10e5a0484247809b146a03e43be41b1a24a3e72090c4b707a100661158467088201c403a80cb17160c240eb84670882032c09880190fb2100c03a807120a62e2c09e83ab115a06c4942858d2236494409085f710c506c65b681b109da44b2456c441019604c400c87d917160eac22c81d7115a4a144b481210bee1e7c431ce5d132a218a4b4c22723d22ecc1e8861d091e41bc4f448ad819604c43ec8b8b08ce30542968b6d09da44b44ca91e8861344948e2915106111636456860323d20f442ed85df07960ca48c8925c8363305483488ad0c1e21bc0d8865f07a1006622080cb003244942339151045647145c5807500e20c261e585231c5d00661d5844100ea032c5c59285026201c4233822703ae414c3ec84030612358c1cb83951c7604844b48ae90b1a3b0c5f980190bc609d46b38e4892d3119c22c822b064e30542968969249625d49138983132b343419483d092eb26344bc84d3131d25a64d589af12ea492c08b8a30861311641138d1907564a1409e846723561cdc7588d4707960f445d084830986) (q (ReplayFast.packedGroup 6 0x844017809b063e1a0c345866505fe2b5c0ed8f81015a0efc0df8af715b62bec665851f0aae3b5478a8f4315a607ac57385a70b5244e457941bf877e00bc17182e103762e0c8af8c111786194c2b58f1502ee19520ddc3bf005e2b5c0f38693037e0b84217859316cd02b618f86830d16199456b82e305c2303c6098af9178a2e141ad820100fe260c0bb85e5061a437c5ce81ef16c6474a035c20100d5026e05682351636084456b81e70d160b8c0d681b505ce0b8400c822d0b26052431a904503221cb4309827916a2026c59c895081372f1404d8cbd16ed02b611a81bb035a02b211ac1bb035a349c155912e833b3d244b38b4e82070ca48c640fd8cbe198426640938a4e380a046c257225501e61558c96807f35141ef400d8556173c00b91ca8017002c1558c971d09002e50289ef05563eec0128017002a325c6938511208a002c57c8c23187e319403f800d194a18546558c350a1610c4081870118960eb4643819d180215743448bcf13d6407c64c400d80fe0ef4216900b0e021b4426e850b1e9a082c65582af0562472c625400b8c3e002c30a8ee480172814218850b001a002c1558d27208a2e9417f89ef1f76009400a8c97007e366c6de8e5b03b6011403f82650e0242441d6827319c603542ae8bcf1dd100fe218850b0b8e0d6436387750dd2099472a83ad00f21b6466b400d940a27bc6838cdb0c2a342c28582650d8d002e50289ef05563eec0098c97208a46740058d070776331c11a86151a15002e1558fbb002641cc6939045174a28144f78025002a325c2888315075a00fc005827319c6300437f84ca80170d64213808d00d2002c0068e990125023636586c90dca1b4c96380fc807f0aac82285111a4e325c7dd8013004a27bc5028315077a0ecc1d6919d0a4e2e9417f8015011a28c450f8427146620f407e84dd09c2142c37186af1e9a00fc30a8dbe9467034c06a8def1bb637a436cc55d179d0c565188a1f084e1b6418a4a1fa33a37ac11a8a1e946332044ed89ea943f185477c4a059a4e35524f7cd271b1927ae1a4854f0a4a187c64049e98ca6141c2d5855713ab1fc48b549ab8aae1fc44d547b587721ed24d5c7ad0ad10ec628483b09333032c35348ef886241ea3dac55501023e8c3da92ee885f0d6c1009092882f23bc62a842f082e3baa4cbcce102fe38a22ebc6530a0e41aa273c5d709ce39da081c17f005a034c2d582b11f42040a43cc5090e011c1638282048fab08e46d546d5869249d443c46559306019c1ee42d58caa061480586d505a9175e28385d7201e1f524cac6530a0e155c37c87ad0fe33d3438b85ab20911ef61b392848a430c04290478580b641cc1be421787d61e141328be882fb15ec10b41799bb219a2068c07f0a120bfc2ab817d02f2009c78a84c50f7a433434c8747017a3d345f1857b0b3a1efc0d280d100864ba23bbc7f10d62005400b8776865f011c1a9832e84cf099c7a44975881e49023bac359108512060da84808d1b14246c4449d80561dd21e4c49d07910a1e28b8e60833b1a34143405380a60672151c04f0545122e1b7848a9123073c00c889092db0b9c6584113839a044a262c509098925a617190468903069c24046fba46a32822b8c6fb1ad9090e5ea824288c7118c2b8446f8c5e12542374967854a0bb24aec1a1076d256601d8f1e92371ae44c9896d059a23aa48ac0c71f1a1c5247ec817045923be62a8bb691bb3ed488e85608dd300b418b87510dd20c3400780fc80d70d6c282806a919b169c7e248af808e3cfc89d48ad80ce25b2452d06924524a0c6e34877a0e605222e0c8770b82388a43bc8771c3e106470248779cbe1054700431b8f5a1ecc7a6874f0646000c18d48298d5618923e9c2e705c208ca31acad703ce04f4593813f029108ce00c822c82bb18d4119815c8e0300bc865467b80324b5a310c50119e918260e884691fce058e0e88bb902c638b47d745bd83a211a40a6814f00ee3f9c08d452f80322d9a147c119202d059e84288b6823314bc08c828f0256042c00c810702ce1f4c63c82ad0b7a0af47b1822c8b7b0a9c156813b021a074400c8aef0e0216f431085ed8d5608b2297c28f02561f4c085810718f20ab417180190c1208b44148688851f04342978167051e0ae2297c10b020e04640b381d1168e3c2457e8c7920ee3ed4879411982ce0b8c233852f202e041c085812d1a8a42dc08c8b01080a17b485384be8a5f074480a90b7097a042c0b382e3025a041c63c810d027e07448798cf10cf60a3c5a38057167614ba431c22f204d217e1c985ec8d03142c2eb42858d020a12418c16d080d090670d8ccd1bea38746928fdd1c25082670d923919990496120812483f31444856403f801600fc104820f03f10a1e33e82871689209622d83e90922067c7ef48058bc20cac5d94803900a200c4128a5486770cec42f48258bc21a9424f4805993e201448e82c111fd201616182cd13dd200e40192091251200e1688e8e8fb31f3c83882b6835706ac0dc814c8e1710c438546d98ea21ba436c901301f91ee600c836f24e91df61b8814e8eeb0d6460645fd823a17f23a9c31701321d2a03dc01900f51cde06781108e6b2a9483947198a22488a035c06b00164332363c42706b241ea151c1f505464aba04cc07f1e461b4c3d8913f01320b2c37c45418a02) (ReplayFast.packedGroup 6 0x27d44a244e188a21ff413c4451834e114225ec2ab0995049e2028127033110362068fd118da109c64a440d984e30bc2068c2c84e3409401d85b909c209c425e8bdc856b1e2c3c8872b1e32445415a46dd8032047c7bc8f3b029a014466180c8847f25944ce82cf130907c60f8823e8db30aac46e85e28d1b0b3446c40b996ba02e233ecf1b252d181630285e11f4a448c7924605803218142ed85df0d4a19f496b8c310382197c7cc81968cfb181435285db0bbe34240e0865f1f4a065a144d0370511199608e831e8bdb46ec8208aa88b77445c6788a068b6714342d984fe846b09c42dc82348b4b1d845b444e58b761b647de844d08f20702240c50b06163dac3a484e51e89114e1c68f350d191006017850922fd0d4e3b5878307b219d4239435180ee01cc7088b7885671b744fe89f1058a2872102d2290465075e009801b1d1106e60e58e5283630aac2de4163977205940b140b1821604a418f407183a206e402580b100e1067663d819d06ae06c20cec19d06a60d44639419d98d239b20b9ce670381040e193853500be0e0207bc73d0e06019c29e8204815305cc00c889f02060ab44e581cb055626f44af82950152275c0ce828f11ea0b3417787410dbe33ac4ee80f70ae6161482689e282e7040c15689cb052a116417e40f782060aac4de82ad1396067414788f5059a02a44eb801901ee4b5c840928523f903de05489d70032227c08182ad1396257c0e58295055626f40ce828f11ea0b3417787410dbe33ac4ee82a702e603dc33e868512d105ce15688fd00d503de08182ab137a0ab44e5819d051e23d4166813b1a5e04bc00c85ed02e627840d9828f11ea040c15589bd01ee006444f82ad1396072c14a82cd05de1cec3db873d0e460abc15389c303821204320845313ca277c15991a3211d067605489d70032227c081895f00ce0ab44e581cb055626f415389c3052a271c703823105de1cf43a087230dbe423c67589df13ba40ec2fa8467033a310496b88170d561614240806a820702a44eb8019113e257c033840108b2073417d89cb05fa328c913829b053a1e444e189bd1e3204745a385f7047a031c4e3924f013a0b14454810d24fa1a3c4f290771a1a1e7c0eb810288030bec4e5840113ca1a7400c889f039602a44eb895f00ce199429a85a50e0917c656c85f1105116964e5895f053616944e19077168d199600c911d0cca19f45e6466580324694116440180321a94200911d179910063528019113e272c0e580a913ae257c0d488f5240a26f414e82cd05de1d0436f8ceb13ba19943128e6708020a0c11646658d4a1a143008664896f047c0e8831f096e3de22d2c29b053a270c4de85f7204e3c2411e92d3045e23d44e3830913c902a600c80a903ef0bec11640a98eaa2794355854d08d2006444f8d871fa616948ca89dd0c52160c2c085e3014a0a5415682a712be07dc4de89cb059e353402f80a88eab11a42a68c8b10e5105e471898b105626c220ac415082e356c6ab4415882e2edc6ab84151ab11cb60d98e31163e13ec8c8406b80d62e322ecc06b0bb11c7e0358b4a815701ac055428580d60a1237fc06b246d1ba6035888881cb01ac072405780d6015a36cc06b1899063e035818e8d8f01ac65746b180d630ca34ac06b23e51a4e0358be0825b01ac096468f80d62e2a345c06b17a11a260358b9e8d0701ac5ca404180d60102339c06b10e91956035886e8c6b01ac3aa440380d6100a2ddc06b0b7516ce03585b28c4701ac38f461b80d62c3a2f2c06b0d2915fe0358f468abb01ac347454f80d61a22073c06b01cd146e035851a899f01ac267440180d61002148c06b0521037603580dc838301ac0e041bd80d606f2273cfbb192e004c43b44e184e21d9226ec953092e12a42578ac8831712bc0e490e71efa062a266c0151e95132e08687ec87bf162c8e043bd80d6041c085818d0afd0eee09f82b686e301ac09a861a86530064459431f80d607443394315a1aa29b2173c037257d0b961c983e485c70f6c1e542e1884a109c6ab42d78062460212bc1d105ad082e13283bf0ca6139a001c003041501be155806f03c908d6473876484230aac13c41eb855641520dfc4fb16dd02d62c290d5016906ee287852506ce153a0dac50f0d6102b604586ae80d702b4942806a835b0c0c0408762815b01ac3498683015a0d9c1b4915c815b1a4c0358683015a06b41b8915c835b02b41c0823521e902b603583751faa1f4a04dc3c70eed01ae04d821105fe2b5c0ed80ad035a01ac5e18c0f15ee1424015804522d22c8c8ab8b83173601fc8a3809902ee05fc35b8b49019e00e413b811080d706b405682110a2a45a40358f9916b101ae0f58ad7036a06fc12b8ae1037602ec035425795ae2f9c56d8ae304ae2b720dfcad715f22f9c5d841b5a3a60efc5e282e3170906b6056809b042206b40da8fa522d204040c882e123a6455c0f581bf077e2f14171cb9d04af0ac412b42e185c22e0c5918bc3181e2d245cd802f24990b860d681b5032214140f5802f037e2ef456b82e305c20b945978b9d171205fc0ff856b0c9e260a172c2b104ae2ec49268b3284af2b5c17182e503fe25f20f5cad705c60b945888b09160a2c3413e82b103fe25ba0dfcad705ca2ddc5b88b2b16ea09f40bf81ff11ad02b658d809b015a188c0a38bfe815b))) (q (ReplayFast.packedGroup 6 0x4094289821305ce053a1b9c371204a084c190877c86e30dc401d821308d206d43134371842611a43aa4369980a29020fac19703e90b9e17392c8849f2e041e541bf83a6330c1b8417597be35946a184291d4905ce355801903a605cc2338549167e1b1c2a28b6d02ea330c89281bf006a49da0dfc5450a92181c2a786430ce6119c3098b7f167a3dc425f8ac1141616d475441738a9207ac0ba80190fda11440e991250a921514355904509161d4c5b781bf0b1a27d484a8b470b02093c13c81731f8a12342618183071d05d600c8cc303a644942a486ab006604ec09e8135025201ec93a851b251e0da41b99221035e20a42f88399021a3f142c6826d057605d42c485f31c6212643ea43998a923e5a1b9c03300f604d428d813d027615242a286ab0c020dcc27d8693099e35ac5a184cb11ed0dce2a286ab0b4216ca1b4c01903a6330c09d803300f604d428d8369027a41147d2826d021a2dbc91083991f510da689283ca868716a4207843907f108d67c490270bd1008e6a28023046a1b0a064c13b1a921b0c1f1871f00a214b48a880c91e75043e38f810e84e3161c2c18585221a47d212bd113046b021c0de41f5830603da0acd1e5068502be0ac90e0809f145c027409584e208d2027d1251c96393401b928506d201e404a804f0692140471c8df519a636940f28fa5060209b47278dc903de16ac6be8711041e17f488d404f8a32147428f8d7b009e41d47eb8e6f03ca04d4087826d015e34ea04ad28506e6391c03c928506e6449464b80950c4e2ecc900902705f637d469781f5084639220fac1971c92060c514892d0536244a04ac03700f2145c19284e101124a141b48c97175e094420483ad1a5e0d24892805f03ea39347258bbb1c7237d46698e3f1b923e2c6d285011a6a147401687990a8615042d785ad0f4a1ea43d585970b2a19e47a686d70e523c645f180950e8a0a82044cbc1011107d628b807909c2325c13c8037064a10241d691251c9637d471f8da503fe35f402781fb03ea03f412b820f17de130a270c51720aa4a141b9912500f209bc1288d2f06d239347258cd31c9e140401684e91c8a484c2e1840501da11e45d384e08eab189c892814e893b12742ff475380324ab239dc0350072053a22ac11f0dba1152381c965130a25cc551897a88973e94891814e86bb490c70d433f86ba2932096c26d1f81015622591ad08f644dc02a812c8487112c0cc8b19233e2d3c19f839f048512763a886cf0939019603287948127086c04946db832e305c07b46b5861e0f42338c07300ee2ca2330c26104be355a05ccd090171195e28487528ca334a44348e8c81eb178c155810f0c4e0dbc0a740ad805a03d405640eb81d6463a2fdc03d087913ce3288e48887b0aac7dd4421839a24521f9c4671f890e3e1e58f7101ed02c6058825685d70064288803500f642b48df804b05f62d9a0dcd2ed1e8105ce30086930b65052e76e86531dbd03fe32f8661038103de0a5829501fe252400c82a705560ab446f891111fe24a43c380f70e7a2514391838f07e61c0c479414b81fe252446f814b125203dc4a28173037224442f7829b0f0e1cf439c87231f0643fc7ae81e7084106e607f8949029624a407b894511be04740dc829d11fe0bac4018ec1128506e607f8949029624a407b8945003222342fd8cf682e703fc4a4814b125203dc4a288df003222340e6869f128215e44a3893708d20fcc4888b4702e606e40f388ff15ea23cc14e882d16d50fce07f8949128215e444681cd022e17bc14d878709e60fcc39e820119bd06e61078019111a073407f89490d3e237c4a08947126e11a4052814b125205cc47f8af5053a252c70d83f31b4206e42b180630bf105ce08e85f701fe25242bc892901ee251416c8019111a1a7c96982eb12962474401887f0c62489c3a087390ede1e6c21e8b528297237c07f8949003222340e6869f043e23cc7b7926d04723eaa07fc229029624dc07f89290456223411188df11e6019c435414b8296361c4a040ff82962504494817301fe361c49b40ff88ba03fc4a241738296250449482951ebe1d043c98d87126e117439d8944829708ac446892911be05cc49b84690296251432b85fb05f9195e14a829b252a17dc48845fb88b6250a0b9c0a50d46019c841883708ba05cc4a243fd850618d21f9c88d12921a84441894082e70a5407fc2e9023e17d4233903b02e61aac31291a50b6e1fcc2fd85490b02133c1f981c11006190c07f9084829724a41fe8465125205cc95c854d245a052a02cc1d9023e0ab47b38cd100b1108691488f287fb0ff414a8d1102e50ff600c888d00be047c3388f671281052e232811f029e052c7d7829503b224a417e87df091e250c11c90210842108c31f875907fa355c84c868a82e7252407bc9f5064e119c00c888d023e195c4a08f67126e05cc14a888101ee237a0b9c019111a1ad43cb87431102119c00c888d13ea0c9c32b89410bea047c35082e924fe200c36d86a50c8205cc7ed46db85d21a8493f8803105a0bac488829b11bd1ad608f8019111a119c4fa83270cae1b6c4a0465783961a84052857916a61ad47bb8b930ee214d43a1888124fe0a5432b90f912951cee08f86db9ece24dc651845f128519c60e580a511063d8433886db0ed642944fa470384f648a40f385e921fe) (q (ReplayFast.packedGroup 6 0x159c33f832283d3047c0de41b185f629bc0d88a99133e0064464806703961a8c0f48223157614f44a38ab3016e43541938efd08b2117455b833d0e0a17d414a829d096e284407b92d320fa2af20f4c99f03622a6403380a910d6028c3a2845908ba20dc0f48ab7052a0bb451c41b183620bec53741b185d200644cf846903620a9415385f7168e4a5411680eb1c1a086c81082390c7e3022152c99f03620ba400c8f5f0e7a1c8c15282f71b0e31d217bc99f03620bdc3528f5f0e821b7c23480191192072c17483071c1a017c247830925ba408217bcabd05ee017c17c43098082452a17bc0191192072c4cf81b1157a1a7417b87410dbe1e4c17483071b0e2aec1168fab016e08e417c80b180e601dc058430791923d8455942a59472079c18341b1853a0a6c5088a39164217dc6018a53054a08bc55e81b1061203da183c5e921fe27d455b42f9803223240e5846920fa03dc02081d1051e06c497190bd14a6284455b872114710bce0208c2885b73efc355812518621c4a142c26f12c107de0fb8c45189107de1a7835b1bad064602087ec82b3145413791c2824707ac1538d3e807f0c8401f8f710fba048c00c836f22a247146618bcf2075048e01f801906423dc409191c519860e9c86a81f682470ddc190803f0fba144482281eb097a20142644109998a302c6f240c985f20a1201fc03f0c2a411401f8035032200642f080c901ee13247d28182819306c40208cc316f100fe0c88123007e0d24175403f82b2411401a81910f720c8400c853505b6494c01f804b00e6032454b8a9d160e230201fc159008203dc8228109006a1ee400c8535021e00fc17988c72566233a179c159208a00d43dc8109021e00fc19092530a6a116c1798b0713ea2afa179c9f515690b6e084805f1576232454c82db00e62acc087803e82b303348228191003206ac179822d097a35240fa821d02b21322179d045006a06440fa91330552132216dc0a50af210820cac04121f506461bb82ea82470bac8928e7f0692391c67d8db11dae00bc32b4059832226dc17d8991024626d402c88e9135e065407581b1052a25ac2e682f2832b0164474828f1302048c4da8019112e07340e88041135e266c22f84d321b226cc581896a83230bec4c88123136a006444b805911d207344d781a9214e26043528605256e268418384d3052a4a944d9412380b223a407cc04103a205a40c8405980b226cc4d784a908b603e4091896b05f62c844c889771fbe1e3c3bf88010925048e4d780591366116c25482fb024503e64d780591366116c2548019112e07144c0819512d603e48d083bd1ef626443c682ad0c8e49b44db4195930226bc02c89b308b6006444b8809100e094416d89b7055234f44c840598032225c0e289af0952102c4db8059091225ac23385f5099607640ca44cb935e12a4091c991059a3f8a02cc11f135e006444b845f13363d9c02c81230d4a17d44fa89a71322070419380a50d4615cc5c94489881626dc155818e8817006444b840b0912201c40482db130204ac323878b0f064144249d0bf136912264d784a908be266c02c8da31321102e34d89af0952047c00c8897038a0b4c81d89f507ce0c9c205845f13363d9c4d380a51726439c33a878d0f6e35ba205c6470ef212ca0dbc041036d0fce0e3849722ed0ef67ff8f7d1fbd0ed62bc869f21c90a465b287cf069200640a382fb006a1d4c03d804b0522448c691822d16ce162c8d742939d862d9a148cb6506921d4c01a87cf0032051c0e982fb1d864b1463140b580b602d20dec04125c10446020860881cf06f4073883081c30384020811084ab16ac12d86530d0108ee155806f002638da112c7ff153d06564fa8059055a1b720c7c6a50bc228520b2c2d302c9063626582548303060424784a5092642d44d64181875a406a0b2c69b12ba43b20b1c0411e49056640281f882a31dac4d1412b87ce40ea086c2250219046690a84ce821b30846388ca482170ed495a41078082058a075c0410b79015e60c8041821a3e947e08041052e015c09f8b1680af3e940868041052e3f048f6404181d604fc09e810b021a07942788fa5023219147e08c97020e0bec81383f308d2010414980570dfa2034101812b0e06203c0c081508257074407582fb00ae06540b28107021604340f284f107e6325c7d281190c8a409c02082931f82203409e86fd027e2ea4244846909de445c815835b0475015e09f813d021604340f284ed192e074400c818d0c96015c305404181d611a4083810b021a079427883f305f604fc09e84ed1f4a3f0464b811903a205dc09582b3222e170400f818d077a01040ac412b9bee33246fc8df11eae367a075c10b021a3e947e0810700320bec0758c79176903ae0868fc11f4a189c095813b052a0464322902705f6042c0f284f1192e0a440c7816901d6102c81d82b323fa0e0c39744e1a44e29aa267ca01058a27ca163c25b132902be16380ae80e301c481841b1821a06c2217c02b085d076e0ed85208997198430e41738a9a05ca24cc301115d12362128f6a88470734819441386921f621a0c53308ce0d02207c40f1ad235042098d5c881f49e421692c287f342243e043e3a072440a1ccc671194d0e3e255902e86e71a6c73c4371845e171c13c42a5854a2012173c2e708d2084a173c37306e2) (ReplayFast.packedGroup 6 0x325c13682f1051a3efa076d1250a1e386c6d08df51c3a370c70a8209058d01d664890c918b500b6037802d00e9026e0698156805b325c28b803d00f2064401681ff05e209e418385c301da2b92016c0790322026c178817f005a3a9a0bfcc2b1aa6080c692402d832201e404d82f10372155c126803d041e3cb41d6802d02fe17e2126c079032208061008cfe82ff05fc12082ee840333341018c1e837309346d0409b8446026c03c81910efa07e204dc1b900f2064404d8ee0837301e40c885350136386c1018c9080eb01d403781b904020bc40ff805b007a422c2348380849b36d41018c3c8107020c79c91d68483316c1018e4a8437311c1018de2840300f428b821b1c36324410182011dc1086e10d809b849a096c28082031bea34946d08e1d0482333417780290f6a194c2b58e0f06ba026c70b425b9aa6392c6da8ee319fe00a40bf87b51fba141c329856b1d763b3c1e0809b1db509366478c2b18b630f4649831d183e1404016817f0f6a194c2b58c850782026c64641ff9b2648fc61d81ff191d086e28b803d04031c6c0a741b980f201ba03ac19100df33847428e291b4e01bc69c802d132e096c6e880751d0e054c7ee86530f6a39f4138856a80eb096c6e88da71d0a3384178826f1d06448c63581b90b9e08ec00680171b0a0abc785851f040244fc13d80748373096c6e8826f224631ac1788e830b7214540378d39132e33840168da71c523a140dc8dff060a080c02c821b055e447c126421b80fe086c6e0425b80de34e44cb8ce1005a369c7148e8504b2450438786e722e901be7428da70aae38a401c8fa51d0e054c329806f1f760944136833c80df3e9474380391d0a369c7148ce11d06099c6ff82ab1f3213c412d8dd100de09a43228d8504f60abc89f87091e5e301c09d8c6a84b7194c12d82b10b561a448cd81770e6d099e7428e291f4a3a1c32981531b4e155c1828267067b374419dc5ab13a9099e7d28295007209b43228ba921e61d920abc07f02ae2f8a0dcc59319c23a147148da70aae01fc1338dff060a06e474385690f5a1ecc7a687f10dae44fc6e882af0c8a34e47ee87b525de39f4138ce731c861f720dcc2671b4e3a14670859305e23e947418d390a02265c01681b9075a3dc49628d2304e2448c0a442679c5208a415582671d0e040428a86150c2e4b1493782b70706160c2c08c311b963eb488b42679d0a369c2ab8e2919c2164c2b487ad1e9a450489f8dd1055e19141338d391fba39f2182c26104be3a1c7d28d38841710c410542879d0a3b846aa8ee5050e0cec6ca823b060a379219dc70b0e921e9c1008a4c86631f6c3b68faa864349bc11641918322145c0f59125225a189a0c8c51703d644c401e8f3d0322013c7d28451003206ac900844b08120eb4814912500be44747da8a2705f60d1447c902713ea4b7c491898312a20f7463e822d041e0c84198845b2106353c6ef8db10562247a198c34d0952084c52b8a7a8643386c6668da11a4a00b42ab817f0bf108261d6820918a6382c666835d1c2e400c04d8d250662384a0bdc6a502f5097612e8d791bce099468d431d8b8a3222183c241060e07f46488c5b192630ac60f8fdd19110c1e6be8cbb1b2a343c6c78fdd1b2d0bc630a86130a1a006439d8fa503ca053c0d5826f02e60bec2ee902705d608b47cf903710f50bbe666817f1be90af63288d24855315e47ba906c844311dc5cc80210749075611081d4803741cc05a801b1679079e1cc82bf038319247da418f83ce48a20acc2ab100a0e6484a8b7b1f3e189c7da8159057905ee7f5862481830bec00c88d3060e253c0e28a87031e286c1668059053a0bbc3a0879301820fcc56340c18032234c183894f038a05ec543818f14360b3402c829d05de1d0436f833d0d4603040d8859f0e8a02a20bdc2a91596016400c88d300ce2a9c183894f038a2a1c0c78a1b059a0a7417787410ede1ce416c82f1091e125c2568ac7036218fc17e832102f602f436081c125262b0c733831c864300644698307129e0714543818f14360b3402c829d05de1d0436f91031f0a2b0c2cf80a885e32a1c02c818f10da286a154c059150e063c50d829d0675063e0c782fb150d063e183894f031e41f4565418f80b20aac0c78ac505522a9c1d3829b064228f2154c5e1055206c417884691fd64b4a154c307129e12b41548aa705f62a1c84287df05a20a544028aca85530c1c4a784ad0032234c02c81c500ce2a7c78c879109ae0dcc3518acb05522a1a1ecc4ad10ad0ef622e9100874f117417e433b860e20ac4a7430780320bec1838a8685e342844a7801911a64a6c54386a3091e071426b87970e8611a419d8a1b15ea0b341788a3c83831a9400c88d3014a0e9c1ec85731812070451e85f5022e2b121d3c327087e27d4562430785d208b418380410fbe123c0cb433d91a63d84561432180320aa411685e1100a07544384307843e2a1c14a8059053628f40b180eb0ea62d1a17cc66f0cea167217bc22d20e614ac35342ed80822562170c2e122e50a962fa90ce8473116c4fe42139f561e4478c81cd1ec2080c58341d581561a940658bad0cd63a2c94281a983f20f2c914821d010a2cf2055c239035218145d692b723722ea41098459052a0aac0ea822d08ce010415388a501560a4449c91f8847306a430289988437)))) (q (q (ReplayFast.packedGroup 6 0x3f04046826d1989001e0028fa5208a122c09e8d0304a209b46768cfb198a0d2c212800721a609ec81b8cba80533e946594005805204dc6708191029e3e940278ce1011200b46808cd3005233ec6818507012a33341308191183e02cc2e887cd0f8a1ca43d3829f04f6001467f8381067e17a465d400599a6340c04a8ccd005a09840148cfb19c2064460f804f0112340428380b30ba21f3439482a105d21f2c36687c30ee6020c7948f4f000a0d0c67c804113d902ce2d585a9198a33e413682ec812b479c670402999c20254014808301122c9c027802d016502560148ce1012a02241b29025075a2c9c67f8ced009e34042328cc50a3a0c0428090ab19f216c47e48cc080533384659812109b633b420483ad2262307c3098cff005234042808137199a2b5436286cb0d923d340f686e50f6244ec21b80d519a6097c07d8183078e33bc8b28cc0826f01e4670412199c200a40168191183e4bac942836519da340c67f850319e9035606780d522b233e2014c0290322307a05fc01905d204845068137127a0a3c0558e2b156202fc8424137859a421425480c082430ba41558121127a04dc1618a4b0fca293a09bc2e91d36421422c848f095e2ac42f0817a8243006414780ab008207445278ab116060b145558ec1018103a604890ae81cb071c40f40b9a0b23d8203ac7fb1d6a0d6c735403b806e04dc09c803b1d3e174c313403b992e09dc01b8139026e07440ec81a7008e189c28785470cc6325c1368d1d061e013c0168074806f01e49428469035e4a1423480eb007600dc31381912062039201bd28501d602e401d8469006e143c2a3837520623de472886ff036a0e6c1ce84031cea3e7c2f181210c4902e601d804701720f340da40b9a50a11a431380eb007602e4072c2770bc902e69428469032240c201bc037008200ec1368764806f00dc2349284806f006485e80e50a2616e401b82ab04d6401c8a28aef004202e48f0868a806f03942dc90bd003205340a781ab009a00dc2ec908b05f607044b6822c81cb1d5485e8047052a0aac1568199082a03940d99079224a46e49498193055a0a5418781fe81cb011c18780e901ca13dc278828f0cc607fe01684168377074434486b0808f01e40dd928508d20dd40a7803b194e03ac7dd826d100a0bec68e830f005a011c03ac98300e906ee94284690c4e3e949428469035f06440a741a5807e00641b781d315b2093a0c4cc9b0862347a0bfc30f02a6142428282f11dc1055e54d844482970acc80a8ff6821309d469740ed87460e9427784a081c312a40d840db86b22f5c3c0846081b303c41b840bf894e030204ac03b012902ce020851700ea00ec00c81e504da0bec0f28983164a091415d80b30641020e0378089065601e414b91ec80eb01d404182f10655020e01d851700f22ecc0f2407585f6264c0208a292109013e023804f1f4a020c2798e4e809f39347d28082808f01bc0168089017e3e94023853500f2189a023c047009e3e9403a83671c72194c757407581b6392a027cee106ce3ab2023c03b008e3b5c770850f06ea40341928c91075a3af402782f11dc9013e68080271c9a002c70d8f4f04c21b2c36487270da60a841688b68808f0c9c02380d900ea013c89280db8ca63b8a06cc19105e21bba023c3270076017c1c0850f064a03640238e3f0ca60bc475f40d999a6194c06bc2f11a05011e193805f0702011c32783490102009c80683ad008201b436284fd256a11ac26140bf88d2022205ec5550a3a0c0428086f7008e0c0427e86af07ea113c95a40bb84da0382044d28500dd020e5b9814a80d3159c76e402d80de00b403c80690322325c13b826d037210241d680830112086c75182c71dc6080c64940899c3638741638dc2810709046fa406985f6325c1368251224a0bc40348c91187a316c6498c470aae07fa034c15705e22c9c64b826d037603b41fd850f007607f40418e4d1afa36947278cd31c720c0402380690e1e1ecc5f187e1041e39247df8325011101a666980271b4a01fc5dd8c9704da37247268f8b01e21b3436b86bd00d2035c06c80bb017a02fc378822d1ef6083c2048be3075a3d348a187ad0fc20622041c2f1164e325c1368157037603b40fe8f8b04a2143c01d817f0a4e07e423181091b72340c7578ee51bce450403f80270602011c38786d70d7a036c76891ad081211ac1d6808320163afc1928ede82132c9c1788157192e094413681bb01da07f40bf852703f2118c287824507f63e2c29a810917f636dc6808de51d5a0ac403f80270602011c0d787f119e61b14387870d00d21af438e80bd017e035c06c8237034a0a6c3df8599149106be1368de50562094401d855b1d7a0c942048edd075a0b52084cb2705e209b4128850f0a6a00ec3298507021216ac0ff85d109c615442aa85570f861f2c3e381af1b5e33046d68db103da1b343d88697064a009c023832f081236cc03480a505520eb42b641098a0e194c7c58dd51bbe367466281090602011c03f802701321f1c35b89750ba2033c4668ddc83ff141c32985ab0ba21f1c3d88fa3075a40320bfcd951b2e35c44f48d7282af325c1368251224a0bc42c9815702fe386c6d08df51c3a26ac6e1417f82fe07fc0fe8c91187a324c4d58c4683ff36546cb8d71135635ca0bfcc5b03fa35f20abc5a30446) (q (ReplayFast.packedGroup 6 0x372c12591cd02963f146978e4b0daa1d5c5d182d6811b0bec00382ab003200d403d804b0ea644746918b66810704f409d806585f6006401a875300f6012c0028b6705d6447202dc0e30329015601c80ba809f0bfc7e184008093043436d404583ee374c6e78355188500c625c90b480530bec014402b8bea1152014c0bf14d1009605e86d0803b01fc1df850901a20c3200dc517259500364c290611fda4212003c2eb000b164c0018007003600140c8806f005e0efc00e8191001a01ba00ec19104560d24022400d898a138c2ab853f1b690016003801b000a088c2c98003001a325c0378149005e0efc02d8291098a155c6da81b9172236b200dc005000e088c7708e1b0452393400d8ea31922348c64b806f1ce20d6c70c823e8037001c0028fd3001a448c628400d800a001c6914005800a00340038ee1000601e4037802f0446164c00d82a30276051c6ca8ed702ea147c1ab91808037000c00280071b6e01fc726926f001a36641148ee100f201bc0bf82ab0b2632441ad801b061a10bc0bb8d9504ea08ec15d401b800e0014770807900de32441ad8e4d24de00346cc822905560eb47b8801b03ca13bc143802b008209d200dc079000a39340068ee500de05fc01c8d551b1a10c4132907a801b001c0028ee100f201bc0bf80031f4a173c0808d8d002a32446db835b00fe0c341d68f710c22482a002c00700f201bc0bf8003005e088c1158593077e00147d285cf020208a4009800d00fe3d042ab87b3098a1b5c68f92ef2475003603782ab1b6a452461e8da5085e35c411d878505ee16ea002c00300f201bc1df800702fe00bc2c98005027600348a48db91b4a0c5c6738f32801b0efc017855707761312002c00300f201bc1df802f000e164c00285571a2e131417081470311001e178851102e6088c2a6800709ce4a140a4800d016a149c16d858d04da41fc00d86431ee212fc0fa400d82923efc355828c800f0bc42c98003001601e403783bf087a009469380051a2e187c17040059a2a36e41058da4800700346808cc10aae334c00c8ccd000a0074024800719663e946818ff30ca6098426f8cc50f861f2c3228f4d0e9e0abc001830a800f0064024801d19a633046808ccd000a001c67f85050062097c18c92451fd241ec3a3874d19f2003c7a687a100520c8c68182cb09bd01260038005061e0d24893804589060a42014ccd3199a3e94659825f19820064002800719fe141418785bf050a331415880d313e225fc7f481e104020d2493a8290803b334c6608d01199a001401485bf008a3e94659842d084e33f467d801d050a331200ec60f19a63e94659825f0b6e34042ab82b101a601247a68717040e05540ef820f19de09ec13e8477170232ec00e8c7701fa07ea024ccd3056200140188d01061e1b8c3d6917502ee01243278bec809316dc28a8005000e33fc28283b10df233bc1d68477229e131c110844d16ba03fa022c557199a00140038cff0a0a340c218865304c232cc322833b19890036002800d008a340c2188425196604fc67d4045800a3e9430b8cb3084e33ea014c005061e33e440e841b00510036155800719fe00146608cd3001a0abc85f804519de01242b8802b047613bc27d855f197607ac8258c1f04f60192024c00d055e34042ab8005000e33fc28283ad0092340c18d8fa28093001418783ad1a02001c67f850502023e942e78c1f224e32cc00b8811224233e492282d310850116680800719fe00141d881550ca61c3c681874f02021e5460f402ba17e00641558571047603b41d48cbf24523c0c8be8f690d0e0324116400d800a001c67f8505061e00ac68181011f4a00348938cb3198a034c12c8fe8805734042ab81dd055600140038cff0a0a0bfc7f98cc504763d243228cbb19f232cc28f85a909d63372003c005061e001c1558d27087a18540058cb3002a005c68184310056334c6608ff30ca6155c6628e770496091c1d68f7109f637b2015c2a7000f01142938007009241d2003cc1f05e2340c0158cf9199a001c6598263000a10c428580450a4e1444187805300923efc39a805b024a33b427f9191069e15446808cd320f6194c73b8183075a3dc423b910e809333340038cb305e2340c1318045000a088c6808cd303f2194c1a49010808b035c5a38ccd000e32cc65d85110092307c01a848b19a6013c2d48cf9000a333465d8045044e3312027cced0032098c00284310a1600c40278cfb06ee050c68086230ca61aec3408cfd0f861f2c0ed874f0aaa32e467783ad0e59013e1a5848c80930014666800719660114662851103fa12740158cfb19f20124676852506d6090a024c4310a160d3c6ba8ace808b098c654402b999a001c65980050a161f22003cccd000a0c3c0038c1f009e33ec3098d03005620742158cfd00aa33b40228cbb009233141368126808b3f04136802b000a33340278cfb0c26340c2158cfd061e207430c860701261392015cccd009e33ec3098d03000a001c60f802b008a3f04669826d198a020c3e5874f06160d241a781f913b633b2041c00504aa3402022c005199a001c60f802b061e32ec0a481fd008a02343a886cf010601b2046cccd000e00141878149009e33ec3098d03183e00ac185808386920d3c38c8cec809f013c7d28d02809f001c60f80050a1617fc212874d0f42) (ReplayFast.packedGroup 6 0x27e40488002817b27ec0e380bd015e23ea05ec005017a4352057c0c5015e041c4fb40b18082209c0588308818b02bc23489f6815f03f406280af00ce258a062c1b9069201040e884591c662c72057c00501fa055405789fb1402061c05189b912c64a7474e40bd81fa2804065809113f20c9c34f8155017a27ec0528579018a2e4a05ec03d140205dc05e89f7066a27fc34f8813102a280c873878f0f221dfc78c87bb020a08e405e89f7066a27fc19380fd1402055485c857d0346279c06382a700be11a4072814e820b19dc2f585e70b3616742808563009e00b43cc40e580763ec2065c0bd13ee0c9c500869f01fa032c4fd803d140612bc78e8b5b02a6017c4dc80f108d248a411a814e81970f8c5a940c5895227f205eca0112c614f407e8a01064e1a7c0aa896300ce23443af40af815e420c07e40af8d3600f4501404b802a1a9464e4049802a1a947f781b0807b005401e832b052e11a458b403d802a032c025803d009200545d6804b05f619ac11980af17520a9c099814505f608cc02380bd04ae232c59e40bd808e0f2a057c01503a9012e02480150cd6011c5d6863d0c76032c91091b909ea06a433d4049802a1a9400c849e807b0ff4353401585e2177c2f081e50d4a02bc2ef85db002a005c01e8039018a180c0bc85190c2e02f402586050cd218fc20382bd081e0394024869504060ebc73480f70c9a11b2072c0af007a0f42062c0af00961814352866922c61044139810507a203da05ec0bd08d2001a05ec2f10202177c2ed80af0bc2428c1d540af85f602ba05dc19500c902be2ed85df015e30c405d40af8bc2197c34586550bbe02f2025c5df009602bc2f086550d1602f639d81e4815f012c35280af05f6176c2ef8d09186203040548b5d0ae6181432780e5017a22448428167018a115c370869f236e3e4481e8a790fb62d4c2808f6f0aaa46143d7856e817b039417d8605017a3d4c49640e58bb6177c61880c11a1202a407282fb0c0a071405e87f50fee24b40e581d70d42044c26b41c585f6176c2ef8d091862030405485e101ca181416688451be6211c0e280b481cb012c17d85db0bbe178430286a5120627f407282c313e2076c334848f03a5076e389896883a7206c40c810d1a1230c405480c1038b044c7c840e585f617844fe810d00961a947a980af891e19a2025c2fb0bc2012c4fe8605120619044f882c30c7e286408684971ea5012e32082fb0bc2181402581d71be5012e17d86051122012c39587390e621e4c31f80e50182417405a904f1f55012e17d863f0c8218b42f08605015e071402540af9be6291454280af1eb6218c51741c585d21814448863f0c8218b42f08295054e0714060869f24561d0439c87930e56074c4818f131431074e174889103a6075e16082cd1241074e34f84d70d3e074c0578a3b092e244a0e9c9211e262962057c0af21c625320e2c61524dd0396141926e80971a14352804b08b2328c3cb87430bc21814351922705fa039414e868c81cb240c07289f081d3071407441c7800a08ca0e0c469068103d623480f481a3034467b8a62819b011c1c1404d809a074402082a70a9a11a401b867b03ae0a240668c2924521102026c61f009906e61a481b9009b01040268c18837f16442c7841283730d2400281d1006e187c2338291114a19ea0dac23104fd06be020814e834f19f442e419587d2020a0c9c4310901061e3fc929682a7061c0d088568217163c1ef40fb8d5a012a05dcd09046502e60a7803b06fd024e02c82f5210a1d0439f86df0ede1eec07d80b90126129c05d40fb9352129c4d240b9a44e11648428181091e017c88187db10fa009c05c830911d502e604084950b4a042a037c05900de03ec47088db18fa416a037c06f1326024c4d480b920bd01be83e80ed131202942578ec8801f0bc40668195000a00fc1d6912500de001c1a4837705c2054c189874d0e961e843d8800f1c3a386c2eb8df4801f449403780070692001401f83ad06ee0b840a983130e8e3d340ca81931aae3b6477282fb1c1208cc007820f17b636e20c9d12500de001c1a48005007e0eb41bb82e102a60c4c3a687a1032a1754003837703250666002852e832b094482241938b8e169c7cf854b052a48846a48005007e415401a81ab03260bec1194193843a1584698839d03e106260028c8d007e3b6a0c1c2df01461bca0bdc067130d02ae0718a4916a6290a00cc019015505d600c81be82cf00640b34173803233620aac0191a41052e00c909a829300646e641478032313a0a1c01907b904de00c9274824f0064907412580321fa2090c0190fcd043600c88a281ff006445340fd8032228207dc019110903b600c889281c7006445540d78032226a06ac0191139034e00c88b481a3006446140c9803222c205fc019118902f600c888e8177006444a40b5803222da059c0191179025600c88868127006444c408d8032222a041c019117101ee00c88be80cb006445d404b85e218a2003c2fb006a0194891807b00960064003804d028e1d4c002829280cb00d403d804b000e01340a387530032001417d822d16ce21ec8d8404d806a01ec0258065011a448c82280190ea60134156886116cd013601a807b00ca050404681e509e213bc2768c9722464114026801903a6120c04187530b2608a45a3928f2372))) (q (q (ReplayFast.packedGroup 6 0x15740b6810f00aa078c69d80410322017c1a480f50982408476f862b1bc201bc0c440f580e6043c0c883ca817f0bec13a409385f6071a037ce1703de364202dc04d035d010e45680fe8067010c22c805b127e17b40198aaf05f613845038c1d00de3dcc51b405b8086119c5568aa9017e07341478a5109a603e45574043817e016c02f802901ea1b844ec8043012628da07ac5ed01ea123c0db40f580b6017c0218a3700521a7c05f8295055a0aac2f68a6b141e0a3c7af910b14a2445c0da405b80b6123c18485ec80b7010c51b82fb00dd010e2fb811d054e016c0218a6b0bda4214503823d1839010e15385f701f62cc2019c0bf0052219c432803301ea2762019c69f1e261e443dd8f190f161cac7c1879702b6125c0e6857b08ae028c0c1817d042a2b343708f6f223246dc021851f0a0200ca07ac15b092e00a434f80bf039a26740a580f508e9052e05f80290d3e3c4c3c887bb1e32219c43286750c6e18cc17c859b0a0214dc10f8f4314d638f41018a9e81eb2674014891907ce40ec1c280bf00521a7c78987910f763c643c587830ed62ab41e488a50cda2a84016838722064a641c48eb68127087c037c99d17a629aa02dc1d100820532000c03d01d628a4000899301d6053c842400181d6016434c864f0002236c02d80f507a6053c46d8891012601ba000c0eb1122016434c834920fa12bc87380ed0f1a1e443b48f190f7605544c4815d0022052c2b390ed02ca2a7c0a983c50b32055c000819282bb016434c81c70b3e0f844c7838519c9055687387910f763c6425786990af202948778b0717263d8494c808f0c4103d6327907d11c2071c2c880b721aa167c1f0833925a2359c1cb8395210a03d448d405b81d6016c07588910c9e01640c0856707f2053e0f38982815743540e34005800a02aa037c00500dd024e0028092805300140144145800a081201dc005007504de00281a4806f001401b40c1800a030202cc00500b104660028118826b00140fc4133800a486a094c00515b1046e0028c7c820b001429140fd800a3092077c0051211039600289d081c3001453f40b3800a02ca06ec0051265033e0028a488197001454840c5800a289205ec00510a502e60028854814300145464099800a2a52044c469029d021e002867a80db359c0364085807a20b203fc4ad044901de05080c680db246c696405ba0fa03da01fd0b51121008e1dc8eec802300141948023039a29d434f8011007e13643c5876b00b629b42bc8b5324620c9c29a806d0701016e02d806d88d2008a02dc023002201dc03681d101d6013402d406d80460a94538832914ea1a7c0e6803f09b21e3c3918051139201fc15582a7015e28b408b806c80ff03dc02889c900ee19b41c285910652008c53a869f039a00fc26c87910f7600441a4883910760b9c0a780b901e214d42a58547138a166417c85750aee3b2c539839f0d0613fc53b8e250b4e15940a9804f0e2236a203bc023054a29c41948a750d3e073401f84d90f1e1dfc00883270afa28b4153902700aa053a01fc4590046004453a8329007e29b40528987005a0c3c1c1837b0a6a0c9c7bb403f807e008a036c9870bde0a640c7828080470ca452f817b00da001402889c914ea297c194803d14ee1a6c0e689870a7a251c02081b914da435401180b7191e1e8c0dd406d800a29d452f8329007a38944c380670a7a13240c4405b806e0dfa028c20f038d00fe15280e48067155c03f802700da1acc36286c91e9a1bdc04c815d0645008e0e38a750022297c02f8329039a435419389871d3a117c0d8401194ea1a7c02f8329002211641b69083062a071a008c98700ee0d2453a869f007e008c02f8329039a20e441d805108a200cc71683510236033c07b805b09ae3c74764878f0f161e34047808b0342068c05080a50efe1cac7bd86bd00221ecc3ad8767010e02245398085099203dc7dc8803036207cc51380bc8113073434f84d70f221eec3c587831d96419433a863705f2214429c856e810f06b48b0857510a1021604280ef0eb24444117836914ed02161f383ff036229c422d84430f123bca02dc0e101ed014603b807314ea017c194812f00a204bc0a08a750d3e017c19481cd107220ec07b805b019e0224062806b0c3605ac5398b971482200c7898f1d1d921b8431c808f011602848b682b480b7016c03b8a751c5a02140358c79038d021602f832902e22e5c76486e1014a27241f08a6c80b729d4194838500b603147168087010a01aa062c0f7025e050453a869f00be0224035861b02d629cc5158a40811303dc065832880b704bc03b807300be014618f809d1d92123c0584033930e01dc039803f14ea008c02f8329039a11440d581c7005a0c3c1bc8327171e29b41f088cb0cca03dc34f8385074229cc765862f0c7229dc7dc8a408047017c19481cd027a04d409d8129000a29d434f80dd004638b44c3805b0e3e420c86e8a6d1ede0f844e44023807e29d4019805f0652073452f8089061e0a441938051171e29b488e802280b704d402f8459065229d406280dd00b60396538845b0361037602080f701ba032e04e81b109523b22062c03f0066297c09b8eab0111016e01f8d8b1c5a1c7c81d86270db2016a057c0c5017a03f40028a01015e23ec4fe84a906620e148cc802d12c5031605788fb01fa) (ReplayFast.packedGroup 6 0x34a062c07b016605dc25a90bf028502b6025807b0c8e1e443dd80b3039200040e3859f01a615e43f58715009f02d4059853700f61594107812500921ccc50480c50315012e08d908303921364025879100223c6406380a3009e2a042cf89d2809f0724000804f038e046c0258011210612bc26c87911e32031c0d087bb02ee167c07080cf18de02b417c90db005a10c453c40ad8096004429a80ac819f42fc93340ada106167c53c8469012a282485f8a42809f072408d84d90f223c6406381a10186000403b878d1ef6012c027802d095e023c0bb800105fe1414067853d10660c5c5318747015a2b4485f8c1c819f02f4010c6ed0041013e257811b039213643c88f19018e028c04e800100ee012c008908302ee02c40278a61005a1d7c19380ae809f12bc0e484d90f223c64063809f0146068c04e80c30f1e1dec3bf804b00220b94193875f005248c458a86770aea15dc2238a65009e298c0148565106a12bc81d90bf07ce28fc2198733018b1724388404f8052159441a8833011e1004027874714c602b435785c907e210d2058c573236e03842c880e4815f0c3c1728a7907960f44148847d12aa11fc17886350fc605d437d40ab87d212447d587911e3201dc3dd878b0f061dac34f8f6122060cc41c3929900c6020407c83c908e6057c843407f805a0efc00140598b32159c03d8bbf1269012e0e6807e809342fc071401581ba24d449580151261008685f80ce802b008419b400181da00044c2803d1326012c4c6845d0092017c00a88db095e016434f83bd0f1a3dec3c5872b0f1e1dec80e8989039a262c424898f0156003c15590bf12f2301433380d9141102ae07681650dd612cc008897907ce217a00ac03d132606e4454828f001e25e486c898a8003012c4c680ed00b211a40008295054e0aac4b8800f002a236c147897923de1c943c9929708b6262a00ac46900020aac00780ed002a262401e899302ca05740084015809626342348001054e25c408b82dd00b203b40e6869f014a0554077899300221a9400a898f1316116c656404b93ea0c9c233811f01da016434f81cd00960cd44c480a50af22e3c5c9805f037a00f4514404b8096261422f898a809740ec1f389f5064e119c08f80ed00b2073494b878b0f1a1dac3c18f7b16a626241528049007a017c4c981bd11b628a4828898f0096199c85f8978809740ec23389f501e2262c055804b0b9a025400787bd25aa04dc5f540ab81da01643bd878f252d012e4c5903b07ce119c07680590866012c94b8b07138a1e344c486750f6e0a947d9804900be015c96a86b8809727d419380ed00b24a5c3c5876b16a62624152898506b601264c280ed007a264c02c81cd009627d4233903b064e0f9c4c5845f094e442477e878f0a6a1d743bd809506be012421a40958b8e1734313806d8556003a025c98501da016434f898d08ba0ef480e81870f1e2624051877f12b643541939069168e05ba024c30f01da00f44c98059039a27d481d832707ce2e3c2118989131e262c22f8311086200441c983cf097211ec23c88db14120afc4bc4043866a02aa01ac18d0422003a010c3d70f7d003e007810d0126087c0578021091e003c0218903007a00d2021c00f20fa12b424b8a1d0092286201ad0b514b5008610f80af1ea600f40078021051e13e2010c2b3001f003c17d80af006a1f7c14a800702c5003e00782fb015e00d401080951ea6010c47681cf1f4e1e5c3a18881007a242c3c58783017e42fc2df8907207623544828213104a0fa448083271b0211ba01ac06d09221294253800f006a242c48380f70c7e012a01ac021007a284c07f8a5b006a0e141c983b5142d01b622f8459094e123c007803d121602c40194043841e024a007c4a9001e0bec0e480211f4e05dc057908520fa00f40a388231042044c492400f839200842548fa70f2e1d0c00780431ebe02ba021c21f253603144df400f85f601b414a80af039200842548fa70f2e1d0c0bb869f001e3d4c3eb8085007a02445df815300be03c404480430065003e00780af039200842548fa7065a1e5a036c1c9004212a47d387970e860eb406b803d043e02bc07a80af039200842548fa70f2e1d0c3c5878302ee3d4c3eb80bf058642fc2df8a23098640ec510806d08e20fa410987d11b7503d63eb80fe81af00f406b8021095205dc4df907d015e255c10980f51375031683e80c480ef018403b40f98aa618bc3198f4281eb076401b8fb081df02441ec40e7870a0f2a010c021018b0bec057402181ce4214010803d0189039e174803d018a0b4408c828f01dd01ce1f4819e80df0c0c0378391094613f435f87470dea0fc418c406f87ee1d1c18c83ef07da3e6a01ac4b902d200d40cb4015802a3fba01ac48705da0f3a010c4a70181003e01e80fe800f001c007920105f6409c0108469032218aa010c469001e00d40808fa5035608340e3810b0331003e037802108d2003c313402183d613c41558035087a01bc23481410042021c09191b910c242f41248ade804300840f584ed006a0504039812f09e2039c0298469032210f41568087028a31e41ff917a804307ac27885bf08d2041c2778191080e0084156803d098640ac07a40bf807a02fa037c13b08d201bc8f540f5879e0ebc401841f036101be0398035027611a417d81c715da)) (q (ReplayFast.packedGroup 6 0x3e9c5c9878b014e1dac1ea86a90e660122011c45f016900560048459002a023401180c908ba020c0e881b90055008e00a81110119005601e807b0c5e11ac059803f1231002601e804f023600bc448802318ae13543c5876b0002005404c885b10b224d40258a9315120024547903b13ea484c193902716a617a49148a8080131e4478c80770f761e2c3c183c908e201cc17c86330ab214e429b853d0156002200ac02f0046130c08d889118ae1354000804f002a032c7b789cf004a4354065832700b23b4c2348a6680b3019c74e4025804600bc49880cb009e046c4488c57000229f44a39083160e01ac5334015809e046c01788910046315c26a87910f763c643c587830ed6000402c80dd0fde24b4030838500b60054495910321064a645838b530716018c012406188de0f9c1f4903b125d016e44884d501ba3dbc1f088f080b318bc027811b005e22440118c5709aa1e4478c878d0f6e3dec3c587830ed600048329051070a0f9c81d80fd1ede016c689865b07de212c4e6800f00b229ec0308a47141210743334061964220ba02dc02f1122046c000802318ae1354027878b0f0641441f3903b01fa3dbc83284c30f223c64054805b00ce298c2348ed280b70e147b083e114f101668819083160e2d4c1c5808f0931013e08d802f1122008c62b84d50f161e0c03d8065011a414401fc3e7016a40ec05d403787c2071a017c111005d00960128b68805f008c08d8001007e00bc0088cb7005a13443c587910f063c643dd80370166026406581cd00ce016c06383b30342418a01bd0bb0ace0efc02d807a805f00fc0bb802300020eb4017813302e62fd494b853d00ce1e3c3c881870eba3c643dd809f06c6016c43c90ba805f0eb401f81770046046c00084d10f1e1e443ae877f1e321eec01b80cb15260194426884f0a7a013c0e68067128e01dc02d9231030e3a741b186770aee027c0178701212e421c3688115066500de08d84d10f161e0c02c819b0386073401b807b01ce418a02cc3ad007e05dc02c800280b7019c0614059823613443c88f190f161e0c3c7875d00020164059809900ce18bc7b080c701c202740d080a3013e11d423980e5070a16441f2832706c20d7c29d84530e0210642224059823613443c887bb0f161e0c000853d217648c42bc8059024a048403d8097009e1b4427e89c1071a11bc1f680b480b314f491885750af213443c887bb05f21e3c3ae8067030e0d8c0d0809f08ea425c3b09160807f05dc011811b000203240e680332432299c317803f075a011a027c5390aca1662023c02d000605fc186807d010211d201fd219005200442b384bf1db9008e000803f0046011c0e68067005200cc0278177051e010451f8631006200442b3838f005a3554164817f11de12ac0ab404f80ce073408d802909b23dbc3c68f7b0f161cac0198835106601840318927009e42fc51f404f895e19743338733180a026c0c54047804600fc02f8001016601ec064853d008e22440469231018a15ec2bc801101ae0352023c1b9051e22a4071800f21b202d2011c03f00be013c01180470119008e0e3803f0002018403181cd00b2013c011834900be011c06e87ef252e069c3c7878d0346027c052877f0ed224ac2cf82a50022389449785671d723acc0ab83c3078a19dc2ba85770a7201fc037844880b3013c01f805f008e24d2027c023007e017c08d800102ee013c04c807b0096069c0d080a5150211a42cf8011076e477c07890bf25aa02fa027c1c70046013c87784af007e017c08d80590b3e00440b28153001e03c423492d480b305dc08d80cf10ae0684763404f82ee031400881c70b3e016a011c023038d012e08d809900f6274c4729296804700fc02f805908d2013c01191050122037449a85671d663bd429a80cc8047046c02c8891007e013c26c87910f76009c23580110b3e008c06e892b009624d2011c059009e008c05e80b900420262011c059009e022c008859f007e2244013846b023600040568a810af243943f589c50aaa008c29c8f36815b167c08d889109b21e443dd878d0f6e3dec01f8001009e0184234805f095e01ac4e282f9160e15dc41f8841019e436c05785751e4e02b400740afa17e4b5425d8a42815b03cc2e58f9a80d711a402f80010a6a080c70a82ab054e003c16983810bd2317a027c891000202cc0468149018a00442cf804e80b7224400080b3011a0524027c0d30af21fac02791bc80b300fc02f804782d2011a025c1cd0af243943f583370b4a008a023c4692162011c02d8382807f046c025803f2106071c02c80af02d202b407080b707c211a407580412162011c0358477081a0302056c04b007e071c02c80af015a00c400840ad807e4a5c3c88f190186000402c802d077e02b2057c11b2106037449589350b3e036203fc789001207b42e48e9080b3071c08d803f21060734025800109b21e3c3c8875d1e321eec063809d00fe249c06e892b0a7a3a742c8836300b20c9c057801080ff00fc08d81cd09b21e4478c80c7013a05a40768001002201fc648868f1dad03b600084b90d6a00b201fc04b00f602340e38169007e12e4858403f800200fc05980d98022159c056c4691dad00fe05980c90a7a00fc008856709563aca01fc0b3097200fc06c92308097012c06280ad002103662bc80d78b3e) (ReplayFast.packedGroup 6 0x1c0018163001a314c004803d05f60004028800b006600440079285000a006460e921105a242fc49d849b0fbd002e17d8001007a001c0018163001a314c00480150f3a004c005803100ce009200ac00d000e000c004800f250a001491e40118f3a001c629800100a20b641678cc91bf2367c00c8df10a6a00ac00e8d24801b001c001800902c600443ce8013007a0bec000829d0062002c006401385e204a409a8bd900562d1c01a801716bd004600880070006058c00482fb007a00040078005001a00cc14d8241121e00b460e40118012001c17d92850006003c002800b000200f40b180130536005400d90bf0b7e1374008401b922e0b44162890c802b002400382fb250a000c0078005001600f40b19027005a00840118951004e119c01440138012001c942800b007a000c0b18983145242fc2df8011898640ec0178074801747f41f58467005d000e00380030012187c693907900090026008801505f6001c0088d2700220134008806d17b2005c009800b0c2a0cac30f8009054e41e47d7803b003e051401c801b006e316c86284b104ba142406d8437088100a60148405186d004623480030c4e3e94001801080771e748114005800a024a01cc251017d003e0498bcb001d00de12881088063094448d402f914a024a016cb21001d00ae1288fc0805309e40074027a5aa003a012c251024d008e137800e804309b4007401b84a2091a00cccc9004e33246cf8e4b1bf239046f88be30a021c1a001c007055a000c00d806d052a06e40148019000200cc02b84591f1e0342001c06d04a20084001802300760ada010c01b00da4a140118087054e00842338617114a085a010d079033a06fc010402380360a54000803d0bda1f7a010c5e90331006e003801a803f0afc3438198803711a403c8382802b001c004801508d20dea00ac011025a0bc41b58d4905f600440038fc1200a071c2f4860c8023001c0444009a24a4a142fd803b0111001608281350439000e234800300220104795801b0012001429485310a4a0b8c0e04003802206cc00180411e561334004801508ca19641ed8b55068d00560088041099a002400a83db16aa4b0200ac0110366010432c8002802304e402086e88007010479580410036002409e800f027e04e400f836b07a21f7407b8003002a0b340c28011191a385c76d926d0406202a00ac0151d41007e00d83d10fba010409f800f01ee06c400f84a91c92320c169926d0065007e00d8009027a119c17d8085226a48ea00dc4db001304f40048c971f820df2004c01b001204e409f801580823cac01c80550dd22c9410c805308764062004c13d027e003c00480151f82007c022825307d5005600480150521002602a8008802b04a45a38f0e8013024c7e0813d027e087c14580410072002415c91790366037c02e4009801e04c43818c391c95001617191f0800300040048459007a046c00a81cd00420094011800515121254317802b125a00b4531845d128e06e402081d1150629e422880710afd00b60e68349008d00ae00a803d004207340028a89220e1e2c3c1905107ce00ac81d8a8280570054004803d004200940e680051512441c3c5878320ca0e14828876b08722d4c01b8a78800b0054004803d0042009422f849108b63eac3c58783000a00ac019892714ca04ac828402b89223eac3c68f7b0f161e0c3b5845b039a046c22c802b125e2a3c0ad802d0c5e12145238159001d00ae81d89f5054a0f9c1938b53150241444954005802a002401e8021004a12447d5878b0f061dac22d845f051e00ac0b08a3f148e0a94002402b87ce40ec0888a64804b11ac0e6811b0266030422f845b0052028481d89f5054a0f9c19380e109ae02943c5879106a63c640ad8f6101ba017c1794021802a073401e811b0012116401280bd0172026406580c108be129c22d802901420a9407084d70f223c647b0805f03d2008406e402580460044012802b00622a12015c009007a008c0088025005600540e6811b0002117c253909f08b6135c3c5876b0062299c0218048805700c45494025802a073401e811b0012000401289351512117c254845b21e200cc26b8a8f00861e2c4fa8151150100960118015039a00f408d8009000200943c5878d1ede1dac7bd802b08b600bc0218049009624ac01f892e8097116c012878d1ef61e2c3b5802d217e0012024ca7d151600fe01f8b528087008c00880431516167c4e6402d894e0734165802c800b0014523803f864e27d2017c4a708be07345338927217e307451f802d8c62199c214902c805700943c88f190f161dac0e68f6f00221164542892d095e00ac53180670a7a251c06380b114f20274788402b895e02a45428011039a167c53c8f6116a6040c58340259f56439c253892c804700540e6803d00120eb487e8fa70f223c6401184c900d224d454480e908be116c5408033054a2a3a011c03d0012008c544845f022200ca011c03d21fa00540e6800908b2159c75c8b1502ae19d429a85c7071e46e487985c70c4e025415582b2802b002400a808308b602d200ac009002a019401180c9007a01ec059811b000202d425382a5207627d40698327004a00440628567005a023476e830f084e010423b8d4a804b02cc2bc84a700ca0eb40188891011a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25075 : (runProg 6 (evenMask 217) (s25075,get4 s25075 0) p25075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h76 h82 h84 h86 h88 h104 h106 h124
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s25075 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4216 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z980,Z5539,Z980,Z980⟩,⟨(R Z2130 u106 106),Z6654,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 Z3099 124),Z7646,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u1 Z201 1),Z4684,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1366,Z5731,Z1366,Z1366⟩,⟨Z2340,(R Z6854 u118 118),Z2340,Z2340⟩,⟨(R u127 Z3251 127),(R (R Z7750 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z483 u12 12),Z5107,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6038 u70 70),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3506⟩,⟨⟨Z689,(R Z5255 u84 84),Z689,Z689⟩,⟨(R Z1869 u104 104),(R Z6330 u85 85),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u127 Z2834 127),(R Z7350 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4417,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5576,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2148,(R Z6727 u70 70),Z2148,Z2148⟩,⟨(R u124 Z3118 124),Z7677,(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R u15 Z305 15),Z4815,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1420 u12 12) u60 60),Z5767,(R (R Z1420 u12 12) u60 60),(R (R Z1420 u12 12) u60 60)⟩,⟨Z2357,Z6877,Z2357,Z2357⟩,⟨(R u63 Z3273 63),(R Z7766 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5131 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1761,(R Z6082 u70 70),Z1761,Z1761⟩,⟨(R u49 Z2610 49),(R Z7107 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3572⟩,⟨⟨(R u15 Z732 15),(R Z5282 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1912,Z6448,Z1912,Z1912⟩,⟨(R u88 Z2892 88),(R (R (R Z7427 u40 40) u85 85) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4523,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1265,Z5654,Z1265,Z1265⟩,⟨(R Z2210 u47 47),(R Z6807 u94 94),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3154 127),(R Z7707 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4859,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1501,Z5810,Z1501,Z1501⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R (R (R Z6939 u40 40) u70 70) u85 85) u104 104),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3327,Z7803,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z608 76),Z5157,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1813,(R (R Z6142 u40 40) u104 104),Z1813,Z1813⟩,⟨Z2670,Z7134,Z2670,Z2670⟩,Z3618⟩,⟨⟨(R u79 Z757 79),Z5431,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1944,(R Z6514 u94 94),Z1944,Z1944⟩,⟨(R u113 Z2956 113),(R Z7567 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3832⟩⟩,⟨⟨⟨Z147,(R Z4564 u106 106),Z147,Z147⟩,⟨Z1301,Z5709,Z1301,Z1301⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6835 u94 94),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3215,(R Z7729 u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z440 65),(R Z5065 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5982,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2513 49),(R (R (R Z6994 u40 40) u70 70) u104 104),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3399,(R (R (R Z7830 u40 40) u104 104) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z634 15),(R Z5223 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1843 u40 40),Z6272,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R (R Z2750 u85 85) u118 118),Z7162,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3661⟩,⟨⟨(R u86 (R u82 Z907 82) 86),(R Z5489 u106 106),(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨(R Z2027 u104 104),(R (R Z6576 u40 40) u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u124 Z3004 124),(R (R Z7614 u40 40) u104 104),(R u124 Z3004 124),(R u124 Z3004 124)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4243 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1046 u22 22),Z5545,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2135,Z6672,Z2135,Z2135⟩,⟨(R u124 Z3106 124),Z7651,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4756,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1375,(R Z5737 u106 106),Z1375,Z1375⟩,⟨Z2344,(R (R Z6863 u40 40) u104 104),Z2344,Z2344⟩,⟨(R u127 Z3255 127),Z7754,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z488 76),Z5112,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6050 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),(R (R Z7032 u70 70) u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3519⟩,⟨⟨Z694,(R Z5260 u84 84),Z694,Z694⟩,⟨Z1885,Z6402,Z1885,Z1885⟩,⟨(R u127 Z2846 127),Z7357,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4448,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5597,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2152,Z6739,Z2152,Z2152⟩,⟨(R u124 Z3122 124),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4829,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u76 Z1432 76),(R Z5773 u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u48 Z2361 48),Z6882,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3294 127),(R (R Z7778 u40 40) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u76 Z593 76),Z5139,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1770,Z6108,Z1770,Z1770⟩,⟨(R u113 Z2632 113),Z7114,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3587⟩,⟨⟨(R u79 Z743 79),(R Z5291 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1922,Z6460,Z1922,Z1922⟩,⟨(R u49 Z2920 49),(R Z7448 u85 85),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4528 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1283 u81 81),Z5660,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2215 u47 47),Z6815,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u127 Z3165 127),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4869 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1507,(R Z5846 u106 106),Z1507,Z1507⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z6971 u70 70) u94 94),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3353,(R Z7817 u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z612 76),Z5162,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1818,Z6158,Z1818,Z1818⟩,⟨(R u124 Z2684 124),Z7142,(R u124 Z2684 124),(R u124 Z2684 124)⟩,Z3633⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5455,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6530 u94 94),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2971,(R (R (R Z7581 u40 40) u94 94) u104 104),Z2971,Z2971⟩,Z3847⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4588,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1317,Z5714,Z1317,Z1317⟩,⟨(R u124 (R u76 Z2288 76) 124),Z6839,(R u124 (R u76 Z2288 76) 124),(R u124 (R u76 Z2288 76) 124)⟩,⟨(R (R Z3227 u94 94) u118 118),Z7736,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),(R Z5070 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1606,Z5992,Z1606,Z1606⟩,⟨(R u49 Z2522 49),(R (R Z6999 u70 70) u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3420,(R Z7835 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5228 u84 84) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1848,(R Z6286 u118 118),Z1848,Z1848⟩,⟨(R Z2775 u22 22),Z7167,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3672⟩,⟨⟨Z922,(R Z5514 u106 106),Z922,Z922⟩,⟨Z2084,(R Z6596 u118 118),Z2084,Z2084⟩,⟨(R u63 Z3031 63),(R Z7621 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4360,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1141,(R Z5552 u106 106),Z1141,Z1141⟩,⟨Z2140,Z6706,Z2140,Z2140⟩,⟨(R u124 Z3110 124),Z7662,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z262,Z4767,Z262,Z262⟩,⟨Z1392,Z5744,Z1392,Z1392⟩,⟨(R u48 Z2349 48),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3259 127),Z7758,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z510 u106 106),Z5118,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1723,(R (R Z6058 u70 70) u94 94),Z1723,Z1723⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7062,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3525⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5265 u84 84),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1897,Z6412,Z1897,Z1897⟩,⟨(R u127 Z2852 127),(R (R Z7379 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4492,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1236,Z5607,Z1236,Z1236⟩,⟨Z2156,Z6744,Z2156,Z2156⟩,⟨(R u63 Z3128 63),(R Z7694 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4849,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1452,Z5787,Z1452,Z1452⟩,⟨Z2366,(R Z6891 u70 70),Z2366,Z2366⟩,⟨Z3318,Z7788,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z600 76),Z5143,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1789,Z6120,Z1789,Z1789⟩,⟨(R u113 Z2636 113),(R Z7122 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3595⟩,⟨⟨(R u79 Z747 79),(R (R Z5297 u84 84) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1930,(R Z6486 u118 118),Z1930,Z1930⟩,⟨(R u49 Z2932 49),(R (R (R Z7469 u40 40) u85 85) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4536,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1288,Z5671,Z1288,Z1288⟩,⟨Z2237,Z6820,Z2237,Z2237⟩,⟨Z3194,(R Z7719 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z408 1),Z4875,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1516,(R Z5956 u70 70),Z1516,Z1516⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R (R Z6984 u70 70) u94 94),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3372,(R (R Z7822 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z616 76),(R Z5177 u106 106),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1826,Z6242,Z1826,Z1826⟩,⟨Z2700,(R (R Z7154 u40 40) u104 104),Z2700,Z2700⟩,Z3641⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5461,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z6544 u40 40) u104 104),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R Z2987 u60 60),(R (R Z7590 u40 40) u104 104),(R Z2987 u60 60),(R Z2987 u60 60)⟩,Z3861⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4624 u106 106),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1324,Z5719,Z1324,Z1324⟩,⟨(R Z2317 u47 47),Z6844,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3234 63),Z7740,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z459,Z5091,Z459,Z459⟩,⟨(R Z1628 u24 24),(R (R Z6004 u40 40) u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2527 113),(R Z7011 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3462,Z7841,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z659 79),(R Z5236 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1858,(R Z6298 u85 85),Z1858,Z1858⟩,⟨(R Z2779 u22 22),(R (R (R Z7300 u40 40) u85 85) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3688⟩,⟨⟨Z960,(R Z5525 u106 106),Z960,Z960⟩,⟨Z2093,(R (R Z6632 u40 40) u104 104),Z2093,Z2093⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7633 u94 94),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4393 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1161 88),(R Z5567 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2144,(R Z6719 u70 70),Z2144,Z2144⟩,⟨(R u124 Z3114 124),(R (R Z7670 u40 40) u104 104),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4783 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1396,(R Z5754 u106 106),Z1396,Z1396⟩,⟨Z2353,(R Z6872 u118 118),Z2353,Z2353⟩,⟨(R u63 Z3266 63),Z7762,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5127,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1736,(R Z6068 u70 70),Z1736,Z1736⟩,⟨Z2594,(R Z7096 u94 94),Z2594,Z2594⟩,Z3555⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5271 u84 84),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1905,Z6430,Z1905,Z1905⟩,⟨(R (R Z2882 u24 24) u40 40),Z7387,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3765⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4517,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1259,(R Z5618 u106 106),Z1259,Z1259⟩,⟨Z2191,(R Z6768 u94 94),Z2191,Z2191⟩,⟨(R u63 Z3140 63),(R (R (R Z7698 u40 40) u94 94) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z349,Z4853,Z349,Z349⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5797 u106 106),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2383,(R Z6922 u70 70),Z2383,Z2383⟩,⟨Z3322,(R (R Z7798 u40 40) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z604 76),(R Z5150 u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1798,(R Z6128 u94 94),Z1798,Z1798⟩,⟨Z2660,(R (R Z7130 u40 40) u104 104),Z2660,Z2660⟩,Z3614⟩,⟨⟨(R u79 Z751 79),Z5420,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1934,(R Z6500 u94 94),Z1934,Z1934⟩,⟨(R u113 Z2947 113),(R (R (R Z7473 u40 40) u85 85) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4549,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1294,(R Z5688 u106 106),Z1294,Z1294⟩,⟨Z2242,(R Z6830 u94 94),Z2242,Z2242⟩,⟨Z3198,(R Z7724 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z423 1),(R Z5061 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5968,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),(R (R Z6989 u70 70) u94 94),(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨Z3380,(R (R Z7826 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z621 15),(R Z5210 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1833,Z6254,Z1833,Z1833⟩,⟨(R u49 Z2717 49),Z7158,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3649⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5472,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6562 u118 118),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R Z2991 u60 60),Z7607,(R Z2991 u60 60),(R Z2991 u60 60)⟩,Z3875⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4656 u106 106),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1337 u94 94),(R Z5725 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2327,(R (R Z6849 u40 40) u104 104),Z2327,Z2327⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7746 u118 118),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z478,Z5103,Z478,Z478⟩,⟨(R u88 Z1649 88),(R Z6022 u118 118),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2532 113),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3498,(R Z7848 u118 118),Z3498,Z3498⟩⟩,⟨⟨Z676,(R Z5247 u84 84),Z676,Z676⟩,⟨(R Z1865 u104 104),(R (R Z6308 u85 85) u94 94),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u63 Z2814 63),(R Z7343 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3708⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5533,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2107,(R (R Z6644 u40 40) u104 104),Z2107,Z2107⟩,⟨(R u127 Z3057 127),(R (R Z7641 u94 94) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4164 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4224 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z990,Z5541,Z990,Z990⟩,⟨(R Z2131 u106 106),Z6656,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3100 124),Z7647,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u1 Z213 1),Z4692,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1369,(R Z5732 u106 106),Z1369,Z1369⟩,⟨Z2341,Z6855,Z2341,Z2341⟩,⟨(R u127 Z3252 127),(R (R Z7751 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z484,(R Z5108 u106 106),Z484,Z484⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6040 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),(R (R (R Z7021 u40 40) u70 70) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3510⟩,⟨⟨Z690,(R Z5257 u84 84),Z690,Z690⟩,⟨(R Z1870 u104 104),(R Z6338 u85 85),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u127 Z2837 127),(R (R Z7351 u94 94) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3733⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4419,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5580,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2149,(R (R Z6729 u70 70) u118 118),Z2149,Z2149⟩,⟨(R u124 Z3119 124),Z7684,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4819 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u76 Z1423 76),(R Z5768 u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2358,Z6878,Z2358,Z2358⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7767,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z551 79),Z5135,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1762 u106 106),(R Z6090 u70 70),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2621 113),Z7108,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3575⟩,⟨⟨(R u15 Z735 15),(R Z5284 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1918,(R Z6452 u94 94),Z1918,Z1918⟩,⟨(R u88 Z2903 88),(R (R Z7436 u85 85) u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4524,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1267,Z5655,Z1267,Z1267⟩,⟨(R Z2211 u47 47),Z6808,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3162 127),(R (R Z7710 u94 94) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4861 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1503,(R Z5820 u106 106),Z1503,Z1503⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6961 u70 70),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3328,(R Z7810 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z609 76),(R Z5158 u106 106),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1814,(R (R Z6144 u40 40) u104 104),Z1814,Z1814⟩,⟨(R Z2671 u60 60),(R Z7135 u118 118),(R Z2671 u60 60),(R Z2671 u60 60)⟩,Z3619⟩,⟨⟨Z758,(R Z5436 u106 106),Z758,Z758⟩,⟨(R Z1948 u40 40),(R Z6522 u94 94),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2958 113),(R (R Z7571 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3842⟩⟩,⟨⟨⟨Z153,Z4568,Z153,Z153⟩,⟨Z1304,(R Z5710 u106 106),Z1304,Z1304⟩,⟨(R u124 Z2276 124),(R Z6836 u94 94),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3224 u118 118),(R (R Z7730 u94 94) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5066 u84 84) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5986 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6996 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3412,(R (R Z7831 u40 40) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z645 79),(R Z5224 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1844 u40 40),Z6276,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2755,Z7163,Z2755,Z2755⟩,Z3665⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R Z5491 u106 106),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨(R Z2028 u104 104),Z6580,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u124 Z3006 124),(R (R Z7615 u40 40) u104 104),(R u124 Z3006 124),(R u124 Z3006 124)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4244 u84 84),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1048 u22 22),Z5546,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2137,(R Z6682 u118 118),Z2137,Z2137⟩,⟨(R u124 Z3107 124),(R (R Z7653 u40 40) u104 104),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z249,Z4757,Z249,Z249⟩,⟨Z1388,Z5738,Z1388,Z1388⟩,⟨Z2345,(R (R Z6864 u40 40) u104 104),Z2345,Z2345⟩,⟨(R u127 Z3256 127),Z7755,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z496 76),Z5114,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6052 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),(R (R Z7036 u70 70) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3521⟩,⟨⟨Z695,(R (R Z5261 u84 84) u106 106),Z695,Z695⟩,⟨Z1886,Z6404,Z1886,Z1886⟩,⟨(R u127 Z2847 127),Z7361,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4460,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5598,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2153,(R (R Z6741 u40 40) u104 104),Z2153,Z2153⟩,⟨(R u124 Z3123 124),(R Z7691 u94 94),(R u124 Z3123 124),(R u124 Z3123 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4838,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u124 (R u76 Z1436 76) 124),Z5776,(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩,⟨(R u48 Z2362 48),(R Z6883 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7779 u40 40) u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u76 Z594 76),Z5140,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1774,(R Z6110 u85 85),Z1774,Z1774⟩,⟨(R u113 Z2633 113),Z7117,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3589⟩,⟨⟨(R u79 Z744 79),(R (R Z5292 u84 84) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,(R (R Z6466 u40 40) u104 104),Z1923,Z1923⟩,⟨(R u49 Z2921 49),(R Z7450 u85 85),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4529,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1285 u81 81),Z5662,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2217,(R Z6816 u118 118),Z2217,Z2217⟩,⟨(R u127 Z3166 127),(R (R (R Z7715 u40 40) u94 94) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4870,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1510,(R Z5851 u106 106),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6972 u70 70),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3355,(R (R Z7818 u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z613 76),Z5164,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1820,(R Z6164 u118 118),Z1820,Z1820⟩,⟨(R u124 Z2687 124),(R (R Z7145 u40 40) u104 104),(R u124 Z2687 124),(R u124 Z2687 124)⟩,Z3635⟩,⟨⟨(R u15 Z766 15),(R Z5457 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6532 u94 94),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨Z2972,(R Z7583 u94 94),Z2972,Z2972⟩,Z3848⟩⟩,⟨⟨⟨Z164,Z4592,Z164,Z164⟩,⟨Z1318,Z5716,Z1318,Z1318⟩,⟨Z2295,(R (R Z6841 u40 40) u104 104),Z2295,Z2295⟩,⟨(R (R Z3228 u94 94) u118 118),Z7737,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5072 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1618,Z5994,Z1618,Z1618⟩,⟨(R u49 Z2524 49),(R Z7000 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,Z7836,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z656 79),(R Z5232 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1852,(R Z6288 u118 118),Z1852,Z1852⟩,⟨(R Z2776 u22 22),Z7169,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3680⟩,⟨⟨Z936,Z5521,Z936,Z936⟩,⟨Z2087,Z6600,Z2087,Z2087⟩,⟨(R u63 Z3035 63),(R Z7625 u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4377,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1142,Z5558,Z1142,Z1142⟩,⟨Z2141,(R Z6710 u118 118),Z2141,Z2141⟩,⟨(R u124 Z3111 124),(R (R Z7667 u40 40) u104 104),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4773 u84 84),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1393,Z5746,Z1393,Z1393⟩,⟨(R u48 Z2350 48),(R (R Z6868 u40 40) u104 104),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3261 127),Z7759,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z5120 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1733,(R (R Z6060 u70 70) u94 94),Z1733,Z1733⟩,⟨(R u113 Z2575 113),Z7067,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3536⟩,⟨⟨(R Z719 u70 70),(R Z5267 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1899,Z6416,Z1899,Z1899⟩,⟨Z2859,(R (R Z7380 u40 40) u104 104),Z2859,Z2859⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4513,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,Z5608,Z1254,Z1254⟩,⟨Z2157,Z6745,Z2157,Z2157⟩,⟨(R u63 Z3136 63),(R (R Z7695 u94 94) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4850,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1470,(R Z5789 u106 106),Z1470,Z1470⟩,⟨Z2367,(R (R (R Z6894 u40 40) u70 70) u104 104),Z2367,Z2367⟩,⟨Z3319,(R Z7789 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z601 76),Z5145,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1791,Z6122,Z1791,Z1791⟩,⟨Z2645,(R Z7123 u94 94),Z2645,Z2645⟩,Z3596⟩,⟨⟨(R u79 Z748 79),(R Z5300 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1931,Z6492,Z1931,Z1931⟩,⟨(R u113 Z2940 113),(R (R (R Z7470 u40 40) u85 85) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4541,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1289,(R Z5673 u106 106),Z1289,Z1289⟩,⟨Z2238,(R (R Z6822 u40 40) u104 104),Z2238,Z2238⟩,⟨Z3195,(R Z7720 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u1 Z414 1),(R Z4886 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1519,Z5958,Z1519,Z1519⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R (R (R (R Z6985 u40 40) u70 70) u94 94) u104 104),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3375,(R (R Z7823 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z617 76),Z5186,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1827,Z6244,Z1827,Z1827⟩,⟨(R u49 Z2705 49),(R (R Z7155 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3642⟩,⟨⟨(R u79 Z786 79),Z5463,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1977,Z6546,Z1977,Z1977⟩,⟨(R Z2988 u60 60),Z7594,(R Z2988 u60 60),(R Z2988 u60 60)⟩,Z3866⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4628,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u82 Z1328 82),Z5720,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R Z2318 u47 47),Z6845,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3237 63),(R (R Z7741 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z465,Z5093,Z465,Z465⟩,⟨Z1629,Z6006,Z1629,Z1629⟩,⟨(R u113 Z2528 113),(R Z7012 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3463,Z7843,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z660 79),(R Z5237 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1859,(R Z6300 u85 85),Z1859,Z1859⟩,⟨Z2806,(R (R Z7325 u40 40) u104 104),Z2806,Z2806⟩,Z3697⟩,⟨⟨Z962,Z5529,Z962,Z962⟩,⟨Z2096,(R (R Z6636 u40 40) u104 104),Z2096,Z2096⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7634 u94 94),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4395 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1162 88),(R Z5569 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2145,(R (R Z6720 u70 70) u94 94),Z2145,Z2145⟩,⟨(R u124 Z3115 124),(R (R (R Z7671 u40 40) u104 104) u118 118),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R Z273 u22 22),Z4799,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1399,Z5756,Z1399,Z1399⟩,⟨Z2354,Z6873,Z2354,Z2354⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7763,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5128,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1737,(R (R (R Z6074 u40 40) u70 70) u104 104),Z1737,Z1737⟩,⟨(R u49 Z2596 49),Z7097,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3557⟩,⟨⟨(R u15 Z726 15),(R Z5274 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1906,Z6438,Z1906,Z1906⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7390 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4519,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1260,(R Z5633 u106 106),Z1260,Z1260⟩,⟨Z2193,(R (R Z6772 u40 40) u104 104),Z2193,Z2193⟩,⟨(R u127 Z3151 127),(R Z7700 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z353,Z4854,Z353,Z353⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5799 u106 106),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2384,(R (R (R Z6925 u40 40) u70 70) u104 104),Z2384,Z2384⟩,⟨Z3324,(R (R Z7800 u40 40) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z605 76),Z5152,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1799,Z6130,Z1799,Z1799⟩,⟨Z2663,Z7131,Z2663,Z2663⟩,Z3615⟩,⟨⟨(R u79 Z752 79),Z5423,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1941,(R (R (R Z6505 u40 40) u94 94) u104 104),Z1941,Z1941⟩,⟨(R u113 Z2952 113),(R Z7475 u85 85),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4551,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1295,(R Z5692 u106 106),Z1295,Z1295⟩,⟨(R u48 Z2243 48),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3200,(R (R Z7725 u94 94) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z426 1),(R Z5062 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5970 u85 85),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3392,(R (R Z7827 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z622 15),(R Z5211 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1834,Z6256,Z1834,Z1834⟩,⟨(R u49 Z2719 49),Z7159,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5474 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2016,(R Z6564 u118 118),Z2016,Z2016⟩,⟨(R u124 Z2992 124),(R Z7610 u118 118),(R u124 Z2992 124),(R u124 Z2992 124)⟩,Z3879⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4664 u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1341,Z5726,Z1341,Z1341⟩,⟨Z2328,Z6851,Z2328,Z2328⟩,⟨(R u127 Z3248 127),Z7747,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z480 u12 12),Z5104,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1655 u94 94),Z6026,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2534 113),(R (R (R Z7017 u40 40) u70 70) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3500,Z7850,Z3500,Z3500⟩⟩,⟨⟨Z680,(R Z5248 u84 84),Z680,Z680⟩,⟨(R Z1866 u104 104),(R Z6310 u85 85),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u63 Z2815 63),(R Z7344 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3710⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5534,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2108,(R (R (R Z6645 u40 40) u104 104) u118 118),Z2108,Z2108⟩,⟨(R u127 Z3061 127),(R Z7642 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4232 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z996 u18 18) u24 24),Z5542,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z2133 u106 106),Z6660,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3101 124),Z7648,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4751 u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1370,(R Z5733 u106 106),Z1370,Z1370⟩,⟨Z2342,(R (R Z6856 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u127 Z3253 127),(R (R (R Z7752 u40 40) u104 104) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z485 u12 12),Z5109,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6042 u70 70) u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),(R Z7027 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3512⟩,⟨⟨Z691,(R Z5258 u84 84),Z691,Z691⟩,⟨Z1871,(R (R Z6342 u85 85) u118 118),Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R (R Z7355 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3735⟩⟩,⟨⟨⟨Z35,Z4432,Z35,Z35⟩,⟨(R u88 Z1218 88),Z5585,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2150,(R Z6737 u94 94),Z2150,Z2150⟩,⟨(R u124 Z3120 124),(R Z7688 u94 94),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4820,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u124 Z1424 124),(R Z5769 u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u48 Z2359 48),(R Z6879 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7768 u118 118),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z555 79),Z5137,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1763 u106 106),(R Z6100 u70 70),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2623 113),(R (R Z7111 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3578⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z5285 u84 84) u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1919,Z6454,Z1919,Z1919⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R (R (R Z7437 u40 40) u85 85) u94 94) u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4525 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1268,(R Z5656 u106 106),Z1268,Z1268⟩,⟨(R Z2212 u47 47),Z6809,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3163 127),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4867,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1504,(R Z5840 u106 106),Z1504,Z1504⟩,⟨(R Z2398 u112 112),(R (R (R Z6964 u40 40) u70 70) u104 104),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3351,Z7811,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z610 76),Z5159,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1815,Z6148,Z1815,Z1815⟩,⟨(R u124 Z2678 124),Z7136,(R u124 Z2678 124),(R u124 Z2678 124)⟩,Z3620⟩,⟨⟨(R u15 Z760 15),Z5443,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1950 u40 40),(R (R Z6526 u94 94) u118 118),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2961,Z7577,Z2961,Z2961⟩,Z3843⟩⟩,⟨⟨⟨Z154,Z4585,Z154,Z154⟩,⟨Z1307,Z5711,Z1307,Z1307⟩,⟨(R u76 Z2277 76),(R (R Z6837 u94 94) u118 118),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7731 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5067 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5988 u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),(R Z6997 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,(R (R (R Z7832 u40 40) u104 104) u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z646 79),(R Z5225 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1846,Z6280,Z1846,Z1846⟩,⟨Z2764,(R Z7165 u118 118),Z2764,Z2764⟩,Z3668⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5493 u106 106),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z2029,Z6584,Z2029,Z2029⟩,⟨(R Z3016 u106 106),(R (R (R Z7616 u40 40) u104 104) u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4320,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1049,Z5548,Z1049,Z1049⟩,⟨Z2138,Z6686,Z2138,Z2138⟩,⟨(R u124 Z3108 124),Z7657,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z251,Z4759,Z251,Z251⟩,⟨Z1389,Z5740,Z1389,Z1389⟩,⟨Z2347,(R (R Z6865 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3257 127),Z7756,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z497 76),Z5115,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6054 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),Z7058,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3522⟩,⟨⟨Z704,(R Z5262 u84 84),Z704,Z704⟩,⟨Z1894,(R Z6408 u94 94),Z1894,Z1894⟩,⟨(R u127 Z2849 127),Z7372,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4476,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5599,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2154,Z6742,Z2154,Z2154⟩,⟨Z3124,(R Z7692 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z335 79),Z4840,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u124 (R u76 Z1439 76) 124),Z5778,(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R u48 Z2363 48),(R (R Z6886 u70 70) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R (R Z7780 u40 40) u104 104) u118 118),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u76 Z595 76),(R Z5141 u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1783,(R Z6112 u85 85),Z1783,Z1783⟩,⟨(R u113 Z2634 113),(R Z7118 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3591⟩,⟨⟨(R u79 Z745 79),(R (R Z5293 u84 84) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1924,(R (R Z6468 u40 40) u104 104),Z1924,Z1924⟩,⟨(R u49 Z2927 49),(R (R (R Z7454 u40 40) u85 85) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4533,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1286 u81 81),(R Z5665 u106 106),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2218,(R Z6818 u94 94),Z2218,Z2218⟩,⟨Z3175,(R (R (R (R Z7716 u40 40) u94 94) u104 104) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4871,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1512,Z5890,Z1512,Z1512⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6975 u40 40) u70 70) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,(R (R Z7819 u40 40) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z614 76),(R Z5173 u106 106),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1821,Z6168,Z1821,Z1821⟩,⟨(R u124 Z2690 124),Z7147,(R u124 Z2690 124),(R u124 Z2690 124)⟩,Z3637⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5458,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z6534,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z2984,(R Z7587 u94 94),Z2984,Z2984⟩,Z3849⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4596 u106 106),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u82 Z1322 82),Z5717,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2300,Z6842,Z2300,Z2300⟩,⟨(R (R Z3229 u94 94) u118 118),Z7738,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u65 Z452 65),Z5088,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1619,Z5996,Z1619,Z1619⟩,⟨(R u113 Z2525 113),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3458,Z7837,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z657 79),(R Z5234 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1853,Z6290,Z1853,Z1853⟩,⟨(R Z2777 u22 22),Z7171,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3684⟩,⟨⟨Z940,Z5522,Z940,Z940⟩,⟨Z2089,Z6628,Z2089,Z2089⟩,⟨(R u63 Z3036 63),Z7626,(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4379,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1153 u24 24),Z5560,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2142,(R Z6712 u118 118),Z2142,Z2142⟩,⟨(R u124 Z3112 124),(R (R Z7668 u40 40) u104 104),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4777 u84 84) u106 106),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1394,Z5751,Z1394,Z1394⟩,⟨(R u48 Z2351 48),Z6869,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3263 127),Z7760,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z525 15),Z5121,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1734,(R Z6062 u70 70),Z1734,Z1734⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R (R Z7075 u40 40) u85 85) u104 104),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3543⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5268 u84 84),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1900,(R (R Z6424 u40 40) u104 104),Z1900,Z1900⟩,⟨Z2860,(R (R (R Z7381 u40 40) u104 104) u118 118),Z2860,Z2860⟩,Z3763⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4515,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1256,(R Z5610 u106 106),Z1256,Z1256⟩,⟨Z2159,(R Z6746 u118 118),Z2159,Z2159⟩,⟨(R u63 Z3137 63),(R Z7696 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4851,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1471,Z5790,Z1471,Z1471⟩,⟨Z2368,(R Z6896 u70 70),Z2368,Z2368⟩,⟨Z3320,Z7791,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z602 76),Z5147,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1796,Z6124,Z1796,Z1796⟩,⟨Z2647,(R Z7127 u94 94),Z2647,Z2647⟩,Z3602⟩,⟨⟨(R u79 Z749 79),(R Z5304 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1932,(R Z6494 u94 94),Z1932,Z1932⟩,⟨(R u113 Z2943 113),(R (R (R Z7471 u40 40) u85 85) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4543,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1291,Z5679,Z1291,Z1291⟩,⟨Z2240,Z6826,Z2240,Z2240⟩,⟨Z3196,(R (R Z7721 u94 94) u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z415 1),(R Z5059 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1525 u22 22),Z5960,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R (R Z6987 u70 70) u94 94),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3376,(R (R Z7824 u40 40) u104 104),Z3376,Z3376⟩⟩,⟨⟨Z618,Z5191,Z618,Z618⟩,⟨Z1828,Z6246,Z1828,Z1828⟩,⟨(R u49 Z2706 49),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3644⟩,⟨⟨(R u79 Z787 79),Z5464,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1998 u40 40) u47 47),Z6548,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R Z2989 u60 60),(R (R Z7598 u40 40) u104 104),(R Z2989 u60 60),(R Z2989 u60 60)⟩,Z3868⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4640,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u82 Z1329 82),Z5722,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R Z2319 u47 47),(R Z6846 u118 118),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3238 63),Z7743,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z466,(R Z5095 u106 106),Z466,Z466⟩,⟨(R Z1630 u24 24),Z6008,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2530 113),(R (R Z7014 u70 70) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R Z7844 u118 118),Z3465,Z3465⟩⟩,⟨⟨Z669,(R (R Z5240 u84 84) u106 106),Z669,Z669⟩,⟨Z1860,(R Z6302 u85 85),Z1860,Z1860⟩,⟨(R u63 Z2808 63),(R Z7332 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3703⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5531,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2099,(R (R Z6640 u40 40) u104 104),Z2099,Z2099⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R (R Z7636 u40 40) u94 94) u104 104),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,(R Z4161 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4396 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1181 u85 85),(R Z5571 u106 106),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2146,(R Z6721 u70 70),Z2146,Z2146⟩,⟨(R u124 Z3116 124),(R (R Z7672 u40 40) u104 104),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨Z300,Z4802,Z300,Z300⟩,⟨Z1405,Z5758,Z1405,Z1405⟩,⟨Z2355,Z6875,Z2355,Z2355⟩,⟨(R u63 Z3268 63),(R Z7764 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5129,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1750,(R (R (R Z6076 u40 40) u70 70) u104 104),Z1750,Z1750⟩,⟨(R u49 Z2597 49),(R (R Z7100 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3559⟩,⟨⟨(R u15 Z728 15),(R Z5276 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1907,(R Z6442 u118 118),Z1907,Z1907⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z7416 u40 40) u85 85) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3769⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4520,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1262,(R Z5635 u106 106),Z1262,Z1262⟩,⟨Z2197,(R (R (R Z6786 u40 40) u85 85) u104 104),Z2197,Z2197⟩,⟨(R u127 Z3152 127),(R Z7702 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z354,Z4856,Z354,Z354⟩,⟨(R Z1496 u94 94),(R Z5801 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2394,(R (R Z6934 u70 70) u85 85),Z2394,Z2394⟩,⟨Z3325,(R (R (R Z7801 u40 40) u104 104) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z606 76),Z5154,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1809,Z6132,Z1809,Z1809⟩,⟨Z2666,Z7132,Z2666,Z2666⟩,Z3616⟩,⟨⟨(R u79 Z753 79),(R Z5424 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1942,(R (R (R Z6506 u40 40) u94 94) u104 104),Z1942,Z1942⟩,⟨(R u113 Z2953 113),(R (R Z7481 u85 85) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3830⟩⟩,⟨⟨⟨Z139,Z4552,Z139,Z139⟩,⟨Z1298,Z5706,Z1298,Z1298⟩,⟨(R u48 Z2247 48),(R Z6833 u94 94),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3201,(R Z7726 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z434 65),(R Z5063 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5978,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),(R Z6992 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3395,(R (R (R Z7828 u40 40) u104 104) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z630 15),(R Z5212 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1838,Z6260,Z1838,Z1838⟩,⟨(R u113 Z2738 113),Z7160,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3654⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5481 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2024 u104 104),Z6566,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u124 Z2995 124),(R (R Z7612 u40 40) u104 104),(R u124 Z2995 124),(R u124 Z2995 124)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4672 u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1343,Z5727,Z1343,Z1343⟩,⟨Z2329,Z6852,Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R (R Z7748 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z481 u12 12),Z5105,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1659,Z6028,Z1659,Z1659⟩,⟨(R u113 Z2537 113),(R (R (R Z7018 u40 40) u70 70) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3501,(R Z7852 u118 118),Z3501,Z3501⟩⟩,⟨⟨Z682,(R Z5249 u84 84),Z682,Z682⟩,⟨(R Z1867 u104 104),(R Z6312 u85 85),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u63 Z2824 63),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3718⟩,⟨⟨Z978,(R Z5535 u106 106),Z978,Z978⟩,⟨Z2121,(R (R Z6650 u40 40) u104 104),Z2121,Z2121⟩,⟨(R u127 Z3062 127),Z7643,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4196 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4241 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1045 u22 22),(R Z5544 u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2134 u106 106),(R Z6668 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z3105 124),Z7649,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u65 Z238 65),Z4754,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1371,(R Z5735 u106 106),Z1371,Z1371⟩,⟨Z2343,(R Z6861 u118 118),Z2343,Z2343⟩,⟨(R u127 Z3254 127),(R (R Z7753 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z486 76),Z5110,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6044 u70 70) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),(R (R Z7029 u70 70) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3517⟩,⟨⟨Z693,(R Z5259 u84 84),Z693,Z693⟩,⟨Z1873,(R Z6348 u85 85),Z1873,Z1873⟩,⟨(R u127 Z2841 127),Z7356,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4440,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5587,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2151,Z6738,Z2151,Z2151⟩,⟨(R u124 Z3121 124),(R Z7689 u94 94),(R u124 Z3121 124),(R u124 Z3121 124)⟩⟩,⟨⟨(R u15 Z320 15),Z4825,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R Z5771 u106 106),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨(R u48 Z2360 48),Z6880,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3292 127),(R (R Z7777 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z557 79),Z5138,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1765,Z6106,Z1765,Z1765⟩,⟨(R u113 Z2624 113),Z7112,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3585⟩,⟨⟨(R u79 Z742 79),(R Z5289 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1920,Z6456,Z1920,Z1920⟩,⟨Z2912,(R (R (R Z7446 u40 40) u85 85) u104 104),Z2912,Z2912⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4527 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1282 u81 81),Z5657,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2214 u47 47),(R (R Z6811 u40 40) u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3164 127),(R (R (R Z7713 u40 40) u94 94) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4868,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1506,(R Z5844 u106 106),Z1506,Z1506⟩,⟨(R Z2399 u106 106),(R (R Z6969 u70 70) u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3352,(R Z7813 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z611 76),Z5160,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1817,Z6150,Z1817,Z1817⟩,⟨(R u124 Z2681 124),(R (R Z7138 u40 40) u104 104),(R u124 Z2681 124),(R u124 Z2681 124)⟩,Z3632⟩,⟨⟨(R u15 Z761 15),(R Z5447 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1955,(R (R Z6528 u94 94) u118 118),Z1955,Z1955⟩,⟨Z2965,(R Z7578 u94 94),Z2965,Z2965⟩,Z3845⟩⟩,⟨⟨⟨Z160,Z4587,Z160,Z160⟩,⟨(R u82 Z1316 82),Z5712,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u124 (R u76 Z2278 76) 124),(R Z6838 u94 94),(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨(R Z3226 u94 94),(R (R Z7734 u40 40) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5068 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5990,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6998 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3418,Z7833,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z647 79),(R Z5226 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1847,Z6282,Z1847,Z1847⟩,⟨Z2767,Z7166,Z2767,Z2767⟩,Z3670⟩,⟨⟨Z917,Z5510,Z917,Z917⟩,⟨Z2083,Z6588,Z2083,Z2083⟩,⟨(R u63 Z3030 63),(R (R Z7617 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4340,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1129,Z5550,Z1129,Z1129⟩,⟨Z2139,(R Z6702 u118 118),Z2139,Z2139⟩,⟨(R u124 Z3109 124),(R (R Z7660 u40 40) u104 104),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z258,(R Z4761 u106 106),Z258,Z258⟩,⟨Z1390,Z5742,Z1390,Z1390⟩,⟨Z2348,(R (R Z6866 u40 40) u104 104),Z2348,Z2348⟩,⟨(R u127 Z3258 127),(R Z7757 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z499 76),Z5117,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1712,(R Z6056 u70 70),Z1712,Z1712⟩,⟨(R u113 Z2570 113),(R (R Z7061 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3524⟩,⟨⟨Z710,(R Z5263 u84 84),Z710,Z710⟩,⟨Z1896,Z6410,Z1896,Z1896⟩,⟨(R u127 Z2850 127),(R (R Z7377 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4488 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1235,(R Z5601 u106 106),Z1235,Z1235⟩,⟨Z2155,Z6743,Z2155,Z2155⟩,⟨(R u63 Z3127 63),(R Z7693 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4848,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1447,Z5782,Z1447,Z1447⟩,⟨(R u48 Z2364 48),(R (R Z6890 u70 70) u94 94),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,(R (R Z7781 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z599 76),Z5142,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1788,Z6118,Z1788,Z1788⟩,⟨(R u113 Z2635 113),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3593⟩,⟨⟨(R u79 Z746 79),(R (R Z5295 u84 84) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1929,Z6472,Z1929,Z1929⟩,⟨(R u49 Z2930 49),(R (R (R Z7461 u40 40) u85 85) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4535,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1287 u81 81),Z5669,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2236,Z6819,Z2236,Z2236⟩,⟨Z3177,(R (R (R Z7717 u40 40) u94 94) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z406,Z4873,Z406,Z406⟩,⟨Z1513,Z5918,Z1513,Z1513⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6982 u70 70) u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3359,(R (R Z7820 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z615 76),(R Z5175 u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1822,(R Z6234 u85 85),Z1822,Z1822⟩,⟨(R Z2696 u84 84),(R (R Z7153 u40 40) u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3639⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5459,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R Z1975 u70 70) u118 118),Z6536,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R Z2986 u60 60),Z7588,(R Z2986 u60 60),(R Z2986 u60 60)⟩,Z3854⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4600,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u82 Z1323 82),(R Z5718 u106 106),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R Z2316 u47 47),Z6843,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3232 63),(R Z7739 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z455,Z5090,Z455,Z455⟩,⟨(R Z1627 u24 24),(R (R Z6002 u40 40) u104 104),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2526 113),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,Z7839,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z658 79),(R Z5235 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1854,Z6292,Z1854,Z1854⟩,⟨(R Z2778 u22 22),(R Z7172 u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3686⟩,⟨⟨Z941,Z5523,Z941,Z941⟩,⟨Z2090,(R (R Z6630 u40 40) u104 104),Z2090,Z2090⟩,⟨(R u63 Z3037 63),(R Z7628 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4384,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1154 u24 24),Z5565,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2143,(R Z6713 u70 70),Z2143,Z2143⟩,⟨(R u124 Z3113 124),(R (R Z7669 u40 40) u104 104),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4781 u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1395,Z5753,Z1395,Z1395⟩,⟨(R u48 Z2352 48),Z6870,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3264,(R Z7761 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z531 15),Z5126,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1735,(R Z6064 u70 70),Z1735,Z1735⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7095,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3553⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5270 u84 84) u106 106),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1901,Z6428,Z1901,Z1901⟩,⟨Z2870,(R (R Z7382 u40 40) u104 104),Z2870,Z2870⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4516,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1257,Z5616,Z1257,Z1257⟩,⟨Z2189,Z6747,Z2189,Z2189⟩,⟨(R u63 Z3138 63),(R Z7697 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4852 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1492,(R Z5796 u106 106),Z1492,Z1492⟩,⟨Z2382,(R (R Z6921 u70 70) u94 94),Z2382,Z2382⟩,⟨Z3321,Z7795,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z603 76),Z5148,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1797,(R Z6126 u94 94),Z1797,Z1797⟩,⟨Z2654,Z7128,Z2654,Z2654⟩,Z3613⟩,⟨⟨(R u79 Z750 79),(R Z5311 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1933,(R Z6496 u94 94),Z1933,Z1933⟩,⟨(R u113 Z2946 113),(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4544,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1292,Z5686,Z1292,Z1292⟩,⟨Z2241,(R Z6829 u94 94),Z2241,Z2241⟩,⟨Z3197,(R Z7723 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z420 1),(R Z5060 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1553,Z5966,Z1553,Z1553⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R (R Z6988 u70 70) u94 94),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3378,(R (R (R Z7825 u40 40) u104 104) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z619 15),(R Z5208 u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1832,(R Z6250 u94 94),Z1832,Z1832⟩,⟨(R u49 Z2707 49),(R (R Z7157 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3647⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5466 u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6552,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2990,Z7602,Z2990,Z2990⟩,Z3874⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4652 u106 106),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u82 Z1334 82),Z5724,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2326,Z6847,Z2326,Z2326⟩,⟨(R u63 Z3241 63),Z7744,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z476,Z5101,Z476,Z476⟩,⟨(R Z1631 u24 24),Z6018,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2531 113),(R Z7015 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,Z7845,Z3467,Z3467⟩⟩,⟨⟨Z671,(R Z5244 u84 84),Z671,Z671⟩,⟨Z1864,(R (R Z6306 u85 85) u94 94),Z1864,Z1864⟩,⟨(R u63 Z2811 63),(R (R Z7336 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3706⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5532,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2102,(R (R Z6642 u40 40) u104 104),Z2102,Z2102⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7637 u94 94),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,(R Z4163 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4400,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5574,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2147,(R (R (R Z6724 u40 40) u70 70) u104 104),Z2147,Z2147⟩,⟨(R u124 Z3117 124),Z7674,(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4806 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1418 u12 12) u60 60),Z5760,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨Z2356,(R Z6876 u118 118),Z2356,Z2356⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7765,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5130,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1760 u106 106),(R Z6080 u70 70),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2598 49),Z7102,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3560⟩,⟨⟨(R u15 Z731 15),(R (R Z5278 u84 84) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1911,(R Z6444 u118 118),Z1911,Z1911⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7423 u85 85) u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3771⟩⟩,⟨⟨⟨Z88,Z4521,Z88,Z88⟩,⟨Z1264,Z5653,Z1264,Z1264⟩,⟨Z2198,(R (R Z6791 u85 85) u118 118),Z2198,Z2198⟩,⟨(R u127 Z3153 127),(R (R (R Z7705 u40 40) u94 94) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z364,Z4858,Z364,Z364⟩,⟨(R (R Z1497 u85 85) u94 94),Z5804,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z6936 u70 70) u85 85),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3326,(R (R Z7802 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z607 76),Z5156,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1812,Z6136,Z1812,Z1812⟩,⟨(R Z2668 u60 60),Z7133,(R Z2668 u60 60),(R Z2668 u60 60)⟩,Z3617⟩,⟨⟨(R u79 Z754 79),Z5430,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1943,(R Z6512 u94 94),Z1943,Z1943⟩,⟨(R u113 Z2955 113),(R (R Z7488 u85 85) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3831⟩⟩,⟨⟨⟨Z141,Z4556,Z141,Z141⟩,⟨Z1300,Z5708,Z1300,Z1300⟩,⟨(R u48 Z2253 48),(R Z6834 u94 94),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3209,(R (R Z7728 u94 94) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z437 65),(R Z5064 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5980,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6993 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3397,(R (R Z7829 u40 40) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z5215 u84 84) u106 106),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1840 u40 40),(R (R Z6268 u40 40) u104 104),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2743 113),(R Z7161 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3656⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5488 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2025 u104 104),Z6568,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u124 Z3002 124),(R (R Z7613 u40 40) u104 104),(R u124 Z3002 124),(R u124 Z3002 124)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4676,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1364,Z5729,Z1364,Z1364⟩,⟨Z2330,Z6853,Z2330,Z2330⟩,⟨(R u127 Z3250 127),(R (R Z7749 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z482 u12 12),Z5106,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6032 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R (R Z7019 u40 40) u70 70) u104 104),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3505⟩,⟨⟨Z688,(R (R Z5251 u84 84) u106 106),Z688,Z688⟩,⟨Z1868,(R Z6328 u85 85),Z1868,Z1868⟩,⟨(R u63 Z2826 63),(R Z7348 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3719⟩,⟨⟨Z979,Z5536,Z979,Z979⟩,⟨Z2122,(R (R Z6652 u40 40) u104 104),Z2122,Z2122⟩,⟨(R u127 Z3063 127),(R (R Z7645 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4212 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25075 ok25075)
