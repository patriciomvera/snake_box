import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s38413 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440913) (lf 7231970428395444469768) (lf 57349)) (node (lf 1564833) (lf 918841538447507508) (lf 1062950674377670712) (lf 1564833)) (node (lf 113812943986823) (lf 138548666662936) (lf 113812943986823) (lf 113812943986823)) (node (lf 1099008067021611204) (lf 9298167932724164952142) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 110511187370117) (lf 3547567) (lf 1062926485121859596) (lf 110511187370117)) (node (lf 1548459) (lf 981897981551394894) (lf 1548459) (lf 1548459)) (node (lf 13758980293) (lf 136347495432238) (lf 13758980293) (lf 13758980293)) (node (lf 13503516619794991923246) (lf 1004418175020449804) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 82814444134824463330082835) (lf 3342691) (lf 103366038880306) (lf 82814444134824463330082835)) (node (lf 1098981675319574676) (lf 109963645501456) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16309215443) (lf 918834384642506806) (lf 16309215443) (lf 16309215443)) (node (lf 70926621122649) (lf 1564760) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 84628054252200188107210760) (lf 136350381572112) (lf 134156257230956) (lf 84628054252200188107210760)) (node (lf 68723839311931) (lf 6862999526919656341528) (lf 68723839311931) (lf 68723839311931)) (node (lf 2072801) (lf 1117005965339246656) (lf 2072801) (lf 2072801)) (node (lf 16980484285) (lf 114355585351760) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1597575) (lf 3522845) (lf 666609716570521612) (lf 1597575)) (node (lf 2214797329) (lf 981884785264377910) (lf 7748569363040101335100) (lf 2214797329)) (node (lf 114912455614601) (lf 9150404801462079504412) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 9298167939321234718810) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624270987) (lf 3260747) (lf 7231871355800711905300) (lf 13624270987)) (node (lf 30240126951443) (lf 14631067738) (lf 30240126951443) (lf 30240126951443)) (node (lf 8707800064226900869260) (lf 819754092523339828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846315699) (lf 860290892853379092) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182836929063844724740) (lf 3178869) (lf 12348751928) (lf 10182836929063844724740)) (node (lf 9076653869361651925158) (lf 117661166649360) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 8265123229802647207990) (lf 1761367) (lf 1761367)) (node (lf 141303956283577) (lf 945847187588923430) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 6107144219) (lf 918841536568459288) (lf 7748461271151486107698) (lf 6107144219)) (node (lf 1135011022429913244) (lf 837753097870065688) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1827023) (lf 1008918480139583564) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 134153237332056) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221568645) (lf 3359023) (lf 7305658327697637818380) (lf 13221568645)) (node (lf 1466531) (lf 13087752250) (lf 8707773037675025088580) (lf 1466531)) (node (lf 99739700883462732043010058) (lf 963880281889751068) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449976939) (lf 860280996443275272) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537246853) (lf 3227987) (lf 8560172037099036901396) (lf 10537246853)) (node (lf 8929043885775664726162) (lf 819738698689216528) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131405532717255) (lf 1008905279020466228) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905641320629) (lf 1044916484390510612) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10537312389) (lf 3416479) (lf 115461874925636) (lf 10537312389)) (node (lf 12416639157) (lf 981902372551442448) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769431) (lf 8265060181606887161914) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599019) (lf 945860937725395004) (lf 16980599019) (lf 16980599019))) (node (node (lf 85835946946058649289785356) (lf 1135014318682636312) (lf 9002920932959310135346) (lf 85835946946058649289785356)) (node (lf 614467) (lf 918844285347528728) (lf 614467) (lf 614467)) (node (lf 942187) (lf 1117015866312949856) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 7674512142180183867400) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 7305793435686459179020) (lf 11208351879)) (node (lf 15637880999) (lf 136352864952440) (lf 15637880999) (lf 15637880999)) (node (lf 1679437) (lf 8265123215508996046876) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1044909887320743944) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898509) (lf 3473755) (lf 11140792358) (lf 44531361898509)) (node (lf 93091568025198314593337364) (lf 1134992876326060048) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085573321) (lf 8265069185507607035956) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 14966816828) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 13086605328) (lf 129755928952906) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 702645109048705048) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698569931) (lf 117661166649408) (lf 14698569931) (lf 14698569931)) (node (lf 14020102025499227553852) (lf 108858027212870) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 103914386137229) (lf 107214463729710) (lf 8707709980683172020280) (lf 103914386137229)) (node (lf 13490495621) (lf 8043708241229526974488) (lf 13490495621) (lf 13490495621)) (node (lf 1990851) (lf 123158993305676) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 747672310840082440) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 90119) (lf 3178773) (lf 7453367386077380771848) (lf 90119)) (node (lf 1564827) (lf 12080930868) (lf 7674728343549600366652) (lf 1564827)) (node (lf 127008023109831) (lf 6715425576528734748700) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 8265123247394833252438) (lf 7047274535) (lf 7047274535))) (node (node (lf 1138699) (lf 3260741) (lf 97866467393556) (lf 1138699)) (node (lf 1548429) (lf 13826023502) (lf 1548429) (lf 1548429)) (node (lf 13758980237) (lf 1117004865827602478) (lf 13758980237) (lf 13758980237)) (node (lf 1990771) (lf 1062954524816015372) (lf 1990771) (lf 1990771))) (node (node (lf 12013723795) (lf 3260777) (lf 114361155321906) (lf 12013723795)) (node (lf 30239992635415) (lf 1135009369000722448) (lf 30239992635415) (lf 30239992635415)) (node (lf 8929206034056095482002) (lf 1116992771199598646) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621024345) (lf 15570108511) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 101715631349909) (lf 878287699444989976) (lf 9002857875967457067046) (lf 101715631349909)) (node (lf 35738221977629) (lf 7896017195049270280216) (lf 35738221977629) (lf 35738221977629)) (node (lf 2072781) (lf 1117010363385823296) (lf 2072781) (lf 2072781)) (node (lf 1056879) (lf 1099000918584492112) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1335443) (lf 3490079) (lf 97865930522636) (lf 1335443)) (node (lf 6509830161) (lf 13087719478) (lf 9002947960054632546364) (lf 6509830161)) (node (lf 128106595131529) (lf 102265050841116) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361843598311524) (lf 9298276029010826690656) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 7305712375291212873748) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 15033720928) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535523139599) (lf 9150404814656219037748) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727597867123) (lf 1004411578487455764) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99516071190675) (lf 3309941) (lf 107764756545596) (lf 99516071190675)) (node (lf 1515577) (lf 136352864600080) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 918836583665762362) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445854497302812360888) (lf 1004417078058942514) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537361547) (lf 981891931351760920) (lf 7305793456577180106802) (lf 10537361547)) (node (lf 516151) (lf 102264782405656) (lf 516151) (lf 516151)) (node (lf 12987084341976450596896) (lf 963883583377424462) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2056383) (lf 1099008066416705644) (lf 2056383) (lf 2056383)))) (node (node (node (lf 882786900221427845) (lf 3162419) (lf 7453313345080875483148) (lf 882786900221427845)) (node (lf 56628003266567) (lf 123156241842240) (lf 1062957271447437380) (lf 56628003266567)) (node (lf 129206509478091) (lf 1117002669220626460) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255266891) (lf 860290892048072712) (lf 8255266891) (lf 8255266891))) (node (node (lf 1171471) (lf 3359063) (lf 8560226080294565445652) (lf 1171471)) (node (lf 33538930286643) (lf 963853888912556048) (lf 33538930286643) (lf 33538930286643)) (node (lf 8191291231262545068174) (lf 918844287226576948) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980582645) (lf 1099000914557960212) (lf 16980582645) (lf 16980582645))) (node (node (lf 1237015) (lf 3359103) (lf 134153572876356) (lf 1237015)) (node (lf 16711622839) (lf 1135024762163740688) (lf 16711622839) (lf 16711622839)) (node (lf 1549304248956297302) (lf 8265069188806141919290) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16846250203) (lf 1098981670956818492) (lf 16846250203) (lf 16846250203))) (node (node (lf 10478020865789331144716) (lf 878301993364799516) (lf 9002947954557074407474) (lf 10478020865789331144716)) (node (lf 1663171) (lf 1008916277895102488) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 7896134317226884448332) (lf 1892581) (lf 1892581)) (node (lf 141304157634784) (lf 97865662087176) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 882782498684698636) (lf 13356032135)) (node (lf 1908873) (lf 963882476215304227) (lf 1908873) (lf 1908873)) (node (lf 59928551710789) (lf 138548935098396) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590604) (lf 666609717040283660) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 82209907356971112272592904) (lf 3375457) (lf 97867943788586) (lf 82209907356971112272592904)) (node (lf 134702591025331) (lf 98960341893136) (lf 134702591025331) (lf 134702591025331)) (node (lf 114912791199944) (lf 117659824472116) (lf 114912791199944) (lf 114912791199944)) (node (lf 16712130803) (lf 13289119814) (lf 16712130803) (lf 16712130803))) (node (node (lf 1253401) (lf 102265520603152) (lf 127557308317776) (lf 1253401)) (node (lf 138001394393267) (lf 8264843990133075312664) (lf 138001394393267) (lf 138001394393267)) (node (lf 14698504347) (lf 136352864600128) (lf 14698504347) (lf 14698504347)) (node (lf 16980599029) (lf 1099000917913403462) (lf 16980599029) (lf 16980599029))) (node (node (lf 6936696433977169445004) (lf 119859854393390) (lf 882806687940509752) (lf 6936696433977169445004)) (node (lf 8412634141899923931268) (lf 8043744270026546003992) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 138552156323916) (lf 7315726437) (lf 7315726437)) (node (lf 3227913) (lf 7453286321284087955464) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 936823495189987336) (lf 1106053)) (node (lf 1826967) (lf 837769597188259894) (lf 7453376421863937851452) (lf 1826967)) (node (lf 7896134315035445444742) (lf 7527082315773431414812) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577798375) (lf 123159664394326) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885902347) (lf 3211591) (lf 108861583835156) (lf 2885902347)) (node (lf 129754989936780) (lf 1008923975214694486) (lf 129754989936780) (lf 129754989936780)) (node (lf 114912724033677) (lf 1117010363385823278) (lf 114912724033677) (lf 114912724033677)) (node (lf 7718199347) (lf 9932890132) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 3195245) (lf 129754318340146) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 117653516058640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443400389) (lf 8265060179407863906358) (lf 16443400389) (lf 16443400389)) (node (lf 113643749955258445950812216) (lf 15839518828) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 828750302635278484) (lf 878301993096364056) (lf 6936804527508742930474) (lf 828750302635278484)) (node (lf 11658900734477227950108) (lf 9297969744653746339864) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1826911) (lf 1117015860944044096) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 1062964968028889170) (lf 1007711) (lf 1007711)))) (node (node (node (lf 872488965) (lf 3260711) (lf 108861046964236) (lf 872488965)) (node (lf 15100813465) (lf 1135014320695902262) (lf 1098981670956761148) (lf 15100813465)) (node (lf 1044945627757707400) (lf 918820090991345692) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16712016103) (lf 860264503768612872) (lf 16712016103) (lf 16712016103))) (node (node (lf 15944059559941) (lf 3490127) (lf 828743701202665492) (lf 15944059559941)) (node (lf 133602945179827) (lf 1135030264486920288) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929465414) (lf 8264979113515059462196) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66528306044981) (lf 1004417076045676564) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12147925139) (lf 3424633) (lf 115461338054716) (lf 12147925139)) (node (lf 35737953558553) (lf 1117004865827602448) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 1116994970222854202) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410180968632) (lf 945857083193573432) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14698111123) (lf 1008913529116033048) (lf 7748524321546269409330) (lf 14698111123)) (node (lf 11806208975238779568160) (lf 918817891968090136) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 141302345375905) (lf 14362935382) (lf 141302345375905) (lf 141302345375905)) (node (lf 1958079) (lf 6789032397843495747592) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2617319431) (lf 3309875) (lf 7231970430594467725324) (lf 2617319431)) (node (lf 12282290311) (lf 136352529055808) (lf 8707800062571324244042) (lf 12282290311)) (node (lf 120410416439435) (lf 9150503880653881835548) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726091) (lf 909832137216704520) (lf 15906726091) (lf 15906726091))) (node (node (lf 5301723147) (lf 3178841) (lf 97867675353126) (lf 5301723147)) (node (lf 64325524299827) (lf 1116976278524854288) (lf 64325524299827) (lf 64325524299827)) (node (lf 1712209) (lf 13423247412) (lf 1712209) (lf 1712209)) (node (lf 16712114357) (lf 14966669354) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838659591) (lf 3506559) (lf 13288276038) (lf 5838659591)) (node (lf 136901614280857) (lf 15033171984) (lf 136901614280857) (lf 136901614280857)) (node (lf 1549304248956297240) (lf 9298122885732774887482) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 2072701) (lf 1004417079266902084) (lf 2072701) (lf 2072701))) (node (node (lf 10537361557) (lf 981891931620196380) (lf 1098976173398622258) (lf 10537361557)) (node (lf 1459208065340948484) (lf 7600977376260437671960) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1876131) (lf 9150512914241415659596) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 108860778528776) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1188959098322862084) (lf 3326269) (lf 7674755338759085572108) (lf 1188959098322862084)) (node (lf 10994736874783047434250) (lf 1008918479804039244) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535388872717) (lf 12080021550) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 1004403881369075724) (lf 16980484325) (lf 16980484325))) (node (node (lf 10035389081661512712200) (lf 3490145) (lf 108863060230186) (lf 10035389081661512712200)) (node (lf 103916265447573) (lf 1008905279020367888) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 123157382692916) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 13556768842) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143619751945) (lf 113260637044752) (lf 127557442535506) (lf 18143619751945)) (node (lf 7010609527555859234970) (lf 810731499300438040) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843419) (lf 1008918473160097856) (lf 1843419) (lf 1843419)) (node (lf 141304224719085) (lf 111057050468426) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221207) (lf 548910) (lf 909828285704781880) (lf 221207)) (node (lf 56630687883271) (lf 9298122867041077215256) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315693637) (lf 117661569302606) (lf 7315693637) (lf 7315693637)) (node (lf 3522827) (lf 8560090965708674318344) (lf 3522827) (lf 3522827))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 81373255860236) (lf 1597573)) (node (lf 2214830105) (lf 109963377926198) (lf 7748542341442337062972) (lf 2214830105)) (node (lf 114912455614661) (lf 9297969746852769595420) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 138552827412566) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403029131) (lf 3342663) (lf 9932832788) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 1117010366271782998) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15906480325) (lf 16643981358) (lf 15906480325) (lf 15906480325)) (node (lf 16443662515) (lf 1004396185324437524) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004465171) (lf 3342701) (lf 108863999754296) (lf 29139004465171)) (node (lf 100617327796375) (lf 136347495432208) (lf 100617327796375) (lf 100617327796375)) (node (lf 1613973) (lf 113261912113206) (lf 1613973) (lf 1613973)) (node (lf 136905775554793) (lf 882796792805621798) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269787) (lf 109962102767640) (lf 6936804531906789441586) (lf 1269787)) (node (lf 16980091067) (lf 7896026202248525037592) (lf 16980091067) (lf 16980091067)) (node (lf 778319) (lf 1135043453861691456) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 127556167467096) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 9395961868) (lf 4630618117)) (node (lf 352291) (lf 963877535123947578) (lf 8707755023276515573828) (lf 352291)) (node (lf 50033081294923) (lf 10469507100) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638241481) (lf 12818907144) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887797105876965343236) (lf 3244369) (lf 846758099712180244) (lf 9887797105876965343236)) (node (lf 133603213631667) (lf 16913031292) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405666967755) (lf 918833285130879028) (lf 131405666967755) (lf 131405666967755)) (node (lf 13724918087124272316468) (lf 105013293285396) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 99516071190661) (lf 3187075) (lf 134153036005436) (lf 99516071190661)) (node (lf 66524816023605) (lf 1008919572671741968) (lf 66524816023605) (lf 66524816023605)) (node (lf 999917328870719638) (lf 13423296570) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615707) (lf 1062950674377728056) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 13087473688) (lf 7674755359649806499890) (lf 8043618171440365453450)) (node (lf 11806492703664705568800) (lf 1008889885857677336) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942181) (lf 14631370842) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 8707493781512778776584) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9597689991) (lf 3424565) (lf 846753701665669132) (lf 9597689991)) (node (lf 1515687) (lf 123158725419104) (lf 1062963868517204048) (lf 1515687)) (node (lf 8043708269824413548682) (lf 113260167282716) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250187) (lf 945830694914506760) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706443) (lf 3293529) (lf 108862791794726) (lf 13892706443)) (node (lf 64325255864341) (lf 85766202163216) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750395921) (lf 8265060178308352278580) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443547829) (lf 12348809272) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282175639) (lf 1335363) (lf 114362765934666) (lf 12282175639)) (node (lf 33539064487979) (lf 1135043453861691408) (lf 33539064487979) (lf 33539064487979)) (node (lf 12765696389844703002698) (lf 136351925076026) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 68727329366077) (lf 1062957271447494724) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914654638229) (lf 10940022812) (lf 7674692312553558081592) (lf 103914654638229)) (node (lf 13758963909) (lf 112160387203096) (lf 13758963909) (lf 13758963909)) (node (lf 1892515) (lf 9150548943038434689100) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 9127526408) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10268778631) (lf 3440961) (lf 936825694213242892) (lf 10268778631)) (node (lf 15772115115) (lf 13691805772) (lf 15772115115) (lf 15772115115)) (node (lf 12248998395249496195084) (lf 918836583665713198) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 909804096918732812) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 3195235) (lf 11409227818) (lf 5570224147)) (node (lf 846777897163571348) (lf 109963377033232) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 12470404365078690807826) (lf 837769590544482358) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577650871) (lf 14966980688) (lf 16577650871) (lf 16577650871))) (node (node (lf 31338296188937) (lf 123156241842192) (lf 15838576728) (lf 31338296188937)) (node (lf 9224227823600260169882) (lf 1008889885857529880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2072795) (lf 963883575726948416) (lf 2072795) (lf 2072795)) (node (lf 17249050813) (lf 1062960569982378058) (lf 17249050813) (lf 17249050813))) (node (node (lf 86441664369572614215221262) (lf 837768497676632116) (lf 8560226100085774745656) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 123155503644696) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241477) (lf 9150566958536455831630) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 7231952413996934955016) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90117) (lf 3457297) (lf 7305757404690416893960) (lf 90117)) (node (lf 1826977) (lf 963877534721294388) (lf 1098979471933505592) (lf 1826977)) (node (lf 127008023060679) (lf 9298275989428408090648) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 136353267253326) (lf 1892455) (lf 1892455))) (node (node (lf 13490004101) (lf 3178821) (lf 9003056020057410568204) (lf 13490004101)) (node (lf 1400973) (lf 1008919577168183374) (lf 1400973) (lf 1400973)) (node (lf 130305886871749) (lf 117661166649390) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 76972190007308) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 3178857) (lf 107764085456946) (lf 10134659219)) (node (lf 1098981675520925844) (lf 981886979388424208) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14430134419) (lf 981884780365217846) (lf 14430134419) (lf 14430134419)) (node (lf 66528306077785) (lf 778328) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84122774184073) (lf 136352529055760) (lf 6936804525309719674918) (lf 84122774184073)) (node (lf 33539064504349) (lf 810731500105793560) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843357) (lf 981902372551442496) (lf 1843357) (lf 1843357)) (node (lf 9445872513900345131196) (lf 122609505861712) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1204363) (lf 3359007) (lf 8707529812508821061644) (lf 1204363)) (node (lf 4362346521) (lf 981891933365026870) (lf 936852082492309564) (lf 4362346521)) (node (lf 128106595147913) (lf 837755296893321244) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 9298276025712291807322) (lf 1908841) (lf 1908841))) (node (node (lf 11476885643) (lf 3293515) (lf 6789203541226405904404) (lf 11476885643)) (node (lf 32439150206995) (lf 14631329882) (lf 32439150206995) (lf 32439150206995)) (node (lf 1695823) (lf 900819993112264756) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 882786897200971796) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182836931262867980292) (lf 3195253) (lf 127555697705016) (lf 10182836931262867980292)) (node (lf 9076653869361651925142) (lf 119860189937680) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587207) (lf 123157516910646) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641238713) (lf 1044926379995160614) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959644179) (lf 927848735823216664) (lf 828760193877082162) (lf 3959644179)) (node (lf 1564735) (lf 900822190256504856) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 13691846732) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 134155384815704) (lf 2056439) (lf 2056439)))) (node (node (node (lf 10000375941) (lf 3457327) (lf 6789203536828359393292) (lf 10000375941)) (node (lf 1368103) (lf 1116994973108994106) (lf 936856480538820676) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 981894680399265820) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742795) (lf 860285394489851912) (lf 7315742795) (lf 7315742795))) (node (node (lf 13758472325) (lf 3277139) (lf 8707745989688981749780) (lf 13758472325)) (node (lf 8929061900174174208146) (lf 83567178874896) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 113813078204559) (lf 12080119860) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549875) (lf 1062930883168428052) (lf 16980549875) (lf 16980549875))) (node (node (lf 12147990677) (lf 3441021) (lf 13154058308) (lf 12147990677)) (node (lf 101717107974297) (lf 1008923970718318608) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348761) (lf 112162668904506) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980598971) (lf 103360469073980) (lf 16980598971) (lf 16980598971))) (node (node (lf 10477894764999764770828) (lf 810737553593761820) (lf 7748569357542543196210) (lf 10477894764999764770828)) (node (lf 680003) (lf 927851484602286104) (lf 680003) (lf 680003)) (node (lf 876579) (lf 1135030264822464608) (lf 876579) (lf 876579)) (node (lf 17249050873) (lf 8707529810309797806088) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355835527) (lf 3473719) (lf 7453367388276404027404) (lf 13355835527)) (node (lf 15637733513) (lf 136352865214584) (lf 15637733513) (lf 15637733513)) (node (lf 44535388921925) (lf 123155772080156) (lf 44535388921925) (lf 44535388921925)) (node (lf 1639378441399517284) (lf 1062954524547579912) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 44531361898505) (lf 3490139) (lf 127554489745446) (lf 44531361898505)) (node (lf 11363716799950966136852) (lf 376848) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 123709085556937) (lf 113261777895476) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986896983) (lf 13154902084) (lf 7986896983) (lf 7986896983))) (node (node (lf 14429642887) (lf 98966985670672) (lf 134153975529546) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 900805697581842456) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16846119123) (lf 119860189937728) (lf 16846119123) (lf 16846119123)) (node (lf 14020088513050675347516) (lf 122608834773062) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10537312397) (lf 112163272884270) (lf 9002857885863061717048) (lf 10537312397)) (node (lf 125907571875973) (lf 8265069170114444247064) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 9150593979034708475980) (lf 1990819) (lf 1990819)) (node (lf 3408135) (lf 6567806576947399835656) (lf 3408135) (lf 3408135))))) (node (node (node (node (lf 155655) (lf 3195157) (lf 8707745983091911983112) (lf 155655)) (node (lf 1826971) (lf 13087703092) (lf 7748515319844572790844) (lf 1826971)) (node (lf 118211393151111) (lf 6862999529118679597084) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798631) (lf 119861129461846) (lf 7986798631) (lf 7986798631))) (node (node (lf 2885787659) (lf 3293509) (lf 101165002326036) (lf 2885787659)) (node (lf 1941693) (lf 1117005970372755534) (lf 1941693) (lf 1941693)) (node (lf 130305886871693) (lf 13825065006) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986913395) (lf 1062926485121916940) (lf 7986913395) (lf 7986913395))) (node (node (lf 14161207443) (lf 3309929) (lf 115460666966066) (lf 14161207443)) (node (lf 65424633258023) (lf 13422297104) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728709) (lf 13423263798) (lf 1728709) (lf 1728709)) (node (lf 66527500640313) (lf 15571083368) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 101715094446217) (lf 107212584632344) (lf 891803991590617126) (lf 101715094446217)) (node (lf 68723839311925) (lf 8264952076524132401176) (lf 68723839311925) (lf 68723839311925)) (node (lf 1679517) (lf 1135024762163740736) (lf 1679517) (lf 1679517)) (node (lf 1056863) (lf 115455096979538) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1597587) (lf 3522847) (lf 101164465455116) (lf 1597587)) (node (lf 6510092321) (lf 1116992774085738550) (lf 8707809062073997606972) (lf 6510092321)) (node (lf 128107132035209) (lf 9150422815860589019164) (lf 128107132035209) (lf 128107132035209)) (node (lf 197920146923622) (lf 138555109113976) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 1155085) (lf 3359055) (lf 7748434233061047418900) (lf 1155085)) (node (lf 92487031319406406267060242) (lf 15033983072) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 61028197556295) (lf 837768491032854580) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306159669) (lf 909808494965243924) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10268876947) (lf 3252619) (lf 108864268189756) (lf 10268876947)) (node (lf 35737953558581) (lf 963882476215304208) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151174) (lf 981886979388473402) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315284664) (lf 1004418177570586674) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550643867) (lf 1008889885857439768) (lf 7748515314347014651954) (lf 12550643867)) (node (lf 516143) (lf 9150422813661565763608) (lf 516143) (lf 516143)) (node (lf 106390194929471083827036192) (lf 1008919579651211342) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2023663) (lf 5460866824533992112136) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1105927) (lf 3195187) (lf 7674674273965792755724) (lf 1105927)) (node (lf 56628540137479) (lf 1335360) (lf 8707773038774536716358) (lf 56628540137479)) (node (lf 113813212455051) (lf 1135017067730141212) (lf 113813212455051) (lf 113813212455051)) (node (lf 7181262891) (lf 882780300131205128) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973575) (lf 3424599) (lf 9002947938064399990804) (lf 1140973575)) (node (lf 31339638579221) (lf 981868287690473488) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092566125297806) (lf 927851486481334324) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104933028021) (lf 12819152934) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3691192343) (lf 3383707) (lf 111063962566726) (lf 3691192343)) (node (lf 136901614297241) (lf 1008926169741606928) (lf 136901614297241) (lf 136901614297241)) (node (lf 1549291054346977304) (lf 113262180548666) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16846250171) (lf 909834883244310596) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478020867438799912972) (lf 89620667170844) (lf 945853784188928050) (lf 10478020867438799912972)) (node (lf 1728707) (lf 13423018008) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 8043708269816829296716) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 101164197019656) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 8707745985290935238668) (lf 7305658333200028598407)) (node (lf 15637880969) (lf 963882483530252364) (lf 15637880969) (lf 15637880969)) (node (lf 42336231399437) (lf 9298275991627431346204) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639378441399468108) (lf 12818939916) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 10035389073414974177288) (lf 3408225) (lf 101166478721066) (lf 10035389073414974177288)) (node (lf 103915996995733) (lf 109963242799120) (lf 103915996995733) (lf 103915996995733)) (node (lf 123159329751244) (lf 9298122882434240004148) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712130791) (lf 13288333382) (lf 16712130791) (lf 16712130791))) (node (node (lf 13745439023113) (lf 13423108112) (lf 129756331606096) (lf 13745439023113)) (node (lf 102816351084699) (lf 85772107743256) (lf 102816351084699) (lf 102816351084699)) (node (lf 16846119067) (lf 138551887888448) (lf 16846119067) (lf 16846119067)) (node (lf 139105067245757) (lf 936859779543466058) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270363) (lf 123158389325870) (lf 8707746009480191049784) (lf 270363)) (node (lf 1630279) (lf 8265105198911463276568) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 9298276018015710412876) (lf 7852597349) (lf 7852597349)) (node (lf 3260681) (lf 7674647250169005228040) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 8560226073697495678984) (lf 1138821)) (node (lf 1564815) (lf 878304194132918326) (lf 7748524327043827548220) (lf 1564815)) (node (lf 8486430125394151096454) (lf 7896017197248293535772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 9150593984532266614870) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033517067) (lf 3227975) (lf 111060607123476) (lf 5033517067)) (node (lf 25841409253391) (lf 1008923977362178134) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906513101) (lf 14630469678) (lf 15906513101) (lf 15906513101)) (node (lf 16577896691) (lf 14966489108) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 3244397) (lf 134152364916786) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 119852807749648) (lf 101717107957927) (lf 101717107957927)) (node (lf 14161584277) (lf 112162400469046) (lf 14161584277) (lf 14161584277)) (node (lf 113643491687329514818043960) (lf 16376127604) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 828746454143238280) (lf 837759151089598488) (lf 7453331375972059414570) (lf 828746454143238280)) (node (lf 12685107381) (lf 819738699360550936) (lf 12685107381) (lf 12685107381)) (node (lf 794719) (lf 1135030259721961536) (lf 794719) (lf 794719)) (node (lf 1007679) (lf 1098993765584617535) (lf 1007679) (lf 1007679)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 111060070252556) (lf 1409359877)) (node (lf 123156108116120) (lf 109964250529850) (lf 9003056046445689634876) (lf 123156108116120)) (node (lf 1044949476249747592) (lf 927827290380304412) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257865) (lf 860268901815189512) (lf 15638257865) (lf 15638257865))) (node (node (lf 42333143965709) (lf 3539279) (lf 7231970434992514236436) (lf 42333143965709)) (node (lf 102816485367955) (lf 16644333688) (lf 102816485367955) (lf 102816485367955)) (node (lf 100949364644900102929465358) (lf 102266661453876) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329300533) (lf 945860935041040404) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 86321931657349) (lf 3449251) (lf 12617187388) (lf 86321931657349)) (node (lf 66524816023607) (lf 1135019264605519888) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164759) (lf 1135009369000771642) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056315) (lf 105015709204536) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 10200834072) (lf 891810588660383794) (lf 12550627467)) (node (lf 11806492703664705601592) (lf 927825091357048856) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564843680) (lf 1117010368754810966) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 9445859000902036996286) (lf 7231754255613330292744) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4764803079) (lf 3326259) (lf 7305757406889440149516) (lf 4764803079)) (node (lf 15503646887) (lf 112163608428579) (lf 8707809069770579001418) (lf 15503646887)) (node (lf 129206509461643) (lf 9298077833243826683932) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906726059) (lf 909801897895477256) (lf 15906726059) (lf 15906726059))) (node (node (lf 3154239495) (lf 3211609) (lf 101166210285606) (lf 3154239495)) (node (lf 64324987412501) (lf 1134990677302771728) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412365) (lf 1135017069340753972) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980549861) (lf 12819251250) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838921751) (lf 3539327) (lf 127556637229126) (lf 5838921751)) (node (lf 16711622809) (lf 1117015860944044048) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 9150566947541339553850) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 945863680263340100) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361549) (lf 1008892084880695324) (lf 7231970454783723536440) (lf 10537361549)) (node (lf 11953940561512599404548) (lf 7896125281440327368728) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925351) (lf 8043744298613848326220) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 111059801817096) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188963496369373188) (lf 3350935) (lf 7748542315054057996300) (lf 1188963496369373188)) (node (lf 10994736881380117200906) (lf 13690830883) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928820162573) (lf 100059853537326) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676941) (lf 882782499154460684) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 3514795) (lf 111062083518506) (lf 1204243)) (node (lf 134702859493557) (lf 12080021520) (lf 134702859493557) (lf 134702859493557)) (node (lf 50033618214931) (lf 9298167918430513791028) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880247) (lf 14966931530) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 113262784528400) (lf 129756465823826) (lf 31337759285257)) (node (lf 9224227824150620029098) (lf 819738698689396760) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980386011) (lf 13690830912) (lf 16980386011) (lf 16980386011)) (node (lf 17249050869) (lf 122609103208522) (lf 17249050869) (lf 17249050869))) (node (node (lf 221199) (lf 1597486) (lf 8707773031077955321912) (lf 221199)) (node (lf 12027736550504854511682) (lf 8265123213309972791320) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852564549) (lf 9150548944137946316878) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 8707664918298619166728) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 6789068428839538032652) (lf 1138823)) (node (lf 2214830097) (lf 109964250497078) (lf 8560199080687033729084) (lf 2214830097)) (node (lf 128106595147973) (lf 819740898383806492) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 9298276023513268551766) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476770955) (lf 3162443) (lf 127553281785876) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 1117010368419266646) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 13758931085) (lf 16912449582) (lf 13758931085) (lf 13758931085)) (node (lf 16577880275) (lf 801722103908155412) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004497941) (lf 3211631) (lf 111063023042616) (lf 29139004497941)) (node (lf 135801968418983) (lf 138546787123216) (lf 135801968418983) (lf 135801968418983)) (node (lf 2007189) (lf 8265105215404137693238) (lf 2007189) (lf 2007189)) (node (lf 136905775554745) (lf 909818390569893926) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1946378259) (lf 109961363873816) (lf 7231952437086679138354) (lf 1946378259)) (node (lf 12685058205) (lf 8043600154838469885976) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 927853686846767180) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 127550328922200) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 127552744914956) (lf 4630683653)) (node (lf 417827) (lf 981891933633462330) (lf 7674755369545411149892) (lf 417827)) (node (lf 58829174317131) (lf 1116978477548437532) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712016073) (lf 9127583752) (lf 16712016073) (lf 16712016073))) (node (node (lf 9887797112474035109892) (lf 3342673) (lf 9002857866071852417044) (lf 9887797112474035109892)) (node (lf 133603213598867) (lf 1135043458626453624) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912858300559) (lf 927840484519837748) (lf 114912858300559) (lf 114912858300559)) (node (lf 13724936101522781798452) (lf 81370236518420) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10268876933) (lf 3219847) (lf 108864805060676) (lf 10268876933)) (node (lf 66524279119897) (lf 13825064976) (lf 66524279119897) (lf 66524279119897)) (node (lf 1108007568553951382) (lf 1135017069743407162) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615675) (lf 1098983324787834936) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 1116976278524944408) (lf 7748542335944778924082) (lf 1286173)) (node (lf 1597507) (lf 10201071640) (lf 1597507) (lf 1597507)) (node (lf 827459) (lf 1117012567778066522) (lf 827459) (lf 827459)) (node (lf 8658067521) (lf 81372987424776) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10134560903) (lf 3506485) (lf 8560136003903971360780) (lf 10134560903)) (node (lf 1368201) (lf 123158725681248) (lf 1098992666073038928) (lf 1368201)) (node (lf 8634004080183119200394) (lf 8043744272225569259548) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 105012487979016) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706439) (lf 3342681) (lf 111061815083046) (lf 13892706439)) (node (lf 64325524299797) (lf 918820090991050768) (lf 64325524299797) (lf 64325524299797)) (node (lf 1513262256791076940) (lf 112162266251316) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 9298276040563618513076) (lf 14966784056) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429659287) (lf 89620398407696) (lf 115462277578826) (lf 14429659287)) (node (lf 33539064422427) (lf 6641530511643681980440) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765570287405265141786) (lf 138550948364346) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 14020102025499227619436) (lf 909835982755938374) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10805813397) (lf 13087506460) (lf 7748479288848530505784) (lf 10805813397)) (node (lf 125907840344261) (lf 9150503878454858579992) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 8265123241897275113548) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 127552476479496) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110511187370119) (lf 3473729) (lf 8707800028486463782924) (lf 110511187370119)) (node (lf 15771984011) (lf 1117004870861127756) (lf 15771984011) (lf 15771984011)) (node (lf 114912724082885) (lf 12482723886) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960527) (lf 1004413776973873164) (lf 7449960527) (lf 7449960527))) (node (node (lf 3422773267) (lf 3228003) (lf 127554758180906) (lf 3422773267)) (node (lf 1098981675520925874) (lf 1116992771199516688) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12470512451469747699730) (lf 7527109351664846848054) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9150697582724241866934) (lf 14094426194) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 48930482233353) (lf 123158389325840) (lf 16375513176) (lf 48930482233353)) (node (lf 1548349) (lf 10200924184) (lf 1548349) (lf 1548349)) (node (lf 1794205) (lf 981897974504865856) (lf 1794205) (lf 1794205)) (node (lf 16980549869) (lf 1099000918181838922) (lf 16980549869) (lf 16980549869))) (node (node (lf 1319067) (lf 878304193998700596) (lf 8707800052675719594040) (lf 1319067)) (node (lf 98531217821735768159698950) (lf 9150593950447406153752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443613413) (lf 9298140911126400680014) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 7453313342881852227592) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3490065) (lf 846751502642413576) (lf 155653)) (node (lf 1269911) (lf 981891933230809140) (lf 7305793462074738245692) (lf 1269911)) (node (lf 118210990497927) (lf 10469359644) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 138552290541646) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490135177) (lf 3195205) (lf 91269397528596) (lf 13490135177)) (node (lf 1941675) (lf 1008919579315667022) (lf 1941675) (lf 1941675)) (node (lf 112713566560397) (lf 1638446) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 122604942458892) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 3211625) (lf 108863597101106) (lf 10403094675)) (node (lf 1499191) (lf 1008908577555300368) (lf 1499191) (lf 1499191)) (node (lf 16309248211) (lf 1008906378532094006) (lf 16309248211) (lf 16309248211)) (node (lf 66528306077753) (lf 1826904) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715094462613) (lf 138551552344080) (lf 7231952430489609371686) (lf 101715094462613)) (node (lf 68723570860085) (lf 900818891721572376) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980385997) (lf 1008923970718318656) (lf 16980385997) (lf 16980385997)) (node (lf 1056891) (lf 1062963868517261392) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1335435) (lf 3408159) (lf 91268860657676) (lf 1335435)) (node (lf 6509830169) (lf 1008913531129298998) (lf 8560226102284798001212) (lf 6509830169)) (node (lf 128107132035269) (lf 900822190524940316) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361843598311524) (lf 136354475212896) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 13624369291) (lf 3342667) (lf 6936777493816350752788) (lf 13624369291)) (node (lf 92487031319406406334308386) (lf 1117012567442522202) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 44535523139655) (lf 7527091336166825705524) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224480056519836713138) (lf 1004410478975811604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182836931263069331460) (lf 3228021) (lf 129754720993336) (lf 10182836931263069331460)) (node (lf 9076653869361651826838) (lf 123158724870160) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254355) (lf 136351656640566) (lf 65426915254355) (lf 65426915254355)) (node (lf 141303956185273) (lf 1062940778773078054) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6107389979) (lf 963859940656201752) (lf 9002839868166017318962) (lf 6107389979)) (node (lf 532543) (lf 7896044216647034552344) (lf 532543) (lf 532543)) (node (lf 12986944728738332016672) (lf 1117004871196672076) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 2056431) (lf 1062977062656868447) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221601413) (lf 3506479) (lf 6936804511016068513804) (lf 13221601413)) (node (lf 30239724199943) (lf 1116999922454822970) (lf 8707800059272789360708) (lf 30239724199943)) (node (lf 99740291233316286277107722) (lf 1008916278163537948) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315742763) (lf 828737104602660872) (lf 7315742763) (lf 7315742763))) (node (node (lf 13758603405) (lf 3293523) (lf 8707773011286746021908) (lf 13758603405)) (node (lf 8929061901273685835922) (lf 109961363521552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405532684431) (lf 1116991671687970868) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664576181) (lf 1062972117538930708) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12147925125) (lf 3506557) (lf 127556503011396) (lf 12147925125)) (node (lf 136901614297269) (lf 14362001424) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426882073) (lf 9150503897146556252218) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846315739) (lf 1044940129527726140) (lf 16846315739) (lf 16846315739))) (node (node (lf 10478020867438799962132) (lf 878300893853155356) (lf 936846584934170674) (lf 10478020867438799962132)) (node (lf 1614019) (lf 963880281621315608) (lf 1614019) (lf 1614019)) (node (lf 942115) (lf 16644636792) (lf 942115) (lf 942115)) (node (lf 17249050849) (lf 91268592222216) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 7674728317161321299980) (lf 11208417415)) (node (lf 1515657) (lf 138551888470140) (lf 1515657) (lf 1515657)) (node (lf 59928820162635) (lf 9298167905236374257692) (lf 59928820162635) (lf 59928820162635)) (node (lf 1639370194860933196) (lf 1062924286098661384) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 18143082815497) (lf 3539291) (lf 129753513033766) (lf 18143082815497)) (node (lf 103916265447603) (lf 136347495284752) (lf 103916265447603) (lf 103916265447603)) (node (lf 1008921229322191048) (lf 8043744285419708792884) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986798647) (lf 13154115652) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429905047) (lf 107214463729680) (lf 115462680232016) (lf 14429905047)) (node (lf 103916399648939) (lf 7895909108658213191704) (lf 103916399648939) (lf 103916399648939)) (node (lf 14698569883) (lf 123158724870208) (lf 14698569883) (lf 14698569883)) (node (lf 14020102025498824900668) (lf 1044943972181205062) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 12684861589) (lf 113262784528430) (lf 7453367412465659838520) (lf 12684861589)) (node (lf 13758931077) (lf 113259898847256) (lf 13758931077) (lf 13758931077)) (node (lf 8929278100447367282850) (lf 9298167931624653324364) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178761) (lf 7305676339897124077576) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 7453376393276635529224) (lf 155659)) (node (lf 1237135) (lf 1135006073083625524) (lf 8707746011679214305340) (lf 1237135)) (node (lf 127007486173319) (lf 810733699129049116) (lf 127007486173319) (lf 127007486173319)) (node (lf 6912794663) (lf 9150566962934502342742) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033271307) (lf 3342661) (lf 103364025614356) (lf 5033271307)) (node (lf 1941645) (lf 1135020368882270286) (lf 1941645) (lf 1941645)) (node (lf 14027432133) (lf 1008923970718318638) (lf 14027432133) (lf 14027432133)) (node (lf 7852679251) (lf 1099000914021089292) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 3342697) (lf 11946098738) (lf 12013756563)) (node (lf 65424633159703) (lf 112155286831120) (lf 65424633159703) (lf 65424633159703)) (node (lf 2007251) (lf 1117002670965456950) (lf 2007251) (lf 2007251)) (node (lf 113643749955258445950943320) (lf 15839256684) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6789122479188201341064) (lf 878300893584719896) (lf 1044926379995103270) (lf 6789122479188201341064)) (node (lf 68723839311901) (lf 98966247473176) (lf 68723839311901) (lf 68723839311901)) (node (lf 2072733) (lf 1117012562409111616) (lf 2072733) (lf 2072733)) (node (lf 1007735) (lf 122609640079442) (lf 1007735) (lf 1007735)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 103363488743436) (lf 7158066364012550996100)) (node (lf 10805813401) (lf 1116999922186387510) (lf 9002956967253887303740) (lf 10805813401)) (node (lf 1044949476249747652) (lf 9297996768450533867548) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 197920146923620) (lf 1826879) (lf 197920146923620) (lf 197920146923620))) (node (node (lf 15944059559947) (lf 3408207) (lf 6936804515414115024916) (lf 15944059559947)) (node (lf 102816619602099) (lf 1117015863829921888) (lf 102816619602099) (lf 102816619602099)) (node (lf 43435743043599) (lf 900822192135553076) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727329415221) (lf 1004413777510744084) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99516339626131) (lf 3375481) (lf 111063291478076) (lf 99516339626131)) (node (lf 31339772813337) (lf 1008918473160097808) (lf 31339772813337) (lf 31339772813337)) (node (lf 103366625961301253300994070) (lf 1008908577555349562) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1121531563521933496) (lf 860290895269298232) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698127515) (lf 1008895936929988632) (lf 7453376416366379712562) (lf 14698127515)) (node (lf 1564859) (lf 9297996766251510611992) (lf 1564859) (lf 1564859)) (node (lf 17248821457) (lf 13826064462) (lf 17248821457) (lf 17248821457)) (node (lf 2023647) (lf 76974940848136) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1006706695) (lf 3227955) (lf 828739303156154380) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 1597504) (lf 1044943972181147718) (lf 10847144907794593103878)) (node (lf 129206375243915) (lf 8265060165114212745244) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040960235) (lf 1004410478170505224) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154255887) (lf 3490135) (lf 1062930883168370708) (lf 3154255887)) (node (lf 64325255864371) (lf 1008889885857349648) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092566125265038) (lf 963880283500363828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16712114405) (lf 14966636582) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838675991) (lf 3408255) (lf 114362497499206) (lf 5838675991)) (node (lf 12416622745) (lf 14630469648) (lf 12416622745) (lf 12416622745)) (node (lf 12691900407449987498008) (lf 8265105217603160948794) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16846119099) (lf 1004413780731969604) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 918841536836894748) (lf 8560235103986494619698) (lf 86322065875085)) (node (lf 1613893) (lf 1117002668952191000) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 8265069198701746569292) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 103363220307976) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3440955) (lf 7453376395475658784780) (lf 1122313)) (node (lf 127555698213000) (lf 981896882039767116) (lf 127555698213000) (lf 127555698213000)) (node (lf 59928551710733) (lf 837768490630152238) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980484331) (lf 9396019212) (lf 16980484331) (lf 16980484331))) (node (node (lf 10035389081661512728588) (lf 3440993) (lf 103365502009386) (lf 10035389081661512728588)) (node (lf 134702859460787) (lf 927840484519739408) (lf 134702859460787) (lf 134702859460787)) (node (lf 123159329751240) (lf 8265123228703135580212) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712130775) (lf 14966898758) (lf 16712130775) (lf 16712130775))) (node (node (lf 48929945346069) (lf 13423370256) (lf 134154378182736) (lf 48929945346069)) (node (lf 138001260109995) (lf 9150287705672744402968) (lf 138001260109995) (lf 138001260109995)) (node (lf 120410684874907) (lf 927853678659469376) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599021) (lf 1004417079669555274) (lf 16980599021) (lf 16980599021))) (node (node (lf 270351) (lf 376867) (lf 7674737348549831868472) (lf 270351)) (node (lf 47834057990151) (lf 117657945423896) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047258181) (lf 8043744299713359953998) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 7748434226463977652232) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 9002947931467330224136) (lf 1204357)) (node (lf 8191210140627507527822) (lf 100066497396790) (lf 9002902924058358759484) (lf 8191210140627507527822)) (node (lf 8486466154191170060422) (lf 8264952078723155656732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 9298167937122211463254) (lf 15638257831) (lf 15638257831))) (node (node (lf 80396297311661228071944203) (lf 3260743) (lf 114359142055956) (lf 80396297311661228071944203)) (node (lf 61026049810471) (lf 14362632278) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432077) (lf 15033172014) (lf 14027432077) (lf 14027432077)) (node (lf 16846332147) (lf 747678908379611156) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 3260781) (lf 103366441533496) (lf 1220629)) (node (lf 101717107957911) (lf 123151745286160) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443400341) (lf 9150503894947532996662) (lf 16443400341) (lf 16443400341)) (node (lf 113643749955258445145505848) (lf 16375513183) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 828750302635278472) (lf 89620398735384) (lf 9002857878166480322602) (lf 828750302635278472)) (node (lf 103916399665309) (lf 900819991233216536) (lf 103916399665309) (lf 103916399665309)) (node (lf 778331) (lf 16643981376) (lf 778331) (lf 778331)) (node (lf 974959) (lf 1098993770618060882) (lf 974959) (lf 974959)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 114358605185036) (lf 4630585349)) (node (lf 1335331) (lf 918841538850160698) (lf 7453376426261984362564) (lf 1335331)) (node (lf 1044949476249731208) (lf 963856087936139292) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835899593) (lf 666607518017028104) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887580933094851559428) (lf 3178833) (lf 7305757411287486660628) (lf 9887580933094851559428)) (node (lf 133603213615283) (lf 16644595832) (lf 133603213615283) (lf 133603213615283)) (node (lf 100949364644900102929432590) (lf 9297996781644673400884) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724936103172250681444) (lf 945837291984273428) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 99516339658901) (lf 3506553) (lf 127555966140476) (lf 99516339658901)) (node (lf 66524279136281) (lf 963883575726948368) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804116066455) (lf 918844287629230138) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615731) (lf 1044940129259290680) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698111115) (lf 10939990040) (lf 8560181060790966075442) (lf 14698111115)) (node (lf 96718788228421268288241696) (lf 963853888912883736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 843877) (lf 1135024767264325718) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 7453115184498247565320) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4765048839) (lf 3375413) (lf 7674692288364302270476) (lf 4765048839)) (node (lf 15503515783) (lf 112163609403468) (lf 1062960569982320714) (lf 15503515783)) (node (lf 129207314768011) (lf 8043708243428550230044) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943819) (lf 936823495659749384) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301723143) (lf 3227993) (lf 103365233573926) (lf 5301723143)) (node (lf 33538930286613) (lf 810733698323546128) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535523155985) (lf 7896125296833490157620) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104664461493) (lf 14966734898) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10268893331) (lf 107214463729699) (lf 129755660517446) (lf 10268893331)) (node (lf 1116994424628740248) (lf 16643981328) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 67626072694859) (lf 123157785346106) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732019261) (lf 107758515585092) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12684861595) (lf 1008895937198424092) (lf 7305757431078695960632) (lf 12684861595)) (node (lf 1459221259480481796) (lf 8043699234030272217112) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1990887) (lf 8265105227498765598796) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 114358336749576) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188963496839159814) (lf 3375425) (lf 909804096448970764) (lf 1188963496839159814)) (node (lf 90068884532267569981440010) (lf 13691543628) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551661581) (lf 12214255662) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484301) (lf 1004410478438940684) (lf 16980484301) (lf 16980484301))) (node (node (lf 3422724115) (lf 3539297) (lf 114360618450986) (lf 3422724115)) (node (lf 134702591025301) (lf 1135006070465789968) (lf 134702591025301) (lf 134702591025301)) (node (lf 63228026183699) (lf 136351522422836) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781975) (lf 13960208464) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945329673) (lf 117658683621392) (lf 134154512400466) (lf 48929945329673)) (node (lf 9224227824150620029082) (lf 83567179055128) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101288605) (lf 1117004865827602496) (lf 15101288605) (lf 15101288605)) (node (lf 141304224719037) (lf 1044946171204460618) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778267) (lf 136352529055790) (lf 7748569360841078079544) (lf 778267)) (node (lf 12027664488512300269574) (lf 119856968712216) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906709733) (lf 8265123242996786741326) (lf 15906709733) (lf 15906709733)) (node (lf 3195149) (lf 9002812823478508863496) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 7231790286609372577804) (lf 1204359)) (node (lf 4362346525) (lf 918841538581725238) (lf 8707773033276978577468) (lf 4362346525)) (node (lf 110514274869385) (lf 900819991501651996) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 123159932829786) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624254603) (lf 3195211) (lf 129752305074196) (lf 13624254603)) (node (lf 1466419) (lf 1135024766928781398) (lf 1466419) (lf 1466419)) (node (lf 130305886822541) (lf 1135043453861691438) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880243) (lf 1004400583371014164) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182728842672787832836) (lf 3285391) (lf 114361557975096) (lf 10182728842672787832836)) (node (lf 135801968418967) (lf 112163608428560) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443285653) (lf 117659958689846) (lf 16443285653) (lf 16443285653)) (node (lf 136905775456441) (lf 936839988334166054) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946378251) (lf 109964250251288) (lf 7305739413381651562546) (lf 1946378251)) (node (lf 16980091061) (lf 100065759117336) (lf 16980091061) (lf 16980091061)) (node (lf 1827035) (lf 963882483865796684) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 129749620613208) (lf 2105583) (lf 2105583)))) (node (node (node (lf 9463472261) (lf 3309867) (lf 129751768203276) (lf 9463472261)) (node (lf 1368227) (lf 1008913531397734458) (lf 7748542345840383574084) (lf 1368227)) (node (lf 50033081278475) (lf 1134992876326354972) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117020816129425608) (lf 14966390792) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10537246859) (lf 3162451) (lf 7453367392674450538516) (lf 10537246859)) (node (lf 6863008549520194945170) (lf 702645106632753168) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131405666967751) (lf 963869282075672628) (lf 131405666967751) (lf 131405666967751)) (node (lf 13724936103172250566708) (lf 122605479329812) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12147957909) (lf 3375485) (lf 111063828348996) (lf 12147957909)) (node (lf 66524816023577) (lf 1117005965339246608) (lf 66524816023577) (lf 66524816023577)) (node (lf 1108007568553853078) (lf 7896125300132025040954) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255135803) (lf 891816085010505788) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537051025421) (lf 1116982327987077144) (lf 909824987169898546) (lf 33537051025421)) (node (lf 565315) (lf 1116976278525181976) (lf 565315) (lf 565315)) (node (lf 876647) (lf 1135026966287581274) (lf 876647) (lf 876647)) (node (lf 8658034785) (lf 6936642379230459625480) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 8707709956493916209164) (lf 11208302727)) (node (lf 1908903) (lf 1638563) (lf 9003056057440805912656) (lf 1908903)) (node (lf 8634058123378647646346) (lf 8265105201110486532124) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15772246187) (lf 74773166751752) (lf 15772246187) (lf 15772246187))) (node (node (lf 113259295359110) (lf 3359067) (lf 114360350015526) (lf 113259295359110)) (node (lf 11363464596172608782356) (lf 1008892084880637968) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 12396644407632502292496) (lf 9298077846437966217268) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023543) (lf 12819333180) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 107212584452112) (lf 13556711498) (lf 12282159251)) (node (lf 32439015923739) (lf 6715317487938654404632) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696389844703002650) (lf 9298276008120105762874) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 114852675792889672658419772) (lf 1004417079401119814) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10805813389) (lf 1116999920441557020) (lf 846777890921480248) (lf 10805813389)) (node (lf 112713432342661) (lf 9298077831044803428376) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 119860458373196) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 129751499767816) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490004103) (lf 3506497) (lf 9002947933666353479692) (lf 13490004103)) (node (lf 129205167022219) (lf 1135019269370642508) (lf 129205167022219) (lf 129205167022219)) (node (lf 14027432139) (lf 1116994970222805038) (lf 14027432139) (lf 14027432139)) (node (lf 7449927727) (lf 1004417075508805644) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570256915) (lf 3260771) (lf 134151828045866) (lf 5570256915)) (node (lf 9002857885867424759956) (lf 1135007169977434128) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12470512453668770955282) (lf 9150422830154240180278) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2039929) (lf 14093639762) (lf 2039929) (lf 2039929))) (node (node (lf 48932092846089) (lf 1335312) (lf 129757942218856) (lf 48932092846089)) (node (lf 35738222026805) (lf 1116976278525034520) (lf 35738222026805) (lf 35738222026805)) (node (lf 14698520733) (lf 1008919572671742016) (lf 14698520733) (lf 14698520733)) (node (lf 139104664527037) (lf 945870277333106768) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319063) (lf 98966985769012) (lf 9002947957855609290808) (lf 1319063)) (node (lf 118211393167559) (lf 9298167903037351002136) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676933) (lf 123159127523406) (lf 15906676933) (lf 15906676933)) (node (lf 3375377) (lf 7674674271766769500168) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 548869) (lf 3391763) (lf 9002857859474782650376) (lf 548869)) (node (lf 1269903) (lf 1008913530995081268) (lf 7453367414664683094076) (lf 1269903)) (node (lf 127007083520135) (lf 1116978477548290076) (lf 127007083520135) (lf 127007083520135)) (node (lf 7047274567) (lf 9298276019115222040654) (lf 7047274567) (lf 7047274567))) (node (node (lf 900803497552822404) (lf 3227973) (lf 93468420816916) (lf 900803497552822404)) (node (lf 12684976269) (lf 13825761358) (lf 12684976269) (lf 12684976269)) (node (lf 15906480331) (lf 13690830894) (lf 15906480331) (lf 15906480331)) (node (lf 131407344877774) (lf 1044912086343999500) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 12013707411) (lf 3228009) (lf 111062620389426) (lf 12013707411)) (node (lf 31339772796967) (lf 12482723856) (lf 31339772796967) (lf 31339772796967)) (node (lf 14698569875) (lf 12214337590) (lf 14698569875) (lf 14698569875)) (node (lf 66528305946681) (lf 15570821224) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 88520954912905) (lf 734172511369134104) (lf 8707691956389057855526) (lf 88520954912905)) (node (lf 68723570860061) (lf 7527082313574408159256) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101173917) (lf 14362001472) (lf 15101173917) (lf 15101173917)) (node (lf 1056887) (lf 1062972121565462608) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1597579) (lf 3473695) (lf 93467883945996) (lf 1597579)) (node (lf 4362346513) (lf 12215148598) (lf 8707800054874742849596) (lf 4362346513)) (node (lf 114912455598217) (lf 8264979100320919928860) (lf 114912455598217) (lf 114912455598217)) (node (lf 197919140266084) (lf 138553498501216) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 13624500363) (lf 3391821) (lf 7231925398996240449556) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 1135026965952036954) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028331806795) (lf 100067638165556) (lf 61028331806795) (lf 61028331806795)) (node (lf 2007157) (lf 891794096455729172) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657363) (lf 3277173) (lf 134152767569976) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 1638416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106587159) (lf 109963645550650) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410315284712) (lf 122606955724842) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537361555) (lf 963877532842246168) (lf 9002857882564526833714) (lf 10537361555)) (node (lf 516155) (lf 8264979098121896673304) (lf 516155) (lf 516155)) (node (lf 12987084341976450662432) (lf 1135019269706186828) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056415) (lf 1099005865245966440) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221666949) (lf 3522863) (lf 7231952416195958210572) (lf 13221666949)) (node (lf 56628540203047) (lf 13423108160) (lf 8707809066472044118084) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 13423050780) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960523) (lf 1004403881100640264) (lf 7449960523) (lf 7449960523))) (node (node (lf 918820095354028164) (lf 3342675) (lf 936830092259754004) (lf 918820095354028164)) (node (lf 1482805) (lf 918817891967762448) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297862) (lf 1135006070465888308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662517) (lf 1098983322371915796) (lf 16443662517) (lf 16443662517))) (node (node (lf 6641530511650192507012) (lf 3539325) (lf 129755526299716) (lf 6641530511650192507012)) (node (lf 12416639129) (lf 1117010363385823248) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769369) (lf 9298077849736501100602) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846315707) (lf 1098983325056270396) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478020867438799962124) (lf 819744752848519196) (lf 8560226096787239862322) (lf 10478020867438799962124)) (node (lf 1630403) (lf 981894680130830360) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 16913072252) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018081) (lf 93467615510536) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355901063) (lf 3277113) (lf 7748515293456293724172) (lf 13355901063)) (node (lf 1908921) (lf 927853686511222860) (lf 1908921) (lf 1908921)) (node (lf 44535388921869) (lf 136349911810076) (lf 44535388921869) (lf 44535388921869)) (node (lf 1639378441399517260) (lf 1098983321566609416) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 44531361882121) (lf 3318163) (lf 134151559610406) (lf 44531361882121)) (node (lf 101716973740181) (lf 837768490630152208) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229322191048) (lf 8265105214304626065460) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986667575) (lf 14966882372) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 100066497314832) (lf 13959364688) (lf 7896026202252887867526)) (node (lf 103916399648923) (lf 8043483061248158040088) (lf 103916399648923) (lf 103916399648923)) (node (lf 16846119115) (lf 1638464) (lf 16846119115) (lf 16846119115)) (node (lf 139105067245805) (lf 1062958370959122502) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12684861581) (lf 117660831105070) (lf 7674728341350577111096) (lf 12684861581)) (node (lf 15369543813) (lf 9150512885654113337368) (lf 15369543813) (lf 15369543813)) (node (lf 1876069) (lf 136353133035596) (lf 1876069) (lf 1876069)) (node (lf 3211529) (lf 7305712368694143107080) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 8707773004689676255240) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 1135014320561684532) (lf 9002893916859104002108) (lf 1564823)) (node (lf 8486466157489772093634) (lf 900818891990007836) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040927463) (lf 9298140915524447191126) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885804043) (lf 3162439) (lf 107762072190996) (lf 2885804043)) (node (lf 15906349197) (lf 981902379597906006) (lf 15906349197) (lf 15906349197)) (node (lf 130306155323589) (lf 14362001454) (lf 130306155323589) (lf 130306155323589)) (node (lf 7852679219) (lf 12819005460) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 3178861) (lf 127555295051826) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 113254932676624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728661) (lf 7896125297933001785398) (lf 1728661) (lf 1728661)) (node (lf 113643749955258445950943288) (lf 15838576735) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 720660063086346376) (lf 819744752580083736) (lf 7674647268860702900266) (lf 720660063086346376)) (node (lf 68723570810909) (lf 9150395792063801491480) (lf 68723570810909) (lf 68723570810909)) (node (lf 1135030266031079580) (lf 15033172032) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 1007727) (lf 1044950569250971730) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1089541) (lf 3211559) (lf 107761535320076) (lf 1089541)) (node (lf 15100813469) (lf 1135007172595253302) (lf 1044938474623008828) (lf 15100813469)) (node (lf 936859236700815496) (lf 109961632284700) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 136904835915977) (lf 1564767) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42332338626571) (lf 3457359) (lf 7674674278363839266836) (lf 42332338626571)) (node (lf 100617462112403) (lf 1117015865977405536) (lf 100617462112403) (lf 100617462112403)) (node (lf 61028197556239) (lf 7527109350565335220276) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727597867061) (lf 936830092729516052) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10537312403) (lf 3408249) (lf 114361826410556) (lf 10537312403)) (node (lf 66524279136309) (lf 13690830864) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511432038939215052822) (lf 12482773050) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315186360) (lf 1004413779926663224) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550627475) (lf 1008889885857701912) (lf 7674737345251296985138) (lf 12550627475)) (node (lf 1564855) (lf 109961363849240) (lf 1564855) (lf 1564855)) (node (lf 15101206689) (lf 1008923977697722454) (lf 15101206689) (lf 15101206689)) (node (lf 2023615) (lf 6567671468958578475016) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1543577607) (lf 3277107) (lf 8707691942095406694412) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 136350381572160) (lf 936859779073704010) (lf 10847144912192639614982)) (node (lf 129207314800843) (lf 112160655638556) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 891787499385962504) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301739535) (lf 3539287) (lf 93469628776486) (lf 5301739535)) (node (lf 33538661834773) (lf 10200743952) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092016033906830) (lf 1008916279774150708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641205941) (lf 12819185706) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3691175955) (lf 3441023) (lf 115462009143366) (lf 3691175955)) (node (lf 16711622837) (lf 1135026961187029008) (lf 16711622837) (lf 16711622837)) (node (lf 1549304248486510616) (lf 9150548933142830039098) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 9298289549712696230074) (lf 936856481008582724) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386186389) (lf 963877533110681628) (lf 1044932977064869938) (lf 103914386186389)) (node (lf 1459221259950268482) (lf 1135017067461705752) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1876163) (lf 113263388508236) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 107761266884616) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9739988966106397196292) (lf 3506491) (lf 8707754992490189996044) (lf 9739988966106397196292)) (node (lf 1400875) (lf 1008918477656555596) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 98960341893166) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726093) (lf 14966423564) (lf 15906726093) (lf 15906726093))) (node (node (lf 10035389081661512728584) (lf 3473761) (lf 107763548586026) (lf 10035389081661512728584)) (node (lf 134702322573461) (lf 963869282075574288) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 119858847760436) (lf 123159329734856) (lf 123159329734856)) (node (lf 16712130743) (lf 13557555274) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759301641) (lf 112163272884240) (lf 14093582418) (lf 31337759301641)) (node (lf 138001260109979) (lf 9297861658262689251352) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956382669815962) (lf 963882476215304256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598973) (lf 945866978798223434) (lf 16980598973) (lf 16980598973))) (node (node (lf 778273) (lf 1335342) (lf 7674755362948341383224) (lf 778273)) (node (lf 56630151012359) (lf 9150548914451132366872) (lf 56630151012359) (lf 56630151012359)) (node (lf 7852630117) (lf 8265105228598277226574) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 801715506368626696) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 1062924286098604040) (lf 1335429)) (node (lf 1318945) (lf 107214598045750) (lf 7674755365147364638780) (lf 1318945)) (node (lf 8486466157489704943750) (lf 98966515908636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 136353804124246) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 3293511) (lf 115458653700116) (lf 9597722763)) (node (lf 61026049777679) (lf 14362894422) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 1117015860944044078) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443662547) (lf 1004393986301149204) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944596496403) (lf 3309933) (lf 107764488110136) (lf 15944596496403)) (node (lf 135802102669491) (lf 524304) (lf 135802102669491) (lf 135802102669491)) (node (lf 2007237) (lf 8265069186607118663734) (lf 2007237) (lf 2007237)) (node (lf 113643749955257345633878072) (lf 16376389748) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 828750302635262088) (lf 107212584779800) (lf 7453367404769078444074) (lf 828750302635262088)) (node (lf 12685107357) (lf 7527091320773662916632) (lf 12685107357) (lf 12685107357)) (node (lf 778327) (lf 16912449600) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 1099000918718709842) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 115458116829196) (lf 1409392645)) (node (lf 319523) (lf 963872585778118714) (lf 891820484265033796) (lf 319523)) (node (lf 1663051) (lf 1008892084880932892) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 1004384089891045384) (lf 16712016101) (lf 16712016101))) (node (node (lf 81000833945388945089052676) (lf 3211601) (lf 7748479269057321205780) (lf 81000833945388945089052676)) (node (lf 102816619585683) (lf 16912769148) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858300615) (lf 109963242897460) (lf 114912858300615) (lf 114912858300615)) (node (lf 13724936103172250681396) (lf 1004418175557320724) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10537345173) (lf 3539321) (lf 129754989428796) (lf 10537345173)) (node (lf 35737953542169) (lf 981897974504865808) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553951430) (lf 1008916280176803898) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615723) (lf 1044936275599810616) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698373275) (lf 10201096216) (lf 9002902918560800620594) (lf 14698373275)) (node (lf 11806492703664705601568) (lf 981868287690801176) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876645) (lf 1008926176720978010) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 630578720528236552) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 79187223900077411688054791) (lf 3391797) (lf 7748479264659274694668) (lf 79187223900077411688054791)) (node (lf 1035927981061849222) (lf 119860190797914) (lf 1044949469739286608) (lf 1035927981061849222)) (node (lf 8634058124478226456770) (lf 8265069172313467502620) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943787) (lf 945860934235734024) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 3277145) (lf 107763280150566) (lf 5301985295)) (node (lf 64325524332597) (lf 837755296490422288) (lf 64325524332597) (lf 64325524332597)) (node (lf 53331750412305) (lf 8043699249423435006004) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980549813) (lf 12819300408) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893319) (lf 13423370275) (lf 134153707094086) (lf 10268893319)) (node (lf 1531963) (lf 16912449552) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 9298167921729048674362) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926889558125) (lf 1044942872669577284) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88521223348365) (lf 1008913529384468508) (lf 7453331383668640809016) (lf 88521223348365)) (node (lf 11953940561512599404548) (lf 8265060162915189489688) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892547) (lf 117661435084876) (lf 1892547) (lf 1892547)) (node (lf 3260675) (lf 115457848393736) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1188963496839159812) (lf 3408193) (lf 8707773006888699510796) (lf 1188963496839159812)) (node (lf 12550758539) (lf 13690830915) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531386436) (lf 1116992771199516718) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1135037413930598604) (lf 909832137485139980) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5570207763) (lf 3162467) (lf 115460130095146) (lf 5570207763)) (node (lf 134702859460757) (lf 100059853537296) (lf 134702859460757) (lf 134702859460757)) (node (lf 12470512453668972421186) (lf 138550545711156) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577781943) (lf 13959422032) (lf 16577781943) (lf 16577781943))) (node (node (lf 48932092846101) (lf 117660831105040) (lf 15570108504) (lf 48932092846101)) (node (lf 9224227824150619963546) (lf 963853888912736280) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794253) (lf 1135019264605519936) (lf 1794253) (lf 1794253)) (node (lf 17249050861) (lf 1062960575552520266) (lf 17249050861) (lf 17249050861))) (node (node (lf 188431) (lf 138551552344110) (lf 936849883469054008) (lf 188431)) (node (lf 12027736546106338197510) (lf 9150566928849641881624) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443580645) (lf 119860592590926) (lf 16443580645) (lf 16443580645)) (node (lf 3244301) (lf 6936804508817045258248) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 7453151215494289850380) (lf 1335431)) (node (lf 6509830173) (lf 963877534855512118) (lf 9002920938456868274236) (lf 6509830173)) (node (lf 128107132035271) (lf 7527091322972686172188) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 9150593986731289870426) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476787339) (lf 3244363) (lf 134150351650836) (lf 11476787339)) (node (lf 32439284441139) (lf 1008926176385433690) (lf 32439284441139) (lf 32439284441139)) (node (lf 15906480269) (lf 6863008549512073887796) (lf 15906480269) (lf 15906480269)) (node (lf 16846315731) (lf 828743701672427540) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182836931263069331474) (lf 3482023) (lf 115461069619256) (lf 10182836931263069331474)) (node (lf 7010591510958326464662) (lf 113263120072720) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134154513055892) (lf 9150548930943806783542) (lf 134154513055892) (lf 134154513055892)) (node (lf 141303956283625) (lf 1004417077253636134) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3959660571) (lf 918823944382414872) (lf 7453313365971596410930) (lf 3959660571)) (node (lf 16980091037) (lf 9150404799263056248856) (lf 16980091037) (lf 16980091037)) (node (lf 1827031) (lf 981896882375311436) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 129757338239064) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000343173) (lf 3326251) (lf 134149814779916) (lf 10000343173)) (node (lf 1400995) (lf 12483584058) (lf 909834882774548548) (lf 1400995)) (node (lf 99740291233317385855918146) (lf 918844285615964188) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1925227) (lf 747672311309844488) (lf 1925227) (lf 1925227))) (node (node (lf 13758472331) (lf 3195219) (lf 7748515297854340235284) (lf 13758472331)) (node (lf 8929061901273753084066) (lf 810731499300257808) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 114912858267791) (lf 981883680853590068) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712114419) (lf 1044940126843371540) (lf 16712114419) (lf 16712114419))) (node (node (lf 99516339626117) (lf 3391869) (lf 114362363281476) (lf 99516339626117)) (node (lf 11511308765289750364184) (lf 1135020364117164048) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9076798001593970114710) (lf 8043699252721969889338) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599027) (lf 891817742196850748) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537050976269) (lf 1116999920173121560) (lf 8560199075189475590194) (lf 33537050976269)) (node (lf 581699) (lf 1134990677303099416) (lf 581699) (lf 581699)) (node (lf 942183) (lf 15034024032) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 7231790284410349322248) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355786375) (lf 3408183) (lf 9002857861673805905932) (lf 13355786375)) (node (lf 12416508041) (lf 1638595) (lf 12416508041) (lf 12416508041)) (node (lf 8634058124478159274122) (lf 9150548916650155622428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 1044940126038065160) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9346855575561) (lf 3391835) (lf 115459861659686) (lf 9346855575561)) (node (lf 11363716799950966136882) (lf 10469212176) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 114912858317001) (lf 7896134304032744914996) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147479) (lf 12617244732) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 89620666875920) (lf 127556905664586) (lf 14429642899)) (node (lf 67623924949035) (lf 6862891440528599253016) (lf 67623924949035) (lf 67623924949035)) (node (lf 12765696389844702937114) (lf 112163608428608) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14020102025499227619388) (lf 945864779774967878) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12684894365) (lf 1135014318951071772) (lf 8560136028093227171896) (lf 12684894365)) (node (lf 15369576645) (lf 7896134288639582126104) (lf 15369576645) (lf 15369576645)) (node (lf 1925283) (lf 9150566957436944203852) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 134149546344456) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10268778629) (lf 3522881) (lf 8707809035685718540300) (lf 10268778629)) (node (lf 1053944578863022218) (lf 963883583041880142) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912724082829) (lf 524334) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 945832893937762316) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570453523) (lf 3309923) (lf 101167015591986) (lf 5570453523)) (node (lf 1098979476296319124) (lf 102258876825616) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14698602707) (lf 109963377115190) (lf 14698602707) (lf 14698602707)) (node (lf 66528440393817) (lf 14966997074) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 84628054252200188107210772) (lf 1597456) (lf 134155988795496) (lf 84628054252200188107210772)) (node (lf 35738222026781) (lf 6715425574329711493144) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843405) (lf 13825065024) (lf 1843405) (lf 1843405)) (node (lf 16980549821) (lf 1004418179583852624) (lf 16980549821) (lf 16980549821))) (node (node (lf 1319055) (lf 109964250480692) (lf 1044936275599753272) (lf 1319055)) (node (lf 127007486189767) (lf 136349643374616) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547845) (lf 9150593980134220103758) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 8707691939896383438856) (lf 3408145) (lf 3408145)))))))
set_option maxRecDepth 524288 in
private def p38413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xafa161c241058509fe11f827e882f0f1c20b4413878e104a207c3c7081d10461e3841088b70f2422d445d8792117229bc59f0a6d14e62cf85388adf16742b75367878e4d9a9b2c34b26c94b162cf92c4a5db090497652d1875e4b42947c045251d4e262fb86daa70f05fc47688139266204a9c2c137031d209641281f8a70700ec1ea538182464dfe98d83d4a6fb03dc9ab537b8baa1b6a9bcc9210d71233647988cc90c324cc43052a9a5520a9a9bbc1ab03d14dd635c937387aa4dc64458928a6df03d49ab536d901e24a29b5c23103294da602e806908614d9e034861f082d1cfe12087430e7e0b121eac3bd07a94d961d786ef02b20c8a9b1c5930f82169a938c1b324e14d460ad9350a6c308741bf819f03894d7e10f88f5038a20864408820a69708ac9a5535d8e860dca2d5c5930b554d6e1d78159063d4d664768931926624c29abc3bd0076048498d83d4a6ab0f2c1e2851ea6a706a405e81e8a6a3167c37a84030a794d3e2188435096e105a9a6cbdb01662b429a5c5930f82169c97b83b6a6930f2432e85e486eb0eb41ba483f83f608140c6461d90e620fa30cc61d0c321eca153c23b054d4d1e116818ca68b1d0c1ba53438c0e014c9a0c629267f01cc99ec90b0fdb239c3f6533b819a0a6a1bbc3ad06ed4ce61d6874306ed32a63db86af0ebd02d60458645016a32a499953378bda18a299ac5230a9d4cce11c808b04e54cc621a8431097a105a997c43524f610c2810c5450a86370280dd02102fa05d480d5021a09a05cc810532d8bda0f52662c6450472022c988827319534a943f94b8f97262e3c6628ca1067a32a2662c331066a33125c7cb93171e2dfc1998b82a6571e8c3cc872ea653056c29d5327875a1a5434c8378a5370f04325929b263d4c9601c83d2a64707ec102818ea6430eb434a869906e54c7e11c809304e51f3623a85f10c8a0ef411c808b00721f32445c8e711154c760fd82050329203e473880ea6372234408c87310214c662e985d50e9d4c5e2e585cd0e9d4c563dd83b49097031405e884b00c200b2989c3bd08de0f4e2f883d2a623022c97252e18bde4b82987c84910111c961e385a10b3e105a38ec71d0e4a1eca986c1750241212649c8848832f451c2f791488327064c0fe8196a6170444284430f87520c3a984c7e711094bd61d292f4a60f00d41e9518f847208ec8c75305813a1162981c8751083252c42053018b2616a40e1925191d649164a08818a477056c0ca47418e821cfc2f2507b8caa1a1a838c09d08b54196838924520ca48ea838d07108d611a483d5071a4a211d483852ff83e603b297ec1a10abd4196236846920c94bee04e845ca5f3164c11592f50b524bde43e88f191e623c297ac22b07714bce39e81a506c14bc62ce83ad0e9a1eca977c04707d14bb6351811105814b7e2e392df0cd14bae16980f502454ba6306805507f11f9e49d87e68e6300f4063472d8e621e6c39652e783c6031a972c03108e6039c05c4913910e1f563ea89130cc94b8e4478882879f0ef41e752e18eb219a296fc90f127223da96ec6430cc90f5e1de83d6a5b7191433252d9845a064296bc3d30cd24b5644392d39256244a41bc7590d751f663ec89270d751f3613988370f9a220c1eb52d18df2059419152cf81324b3a44dc89b1272220a967c01b0026025c04392cd830e060c10a52cb8be600ec1eb52c98d421d3416152c781ee048a962c6f902ca14ea961c21f03f2169c411894b11d14b061e1868d01ee13f2406c91d10194afe44d89390fe54af638c871f0f654aee02283e8a56f205447989348b67166c2d9466b87924ada333c66b0b6e199a95cd2b90312051a95cd2b1042a06140a352b78cba029c22d52b582fa1c1c56852b38e960dca958c10502060852954c8491272248293cc629105b4aa44165265878a106425b83e90b96116a425c1cd03ae02f410a8103047a031c01681cd03ae499241ac24105de49e2003c0070006212a265c5a109951f863f08834a55f20cc44bc8e7112d4ab649c889a911f1f3444752ab911e4aa649c89029153247c45452a7851a45e2879c6450c8643ca952c939106d4a8e448889ca543056c10a51978c8a190c8cb48c38fb2230a94fc60707ed241631487d18fa2241294ec6290b7e1ad2947c5f9251d213e3ec884e91231f44448484b8c86110a417c82f1276212a94dc4430fba20f294cc035006200cc80c8519205d4a5e3349295913624e44875293927620ba948c289225d4a3e1e2842509220fa2451c28922691f763ee88a2a51b24e4416528b92261f5449286baa513213441dc92b10754a1e3048628a50b23bc401c91f10054a0e0af816300594a060b0815d005949fe0ab8155005949f606680ee9a1321a44a5893c876f0e941db4b9f85ce041c1604b93973e342419d832f172534265cf8d09065a2ef25cfc33906560cdc5cf527b882a137c20b5279820e1a64160527797b6378c2a18dd8a4eb08b40ac8194a4e749cc8f9847523c949ce236846b23d549be11e80210bae095a936c23d0baa0ae412b526ba4d649b49379138a4e31e843cc827706ed49ae93582d70592444a937c2cd220149b688a926ba24e0b4487f52699b7e1364593526780c249960328214a4c70d1c0ac819287a30ef41e85261a4c2498c0189018a4c73eec930c033006e3eb292fc22b0769) (ReplayFast.packedGroup 6 0x59429e543182b614f29a7d34f0ebd4dd63dc9374a85f1b9c187542d91d216a2992d325032a064c09d927ea64b01e403f927f264950ae00e814691671f8c4595429840e132aa13c73b0e72354aa12c821038d508e40f886ea773067c39d93b9038d508602886092601507e3e88828a83b0834192541b89fe4b12a0cc0b9282f1fec44654158fb620f20cdc1190335504e31494118fa22212a07c74b04f20dda9f1c3ad27c5503601f93070059502e1bb80d704de4f7aa04c87303421ce40fc85270ab9501e0ac8190a7f309dc9fc5405919623b2a01c3fd085950062d4928527b14ffe46f88eaa7fb0edc0e393fb903e21f29fcc2b700594fde34e86faa7eb23c42d453d5833e4f529f9c1a7035200b29eac38727a94fc618c82c0a7df200c3f853ed91be22b29f5c22d026e064248cc7fb12314fa637887b2a7cf10e49f2c67f09654f8e3a3837527c31a743d953df8cfe0a629eec87d11e216aa9edc74b06ed4eb61c693ac8cfb0e1c33e53d9819a03b29ebc7b90b514f5639d8362a543167c95053d38f764f461db93cf8ec204ce4808876824f04cc093802ca79b0f6421a53cb826e064a9ccc22b273124463e88910a7931cf421c855ea78f0ed440a8180a78b4a0419253c381ae12d2372c74d0add066e0cd81c48cfb1cec0cf83a70f72087c2c988e911d621a4922890106c60d840e281c70ec21d7c932808b0c8a1a3c07a80b30cca243c9528849104e09c415386e50cfa23da9e0c15906454ef606693bca77f010c06353bd876e4e7c07653bba48a20929dcc761104320844a353b7834a157a9dac3d909414ece0ff820d031d4ec60ac8324a6eb4dd42d452ffa5fe071a9d7c14d03014eb63dd83b6a757204446d53a9889602a29d3c3fd09914e961fe84cd27471eac29e53a1843e16a29cfc80510f94e763e083b6a7371f2c4048120a7331f041db9397a5ee16a2928c1c724a216a240ac81510f94e5633f829aa727200c40e5391918622229bcc8bd26f14e3e39c855ca71b11ac89f538b819e1f7a9c2c20d03294dd63b0934f920223aa99dc88b100d4cb630e8822a64b00b498ac12b03214c363ef88e8a60f016402d8214a6031f6c40352fd83f223ea97cc5f326e94bae28792c4a5af08b49c252c387fa14f294fc739124d4a763dc85a6a537044435182c2a4f7204c0c052658ebe17bc3b0484b8086212a92fc3c9269d254e2c992c292a30ef496b494f8bd64a724a6c21f2601252e019930c92930e9497c494188ea4c9249fc035265924ee049929a92730eac99d4933874a4c521e9c3bd07a524ae1de9306924f165497e491f877e4a7a48ec03b25d5246e23d926487730e941dc429987560a62139c23904e509d611c827484e308e413844478782111a479c22724f916a62c985a887e70efc1f943f9877e0fe2188c3a90621093e11b824e849b08dc126429b87560a6a221c3c108850aae11d82aa855308ec15442a584760a92473c3a524bd0ed61d283b487670e941d943b1874a0ec2471c3c724f5220601d83d089f70f0c27d43f5877e0fd21fbc3bf07ed0fee1df83fa89ef0f0c27b44f9878613e22adc5950ab5157e2ca855e8967166425945598b2a15623f1c8810fc50256440809490ff220443f48479102211a0fcc8f303f1207e479881e916323cc458487391e6238a402c8f3100920564798814801f21cc007487190e621c23fdc8730ff51fbe43987ee90a721cc42947db91ce1f6a46cc8e711b11fe647387f8918b239c46248af923e22ba421c91f108521664998858919724cc465410192820402480c941127d237e4a088de914f2504453486b928221aa42bc94110ad23de4a588f68fbf252c3ef48dd92962372464c94b119122ae4a588aa90d3252c434485d9296217247fc91d124d235e48e88d690cf247443348b9925622e244fc92b113d1fde49587f68d0324ec34048d39276234a45bc93b116d209e49c88268f9724e43e548bd927222f23cbc9530f2d23f64a6879691f725443cb48f9929e1e5a47bc9490f2d1a0648d86808b8f23f42e3482b91f6171a414c8f90b8d209e47b85c6904724042e3480791fe171a0fcc82903f11fc641381f88fc720ac0fc47df904607e2080c807020102563f8809480af1f8c02b400f8fbe003a3edc7db001d1f5e3eb800e8fa71f4c00747cf8f9e003a3e5c7cb001d206610f85930b5223ac4a08819033e071449f873b0ebe23a44a5886905a60d861d3836086c70e9c1b1455d8b2a1572295c5970a5514b62cb852c8a5f165c29744b18b3212c225ac599096911061e08440888b0f04222443f878210fa27ec3c309f9169e2c985a68b4b164c2d2536384564d8a9aec3ad26b94ca62cf9328a69308fc9a45345875a4d1297ac7c125e94c7e325931ea60b0f24982530b8d464c2a97dc3c925f54b2e1de92caa593090496452f3874e4bca838c3c920e14ba61df92e8a5df0f1497752bb878a4aea959c3ad2565133e2d084ce87d30f141f4445f8792117a22cc3c908b1115e1e48456973f09045cf44c98b421322263c5a1098d13362d084cc86430ebc1904325875e0c92193c3af064d0de61d6837886e70eb41b94371875a0dc212bc23d04ad0af612082bc8583090416045098796142220ac3c7082914fe2cf853e8a7b167c29e453b8b3e14ea18fc3af063d0c8e1d78322858b090416242bf8482)) (q (ReplayFast.packedGroup 6 0x4ceca0f87a10f5e5464a8b95210e5e3b8c107820104be54240c75521a676507c77195191f32548412f95091c723a3c780843102ea2e12a90d33b283e5464a5d9517875e545c5c783551dad545ea0f8cf51dc63c1ca8b8ed302d24dbc74795091dae547e3858f00aa333c1c789951919ea1c0c780551b81ea0482a8cc7a10f5e0964394550d80a601caa81c5db0db5507e77182c72a2e3e641d78ee91da6540c76b825f1c7200d4029950d1e261a3c16982d11d1e3b74a0f875107aa223444487ef11fe01cc35a94bf82d252faa0fc3ad283d543616395171da6540c76b95091d1e0b3c1458edcaa133c047cc8ee904be38e402980351e0e181c1ea88830a2a223c77d852307f1540e16383ad059a0b2c1648f131d1e3b743be941f83ca0e8299dcee32a123e6499d8ee91e1a3c1c347825b1c72181c11d83bd2a1a3bbca808ecf0c8a540c403533baa123c1c7cc8ee91da63c34a6b8607077a0eb41d78efb0d1a507c12b85d30baa0b14011810704fe3a3c767803b0472191499d83d4a83f0ef41d683af0096006c00e805d058a38e42ed893f04fe220c7678239283d54261d683af2a123b4ca8c801d058a1a647895519aa323b4ca8d8ee2aa3b014c0b98072aa370eb41d782570baa0b1408380f3058e3c4c74782e926ae3b5c0b9950eaa333b4ca8bc3ad075e0afc15e85d5003a095aa84d5091e0d545604d827eaa27174c301907109460fdaa88c08b01715426a84950f84b638e2a84cf991e263ba47718f0d2a1a5424777550d806a181c234950b87ae38ce7198884aa13181c1df823b2a023b3c3229503100e541e34895058a1a3beaa81c035296d54061d694f98cba029c13f4e338fa2189a5e9ce3307be2f4aa0fc607077e507aa7bc4650cc92f4e7658e330bf217fc5e98f00a83f223c413891f0c961914251845b1eed3ccea0f862897a73e643d7820f0a7a3ba479987a10f5e1c9c6d9852317a549de322882697a7142c77d410f9cce37540878bd29f4f09747654fa1901e048a763c64b08853afe5ed8e579cae3452759c0331d1d399e29092770a8215145eb4e5b8ba6116a72bc331066a35d2721c0f505a63ae49b6894a9c673b2c7d083e904b653dc212851929f23acc7198e5f1cb6390c28b8e669c87181c2f587030c52240c48488bd11fe3ae472194d71cae148c07b868d09f53ae62f582d31f4d3ace7d083e904b653dc212851900a6145ca808ebf1d723b1c30385eb0e0618a4481888f07f2148c2858eb2aa033c04783803302ea53d47894f3384b23ccaa7fc3f90b7e13eaa7ec4fb29f7230c44a54f99d963e6477454f79f32097421949498f8225225a9c5450a8e2d0a5a3cb4715a2150c5a954f58bd61c0c9a154f3857a3b4aa78c59901ae07e2a77cac106662b0a7d0c3af0022011c02083e104ae18547478fa11c713e9e34794da9f43083c3d082010f5e145c0c787271e0e3c0478981750e062f3258fcb1f1b5613545924f99875e3cd630f806904ad3cce7998f351f421c147cc4f358e161c1c7d34f339e663cd43818f3aa9db194497d54eb810e53a600d80c6a9cf4fec0e254e582fa01caa71c60707e553862b092faa9bf017c20a54dd811a02eaa6dc7030d7131ce639833516e953661c38d2ea9af0eb41d794d582221a8c16254d38ca219daa68c429299f01041f454cd85120c0aa65c495018d53266ca83351a0d211e4238796a98f1a6415f54c586fe32d2a61c9190175530604580ba983319149994c0b981a302c1c08c18a97f1bf41aa54bd8c0e014c1fc54bb8f421ebc39754b98c0e4cdaa5bc88b07a952d63098414a9671a4407f84faa96305dc09054af99462e141988cb6a95b04f40c854ab871624caa1dc1ff040e50eaa54d4a9196e0e0465654a9870a0e2c6934dad964e36b426b8dbea7c31a849f054a78e761d82a52c0b30436071aa51c5ff257552863298676a7cb035c9f2549f9186171aa4ec15b031d526e47888730b5207ac2af534f8e721ee410f93d7071e4d3aa4cc051006a01cc98483d0a92f1f0c364872aa92b1f1c395539fa73e0ee2a49c19f0e760d82a48c3992671523e37b8326a91b1f1c2d9857f09d1522e373815306215226430886ca90f0a743538300a7730e1c9dc54858a8e150c70d5483a50200b41578322a9031b8419a870ea8ff0cd40a5947d8dc20c42a3dcbc928f340846d7547782ca14faa3ac73926e906061128180a8e751cc6d98547178951ce2a08543179951c636f8710a8df069c0f4410f8a8e49da085c10f02160852a36c5070b1d492692a908108d64922a35c4ff0a6d51a6098802ca8cf050c0f44d0f82960534687546583560e540f4546384460e2c3dd833707695186a308b5309a62cf2a30c4d909aa37fa9e8c7bb0e724f42a2fc3ad035608529f8c1ab06ed49b693693f0a8bb38945aa84d71c054ea606c93a8a85f054ca17545b858e50dc935545990d621daa09d41307ad4e76115939c963f134c26c8b1ea8af2d5471284d91bcd4bfe10d8805103e4bfaa2ac0b30436514e26c93d7250b4a14076545182a61b9c0fc8865061d513e095813b00594fbe9f780eca89b13fc29d544b8bf61b6aa24c051049d511e08d82190389511639c8760a847508c0e25443807e021aa20c15d063d50fe45788eea87b0c7c37982c2a87703140f45439853e4bcaa1bc107057950d643492f2a867) (q (ReplayFast.packedGroup 6 0x110a744c27703660dc2717c26b032133e647f82a9123a32d61c386ba995b1b241aa4c9f88d23a22636d3ad0fbe21d2492c21d27f9245e07f869109f924560ba8072909b003415445bb90fe24da123c5bb1da63b8c73589171dae32d442689151d1e3b7416780f51dc60ef414383ad075e2494767835918da327c123826704ca549c7838e39127e4d5c44281690fa20d54573c6fd0c51249676e82cf01ea249248ac5bb196a3b4c48a8edd05a2545a48ac5bb1da654641d68cb51dba16ec7698ee31cd6245c76b884d05063b3c1ac826704ca32b4a9383bd086a0a1c1d68c6d075e327c1848247052632ac7358e2f046e0e8c268828d1e1a2b9c322822727de03ec411484d9dba3b5c76982c719f23a3c17a8f130be61a3c4268ecf2a023b2ca8a8eef1e1a18fc234875925164b82428c8ff1229213676b82f51e2617cc1638edd109a03fc7d0484d86b21a3c1548851109a2124462883b12421aec3ac8f0d263e3bbca7685530ac213f477d4cf99da6045467c8300a61f1224a7048238552214c4114f958f7e1c4449b887f077133f63df83b899f3541c76e82c701ea2494767835900760aa44298cf92a092496a808ecb2a2a3bbc786863f08d217c44924cf9911a231c27d84fd0aa655041e9846108de11a477a8eef260a12dc78085231dd132d61448e6a994312dc04e856108b130261d683af193e32841bf8c08922f3b4c14383071cd6245c2dc85f10be63c347898f95196a33e467e851b1d1d33f607a803b02424c3c1534cf99d963b3c1438307075a0ebc19e8cfd19f132d67658ecf196a33f61ac828f1db932d61d683af193e1b4467e49179da6245c7358e8f1f2a146c7898cb51f43143c77d4cb58d1e0a1c18380ff19693e561649552996b0a9c42489210d721c1c78049179da60a1c18380f500760b2c48b8efb2a9a04844048849054e1a3c2868f12922f0b2c01d80f5050e0c1c34882a7296e21422ddc3ad075e16ec7718e6b196a0b1c48b8f1305de1a641768e8f058a3e5400a8023051a3a3c76e82831d9e00ec7868645124a11849bf81230376031a492c03b075a0f5c446888710224b4c0918669071a536248bce6b2a82535c77d85bb1cd632d41638ee3122e54247478925106e554a492c03b26e5245eaa085db2a2a3b3c2e685d529ae3bec3468645124a0014a988e8f05d63b743ac94b7122d24962ed95151d9e19142e685d529ae3bec34682c72a9e3a3c1758edd0eb21aec48b8925118a4b4c27e92e10aa611847d0554f8bb6535c77d868d058e553c49495550d75553e346954eaaab1d64aa9c2891db932d6a6b83ad075e0af4a1b82bf01e6008c2ea86890bb6173434c827f1d9e32d4aa981e70741554e7898efb1dc63a3c3a8828f1e1a191448b954f9116553c23092ca922f0ef41438237122e24a440386690d6a1834304846f0dfa3ba47838ef52aa3107c31e554f918a222c27e92cb0aa63e8623492fb1ddd32d67898efb1dc63a3c76e8fa1196a55061468f0c9f431ea43d0828d0f0532d601d83ad05b61d6441b8cb5198e24a41bf8fa08b7716ec2f98ee28b77535c1d683af1dc63c4c34c82c5057e0bbc0798efb1d1e00ec2f685f10b7216ec1438237075a0ebc34c9541058a0afc00e82c71e0e39ac7868ed71d963b3caa78809117a13ec27e85210aa653b477780930f96014402a8e391dd2184c2118414aa9f0484aa6c1771e01552e2ea85cd0c7953ae01e94ea9227244c1eb5549a72213ea7cac0f31f29551e2cb84faaa8b17d431e5541875a0ebc34c82e9057d20de346883696e70ccc19e8b72aa2b0eb4a8a553b892a13baa90c7050d71547e00a801d010d543e00a8023018d53b624594ec9f4f18243134ecb875a194ca8a4bd380e24cf4313449d8e1618a2143cecb04b60a1c24e8e39006239aa143d521093a00047d38bd31d963e641d687b104263c1c77495351dc654ec24884851d9e133477a8eef050e12940628edd1a9635fc1bf8c58893b2f4ca8f950f2a823b8c24e8f0caa87181c313550faa1e3c34aa0cbd308c23e9c7838ecb1f323ba4aa08ecf0c8a54faaa0cfa71e0e3b2c7cc8ee917a61184a808eef0c8654fe2f486070c4e2444332550faa1e0a14767553d8fe64ab4221550faa3e3e9c5e984611d963e647838ee91dc639ac247848301163bd477784a50c96110c44e8891123e014ca87553b88c21244242849d1dea3bbc7868643094a024c48f92a30885547e7d3951f1e0d54e60df94c0aa3f17b45e984611d963e641eb88850fa209647748ed72a3e52e2a9bc0f702412f4e765825d17a554d601a8e38aa6733fc19a8d689f2b03dc1d683af29ae0b1434c8f94aa6303d407b952f9da6535c77d552d806a0f549848070aa57225c4035529911e220c1ea532d8c964cb498f4e338fde01ca5e9cbd31c66549e78385ed1dc538ce5e98e331d9554962e98676aa470c0ca8482faaa43096c765551381fe1f2aa84c3ad075e507e08382c4a6770534a3892b702fd38cea0f933b1dc638cc783526f8ca241c2719cf991dd2181c1de83af1c6638e402e825f04ae3b5c2e485d32a12240c485888f11160f5400080391cd6544c777926f00763a3a937c3af00ba095c2ea926f047a0eb401f8131005a0b14769823b01363b3c32588272a331a3ca8bc51b1e255426a5c87051e261b5c33b4e338c0e0ef4719893ea83f) (ReplayFast.packedGroup 6 0x1f4c44f94e0a70f053411285430f724e1c2d3557980be1c92abbc469079d10462cf85a1082155d616381208fb31f64444441180be107420855738242203444483d0aae311ac1eb4ced8b36167467a854119d955be21394ceaadb167c2ce85a108b2115c01185db0a1155a62ce85a12acf122498255658a361e0aab1c59d0b425576053865d08bd556e34c82c29077121c41d5559a6fe0472aabc0d101aa1f2aaa7c8ff0d6954662cf859d10a54db69b686baa8f30c8c19282b104a617929efc39705854cb610882030a32064269ac0d727bd33e667c8d34a01b152c801c8d311093f9607b868d26011fde2cd859f0b421fdc5a18b2b09a62cd23fbc59f0b421fdc26b84d91b911fde2cd859f0b4237bc26a8dd48fd31fdc3f44d358b36167c7084cf98b3e16846f884d716892d4e11587c10e720e2ca558b4782661d7a534c6fd0b36167c2a3947894a7151467348c58d1e03d41ea8883111a2224424881119f1214e1e5930a907716742d0882b8ca2115a403c05f08211f6e3dc87648e7b1d340db837689cb0e341c38ba0888f16d41ea43f18be2244a1f7c37d05a64bca124c3470649034e2f6849c80af01047ec8041008e3eecab2805701a60b6c7e6956b058e03dc34683e5002609247e9845d0aa615ec2bc84fd118e18741d0951905163f72124c041008e3eec06982d91f960b6c7e6956b058e03dc34683e1005e005400883c3011a092446388c11186214c44f828b1fba17bc32194e107de08dc11c8fc51f8e0c4caab82bc87df128c00783ef0b8d092602080471f76034c16d8fcd2ad60b1c07b868d002a0f0c27d824907e2148c7e285d50c063f4411b82c30c260d5c1b28fdb1f8e17ac99640d38082011c7dd80f70d1a0f941f080130022034c7ee8447118a1f7427e84fb0aa6148422e8fd31fb2538429184a32ab9111e02080d31fba17bc0238fbb01ee1a341f283e1005e004c00883c312521ae47ec824b1fb6111c7e984e509f60fc429186131fa113962368643011a2304461889f29c2128c52987d7100e0fbe30183ef2ab1111e07b868d08ba154c2b884fd118e204409085471b7d09d65a98b4681a7034c4948041008e3eec07b868d005e3f641458fcd2a9e202445e84fb07e2148c7e886131fb6092e2f594da849301040238fbb01ee13ec1f885230c3e3f42069c041008e3eec017880f2a9e0a2c7e640578082011c02b80f71f75015e02080471f76559441d85d30d1a0f941f083e7008200bc1e1805704760b4c71e8e391fa602341f888c7118622f44088853001e2484aa78121054e3f647e681771d723f2c7ed80d30bde558c7ee40d38c7e171c12582611f89015e020805701a620ec2e9863f0d1a0f941f083e7008e00bc00a801107863f747e98fc90ca602347e383f1118e22fc46088c51022187400788d3113e553c7e68fd91056111c40382491f960b64a5842498bb618fc17282c305820d5c189827504923f12223cfd90f0219343278e391c7a174c2f58fdb088e154c27281771f961c7431e44e58242047435881bb0a9a168c2c744479fb238e471e85d30c7e111c251955b1faa55842728fcb032615c40bb8bc687e30f84020801109f620ac7ec40d384723f743298fc680af20ec2ed85d307ca0f84020802f002a004427885ef2a12015c0698fd31f8e3f247e6846d06ca0b147ec92c5105629a2069c5ef0c7e1a341e180d307e2209a069c057005e17bca8485db008200544048fc71f923f341b282c3058e0b9409080d31f950fc602b802f0bde542441d85d30d1a0f941f0804100220f0c45e84fd09f6148420a873d0fb61f2c1f890031fca40347f3836508da34d23edc08d1fa51cf6979873d034a21bc43987db0f9602342af47db87e23f4202bc02f0bde542431f868d078608e43ed8057104d1f6e0458239005e17bca8485db0c7e1a341f08041002a00447e48fcd0fb64ccc1ab82c3058e0b94ab38fca80af022c11c92a52666015c138483b8bb618fc34683e10082011c017801500220f0c328865d2ad220ec14e8fbb1fba3f1c07b85ef0472022ca8487db1f9a4ccc138835705860b947e5956700ae209aab3c041008e3eec01788090242034e0bb8fd880af0f0c45e87cb09fa13ec0a880d304920fc4979886b00ad20ee0088015005e011c02083e12ad2197432885d30c7e1a341e18fbb1fba3f1c7e480f70bde08e404587db04e23f6441584fb118e230c429800f0b8e0a9c124830504ae3f12415c5210a46559a3edc5d30c7e0f0c41e883b118a1f6c41584fb0a420fc4ab35569aad255ae7e482d31f7555a6163865d0ca2176c2e9868d07860b0c16083571f763f747e380f705b208e40458c191f9620f418988c50fb63f1427d80550a42559e20a8fd0aacb01047ef55638f02558633b85d30c9e193438e9544aabf184c209555d88223f42aadc4a3094a55662098fd0aaaf0d5c1b28fc905a60aa2aaac00b07f1554e3818548aa9f0b6c0df92c6aa9b197422e554188e61992a7bc64329ed5386046864329c154661ab836518323f1aa8ac60700a60fdaa84c2db106e06fc494880f258d541e3049448aa0b181c31454ed80ee02cc08e54e188da110aa5bc313058151de463881102414ff623a83d6a5c31e8c3cd86d50f054a5e37c9476a517172c2e484b70826006c22d4fa1881e105c02f84349d970234321846d252e)))) (q (q (ReplayFast.packedGroup 6 0x50fa3e7c7e70f9d4e5e3e0939711cd59f67018e2509a6379a297c6df0a5d24be480892eacf74ac40b356798a8e35a2b3bc6e1066a1c52b3ac3df0db21802b39c3fd0d0d59c69529332a4e749cc827904708d24122b37c60d07f559b623483d2acd703dc27d566982ca0c92b33c1fd0a7959960fe85b2acc70874b30c38d1265597e46f887683d70d9417f41c9839207ac0e5565d83e2071240cc7b91031504699b9411079d596e7128bff0a86385ab2ccce315e6135c67856579782357c19e8da4acab359c68583311795594e5dd833b1b294f1e11193c6aca30b4c843564fa2ae42441699104ac9b451c81e846b22c15856b0a914708e240f2b25cde70a82375a6c3c5411b0d59260db8378ac8f0144b0e482d905a189aab5d56b1fbd2cee59d8b5109a62cbab22cd7f09ae363ab21c14d02963472b20c5471b89206e42c881aac7f1edc3578710ac7b1b840a592fcac7711a48a156398f7a08942a385aaac6f45b41669108ac6b11a44955633a5aa0f4ab18c833112e4ba2b17c4691fa54ebe2a293aea7bb08ac9ee56138026584ab16c0331f9d58ae27085b2ac53041c1605627a562051a9eec7c127ba239ab12c13d0605588e3708714ac3b00d4b0e56218846017caaf561f88fa4a2ab0ec0712c374c244955619a6b216aab0bd617227a11b4817561788ea11a4819561588de11cc81756138036021ab08c1090581583e02f8412ac1b1a3c07a82a8ac1703d4153484b847a212a74bc3c31d2d504e2f69412a677151499d54518b2e51424a8c5f112a154862f59520ac1317a4313483785b620daa84c5ef2a1155062f49540a4db019493653bd844e4ef240cc385103155de2f89576abe3183caf85607843e169aab8c0392ae158162f693829d730b4c75c40d38c12034aa7bc5e929ed53c61d594f0a7cf035c9f353c9834a4f229ecc22727b157ae0b095ea849305641245493870e524a9d6c21d2759580e10f93d6ac0308c491d4941877a250249fc3bd127d239e3e088e6abff17b449542718c8a09c2afec5f307a957ee2b0845ca8671be4a1955f98c1e18443d954d18bf25342afbc5f9257550fe370830e896b16a4a1f84b4abeb1254011801503ba031aaf9c2d91fbd57c632685f50bc957be30b8412abdb018c10a55eb84a20c92af4c4d91b45579e84c82cf221957969f082c2934f088c0bf49a5934a269c2f24aad843a089c1118abc95332a642a18aacabc7164c2cb8e12abc31a0c2f255df8f4a132aaeec0a50ad21172aedc7c30e4d5766368872cabaf068410f81c6abab23d443f92f4aba711942528dce854f1a3c15355d185a63b52ae2c5172b89573e45e84faab9b148ca5955c5ab8a5682ae5d5a3266d572617482c0ab8f03dc07a8f2a8f2715743c987deab8b3b9c2f6803b07aa22143e885ed2a86564a496c6990db52326464892cab873b541678ee0ab8300041ea55bf8b361684a4fc49509d54aa6a4f84fa9d7303d434792a91d7156f63bf86daaa3b00cca8e55938b3e1684ac955bb807a026c06354b181ee52c2adcc5090a3d51fe01d83d51106212407a82a728fe4d5aadbc5191d2556d60428194ab674a343f2559d851a5672acac59f0b425652acec0cb1cdd55564479554a617167c2d0880697131fbc44c4a539712294c5c54b898a82151c5c452778b3a168424293049d93166c2d0849509cd3af644792e89d3b08e42f492769d330b041bc481582fe20541da4e9781fe1a4441140cb819620ecad98f1101963c2cace95631d32191411c8e970bd20f2474e850b1d6e0f0c75e4e9d8b3e1674752851f077a250498588831d923a72acec0cb2b663c2c788850d1d6e0f0cab18e990c8a022c2f485171d4a00e423a894112a2221c3a892d32b3a550423e8eb0ab673c440658f0b2ac63b44322808b0bd21464773803908ea25441eb8751110e5674969847d2a823be2ad8d411266d56be34686b8ab5b008c0a355ab911a1feca8855a98316051aad3c107028d56962529580996b0e0c65a55a3a8220f52acec59b0b3a163c0dd9597ab160f5a065ce930a1e3c2c0658f110bd25674779864308da568428c8f171dce565c4a8875905023b82ad0c51b1d25567e2088eec849b1824028824cab3b00e4acdc5191dcd56662f683d48aaf222446b933482a30ea437088f681973a4c28c8f0b02a2032c2f68ee682a300e477340cb9d26146477380cb08d63bca065ce932b36223428c959911063b9c44488ff117a3c2c3fd851b077a143c2c88ed51e2e3bfc7168ef3047603fc3488917011a155c00784fb017602e4065815104361f7c78288170e06071416886b8ab3714641ea8ee6ab33146478595190a360a14acbc59f0b423b9c78b8eff1de63b441de85ed00721a34ab882390c96220c41395958c12181cac9cecd26ce3bb29b1c22b0f820ee497b93629d9308ec41386910d1e3adc2868ec889eb1f2c27a88269d7b3a5c28b8ec91d7a1a343818f329d2f167c2d086090c0e3a5c9b38ea8916722cc25944f389e60fb43e54923920a248aac8c59b0b4213b2ac7c1070585563634c810705de0b0aac5c88d0ff602eaa0bd4c1282e0f4aac4c03d010d561e44788bd09f613e42df843907e556162cd859d093e1dec2c755838b821112ac0c0550c1a0fda9b6c68d26da4b1aabfc42709cd55f62a38df28faf230c3eb557b891a166c2d084e68fa7) (q (ReplayFast.packedGroup 6 0x3642bcac39d2c495e4e0a28048af2304f40c9578f88ea2542bc6c47308ca41d2bc5d64117f15e2630b84bd0d0d3b1e0498ec6af0f44a4235912ca6030154980536d837e4db2bc2c5f322fd5e0e028805321b15e06200842eaeff17c42f6917caefb118c2379160aef745ac2349158aef300d497c57778d1a4be2bbac0f501ee3fb2b0ec46f2c395dce34686baaee304f40c7570986fe5c22bb7c5e922ed5db684c8173224141ee260907aaed749fc0ca504180a60144820576980764be2ba8c5f1032d1b5636a8600ade35d44b784bd7867a2f5abb3cdc50666342ab84c19f12495136827846723e52d765ae944cade35c24b784b5d867a2d72bb2c22b044626b2516c223043a2d8a4c8c99114595d8e6c2854517715d862d48bb8aebf14f4a39499786660cf45cb499193220cf44cb575d82860c0abadc5471ac94bde11587c10b564bdc9ce50ad82ea42b2bacc6cb0e5151e61a096bd28f15d5e622854716c53086610942f18bd5d561e383c508615d4e1e383c5085d5d46b848223043a2da2613d75107020e3461357519aae0dfc632574f8222147aba6c73903421572b4bd6970ec15136610833116d935761628300914f229c4754c6ba89a163a283c1b10a0d28b651689be985731ac1c0838d185531ae635837f1ab95a26b448302ac5708c4b15574b8bf624b2ba4c46b23dd59ce30b9672ae8f2b5c58d5745840a0834054927eae87195425c8456a87f50fc0f88360a4a308a49285741870a34a2928c0b324a158fe2dd963eae7f2c6c1c78ae8ae7b142c218573b80aa093ab98c38b2e6120562a2881495af2b5c56c838715fd285e50b93d4987b0e0c1c28c3c94a31efc5284821871e20820e5c11b03954ee63db93b895af0e041c68ad6ae7313546fe525b8d5e1edc1138339295616eca3851fd8446086456c51f9a3f21c0c8fe51f7a3ee495e92d870524ad5cde3268676ae6b0e4c1bb5733845616aab98c3851a5d4e4e33885e481d34e4c0745729ae522eba55fcabf2e622c6419d8ac2ae630cdc19c8ad0957f33d4574833d157d2c7658f8b1cad130e4cb4456d3a7f65c6ab37c2ad2da60dd2b33d6670b6553be26c8d7295f70154b374af595ea53bc19e833515ed2bd658c8ad106622bea56acaf507160e3456a4af595c20e2457a440b881601aab97c22f0b654b7e32192deab7315dcadc56b78f565adcaf04c918a863242646c5470a8a323213ac16904e95cb600b8025018d5cae200806aa9d30044a745729867632dab7fc64512a1404680896ff23ed5c9e1cd812d03d15a6e3d287ab2d352d765b0833316b926464cb833313215c9614f96b894a31edc6c94a2d94a20cc4516572387260ab474446c58d8a0ac417d572184ee02a2b8fd55b2536147ab8ec54714b15c6e3df83b4ae3330dc69683871b255c5e1c08c24acb7596cb8c971717f15c662a385451c215c5e2a08beca18711ac8615715a51a541a283c5070add5c4e84e82d322215c4634c82c0adc75b8c6618d2f070630e2b87c7bd0f7e363ab42cb9d06662eeaa64d6852991462e029805123155c366b38dc5067a2f2ab85c6df0dc23472b84c22b043e08945b05707abd6520ab82c58f2e07142c2b75701871e3662b7fc173218d5bf6a199472aca7594c66156e98b925ba2b7dd1792c7758ec8ae56f9803e006c0088251250201aaa6ccd9729b230e2b7bd1e3215a0b4c8cc56f596c20e3c5df547b8f4a1e74361878290af215c43b5473a8e651eab52d6af2d4930b61be8389071630b2b79c60923155bc65dc8219186d20560a68814addf0cf419c8b84ada31a64b6856ed86723432998d3310c2e10c2641c5411905072e1c496cd27f6072ab75c5f50c1d5ba62e58686adcf0e3460b4d538342067c6a9561d8be25872b72c389071631aab71d6e3182e0dfc65956e387120df461456e18caa116ab6fc099012e0852b6ec01100260372b6dcdc52db315046d856d7810a5b3ab6ac54102a6254ab69c20506455b46351851ea94f059435183269a134c9c36d4a179a12529a410c739034220824a9c1a112a52336466887c932f265c19a8a169f433e8421656cf827a0d340c956cd843a0e241da565d8baa176c3434ca982360e2410c83b510f221f4409881f2cb920860e2882119515b2e19b8cf4ad931b6c93556c38f4a1eac15c96c3064d5b1e280853aad8b0d3c36894949d2f08ec74b56c3840a0de2b60c3fd0a6d5afe0218146ad7b08f412083208e274d64389565dacba05fab5dc93d0ebd5ae6a498387033e508a307c60f0c795ade1fe96a0abc31a14af056b58f3a1eac31d8726ad670ad41ba548190f2216417052b7a56e269a497c92f29012056111811b07122052b58c13d19e95abe1e583c70a6d1a8e12083cb0d461792b56c63b0e5d588e1999622ad570b6c8bd56a985a64432b53c6a30a3d5a96941853cad47423c849846921391e1e14e86a48e2f140499447138e2e1e1c38956a18a0214dab4fc50125895a7606e8214a7db087c56c53c9a7924fb49f3569b8ade081429f56998e7206843af9697904207129e3c14d278d5a564358824ad27008c00e80dcad230594193507d816641f29afd35f0b515a3e84d968722fd5a368b6909505a64422b45cb8900e15a2616282fe8fb724043ed568785a6443ab20d6411b7d5a1619e83311a495a0e1a08302ad030814193567f8296) (ReplayFast.packedGroup 6 0x81494185e508aa15ba707d5e1098e1334227820d2fee17926e9c26b0e5536f6102820d2bbe15ba6c1c5931b7d316e10384c30add2f8629c8537041a1eac2664b41a79e0ed203bc5950b2e387403b8b410b02383a5a0c59700ee165470e8d830b2e16542c18b4118b60e345f0924510ee4eb25f0c5950b2e07d4a528dd280ef613c2688e1d00ee16641fe85951bed01de2cc859500ee16cc3cd879d0a7a08342668df680ef160c2cc859503ea07bc0fe81ff046214f403b87ab0b0215fc2668dfb1b9635ec6fc8be118aa2cdc1c6833d2da652926b1c59503ea1e2c6b18dbd1b3e310c591838d01662492c27c5951b7138762c985951c3914fe26384c90f56083429f584d840e15ba372c1b70dc9612e7ba84631ead374e2bf8dd2b093143c7b7569bad36131a3a2c7450e921792c23d4fb07e960962f99824b08b183c31e8613099960f62ca85931b6d60e6238803907ad602e30886f10bc93d0e2ca85971c153a0e956890f29ed22e678a980b1172611474185970b263d547a98703302a1522741d84530163c542cc85933072611c7c58f710902146475d981d117e22f445b892109b620dc2398f431d06079cc1e5845b08a611e78a87030bd6554c46b89090c59611678a980b1172142c7aa48b98bd622e2c14c5990b2a60a2c21d4e33026554ac0ad8153039602ec058f153086554c781584391a222f4c20d81d0a163bf2c1fc6510bc960c627f8dcab0173b94787980b08e2609e1468e6cb0173c542f59826a5f700e4c05889b07ad22d62cc85950b2e164c70483fd1be9179e2f385cb116a60c424d98391de24bec2bd98391de260f604e983b808a031ac1cc5990b261194c0784db116e2272c1bc5bf0c4960d644794e31ec160ce46b8908b06317f4787582f9f22143c76148b58bfa16642c98f0f1cda11cc26d88b5255a602c77883df0902368ac16c5191d8160ae2bd845c8bcf179c77255538b2e164caa9582187fa10ba45cc46f117216642c9846f09b54c4ec1083d48bcf4c4c78a85e7305611c4c13582b9e2a179c736982b304a607401a803b118622241e7846108c638ec7488ef103c6607ac15cf15262639b42e585e71dfa4c3c7788463304f609c78158299126223c44f88830882000c1eb58278b2e164c38183cf3043400c2a4580b8b321654c0553139e2a609c9898e3b110a22dc44192ad0b96179c2cc8593006a6094c10846f301e13740738e6d1dfa4c3c77858238a1e39fa989c5e71c7600d449598252626608ac13d8210cc209a43005391a7220f52c10d8211e11608e2388463304560961ea93913039608e2e598230bea3a1c7ba930f1f1d608e7458f79261e3e42c10c5f51e1d22e645c83ceb03f00f4bff581d8d1a16542cb84f6b037027401643d38b2a165c34683d3272213dac0cc8c3300d605e2cb859302ea152cc039815917a2342c09c8d71129604604b809d0995603e2cc85950c8610fa45dc7ef1175538e2cc859729c5603646b854ab0170234220580980760f449c898078b2a165c07b84f8b00b12641f4580380a60fd2c00c1e32fff027406357fd8bfa123c1f457fb8e1618b29cbc6430889366e3ac85ef0cc52c7e1159396963b2c7458f8da109ae366abfcc3af0dde1ecaaa6c0a72a99499e9338256afef1bd429e57f5a11e0b4c88157f3a7c20afaa11c19f28464f52bf8c69f0d361ecabf7c6f10f661a7c29f48b99172221abf6c6950d261eca9cac0d727295fae19e9362afd3491443b83b0afcf1bac37485e4a72719b49c9539f844e4e7a38ac6df0a8a1c52bf2c34b27615f8e3768726afc31bb4befc3fd25860834266539fa73e03ba150c2a1061d14be0a685450a5d5f761fe8432afb70cf497a57d9a0320b4c8145651aca243a203bc6ed0a7901d603b800100e95f5e1ca93f0a82f11d4a0b57d58c361ecabe9d5f90c795f3ea5497ceafa3089c1db57cf9ad60df469d48478b320eac33f884705355f369cf80ecaf9709a4133818caf93184c31e57c784ca0642be2c38b0f762d1ca3157c38cb2115abe0c6c90e515efe12c8326af7b1b24aed57bb91622112ae2d5c51e155ee611881258f8e16ca08fc125000a047abdbc0f701ea46aabdac5fd091e19dab8cc5fd093219da832c3c720c931a61c08c68984f309cb8c4d978f72365abd9cdc31aca0e3462257b180660f5241bc5ef106d542601b9508a4db0424936579b84ee5e6aba8c6612ea129463de8a50a3fb08848fe56c78de25b1ab3fc3352cfd5a8637896a0a78719fc9e157af806a57f238bc6f10e2d59a637c966889eb0f0c27a54098b2a5022459c599116513ce1df84f2904708ec41155618bea5582997d755265d4cc6baa9330af5b1b5c18155ef897a57babd5c2f90efa0bfa835c47308ca4122832c6170bc9418e832906b08de11cc2329062a09f413cbd4d7a908de11cc82357a9a09611d48f3504fa3f647ac238904eaf4f1ef42d357a5a5aa0f3abd1c46523c956aead583d695335e8c54c89bcaf475e8c4d6854515215e8e2a38541134949066b98d4306fe313a83bc65508ad41ae835846708e24902835d06b08c641daa53d4a725895e86051836b021a06e2921d079249e11ac921579f87fa50ca75ecebd11055e7681a846320655e1ebc3902caf3706ccb9a5799807642529b9c5f300764dcc35e57979762150c6b74a4194820dfc4ed5763aec6))) (q (ReplayFast.packedGroup 6 0x44328e8c05323824744c23c45d08b6148c2a984a32bf7611c27c4d8388da11846c195fb2215360e1ef85f90bfe0454239846d08c213c4883910908ba116cb0f85530946443c88691052216360c303852330af615c45f55fbabf6441ac30c4732211617e01b8175220a442c0298523297a03dc44c985d90221fbc08e80b300dd616e8dc95fb2385473e8e28425239d61662128419237e46d4afd845b08ba014c8e684a30aa603dc291984709f9615e44883f2ab6b08c40ac83472b695f9637797e49847067c1c381c69817302c6168c3d184561563048f32b0a7145c28c8302b0a317d433b584f837602eac00c0433001612e24c94d0a7d3167c9f4583fa7c20b12c16c5cd0ced606e23583d083db0d9c16240f1a9922ffa075c0eb03da03c2befc3a902961f8abd4c201041e063abc6c20506e95e163dd81a112495d2621c93ff8b524ffc2af43618f1a0d82b6ac7bd2da95ace3a396b2a4a31364928552d80a217b4a96572f892619da5cdc38517352686377872e933f26844cf802c97b75cbcb658bdaae5f0ce419e8b86a71b5cbc9c69158ae5f119c238913cae4b194422e56d3976234041968cb8acf718c431b85e4a3cb1e8c1ba5049acf60852411c3591045411e8f290472096118c82451e5ada6479c23391e4ada711c4ba456bb8bb2174431e569b8bda5e1292cc47108ea45aa92ac5d308ad4206840978d249e11b483c5081a4b242042339254abc7177c2e88676a8d317742e78676a87f172420a54258ba6172c31e541986720e2c35782e0a8071bbc19153cf855e0c7a95bc7bf029a4adc38a539ba7e607a29b8c08503254c0611b805102e64e6a937c037037e02ea7cdc3ad075e0b9c15e4f43896e116a79bc223044e2b32791d3930f05387632286689c1f0f3c9b895209c0308e404587ca9bfb08dc9804dfb8b3e168420d81ee9bf350644954ded8a4652f26c1d08922264b048854d7b8d1a13f262dc03b211131562fe94d2890b1214c1d4b9b8d5e1cec3db829f065e5aec42e8869287d2cde06693ee8e3b1bb429b440f8d9a1afc2f241ef8c26103a03bc0770a2e07ba282c697265107be2688dfd0a0a01dc35387910b3216540fa81ef0f16165c6c18ded1af61c746fd8b370b6604943cd8df91af61a9c2c1850d258a3154994878717351c766fe850500ee16642ca85850ef6372c38e930518b52cde1178c55166e0e3452c857f0166372a6c1c5711bf9316e6c18c5b1eb137f628285990b2637f20d8c1b5036136f601e981a9b0711cc2378e729ac7056c681c22d031d2966a12875e8a0b141468184d10bce29646c14d0394b237fa5f0c7711c2129662b88a5897370e3429f4a5994b23d0a541c26508692966282859509a2179c6dc47878f0e0cf41998b9a8f0f2edc19a8d028a7f1d7c099971a8a0b01dc2688d631c02141434b869314b214fc1fe983d1b7a14ea282ce1d1c02358c03b859309a214142ff85f714b21e1ca0185771b4129662688e1d1c02358c2c9856117c20ff46df450589a2380470e8a831ac616442c9850509fe2f841fe8a5895070f2c1e483c72d351416af085051c1e1d142f2844f0996084c54187b29c3b38046b180770b2a164c268850d17c20ff46db4e118bf619da700cd631bff165c2c98e109ac7358c2b88f429ac713442d9972f03fa07fc9d285710b0215fc6b14d49836e1d341ba4d17928e21fc1db41cb866e072a670c6ed2585316e2388e8a952316ec3874a838f4614c462d48b9879217ecc1f478780ee17ec2ff871d8e3a3de42318f588e3b11942378f4a8bcf1e743cd97de8a0b17542ec84091c1d01de282857100ed141645c8a831b0601dc2f38f150b2e164c268850519c20f1c1fe840107fe2a443a2851f18b615e42bb857b022a38546ea8c5d0f0e113c22884c10bca1c7435297e71c261abc673814528d11c762c985971522513c5f581150f2216440fa81ef0f160a7408396b9005a353401f814500860eb415c925f19ce346c357838f065a578cb4b871d2f511e1e2cb8593152207bc37284cb1a9a1eacaf087872d71338628284d11506164c2cb8d488a0b2a0c03b85e70b2e164c26883cb19c213fc54885052bc215842634ce19506360c2cb859307fa384245cc50b0b2e164c2688a831b0622e478a8ce11a2e106c6a4cbe11c2133862cb8593083a10a47cd8f651f1e607445f889111a64ba42a48f230e0e097c79b4a8399c249bc2cc8593150a2a0c2cb8def1b0601dc45c85e709fe0f8470e841b1a2f3e6c7308f8f302e60b20d8c1b10059338693785970b2616646f78d8300ee179c78a84d1086a10bc30984050b2616645418a850e8a165c6f781ef283613fc28f857b1a2e15e408a8c571c0237fc372856f0a0e35240da802d2d72051414f8ce09bff16642c985791c022a0c54287450b2e37bc2bd8c57022a15dca0d8d1709fe07bc3358569279e116c2ed8dff002a051467082c106f25c946a44dff8b32164c5428a830b2e37bc941802d0a7604c43768ce10d5e37fa9e7c5930b322a0c54287450b2e37bc2bd8c57022a13fc0f78013004611542f2980b0e2e1a940a3829d056a5ae46a4526f8b32164c5428a830b2e37bc6c180771172179c9e784ff0a3e15dc01f8dcd1c3a108c7ab984b08de11c47d2926f1d0d4f3e2cc8593150a2a0c2cb8def083a010470ec4ff2d4251ac29c87a30dea) (q (ReplayFast.packedGroup 6 0xc1c88682c506ae28cc4b691790be2190cb1a8883111e61fc27a496d8926127c8b3903901ce25b2c39ca41143627fc4d380210bae095c13649a786520d3c1a68a63149a267437082230f7e052c1dc8879102624c44d38711022a61caba9c3c5228527fe1e289ff2285588e3bf851e93ff29041e391511fb25d4c4ff9881149a0cdcb11833904ba61e48bb5881949a4d8c52d857f254e2952c3fc43d2b015d4e01a8fd8ac470cdc1958339133a286cbf28a62ac37586c03952758f461e643954a41949a5d4c1e383c508622904271962324ea0ca49b581590c7661fc9538a1cb0ff0ccc9538a7aac470f1c1e284310c765d4c52084e300560084013801924ea4a9c4cf833d14f54a9e1e283c9228645742358469254e40e293ac3c7078a10c41339120948329341e383c508625d4c555862309a21f04b9988ed11ea24c443f939d25ea0ca431d825d156a588cbed8339145226e4505935b24ea0ab4520573b8c1a5ceac3ec72930f71e8c3c158798bda4d0ac3bc22901d961d6292855ca50b08a494285a8b0e71a9c9aa4dfd8c8637f2baac63b2ea94eee0a583a92776511a53fc3c70796165c2cc89a330d629fa52bc4e3094128ce1e483cb14661b9452b587189ae2a2240cc543131119f6b0188190cf9308e0598c22b0df1bb4b57586d855a0beac35c15b0a71500e1569402a5e7067c10f87bd0a82581c47688e911d624c4434924525e6071416582d328e159361a5940683d707ac181545f845a517ab0bd6172c9953161c68c0a985b302c61694c4b0d361a484f82d1211161a616782db2225619e6598cc319ee0e0458f58658eee1db43d95863999e151c5c25377872e4ddac30c4bf2db95c860d99720b0bf087c9af4f7788ea11ac7bb57c18f865f02bfad033007244f22e3c47b0b8d12d633f84b4acc35fd48a447dbacc20e343ed88768c9b193432787b2ad3b5b7cb4e54d98806529e37c94a69ab719cc33785e498d31bbca4b4c29a9b231a4614838d1ab531a61bf8c68b0bb61748a3846322c1617623784652279540e2e59502b0b704b41cd8300b0b3044496255fb88d247baa72d4e52bf60cc41968cc2b0af057c95458478f561e7439751bb81b246eabbfd77f228e17a48a2580d99e213645795691a2ee1c148bd561f977e0e145d055fb971a0cac5dd4d33871e34caa76c15f0a7553966538b9d066e341a9bfc61b0dda105a0f0c1e12d7d4aa6376853aa51715842c7524f8b1e47462b0851e8a0f141c2c751cfa1360b3c88751cd878e100cb4f85e4a39335c42a08d6ea38f08c42d951c580760f5a8e1d02b08e244728e0c5ed0c12542a8dfc5f1079d46f68918703224d41e68de846308d641e28ded24f08e241d2426c359109a09ca8ddc453099546e624394d2a36f1dec70851b589ae2f928d9d29b25a130360598c0ca363103cbf151afa6fe047a8c7c6f92d213fd6ad895fe9fe309e47f7c74b06f13fb60be950c9fd70144a724fe98c3e096496882569fcf4cf43144fe3b01a225272dc0a1097611626c1cb892a1935ee2b397c280af11d4881851900ae4222080c1011049246e29186070e06246c00583f9111e240c31245c7a51612dc1f480110026396c209405788e611b423080570026171c6bd8d8307d217e48da91c72c3e46fa6c1cd83238e106c8d74d83884a10648da4d7b88c211b423980570026171c6bd84f11b06618421384191fce617c8d94d8388c211b423980570026171c1f49107220a587c8844d7b9af60fa428591b12386587c8dd4d7b8a1646c420c91c292371a3430385ef0a461c0c27d8905117d171e48d85ef0a160efc02b846d08c2442c886910701ee1a3429185c5014e13ec7e490e91186534411c86450b8e181c887491b8a2e444a02bc50b30c2442c88680571af6172c2e9846d08c2246c7f183e9002217146c18413096e145c8e045c582ea03dc1e180370b893f8e0ba80f7078600dc20c8d830b8b014c2918fe30b8a16fc1fc889910221fbc007811d015a01ba6c1c517236d246e02b80f71af600dc23684610d1a360c48d4fe382ea03dc01b80530a4613ecc2e88c69237441c882865d21d208e4045891a9b07172c2e9841907d2441c00884b70825246e1e180530a46003c46384fa80af35ec2e5863f08e611b423085170a16015c7f591b9238a470c8e494d1299e107432e83c301ee17bc34691c7235e463c6c1405788c235ec2e5850b0a2e18fc236956f1fda3fa47fa8fef078603dc02b865d0bde1a341f4891b1fc610947f382391fe2360e2918607255135ee239846d08c2360c6bd985b2ade46f42858feca37b35ec28591cb08c211b4239985b2376116c25b845d0ae2617c8e691ad884a13ba7a1c0530a4657ea6bdc0f71b0611cc23684610a2e3d0c8d68d7b2ade109420c8ff51fde3fa47f88fe70d1a116c30385230946615c27d4d7b9fd646e48e291c929a2107422e845b238e46bc2a984a30c0e148cc2b8d7aa35b145c07b803708e611b423091ad23724714a7691c8a35b3d0c28b80f708e611b423091ad00a647443469847237a473c22e845b0c0e154c25183f729f635eac23c0f70a46616427d94fb297946b67a184190a2e03dc01b846d08c246b48db91b329db11740ba85531af6231c40887ef29d93d0e23991090a2e11846c183e900ae611c23691071e864412c23c0f708da11840299107308e) (ReplayFast.packedGroup 6 0x15ec1d046b38aa62d4c39c82e12f8a160c4d8464b858e4d542f085cf0efe1b6c353832906f600ac1e483cb05820b0c1a586e5149a282c170c64b13be2704553811b03420b8440d94468c97192c39c89d11352046ca4096628c971eecbe2875f1312251c43f96628aaf17842e785dd0bae26945478a9d0e725f121b2c4f30aae2a5c2f082c700560b0c1b283570d66146c3ed83c5078e0f24848913b229643c432590308fb70f141e483cb0a46450484b915b206e43dc325c46b0c962202359c5e1058e00ac161836506ae0f2c35987db0a4645d23edc3c722ad1ace3ed83c5078e0f2489d914b21e21acc81847db878a0f241e585232282456c81b90f70d6717ccab8864b92da220a2abd1ab078a0f242ab87810b12585c535455789e6299454d85dd0bae28142e785e1134a192c28d9365143e0f141e383c907962a74526832b234a466c821919f233a468435985572ae1192e9b28a1f0752273c3258a930afe15c411897b914d62a3c0c884d10b2a06840a489e712ee086c06680b327dd192e9aa877f153a1a9c9b28a1f139e0b1c1bd821f0f72192c2bb8a8f0e72068452c8a030cc2293419587da8c97168c3bf864a94cb281427982c70bc2173c2ee85d703ca077c2c1857b0b1a4d5436d86a7141646ac54e89a515262a3cb268a1f149a0cac5a94a0b8bc200ac9ef4a0589e60b1c2f085cf02d241a49aa86a70efe1b6c5058543140a160c2bd8a9f21462ac2502c543058e05a48348a65235242a408d8a050afe275a854c3c7079642ac29190a8940b0f240bb811b208628148cf4a65858e05a483493550bc21dfc353802b07920f2c16186e514ca046c4e890a313bd299655582c702d241a49aa85e10b9e1dfc36d802b05821bbc35387c70e5e462c31d8a64a3170dec5269463066e5202834c02b003241a2505c4f3058e178401583c90796282c16082c318d21b9454e8a8f21471ce4be28a4c94170f1488184f306f6282c4e785830b1615ec5498a6b151e08942c68a9d205211c423a9474941705a4163802b003206ec08d814721460cdc5264a03878a0f24888805714d6162c2bf85770942273c5498a8f09a24d3a279ca0b2492079427989e105d6444c92481e509e627841788a0306f604542ee85d7027a173c2f089a5139e4a9c17583c5220617cc8c5868d0d724be449080052b9d4a9e10c83c50792151c549857f0ae216045358a8f153a068439c87b72d2e5a64330870724e5280e92481e509e6278409e82f105d6280a502c46b1399280ec3783c707964a5c4c890fe93c300ac00c81472512280a279c37b0bc200ac1e483cb23560bac4e282c30dca28144f081a10b2e04544b2821b09e6071440b87930fbe149c91f49e18756278291fc3c70796453a3c9c8dd0b2e148c2948792a3570f2c91f51a9878a0f1c1e591ab0a4646a2944c3c7079661aa924ca0b26a9316ea2c94929417146c50582f305da316a91fd23f0a46442a62dc3c52206462c62d9089079243fc814910729624c6cc0d523f878e44128c5c3cb221541e61e283cb139a29b453e851f043a06849d6811529cd41d610587b2a0d307940a34c2d8dde0c8252ac0ff06b20aa4944931e948304f428f4a3383560dc2074c1c9043603a250dc18b010d13ce27989e093ff41e4921923f08ce41a24aac0270032031a48bd4c518591f7692489ff247e11b4834464b87920f2c27ac58f0dca0e82279c0cd12c9048e1c68a4c8127048c953809321f2192c3ee9133078e45441e5916f079245741e2914309ea00ac2ee8019143640e4046891724de02ec5199099037644840a3851b03060f448bd853911060b5c14292ad12aa280c8bc94e109e64e5a48bc7f30ff64ab444683d70b6e023422184a5122e459a519c3c922ba023427a802b003249bc05d9099037656a250dc093050643e23eec3c5228600e414190388c97024c14090f881274a9c1e39151079645bc1e4915d078a450c09185e100560eec11c80930c961f7441e931f06ae0b0c88683592266286c07f83d111064ab445e87cb08860fb4a594a1b878a450c01c828920711f761e4915d0c96024c1e39151078a450c2ee888b0fba110c2529167079e245e2f98a3322f5048e9538a1b122e40e4ba981230076290484c41239436245c81c81231483009c00c849525cd048e50d891720720f2c8b79753058e009c00c909901ee0f444468811024606eca654917878e45441e5916f0792457450d9753058e13d40108019007211ac48b909901ee0f44446888510221f440908169010e10ac8bb85ed2a85245e1e4915d011a5d4c235803914360f4444687fb017202ec10d80390792457423583d1111223fc4418115011a0f1c8a883cb22de0b1c27a85d70a3645ec2f9868d0d761ae437e8917221a0b9c175912122665a443ac842b2a8a45e248bc68d0d7622f49568849047603fc48b82a9296613cc65a8ec7284528ce2f885ed22f245dc249877b30a1286e1e283c7143610b452f4a1b84d213d24ffc46908ea41d24d3c64308d219924b6d2a5263d13d6ba989ff09ea0c147ec803506820f1c9539151224229341e88053006a220c4468885251a1fbc3e88073067a52e48bb825d2e7643824abc2ad06420c7c3d1978c89eb3f6452089ff2ea6286c4d389570bc200ac1e383c9079600d4c39825d23164a9c52a915d22de454487091210c1a))))) (q (q (q (ReplayFast.packedGroup 6 0xf1c818410189fa04041f64445a47a148c91a43ed87920f2c1f6852322b50fb61e383c9229504060df83c70202148c1f6851b21210fb629183c5078e44ec04683c7007211ac1e8888311124ab447f84450b6e17048ab92f9071e1ad2080c3c70796149428d914f011a06fc0de821f079614a4080838f07da00e423583d122ea220c97c92ad2b050fb61e283cb228104061e283cb228202342cb83bb079600e423583d11106222495688ff088a11042db85c10b860fb425686b50f963e4c0804525837e0f2c84b44fd843e0f1c1e585d7011a149c01c846b07a2220c44492ad117a23fc2229397088216dc2e086470c9213f4909922b094a4dd491086b5092648b453d86c914f913f610f85970a46149427e8f3d01ee03f40e290b5102e146c47b92150f721ad2293c3c5078e0f2c2934825878a0f1c1e483cb153e1b942bb8579147a29c455883870bae1e4c2358527a416148c90241f795561acc54b82e103ee293442f89f30a860f141e588250a4e0e2443286c90a3e257409e89648a4f0f1c1e4852701924e6426884c912e51e4e1e383cb20a6148c82b45278f820e9410f81a1076e16541e383cb10fa21d40fc87930a4e484a412c21f019a155455c83a5043e06842ca83c507961624364851f022a22b44129245038602cc53c48ad8a4e14a491f4863a9ce5f4242fc7c1043e260c4fa80cd0aaa2aec2c48a7b01661364a004555874a502442f44b1878a0f1c31d842c83ef1acc17084b10b12218c52681f7152d154e1c687c1043e06849af85a9022a23ac9aa89010d4e155a0fbc7c1074a087c0d08595078e0f2c2a188650bae07dc45692130a4e15543ef8553285922b63c984a5285907de2eb83c7079607dc2568555242521961c683891576270450786d1027a0d4418141f783ee1f041d2821f034216542a9939890c70f1c5498ab1149a0e9410e838d0bae217ca0484ad2255217e43e93ac908716540fc882511f6237cc3a45538bae0f1c1e584a5094e12a490981f90a4a23ea258c55303761acc2c784b11555175e1e383c9079648442919218896306841e283cb043e210c2eb84b114f61b2428f8a4d022a04f43e08a0107124d7c26b896e896329342698439043e06843e085a911d2237442f88ab0961217e3e0821f03760f141e58a9b0d92147c08a813d26be0e244f044b18abe156c3c785230961175e2f0802b0042173c01385dd0bae00644d2899f09a6262c21c83ab27ce19fc06b88ad1166237c293855a90870f141e58543153629ac364851f022a293426981a10f82253405989768d670f1c1e483cb252e5abc29c986f25121b743d187ab02920814106856f099e2644279830f10ca1acc4df8aa51516210c4ee8219034253c44fa4843b0de0f1c1e58539041a0f24b5787ab099e2a2c10287a30ade2a9494489bf0dba0524279830f10ca22c447881fd0f36206c55785b30b0e134453d93e713e9206e112858b0b1a29ec55d84d327ad1ace17083c707964a5cc3792892d5e14e40fe8991041a0f243d584cf040a1e8c2b785e10056008401380190d66151c4d489a3108626242c594671036267a421d2890a8e0f1c1e58539041a0f24b5787ab099e268c10287a30ade26a436e814909e60c3c432821f034253c44c546b385c21accb5786dd078e0f2c94b986f251214e40fe8991029213cc1878865041a0f243d584cf040a1e8c2b789b1153e2a1442189d704320684a7889ea9087178401583c90b16519c538881b858210e488346b38b021acc3edc58313b51aceb5783c7079614e436e929730de4a244c8814909e60c3c432820507921e8c2b7820d0f561acc2bf83c70792133c0158021004e00644cf8a6d14ce08640d094f113c51aceb57879b078e0f2c29c81fd0b66134436e929730de4a244c8814909e60c3c431884310be21ac43288b110e608343d582050f460f1c1e484cf079615bc35987db2926206c540940b1475206e9f38a888fb72a349f38aa68d6727dc4f289e908724a7a279c3c707964a5c51442e1878a0f2c27982c705c261bc94490692c4617842e78365878a0f2c36d851e85c313cc16385e10b9e0b8437e83652b7a4d521b2c1e513b613cc17082c703ca04541bd8a4d06721efc10e83b510f221f442c881f2832192c4a185410d661f6c55342e189e60b1c1bd802b00320f241e5836506520b8408a81e5028e293440d834b13ba25b443e881f26c2192c52286e5154925b64739663155e160455d481b858e0794526811506520dec40d89cf043a5fa44a1c3c907964d843258a390dca2a3a40dca4d06f60f241e5881b285e272410e83b110fa207c9b0864b14261b94511481b949a0dec432885d103e21d447386b31036192c4ef87bb07651ace1bd85810af2275c54f864b843a06840e242e186ca0ca427982c70bc2173c9aa86a70efe1b6c32582e10d66206e1bd8a4d0fb62a3c5538a23285e217443a88e72cc62a7c2c189d08d6713cc1b293550d4e1dfc16385e10b9e1b6c32582e106520dec526881b11022a74359942e91032d4c2ab8943128e218443f942f2cc62a4c2c189ce903728c45a98557144a251c2c1887f2cc62722359c85f10ba240443a88e70aae2ac42c189df043a0ec22abc7390f761d7a170c329058e0dec9b28a4d0fb6155c170858310361acc4e085431561206e4d48543153d1f6e1e483cb0dca) (q (ReplayFast.packedGroup 6 0xecaac47358f561e7439346e58dd6188235acccf129232da1d9c7bb168e0eca359c7c1273d192606393bf007a5272323c38b18a5178614083788bbb00d44a845d7870e331a2e7c21f043a086c58a45c3848208fc3a683788ab72ab41d841018f8204022a9c7c32eb114a636583028a4f18ecaec44fd8f8e5ab2279c3a5034231b2269c6ef06490f2e01a961a87931cdc39a8828878f1f3c03943c589a64f221b2c4d3034a5d22170d2ab2a0907de45e94b282035754b99409387064bca013c393055a0be2010c33d2cc500660498a5f0042040417081f7092a009c00c8365018d07de1e283c703ed0d96b6b83648203040454b83c90a8626e21e4caab0b0613ca091c38d2f09040627e858302020f1c1e585392d5e1eac1068123078e0f24292c4cf09d5048e09183c7078a1492080c4fd03764a24c378587020113f61e383cb0a7207f4b57879b00420f1427e84950b66048c292c42d04d210ba27ec9550041048e944986f02462672279c021004e00642bf80c686cb17842e781e30b1a0d92258c69114a9111611681e907db08140c843bb8a361cb2170c0852ea903562a880d1a0060f4205bc35326e1008601080b715550086068802105c211842e785dd0cee149401080d105c2173c2ee84610cee1e042e1877b0a860f141e5851f01aa02cc1f640d592ba04f4526838912c9008653c80b701a2165c010829d078e0f2455585410a862ad44dc8a5f0b12162c2bb93651572276c5518a290f72087c0d087390752054c1dd897f088a0354c3844458aa629321ddc21f09a2137cb01897f15124e2c47440d58992131c0648679108502de2c080d101aa297c05b946914f20b861e283c707960eec170844508da12c483343bb878e0f2c1dd84fd08d641fc291906e8963148c8304445878a0f1c1e483cb08890b8623a846905c10eee1e283c70796491c291923881ab297c06a8ab50962138c27085830ae229e4544897f154610e417080b313b50b861e383c9079641b4291907281ab15144dc40d1952e034406a410182020b842c5898885c3151c2c589d68203162c4ee40d5a51261bc08080d51371048e52d854714c504062bf8a7881a30f1c54b96af0f560f241e58539041a133c10287a30ade13cc1d48149251261bc01080d10202048c06acab50a8e2aaa068c7db152e008406a96af0f360f1c1e5853903fa16cc10283c90f4615bc0a484f305c2034455142e1878e5abc3d583c9079614e410684cf1511034610c84d10752034206ad289137103461e283c908725fd40d085950776034447088e5115e1f8c9f280cf12c103460d0823b124e156c3c780ff296622cc46380d101aa003a091c23b07760f141e489b1137e26a44d18a7f0f7a087c0d084d308724e84bfa88e911ba1f7c2ad80d101aa03fc3eb94b282030f1cb5787ab07920f2c29c820d099e08143d1856f09e60ea436e928930de04044d88989137e26a44d18a7f0f7a1634269843913821ce4a4d88fb0cfe262a080c3c7079614e410296af0f4613ccc37829d0bc2173c1e281010a8e275c2c681230db6281c28f829f03ca0dd451e412383fa08141cd946682030f1cb5787ab07920f2c29c820d099e08143d1856f30de2abc4ee8aa51516206c269843911d222ac9f289f4816f0f141e384e303ed00ae235921e80431acc54b81010a520084015858b0b1a29f2015c9cd0b12277a010c10105c21f6c2948021016e00ac4eb81230a822772015c2e102021f6c2948021016e1d440b4858b026e19249aa8a7b0da2209450040218056008401380190a4e162c5388543133d149e40c89d6816f149c3c980390bae023432389d7139a15dcc0d89d11106223439c8a4d255a1fec11580b727324f4c26b94e08c8f08b42c5857b026e29c4536935503d21ee439c86a703561d7c51a9435127914a617081010fb6170c4ed85290c921b942a186b5137e2aec09b822d03d206ac3238a448d6b14a417081010b86276c35a8825131a283c09b822d03d229340d5838113f5209635a85e1005646ac1608a4d0716270409b822d2c991b965578ab10d6a281c1c58a4c8d6b050c36893548c9315142a089b1156204dc11681e9035628f4323c381149914a608085258b1a276a27ec3c707920f2c92985232495048e1e283cb149a0e2c4e286d114810406091810083ef021421741018202149417087930a4e00e42e183d1111a204429485450dfa15fc2c0857114fa29b43db81a103ee146c27e41238a52048c2c08461078a0f24a349616824715fc2c0812314f914a608085250a820b8429483ed016625ea2e1c5d70f2611ac29345298a8220940d0854513621bf41e383cb14e2162455887b702461e4c293803907a2223440881f70a3604f450386af245a148c90a41f78e7217842e7935503ee1a9c36d875f058e2514090887301ee1572292c6b3152d04063598a970a4a04042bf8581149a0e3453e83ed01662612292c1010d660b840158021004e00642eb87930a4e11ac2bf85810ae229ec53e8a6d0a4a1a9c28d86d1140207dc08d899f04622934b268a1d065622020fbc3c7079607da292c5710b0215fc27eca4d037641e20fbd0b50a4642da080c6b307920f2c0fb810115262a3c10f86e50af228e454e873b29261ee41c396b910d2045449e93550d4e1d7a080c1f705c2209408083ed87960fb4291903687db) (ReplayFast.packedGroup 6 0x21dc39c80ad0162207c43988b11082240447b875f0ec2066c932929f27864e54305868b1bf9206e0598122873f03ec1cf857f072e25f45438a75147e2adc525881910fa21cc2ba881b1541275e42a818e93a3019caf649cf81664bfa41fc22d107e07a24e6c8f510fe5f6a4e5d13905a644024e4c0db0059271e0d0938f2cbe598a4e2c53728661bc416049c38002002c09049c1aa560fda4dfc5d90c2a184c035802c8c5b58c4b9d462b8c5a16d43154915806624524dcc6172fa926c619c963f2955006600c8d5a935300649c949a5803246c24d1c0192cf5103e00c840e933f00646de499d80323c8a3a2c0190e89264e00c980a836300640d8499180324e6a4c6c01927e5262e00c97e6931300649e2498580325daa4c1c0192e89260600c947892ff00649fc497b80325ada4bcc0192df125de00c970692eb0064af04973803257c24b8c0192905049e00c812692df0064a27496d803250324b5c0192649212e00c884a8e8300643a0485d80324a0242ac01924fd179600c9282805b006401641a380321792099c38d2cc604cc0d1430f833e0a7c16e885510ba21a4187496994a633d24b3c48710551a7ebec903e8ac71a7c2b1850892cb006495e865b081d1d8e50a80fb06f60e841ab87628527090411e82931429258e14580fa92c3090411e834326b5257e1ec858e92bb00e41e8495b850e3b3410a4955841241d23aec5cd0eb9253611383b890331eec40c4945871a155a4a1c039303524f60348fe8854311ac97d414f829e0a82371c7bf0dc505fe0d7817e868b0d14a0141ed821a07b247dc22b1e6d121604e848491d705749e7448389063152472c7c11b2d238634191ba8b8f10642e348df820e3e6a464c0771d5d22ce03b8f4e915b01dc72a488180ee3c72427c0771ded20c603b8f84905f01dc7b5482580ee3df240ac0771f011e561d4963c8ebb1754b6846e3867a20520e5c22303950d7e19b8ca886bb0ea4a28431186fa30f20d3c1a72e4d0c2e06d972a8613089c3fe8803108221ec49c8789077107d6042835e81f703ec2c681f48557151cbf541f581f616040fa8a4a85274d6c4ca41f593b2090411f80fb26ba07d41bf8a3e83eb0c2c51381f505260c4214dd39d26060a6a149c2ab15521d74120910113de0a4c14a859307560d7437183088ebb08ac10f89ca8dc71f04525430b86162aa22e1c4d927310c4611e90d48617292c3888241047a463c9a58831068e596a155caa903ea292c4ec89ef06fe067c9ce8875108221a41b1878f053203344be41f5848208fc07d935d147d03ee55b875d149603ec10e82270446257c4ad85c3068e0d341a9896912ce258c5cd898081f7090411f80fb0e661cec1b98a3e81f7292c3dd875d06520ee42f185d101f60d1c1a68353104a1b6c51381f513de08f411f8ab314121abc8ca8295231107d643a87bb13de0eac5598a090dc21abc7a488f681f7292c3ae80fb12fa26d40fa8a2681f7292c3dd875d06520ee407d887910fa099c13289ef0556256c0a594f112e20c2c1a7898102f225ac2a2854712ea22bc4bc430b90fa207c525882512c622b44b485c3288e257a155c9ef019a0ee443e83ab136a052c0fc94f10b26165c5438aa9152a22bc52e40fb90f22184525875d065227bc120823f03e206641b880fb0f2a28fc4be89b5070207d45138311052a43b20fac241047a463c3888341152a2acc504854524b503ee120823f03320dc40fa81f310ea210452587bb0eba09944f783ab05360a6447b860b06162a5437386e3055609047e69101289220bc07d42ab870220941a08a1081f70d7407d82aa8617090411e918f10ea21040f989ef05360eac3dd81f511ee08fc0cc8371144e28fc185838122011d76525875d14121d7411e8241110230b455b8825144e0cac88a4825871620923aeca4b04820be43ae814313b20e3455b430d90ea210443e83ab019a089c49c830d03f11d7612082f90286090417c813d0eb9210e3dd97d1275a257a3b1ca2f10861d8c4e3475d8eba090417d86a705f2045455686d1156e1eec1db8877120244544648843109e22cc4c948c986620ccc4de48b3848208f48c7884f146e290c19e933a908728442ab82a714411d7655b8a4b04820be408a82fb0d4e1d740a189d88ebb0e043dd873b047e08749d6819f10fa21dc40f89010382210c3ae48af89c25f72456c241053e4402440c5e30482174416396c8904b20942e1838b071a270a388c241047a1c42432d765149208944ca485f80725302427c241047a08fc1b983710f465a02421c661106702ac1484831848208f48c785e30ba2177c2ec935b185a2a6221dc6c90e590d7e11e843a86130d7c184830b25f920a6884911d05964252152c0cf054920964fe8a0d070227e240dc73b08724eda40cc3812fa11d961c0873b27a50ed63b283b48fb7090411f839926b91d9643e881f26c11d8e4a3887f27591c461a48c2c8b87090411f8397146510ee1a9863b04d90d86b3f948929250c3e1b0830e854f06dc2e142a58f7e4e7a0d1c7650f0a1d8a0bfc2b706f105e6370814b10262184498817f2cfe1c4408a948682df1a3c30685f3006a0ef40288237059a0c1cb9d883310624a4c44b87ed1116213c41495812a1a01c41eb82a7054a19ec21d84d5019e05e40b781a311651f3e38a88c90a5d1e4e04e93be8e6f))) (q (ReplayFast.packedGroup 6 0x143c1638eff1e0a0a247378a110a323b9c2f98039142a281c5008eec942b0044a154a119cde143c77f8169031638f401885191dce5ebc441888d117a1fbcae695931dda01444f5841f00de039c77c4a01a72257324fcceff0a46564a4d8c9b114223c5c16b8ee103ca27e4ac9850f1dfe280419482c704221e7c2cf82030f5a3c1439585230e0e36cc50981951c7a05f45f74a13807e0214ad34a0194023b52505c263032926c628d8e9313f2571428d8ecd04c60ca4505877f040608440c885f70a1a0b1c2cf82cb1e0a3bfcac98ed51362148c496863b178927e619487ad0422090c19289f9141628443bf850d058e3c1477f8e9302ee0b2c76a86990582007450a85f7140e24b477686fd142528564fc83290f5a08441218325040606443cf872f1725284678b82d91d2527e619487ad0a361e7c782872b06521eb41088243064a27e45084a1393c6604c99a49f98652084410189f91725284628d8a01058e3c2c38581150196143c19487ad0422090c19282031dfe39bc76a804303c6041cad382c102d2065499685d51dce55e40698eed30664cd2507c2d326dd2836506803b006a38da506cea500663932505cedb1d260b547704a099dfe54dc7494a078b3e16844fe4a0582ee00ecab94a0382ee4d5a500c2cd1e2d27f6309841693f7148c4f194fb296527e6134819493ef00fc0a345e18bc20e824facdc3136a2f3a4f9c2611e1527be1458f1093d7167c2d081ee93d356447a849d9819627624f3c5ed2821279601d91ae93c7148c97449e19d9a3c447768ee71cde3bfc78289410a463af24efc0e71bf127762ce859f129e214c77f49db8b3e276c2a08db493b7166c6e149d9851239ba4eac68d0d1e270477f49c58c86191477995631da12706a8c8ed48fb71f6c62549b58a8636d24d8c17502ee391a4d6c22b0a821b7c4d8497d97b635d45d8833b1971256610882030e4606424a7ce932ba23c5a426c05100a6564a422c0530d55210e2f58f168fb75c5c61744e589ca2d7c1c08b6083971eec05981ca8ec31d845f3854117bd1d862a1957c8e2336a42a18bc28d63162408746ab8a4605d407b854b11a2223c45e94fe8bc71a3c2f787590c8a1aec49092a510922132187c0d901b625ba0f0c10703c10a9e16282c105ca1cf214fc9c502be14e211ac5f70e4624b2058c889110a23fc3e8894e803f02c407d801f073a2ada00fc01f141102c64be823508c2007c05884a301f60dec504839b0726292c4ec8a3f044e0a7c2bb8aa0853f1eec1db8877120221f4439873b02464a7c9e9926525ba4a5476394e1142d08d600f8a7501f628241cd839313b2292c51f80b30f765c220fac7bb277900a6120823d068e4d6a00fc97d0d56276410d829f144e178c0fa8235003e02c425180fb06f60904525828b05120ec443c887d10b221cc01488430ec228fc15387db15422adc091929f016624ea014c9d9058e03ec1bd8241005208fc00b826706a626d40a3814b02365a3c843862b12064a9417197130d3e0c3c60c46ab853e289c0fa897d01f60dec5258397044e0ec451f887510d250e42bd8aa08bc708d4559429f846a1c4455941f5846a090411e832903ea30b49ad89bd066e293a0fac5e3046a0a7c35581f5148e0cac50c46ab932a0cac4c7429f94560cac52742938dda1caa11ac23506520ce4197833b052508d600f82c701620a7c1328267046a45ec52e80fb048208fc3558a950a8a15044da8aa92c56160427087990b0610d41d0851926460de2355ca4b01f60dec45783fd155210cc2689398846b03ec14f82890516099c132897d01621ac435586af094608d411e823f108a3f6c8be90e321f640ec02880e70c8a3b2c8b4915f096e454c1df860d138121162518703207245e487090f91fb23b2c304864500a2039c8ae9167096e4544334c3bf13810a7e42286b10d5e007c421897d0162128c07d8241047a0a2c14490d321fe449481582d31d96422c88d8669121e4a949468c19053e5cec88c84b7223a039c7e5826910cb46f489046698c8a19a423a8519222d211600f9126908708fc87547638e720eca3b0c29f21fd177e0d09446833715149e3401f8bbe007c0cd45e3865a289a2efc0fb051600942ef85830afe15c428b972d08ba585c53a401f8bc61b2407d85e305160b1c14484d10d4e02c42d08029003e1c443b0857f14ba18ec0fa83d9085a162c43284a107fa08cc3b183a10986059c1d6897d042a066403b80fb06f627bc0668843135a4eec4ea476189a202c407d8241004a177c11f87610f8e160c1d085b3054e07ec0ff845d2bbe0de2421c9ef019a01dc07d837b0452289c4da93bb13b1178e16380fb0bc61744ade4761955225f426c8a74816325f40588a8709ae1354554857f14e91d7e10d8c228c17207c325439fa7ea2112186c4ff0a71093e3e8824f060a18a4a5f8072816302c40cdcaa901f60dec9cc8a4a81630e7c5438581156e27644f7867f0b3202c40cd8aa1054e28fc39d819f149625f44ec821b13de19fc2cc80fb06f60eac120823d0f76210c43e887529e223dc0a486dd061a0c9c513419b92fa276410d89ef019a03ec1bd83ab0ba2177c0d0873914961eec42184f310ea052447b86dd061a260451340b194122adc4be89d9043627bc33f859912b203ec1bd83ab0742292c15387bb10862a849de887d10ea) (q (ReplayFast.packedGroup 6 0x17b43e5888f2aae1f9c0d28f0b0e1e10f450e8095126d07de39182a906a2166c2cf81f717d605d43808e9283ef151c0fb87cf8a2e3c5a0fbc723055207843808a0d1e2e14341748eff14123b540fb88088e030bd478b43518422080cbb842a983c208442cd859f040633d4529818f0a363c5a125cedb0e460784108859b0b3e080c1258cf514a6063c28c824b1db60d44154859f0b3607843918cf514a6084496b8203031e04540b487031e161f3c4ec89d51dce00d4bd785f311062234444888f117a1fbc47f87011d9a32f450e84f72ee6048c60947018b3e166c0f0872319ea294c1088203031e4b5c1bd81150e0233b42a08c150342330410e886315e11f3e1bd859f0b3607843918cf514a6084496b8203031e143c08a87010b42090c9b3842f09a227e40f0859b0b3e16746728ce718260684c2f42a99db61c8c0f0824b19ea1c0c785859f0b36294c1088203031e143c08a89d91dce287c770424b849604f476d824b05ce0bc408a89d503c2166c28c814313b23b547738ee101fe00d4bd792f90be6220c44487030e02212445e88ff05525734a598cb50f9e15045b4424b93822754353851f03c23a4c77f803302ea03dc5048809101e22f449484fb0496148c7768dfb1e15283e5078ed49383143c28589c1141f3a4c7738175129d1c8e1a7872293df143c1738f2a93b33bfc2878e928e471bf44ec872303c23c5c4ea89ef1d2627cebbc959a93df07841088203022a05d40c78b8c93b31e7c3d687272b4205d42868f0b03c2145c7738eff2b4217b49be435183c208443cf82030f5a0d444f787270a361b440c7871193e62e121a8cedb13de1c444ec81e10b360d441a78cce86a307842cf8949196e0d444f4cd610a862eba4ecc1e10b36167c0738b2516422bac2a1835115891c4676d89ef0e2227642cd85a1141e27a42528a231cea39ec2408b1c93d3289450b89e8944b39d4abd8e7c944716742d08a172ace3d32388c1e10b36167c2d08ccb1b560d443884a17893657da507cedb13de1c8c37e81e1006a3c5c4ea92f893e707842cd859f199a150c66749ef83c208442cd859f040651cc0c7813d13d733344eecccf0a8233d24ecc9eb1dd926c624d92ba929f17cc507484d83c216742d0817d1fd652643f287eb0fde223c406888d13c652c41ea8ea90be227ac20f8ec51d62259c2318eac90871a3474e472580a6380211ac3c125bd07864ee8235142e3c144ec81e10e4a012c78b8eed1c7a3a4c0198175109a3c2caca88430e064d02426cdfb0a3d1c960f089d91e0a285c11a8f171dda3a4c3928a070c063c2c42187031fce21320f0c9d913de26c44a782c7022a079450a8ed51dda078451149d99e0a277411a8f1713aa3bfc2918a251dce276444a88c309f603dcadb49d99e0a285c71e89dd1dfe27cc4ec4a259e0a285c71e89dd1dfe08d478b89d92f5e220c44789f393c637b44f98ecc93df3c1450b89dd046a08441018169031e14644f78f171dfe3b9c71e85f3006a0f54441888d1112223c45e87ef11ae278c07c49ef8422080c50b818f0a3205a411a8f171dce38f4ac980352f5e01444f74a239cde281c0654a199712278a50bc26513b108d64d889d9058e14343bf95a10a2e285c11a8f0b2b8a565477f8f051dce00ec2f683d511062234442888f0fde1f444f18eed109a55e42e48ae71259213671e884d1229285e4a78ed4936326c450b8a191e1657144ee859f0b3a16847708eff2b423c1428b8ee7007617b41ea8883111a223c3fd89e31dda201c2108ef914463c444b38ef308c60a341428e6f2a723b42511c9b1142e3c1450c95c513ba3bfc78585171dce17b4ad0803b07aa220c44789e31dda16842cf880708423be444392d3138a11bc3324a199e0a288c4d889d9058e2864ae182350ef6145c2d08a172c42277477f8eed1e223b9c4f185f1007654a2511ca2313b12866ad089b0942f38f47828a171e1626c4426851b0a2e3a4c48a87ef111a24fc77349b19e2e26c47704a1784ce27624d8ca170d1a27644a782c705b63b54749810714323b9c2f989b11e16032c73781e32d7e3c140c587031c7a5674bd78f1111121d64aa749b194323b9c16d8e9313b22894441888f1362288a512c5f3129e3b544ec82c72f5e38f401f818b2b4e078c7378a2180720f524d8cf05142e168451289b12c422882512c011140e28864f18eec936338f450b8a191dce0b6c749894f1daa27744ec89b1058e3c14bd78883111a223c3f78a1f2b4e16340f1858b1442288e1308ecc944339bc71e80350b36278c50e8eed13d6107c77c80e708e21fdc59693871665287e71e97af1112235c44687ef110622f44478035042205a496b80f913c628747768e6f140e53a42308489093e0a0c78890f301fb1d644a840f99c5a1a342c8959313f2014c99a84fb07ea152c037870101f203f406784d704524c342d44a1d80a2278c0378eed01ce27ac20f8ef894330b6cadb4a179dfe2776278850d0a1e27724ecc9b11db5253e4a782d1059e568478b494f853a2764ae189b1129e3b6a4f7ce331119253e4ec8115053a08ec1338f0b129e1434ae28f051dfe1a444fd89ef1c7a014448a87ef111a24fc508c5171dcd27be2868eff07865654acf8ee7007617b41ea8883104e27144f74a01959a2b242a08ad093b33b8474989b11db6146c4ec8f1703ca) (ReplayFast.packedGroup 6 0x45425685910d6338bca3945918da2256438844ad83ee0f3408a851e8957054401085231efe054401081f703c2143428795191f123ca4758868f129e1514bb442a5812a10ac764424b854a56fc255850f1d261e7c3d6850d0e4e07dc78585ed02a200841f583cd0b36092a255c1510042148c77f42a582a2008429182a51d26032c2878e80854b07dc0a880210a460a9478581e11e2e1c0c3d342a58a1a3bfa125c42d20421c020a8c0951dda4c2c2108ef8804302542cd859f02a200841258daf054a166c0fb859f1b5e0fac1e6879f0f5a3c2c21684ab2ad211f4ab684ad0e4e147c70981150e06032c74644ad9e1612b40fb44ab9e1607dc25584adab8a4ba444788832c0a5682255cf0b0f3e166c2cf87ad0e4e3dec3818e12849705440108ef303ee0f341f5859f0b36092c2559473095a10b404a883b2ad211f4ab6825b13c112b62cf859b049612aca398095054b10ac13182a48957092c0fb8151004202540b484ab095a16442158f6d1d6220ec38085f11f0d16461018211095a0644194859f12923582256c1e10b3e218c09e8ccc895705a404a8f0b09563a4c065818b0b221c2c25645919e5e55a473844ad83c25ac2255c1f70bda56540f0960526ae5554441424b812a07843cf859f0f5a092c395872f04c60a9421586d119990a960fb815100423db478f883b2ad24ba47c38e7d111e220c4a0424b83c2167c3b087ce82a307843cf859b0b3e1eb42d08cdf1bde36a40a886d10e560ca44a48d7882a3025404287228043166c2cf85910b3a12b4255824b0fee2134152810f0d62162c01087b70f72243c359960311d223d4434894717de2fa439c81510422167c3d68323053a0ab4a498ba4928f087c108859f0b221eb42ce85471c1a0684bef8d1f06460a7415694931a9d243e62f854716c91ede70d854717e11ace194859f2c0623d443f96630d662ed20a8c15117311ace2cf853f8a8e3622010c2110b36167c2c887ad0b3a384c5f58e091c2a317439c87b7034208643ca8d1b0d660c8c1948d85074a00841c6853f10ea1bfc47b46b38432167c2ce859b1c1206842c8829d055a35341d396b9292605b4b4a42a5909a08442cd859f04061acc7098b43295a0254036859b0b3e0ca41528d848d67213404a806d0422167c101890f165604f40c883290d6635ba487c84d0422167c10188631b6604f42c5858913b6064462083291ac20e3458f4863810a0252426c1e10b3e33a23fbc24b012a07843cf859b0b3e1eb43b08ccd19aa339c2c58589182633acb0188f510fe1fdc397842b1df11fde0f0859f0652598c65e4761812a1e7c3d686d10ec1104697183ce849710e42cf859d1c1507de04a879f0b3e1eb42ce85a114223b9c208886303ee259c24c984b0a163c2c393824b1f123d747b68f831efe1c0c2918dd91c1a10e46f947238b36167c2d087231bdd092e125879f14221eb4773809503ee612c3938f0b0932166c2d087f7109a1c0cb3e484d9dce025428584111422243c7b4424b84960a340fb424b9dce02540fb984b08223d8c2d0859d12ce3dcc2528f0b14223e8c24c879f0f5a1c9c2cd8e85049637346e8870526c635b20fbcf05012a09a40fb884d1dce28443cf87ad1e161c9c38183d91b8907de4a381f71dce21342408095082228442cf85a11ed23dec29184a51be1251e773850b1dfd07de773884d10c628447c48f871f0617bc0fb850b1efd07de5088ee710c63e24346849b1cfa02542088f5d0a46146475880f7006e07dc27d484d9dce218c04a841114225344785884d128e3e247ae8f8712be3dfc48dc5eb1235257e2858ee6928f2134773809529a21e7c50887ad0e4e3c2c208859b0b4259f43818f691f52574c7bd956d19f2243e2918f96909b3b9c04a94d11e1656544318411142216742d0850b1f463d8c7c68f9f1f060efc34695d31ee6558c93b84571e4e3a1431f884c90c702542cd85a1091a55fa426ce9d121e55023e7c329129232f23b0c72b04d61c9a388c1e10e211c8e2cf85a10ec103e63068826812b03e4749851b01f23a4c71e8f05012a078478b89d50e0e27ca07cce3d1e0a045407c87230a1a54645078f168e4738f404a8f0502fa03e43918f0b1dce00cc08a81e11dfe282407b937d109a20242dc89f92b9d03e671e80331e0a02540be81e10a163bfca5888091016223c45e87e711a63fac07c87ce8f4f2754bb4472383c23b9c2f6937d1dfe1434a8c8f17129e3b52380c1e126fa3dfc28695191f12253c794443d8bda542a1a8c883255a3b1c1418ed0812b025478242a984ce10ca125c59d0b4211cc2338f9f12ce3dca105c48d09d5025604a8e3c83ef03dc34681e10b36167446388bd1022248409092c70d725dcc0dd8a690ea2257a04acedb0e46092c15481f70e021c8c15483510b3e02545f781751d25025639182a906a207843d3859b041616742d087cf141a3c5c7498ee70a1a1b5c17982e902ea571c1de8eff13f228246018ee106ea3b545f38bf717f626ec9ab80511012202c3dc942717560d642f685f10f96223caab87e7034a3c2c3ad843d143a02544a341f784961f3c76d824b0e460aa40fb85450e02166c1a88541135616745f985a117c626bc36f81e10f4e082c5068f171d263b9c28686d705e60ba4ae38eff13f228245fe8ee106ea3b549ab80511012202c3db8ba706b2)))) (q (q (ReplayFast.packedGroup 6 0x80c085851e98db0bb44964c5f87b2043a62ac4050059314e8b38175212930f642a802d04060642611ccd926c632e25fbd03d08ce45825f7d16b206a11b48ac4beba0d651325f4cda12732357a5f3c6110df52f7e2728b6e97a72f4c5e68b9506662eba5edc6ed02cd2f4ea998331067a34324e6cbb92eb636424cbcebf139a265c5d849cd939a395a53fc6f3278129e653f8a78978b1bcc1934bc385e60d520c6c201041e06325d3c5030a712de65bc8c8d192d2e965288bfe973317ccba891808ed717dc3b5871097130de43a38a8496cb17dc35886da96bf06846954b538f561e743954b478e8e1d2c4d14b21b0b24b4257cc7af041e14f24c9c65f13252bc6098802c95d71d1c1bc4abb8f462aea573c98b0e4d2b363d7820f2ebe3c0255dc65f0de52ae63a69648956f19343a74ab58dd6095a534c01b14d12ace01084169043046c4104ab18896132a557ccc10d5e3642555d367155346cc9624aa780421052552c3510c312a8e0ba8ffe95431bcc0fb4a9f8f460da41914a9da24e43fc169908a953725bc0c744a5a23a4464252911a95334bb414f4a97822600b2545ca8b1b252a56327874703452a4e9f486f503452a3e84c96a922f52a36235915e95172efc2a18d8a9513100c3104225844a2b0a543c6a5021614040b34a858e96068a540c5212a9129265248fc302ee405a53fd01b1f5605dc7db4a79a0363ec24e6c9cd14f129f686190c494f740748118469203d29e619a8d00940320ec20946f38dee1bcc0d1427584ea280232cc65903ed29d626c8b3a94e3145c3964a6d8f7a36fa535c71b0e4207da534c02302cd299e81c8177203129968a487032289298e0d0835c93d327a46b24a5f8d421d3a523ccff065e35a2522ca4702fa291252ec09f01b929365268a5d24661c1c9174a5d8e0a1c2c9184a5b845a07a252ccc7706622df252ac0390879293e4c58728949b478c8ef870323b928fe33590628aa728fc3d1855294970b5c67a4a4982fa05cc8664a479f7a05dc8024a4582e642e2521cff7215a4772520c243050e164418d864d034528fe36587c30f0528f60ee81d303c128ee0ba97b10e6e223400587ef122928e6234912c9417282c84a4a37856600b251ac5fd091e533a15dc2bb034502c638180b12f5d28c624892ba8f1b01443048bd28abb59744b9452d85b244e2295c107005907c647688e911962374295852d0f1a07c42ae4a2fa07a17a481d4a2baab60afc0ae8a089453215496c4a2795f22ca41998b0a944b144429c4a23866633d250fd86319e92876054802c942309e432f4a0f85b245ea506c10902cd282e16c916c81e35324b4280f09413134c19286110c79281e9bc84fa93f3179429c49f391ae15224f7c7af0f421caa4f0c40f0279167e05280a10b3d277e1b3836b052127762c882c093b7148c07b868d29fa278a4ecc1b313ab06bc016496d8086060c0c3870112da031c0e683b493a317d48dc49cd86620cf468a49cb875e05640f049c5804606d4964856e93832734b1c49bb86a61f1c11886ef02b25f94505872e9373401c0739228935f272c84649ab93265a924bbc44f0e926134267496d803e1c040218127018d019625b936680c3019403081e092cb00d423889de8fd301d43f480b892bf17ac94349598be64e0a4a3c2d32c15247648e931b2bf9028e05181e092470d4c0c9484d868225da425c84b109a243e0be886382ea422a426cfcb02ee3eea425d76d1fb1008601089d0907700844dc47f7804225923e7c0212fe51ede010969c8c9b008432647b38042517a3d6c02130c91e9e01090488f3f0084c1f476180425fba391c0212bc91c4601097d28e030084b6f46b380425fc2358c0212fd9186601092668b430084bfc459f80424b322cec0212bf1166e01095608b2300849f0410b8042042a256c02112d912ae01093e2876b0084983435180421862152c0211095092e01092bc842b0084967421180424ae2101c021256107de01087b283c3008410a4151843a0dfc1da413d93161caa07cd10d060e4382065c021039a589a04ac5eb12461ae2010c5a1012a07dc1e680f9027a02ac065962100421984749850f02a1008678885a1012a03e409e80cb2c4207dc0108471007216744b38eed1e0a276477983d10a4602342528883111e4ab41f985bd088504f673780f903ee04f42f885f31d26078c78895851e2d04f60fb82031e1603e409e83cf111223fc4ec8e9303c23c1428d8f170d1a536a101c5a1012a5884ab4802103ee04f47768ef3079e12941a8415184c6278207cc0f903ee00ec1e8813d804207dc231846f0b3a168478889671de503e607c813d110a1f440fb8f0b2b2a17b4313413d9106223c78b850d1dfe3c142d080952c423bb44f1820281f3054444287d1027a3bb40fb85f311060ef404a89d504223c444e282631d9a08dc07c4211911e008404a859d0b42259c77995a50407098c7664151910a1f440fb80951e16565499b870504ca3b6a09ec1f70be60254abc805f140e180c78586290e063c12010cf05012a1e7c3d681510042148c12584ab027a14346e9850f012a10ac108859b0b3e080c358413d854a025421581f71d0200e42568eb703ee02540f0879f0f5a146c7cb813d0dfa1cac97c818b0d1e27bc388413d83c2166c2cf9473027a2772256c095085608442cd859f0406) (q (ReplayFast.packedGroup 6 0x1bcc19040d181a2153a714c6570cb6092a70acdfd058927ce444870313e51af671485451c291ade35e85b90d6d3ffe26f97e095e305145784fe987c200b27f3d36708613f0e08683769f7b44cc16b917a9f7337f41614c2585824bb4c2b49cd984a27327dbc975098d3ed63cf82c50b9a5cda7c1d025037e4212712c3b92e1e38926a8d7411aed33ce5d68d570a863542658ccb1070233ca6a3c37d0716351a6ccc471241934c67c18d31070e3662625cc4b1ad60e3c6174fab81ea03dc8e54fa9840e0dda61fcda71abe0e3461f4d55870235526e1cda126c6357a625c38b0712312a6c9cab9050235224dac9b51b8534b669683851b25334ea5497cf19a518b6291862c9f47350c6b983811bd13e7e6b88d41070237925f1cbe304e9360632698509adf36046408d8d279234c268acd6f176215146ba4c119a2a416a323c647197230441c68cdc9f372b1c596854316553e5e18a836703c13e4e173875c9f1b452416891029b0b19b46c24f89a20645047c3d0ef096244f24d7d869135d191e3238d77071e30c2323c3890c8d308e5c38cd519b2150c61141ad835a07a2795d6151e553e1688794b322e13e0e6158c3a9f0338443e4864c9eff1b640d14e8d8d8e068a5dacbb50a822ef2224c3ff0892068a0efc2051d1907560ef81d503c13df68da8ace9ef71ebc3d0872695771eac55d4f738b924dea7b6cb571c4e135c7024f6b80764e027b4c02d1bfb04246fe4f6395121d024d0c7c713413d7637787269e2f594487e4a7d9e2e103a53dca7b14fa11b423a90bc9ea333c45c6854319d13d3e3268f289e9b195422b4f49999e040465b4f3dae221a6464bc10d0212325c15f4f3797b2375c2a28de69e5f46dc3bd95029e5744fc92c90348e531f0c3944f298d92384232cd65d0d61195632a86589b9f373c6f04f27aa0638426e7cb2f09ae373a671caf309aa338a791c2d122113c7e19e96ca9e3b041cba74f178cb6195c5354f11875e1bbc3264f0b8b925492754c7211d511d869d18760949f19c45274f058842149257ccaf915252a861d78aa09b0b19c46c2474989c2116222dd6e108b611643a48a6a9dff214c28f4ef9ad4e56e277bc5bf13cd3bce01b902e99cb00e46724eed8f461e643934ee19dc253e2773d54d1a9253e2770cd492ab9349e1c68d269b0b1f0c6c24cfb847e0444a6a82770059307e67d837f183d3b6e10081e89dab132c7d04ed198b22b7c26b8c629d9b25d4266419b8f7e066a764c6f313113b1642e831e9d7f37ac6ba838d18a13af66278de9071a35ca75bc5db30593ac65638b310a8a2caa757c51f0ae21422756d103211e0b3c8944ea98e3619342074ea58a3e0c0408882a70a113a7688d902b08d6445a74cc47522f13a4e15683729d1b07f40f4419b867a066a2f1c2d10bc513ce10e84f2932303ec4c8491d807624726f7c33d1bdd3a1601c94168ebb176c3ae42b58e8e0ad2740c21f253925de34189769cfb1a64ae44e7b8912600251ac427146939d6041807d1ce3007c016435184860d42737c0332601383e2f98e0e89e716542794e57a9b250ca72ac3a92da937be2a292b692ff09044bf4971ad7a25c26e8cdef09ae37442a38bd09bdf2b1c2a38b3097c7135426c946117c615146f74a3f88c228fa726ce4d08de57ea726d1f308c647ea15dc1af0575199623786649c671cf44294c65a39235d25e0ca0b2239117e250857708bd07b617f81ed060520866648da71b4a30fc5e08d9f0432208260acc651c660e2c1c68c149c8f0c8cb5e885c914f03ec0938a5a88ef11dc45385a89c7b5c0461d4e37a386445a719ccc1071e30da632cc651b260e2467945658b1e159428f4aaf955e364a5d0c50f0add2626b5e8988878b2edc5d08bb916ea0f145d94e2f98de32ac65f8cc1078a32ea716c3992536588a530c3371799291e523832b2dd9198e96a866293332984b8e89989c3752bc1958337172938368f091d908de474a15dc0fb05760dda6fec10d03c10ad615a8372983b008c0d98e98981f30746074dfb835e0dc26fcc2b306e1307660e8c489be70d3c1d04dd984460e2c5a0456b8ad625525a0c7bb168105466228dc11aca34dc3df81509ba74fec0e44dbdabce44ca699d03908da457215dc27905760dd22b5c56b0b1d175e2eb8caa86230c446994db5a9f25acc9a44db38bca14ea69dc37f1a753096b3c8bae983b30946258b9b183936be6d78fb508d23ee26d7c47508d6403a6d5cd2918620e1c6bb4da9981e32dc1c68cd295272a4c0fb4d9793165ef26c5d10922ca456487a84b1225d36164c58ae70ece07da55bc0a508b106b60d68ab69adb04b409f802c956f08244aa81ab156d264e913905508ea482209cc7a3132504a609c81290059356e237847320a119962f897a50cc90d4614383509a9f17ac3c64d4d8baa346c2b5802d035e4c62695c2050152217268fc377035e27741b94d1b836a06cc3a74327875e217401681e1021a0c9a423c5170859035e06b884699974e34665902e9a2b119c90d4d0d860251941624cf982b617f4977818e99db10ccb7e4ce78036105a654cd9d195236923b0c7612fee068a52aca552055339601d901899bf1a3c04a4ba78dea18820afc15f174d2a2637a8a8899974e34bce4cb58bfa533a654c5411b41325e1d681e098ef019c0ad8416905b182441695068217) (ReplayFast.packedGroup 6 0x30bc8979035037e05423b0c66d0ce203ec1d682b526ba52444d482e7040a20ec3b08ea482a346e40a88949139927ae13380b1150508461338259016219b433a867104ca0a2c142828d065247bc2bc858d0eda1ddc676835513d608444b38ca91996370a654c0fb19a2453c665850f030a2c0465449eb8b1a03ec1948cd128ae46ec8a781150a1e06145808ca91996577499c96d902a108468b38ef501f6084438b90a8842303ec4f5914f025604ec18782112bba332c6544ced8eee03ec1d786f3049246a46d691f312ce33b49218dc2a35346eca3996fd0812529a719ce932b1e3c8a494c4cd01b25c92058c66d0cea099414580fb0162099c2c0892920cd355e4ba84e8925346a427740b18b02355c268867504ca0a2c07d8285051a0ca43bb826709de13ac21891a9097a12dc1fe89a901621d7446f859081631a243a88f89016224a477186b31c653e2672a8cb918ca452a72ac9491bc102c68a597871f1a4624168910f01623f226abc581058e19d43a88265051603ec142828d04ce0d3427784eb086246a41fe84b713521a247c983011caa143c6ab4e55858e0c0428789291c673e24bc34929ad36462435d892911162884bd78fac9aaf043c2584d059c664a6a61dcdfd0f3d306e9b18cf096275c544414b1196224904400d6f1100204042d288ed11de21844019877016630ec60d967f16c12006b78880101da02cc6ab8c3690032004401886110f638946828d912cfe2ee2588cb0502022bdc58c8b111626395456c4b05962a2c1456e52098f3a1882258c4b12265385e4c1818e8dcf5c2c69286e71c2d2e9e2048ba6a15325d45494d3786a226a265ed5dd21512c0687b853a91cb2c04af48d3683e323949b185a7197a07c465f52079a763f32902c949198500ae015905e9e473c8c89741db83b607440f051f38eda1eb441d8686a3df099c21a4d458c221eb2628cd4518a20e1c6f551eb9f9a34ec86a91352a5a44a28f3d02701ce3f1a8f0c0a90bc9477e78594d32185472e9d4802ca3930e041d951c3977a300c1c68b6ca377359c9b18dbea37305448dad3631acd46ce2758a1d880212fc25b8a1ca313462481f51b181ce38e28d7c7c923493d8e35093f086df07841b78fb892cb022c4b24d6b8f4a3d8a6abd36318c52c169b1837f160934ee81680e7225d34b6466852e998334ec6b54cb1996234b41c5837d1aad2e0e3cd91aa97032e045c88381170532c66588cc0a35310d48d48430a3571e8c3d58a92a3530ffc27551a7973e0b040aa818ea34b19bc20196730b2200628d0cfdf05a23f2259bc3ab166d339e5798c1719ee32cc10d8ce6a33f426c16d917e896345bc87c915d09624432510d69b14414676381903aa337124c2775195a25a3b1c8765157a1ce56048ab5193a55e5cea8c5c83b1351462623591628acb51b42b2802d01b207826a6c0fb06e60dc46a68a94a2eb530405d808d232533ce6728eac87070e3c1c18cf2a2b71c6c7a7514f8a3e4bb44d74f239e4645b28a5d13322f60b4488650f78f461eac3d78a92992f325c16050f1a072450c235915ca19b603466d4e939d2644ba862c73513ba26ba749d16d05b6425261fcf6d2cb20e3c7684be9987e2fa2651c0a706da09fa637c74b1d250cee6378c8106762dd241fcca3107d430e3a2856ea17b00d4028961aa17711bc2329206a17308a456c506b80a2182483550b7819e12d2852c7bd2c321c363de870ca01f403c16c82cd2149403e85d82cb234d12ae2559051201d42d63a08782a15f00840f0809f005932de1cd8cb695b72c34599838d15b542b637993b0937f3a241b88207137d32de09a883e8ccf58cc3334ca3818202f442a9346948f291c65140a3813e028a651ccf519460ccc65b500f8956403a855c1070e45386e376872e99ff2ab49e94ce781664ee20f7c8e119cd036e0f784150036036cb9284ca865b52bc70d8baf065a33fa854c4bb03c1428e2658fb701b6105283fc47f0f25196e1b6865a881711f42c7416382c6102a83cd209242e11a49134ffb84524a72530d07f2dde298467a4ff988ea41e26d4cff908d23fea205c0db08152b5656a973f15b1312e6258da896bb2d7460d8b61066a30ea83fd7291ad141e601c83f0a0eb19141f84c2f96c630bc62289c1189135c61068d2a97f702840f04b8b971635c45fd8bb89ae30cec19b8d9097af35c45eb8de2971733d4660833d17152fee19c8bfaa0e704bc0e6802100592ff601a8fca97e32fc45fe8541180541be6ba8d710a8e2ec251bd79b146e0dca836d79b06e60acc1bb802d040a081c035506ba67e189a834d50f2d7d419e36186d30345419616294d529d9418606080bd1311416e38080c6a0af413c9828c26a0ab2b5c599505384f25cd2828c2790345393617d941f060504b609682a49b6b2ae42c746638be2198c1ea435d819a0d72698c2811b69309e72691eb2f46479a5efc5f112c92efe61384e50a8e30aa272c4e517be2efc1bf8bac985730ac69850498a32064a27fc4ff0a623d327fec46d23dd1d3e7fe8175215d196e32d874ea08737f4160450582b62a4c3b087ab0a0a41927decfbd2241408e63b8430930b011c4c247f7847e1fda810c201041e065280fc1ff2709407609d8982a03716740d150178de60c92807d3db03452f8e5f1810ea00f07dc41d86fa80c3006c0dc8060a007))) (q (ReplayFast.packedGroup 6 0x267c2644def83fe16ca617cc2f06211d1e1bb8747058122ee85981752001137603a88bb09b932465868b311bde2caa646c1d720e52de65d38edc96ef2de46468b7716f932365bc8c8d192125a64b496589e9f3adc5f38d809d530af435083769d4b018c06e44c189821a1a72ac54119d138f6260842e9b171d9c3b887108d6716443598f231b15373eb258de0870f0e1c66a4dc3a4d2368a5cdd10f226a0b448bf41118222616a5a6cd4117363792583cd6b1525024e56f8b4d168a024c5834b778a82151c5bb4a9b84622a6a015c02b241d355627184349a5716b4326972e9a4f07fc092415182a210d2686d0a7296642fa676c03500763eea0dac1b51e690a9e153858e998302f4060802c98cb02f40608c64825b090c143812c98cb08b409389d6985f010cb5f95a7020a0dc2557c101162d29d66e78a75155d304e2e790b8978b540c5e283549817081c0ff81e8975b10d425f843095df5d2c4b3d2ed0a3d08461088434861f0c3c20084b72e4225ba3edce5518c91d963819014842308442184501a642512a1c3cc1301662bba058c26701610dbe18a831706de25540f041338fb633041c38d26816302c428082650eca10d4099858314411d96280813301621d943e3858312ce1b445d3915b09c6312a5d3c3ad0621259e09987650a0202c41458285069e1f1c39386ef0e6a3bb47bd85831a3e0c423b2c1330afe1d941458285016204cc280896705d2160c7088a8ba56630a24b3d44b1d6e4c842718cd28ecb04cc2bf81330162140414685830ae22a2c4b38765151b3654633838d1c551d963b28ebc95171384510438786ae0e1c3ed4a219ace371c1c68c46943f5b9471e47658eca40ec54691448ecb43c4381871ba3124522280c26702661d943e3828b0a021c6c76e857f1e9d1d9613381330afe02c4132828b1d6e1404a2582f5058e44d4286913322523f3484691310bda05d49be450185160a3489a8259205a435489481d10c1256c4510437da26a07468998703227105462708fe682670994099826702a210d41a4834f01620a1414581d11896334c1d68a3327e21e643d2864f13ba162c8db8f1c83a30994099826702a210d41458259225e36b4146902d1dba0d3c1a48cd10dfa03ec14281d108c21d9424386031d523bb439a914f0a02132c7d4943683a307446d141adac3e0df41c58bac82a3466c099834f01620a2c14681510e421c6c35f8a1f04021ec41d68edd0622146c0d64a1f82660544390849322b51d9689a91291fea3f320a8c26704ca10c4099835306920d3c12c80b105160a141468eed0eca124c0a840958c1202521c2c38506fa2a2a0a8c4d106523adc2758151229e23969028cf082a3100407d8b9f02a20dcc188476589261d92280c50122951d9621884d11d6e13ac1fe84b70eca33c489993992f0e5e5a3b2d14f173e452cbc38501a26a435430485008e670b3c84a45d78616472a188c5d71816245c18845d7922e175c60541b5a39a4d9a0a8c141025e263450e4133816209941458285051a0ca40da8c2f0266099c0a8858b04b20d3433980fb23d65ecc3b28dad18520ad400c8975174e51cc8da4565a9323f320a8c28b026606d4133858b185e02c4132828d04b2312c8f5413382660b1c0588f0b1d6e30bc0da828b01f60a1414681511c220ba445c92b30a1a362c6e38da31ace15941c088e482a3287c6768133016230bc0da828505160a341948eb70cc205440a1857b034e0c0428f821703fe13c4a6a93f10e661e943b28dc7163a368c6b387bb09960ee421b887d10e615646db84d916451d966b389491b7d0546b78858f0e7a05444728dc70eca359a676c3410265287e1a68133816230bc0da828b051a04cc1aa832923763adca2589cd28e6287c962850f1d26371c6d1838b0ac904ce0588eb7289630bc0da828505160a343308347026604dc52d822d040e08240d58fb9181f26bc66841338652163c39e8da3026638cc66841339b8e359ca2b980d181e1abc0994ca99392133a61fc409286530be24984ef036b06d460dc26523dd26fe1b88205137d2cee5fc81791a452abeb9c8b3a95074d8ca778b0c92cb17cc4b249699eda517461f86af227115ae26c9363162d159681681d188e244a20dac4930162099c132828505160a3427581b5068207421c1cd551b1d07c66b981011bc1074675b8f0b0f9203ec21883fd0df607440248ea50a1a0ba47c08209041e044c50e41d1897a04c40a281430ad628720dac0b11d6e099c132828505160a34a2584eb01f60ca421883eb097e12dc20083fd036a0d541d781d10092147c69584f1070615ec4c88853042e26bc4b4917b183607c45574383846615920e8c3fd096e12f426880fb0a1e0e0c0e88141025e28721c1c7c90b1e1cf48558f890706452c258438392d25e1c1c18c0a836b03ec0da80492646147c52d946d143906d6200812b026e25bc09d8a1d036a163a1e2c9491ade151c1e241a7834e34324f5ca510f7238aa4e4c0d91391140689a912922723f343818ff484231934bc481f68163099c14580fb0cda19c46cb877b0b02099c12c866d0cea19c414580fb065208441a689eb01622c743b68777237651cc87b8501135225d45d3476181f60eb415a918b20d902c64f58211069a0d04058828b050a0a34194858d0eda1ddc3b081508a033e4c28086a482a3) (q (ReplayFast.packedGroup 6 0xc0414e90650f3616cc10b8c2919fe1d841b08ddd1bd24f442ad8d7486c337c426a8d191c0a352c1b08c588ec32d5c3b08b16834b06941db8b16834b21e443b88cb120206946ee9445166506966f8852f168901de2fe8eb707d63c2cb9b84d10906198428c857106020a74162801d082e132c0648c29034a47f43ed80771b2a156e2b581d1182101de03b83a50ab621e443e8861103e25546108d53294a343c0fc495590f22184465852f2cfe34723edd1fd14c61d8458c8aff15b20d8457b4761a7a24f4c39d8b02834b1f6c3b081a48fb72b245608ad315862b2c55e815309e51d9660f887910c259fa2b5cd01186235dc1b08d28821b0d34086435d802a011c6ae410d81620f640868265054e02c400f82850a320f842fe86770c9e0a2c12c835d146e1014836435d98520d74897841902bd043605885fd054e024c142828b021a0d3c2b54761955a086c5b046ab95a62b0c1c68abc8ad719dc959829d27b6066475b8c6f173e0eb4785832904ce099437d8d2b225e2a342b581a6821b0d3c145876106020a9c12c826506823adc78580930b460a2c05885fd29aa0b1437d8023003a04240868c29225e106427085af1a5603744ad8f011d423d047248f3f00aa1aaa2b5c56b22ce05d43b290128ad7431c865870321910d761808eb706820b120d3cbbb155a069a0d2c1a717ea06945d442a78b02024a0d3cbed173a2dec1ae8ace812702c404982a7034d141e10987b10995069e058809316921d841458e93034e3342260c2671b2d069e0588093034e0a9e24c8dc2834f0d3c05880931692459c194834d139a2524bc54093850a0a2c14680b10bfa024c24181a70a0e0a9c1ec97370cee193c26093f10ec2302c0ef850b0af6132c9548a751d260ca41a9856a8ec31464058456b98460ca467889491c5d1306058809307b20f841538507050a0a2c2fe86770c9e3adc24191cb0b1e1cf4188912e854f069c058809309060a2c14685fd091e109420c84c12e6e3bb42678519054d141e1a781a68983123c275447787fe1a1426343c5835202a21c1c64f075a4acc2608d1e86cb0c447198382834f024c058848305160a342fe84990a325c64b9b864f054e304c2658a75034d0a9e1038c0b2e09069e04980b10932099cb8c864f1d6e17f4b9b851909060a14145828d0652069c1f082a718164fc42bd8c131d26132c67a970f236a32c44a48cc719722ba46558cbf197608a439d8364854f1f242c782a72372364c4d78311070746d467a41a7812602c424c82672e32193c75b85fd2e6e14643e48483050a0a2c1468329058e0c0423b82a718165f5c60984cb0982069ca6a857b045a46248978fa3078a0e0a260c3af062e1932153c58f054e5c0c18b895488ef146418097190c9e126475b85fd2e6e120c780864d062e0a9c6058c1322cd0a9e28382a68127099c336801f016217f43bb8ae70eda1ddc058851904ce09943368675050a0a2c146801f0bfa11dc219856b0ec2515c8668a75135e0ff41ff86a303461f6cbd493230b224ce452d84c12dc6430c899809316a220043819134900326e482f4093a8ae373c26c80928fb7096400f835510022a823b0c26704ca3a4c67a91b50ec24c8c99c8a5b2dc51d8612c83551cae1f6a2b5c26504ce11dc21980b10a320964336867505160ca41a0834d06021d84b3987db2cb616342b594572de22a0c7128d8e95075bc4b878b3b10f115ae2b58a828fb7596c8b347618eee19b400f80b10bfa1d84583820f29ae2c023b0cff50f5a596c78044778eda1ddc058851904ca19b433a828505160a3400f85fd0cc20ca426884eb08321d8455797a9068e4c8c9d9933914b611dc3d584b928620f8470b82172dc644cc3ed8af916a2363c7128c63139e21f257cc9491b0e365223bc4d1003e0f3457c87cf182626bc7c4843708ee33c2557c4eb04b2007c1aa914b154225d4400d6c30b1a596cb7191328ec302c420c867509d6134428c825904ca19b4142828b003e17f41948341069a0c0414e87610f561a144ba86a3056a14dc2c6965b03e22abc64a8801160a44ca557caaf1622200606688009623040463f4761853a02c420c84d10eda1ddc3368675003e17f41948af907c216342bc87610466596c7808c3b01922c448994b49891e13ba57ec4e11a4e132a531cae115fa2d3c5318b48a3d73114620854316c5472e00f8507139229d28dcc507195146d691192250e0648a285fd3b32f52120c2fe8c130462527437d8d2a982742fc277447788ee2524b878d9488ef11dc4a48c12939327248d5c9750995380e27889c69be32d5426a8e02968b2d1426a8df099ff30045d48bbb0e7633fa193d3db256607ec10381b3062e01ac19351a98a6e14e48c5c79b2cc9018600e8243050e15c42d78060a31346248b685eb22d146268c49035006e42528c4d12f206a42548b2936d22d9456e118818e99c7338c66d514b883250ca654c01f083232a427550bf8832149277ccf1d1df142e63e291c6a15744d46799129215644aa50dc03f1435335667a8cd50a8a2e1a074c0b301d142ce381895ea157181ca0950a9862e0da40fb4e279c4e13645ab50a793921332839c3ad057940560d890c2a003017c21095ee956300b44e48ab0834f0e6c0d34ff58c364fda7f3d029296640da7d4c277056639d27b6c79b2356186c47144c99392) (ReplayFast.packedGroup 6 0x3c2c3ff826d050a3cd412b843308620074bda82c1256601823ffc07706063adc785863930a2193c32982bb25661e1e188911485770b0415d82be81d310c421a84e1082d00ae074802b00ee080c2c08a1313ee0414142826906e2206a074c519005601f4036811500ee080c2c0801f05f6041c578850f04d20a3407482ad258a30a452689b881d72d544ad8c6681d3080c03b857105f6160475b82c52f361e8c0748d7b09c203ac897902d0f0e265c88a478788e220848e940eb81d6265c89091bd1d7d03ae0788e3681d349c4b9080c903fe08342d9853b09a203ac526913316aa319c0748f3681d73af474e8af516ba2084075821b0ffe49140e181a10f0e36341c68e228057080c0158a1500ee160475b8f0b0a32143c4578431086a138420b92c52c5224f413648af840600ac2878519142a41a403b85811d6e3c2c00f985112e627443278653115e1e6c2d6842f12864b1420b84cb04ba50724a1d629171e0dcc18891d92322478c7fb91d312ca4112457c58113a2080c015850f0a3241a403b8943258a287c4be88ae943f3a74bc3871b88260b5c38d49ff9ae20c7a4a1d8510ca6193c4e8850f0a323adcb148b8f06e60c44796919923b6478c8eb91d3208a3d3c34780ff1502250a410caf501662d72015c02b0f3601dc10185811d6e3c2c00f85ad0a3210d4217985113a2194c41095eb139a105c4708af0939b0974b3448218f3a1e6c726927127b64efc2878205040e14ec26589c91042470c75f904713fe37c40be8fd4939344cc6658f3690433af482389ff15ea2d7438386ab20f900ae03b8519005609b4218815125d63cd2015c51900ee0bec083829d0b023adca91811504063c2c330801f0c7236044b989d10056085c0fd85af09563ed437c828d1042319c6ac96b91c5520864109047115f3cdc8904821999635cc457833d19fd00ae2c089d1003e3adc4b980772a46360431c851905f6080c78585b3083e143c0a28821060a0ab452086f9063a416c316802b185626e66338b55205a44cc4adc0b31e6d18b688f90d3224218b488c402b805622bc4aacf37226522be272833d1b5500ae614802a904361443278eb72a4639347a7979b13f100ae899870700551f6e118843509c21f6a400d26b1d12200240dd26b10030c445268cf48fb7408c0ca4203ab6a021411885811d6e01dc0c9901f20424c7410196d705821f6c3cc83750622021480f90210326080c75b82c1032a007c9358cf5149a18e4c2894d30ca60a3480e47db9d6e56d478580852c021bec118819520421934b158f4f2e32408a3b0d20323ba0b6c85846e3a126119c80c455b8c66094c1364413882633d2260c33b067a2dc2209ccc3067a2e321c1cdfd05790d7689996ab21310a9eb39853683a3100c29b40778126160c03b41a7856a0acc4e4410dae8e2b5c584837f15c101de0588499016201dc2fe83e9002a4bbc049828b021a1f1c0d386771d6e3c441a782c1181d069e05885fd003e19b4260410d816201dc2fe94cf25de024c142828b04ce0a9c2c084832e6e19dc7858eb7021a08c467c818f26465ea49d98aa702b2133c8d390bf034d043605885fd0516024c03b92ef07d2005415385811d6e3c2c33b97370906099c0088285051a0d5412c81d109a204348c794330586104ca1493da821b312c268801f2146069c161873d2266043441041d1854e0d5405885fd0516024c03b92ef07d200542c0848300220a140e8835c86c3287c67a435d9d6e3c2c33b9737082a334474989af09d20b0c267820727b50d0ebdf8354854f02c403b85fd07d2533c97780930516160433b8eb70c9e0d741a19323054d0d7604980770b0215c43308a211b8e2f2c8fe8d6727a236e2193cc0116d60e345dd42a7a0a60d7203bc0b107b201da086c10d20be119c90f41a7a56626bc671836480ef0a341428077003e02c4153848307c2260c04982650a32456a03bc2a71d6e02c42fe86772e6e01dc04982850516069c3e38f1107060afc28c89af19ee336c60b857119de2bcc40d8cc2834f02c403b8355034e074628592c4834f0a1403b8355051a007c05882a709060ca4145809304b20f846b882651e16099c2fe86770c9e3adc33085190ae2069c1938361225e156c15d89c91e6e30440e88df08ab744bc2ad86e30ec23ac468a8801155a2d0435794268ec344bc608920703a2509c5688dd916311b8e70c86e310021d845ee85451bd51d8660887031c551b8e5708b1b15a61b8c5ac455b99ea339c66a43619d6e19dc00f831115aa191c95982b713921aac7498cf506c25b9c661436199d615145c84327a266007c1888ad50c8e4acc15b89c90d56459a0d3c519075e17f433b801f0cc210646958327062e26bc66d8ce719e901de1a68076834b37a426a8e04821b37c43818c1080ef02c41ec810d09a202c4153848301260a14145828d003e17f433083292e6e19dc32780770e7a31bc9ed92b32f3606640fd8207053a04942d984cb04ca099c3da879b08660f8428583eb1b66156c0d281a71e6e40140739058834f13540d38e051afe37dc8fe93d0834b156c1b08ac723fa06921b0c361159d156e2ad8ebd0d5713547028c59071a35fa2adc6ab15b60d866f88b450a8a4574233903880ef0d3c1a082a704ce04342688265086602c475b848301260a2c1468661065201dc2b88519115e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xad45df9139205a3f3488a912f01ce4ad24a1c0f12241104e015857f00ee0a1401586730cde19d424f84990926121c00f87c90826250c041826904b610b42c5895b177e44545c789659ae2405a4adc08300fa19cc337867509320eb46a68a13234a3be24a1c02b093201dc20982850cea127c2498435085e18cc2c58b7912862efc88a902d225e2afc0738fcc9287007c015867300ee104c33a87c9152a0dcc8d2965a88273ef42099120922f2a549f848af94b23202432c401214d20fe2ad82b100312086102820d23c1206e00995ac90030504097802c8fff0b047e182be845f08bc4c84787818601223b0c49300551a76bd4869c864735c4191471b8a6a0782371d4ef162d1a8e0bb817d1f811a769918431293a2aca329c24304d900ae03b802a86cb08448b6913f206a459401c9776853f35c44c0402b86ca0a7c0a1802a86cb0c0c14fc077053d0a96121828705490a7e01586530056160c34e86a3053e0d9401590cd0dc6619c67846e3850a33d475b8a332c52143c9628a5322411a8e34e84128983130467a469d80560d9475b829f0b0649acb14850f258a596c7de429f8056160c14f466199ba32e41c08cae853f101c67a829f0bea104c4324407880e14b6330852d2119198616b82d5213d101e88a912705b6422a14fc02b051a302c1b294d32e6e0a7c60984cb14ea101c209911c853f00ac14283650cee193c9f8973729a60a346058f0b03761f243308cf5219a104c88e8f05219a007c88e84eb053e133c13683fd1e6a290452991a32162480c48e91e88cc33adc9358f1d0585194e00f828d026e08b441f935328de1936040807b005918863cd90f68adf2e2c55f84d912f912ae01c958a870f02149e543658b1a00aa185d11d22da0b5c897429f89d6095620f84ce842347dc8fc87070e1649720d8c07d04a2058418540938de6068c4ba863304a60ffc310402b853e0954015809304223ef40d884072f3e596a0d8c2110056024c0d8825524d6284c2ad829f1f7a0e1c75b958f050a0d921c3c01f13525a7cb2d431d84524fb214fc211010a498c12a802b012649ac083828d050a4c7414f86390bfa04ec329429f8422021493182550056024c93581070ab60a34142931d003e06c414f866d215a09741c3429f9d6e1f24b9b84ab2b1d0956015809303620a3412a841319e2433414f8cdb020241346068ae8853f33c467a8547171909560158093010a064c108802b012606c46788cf5053e44842a0825523790a7e10880850056024c14682850362007c67890cd19ea0a7c18e86390bfa19c4526925708620c4418784ea863b021404990cd003e0a14146829f263a0c74095838782761464329431d850a09748568cc30cda4f6c48b92f6853f021498e87070e161504095813b053e095612e8254853f4334329925d2106452c1c34255acd233a2108c1b10056024c142828d042249ac976831d171e095420387612cb60ff414f4255a4d60c745c7945b2b4e0954b14873d0026011c10282070d3a5c942b784d114ea4e9c823810f224115be88e84eb2586159eb2d9120863b02140c9931d04a908460d8802b219a33c41088b8f240908460d8802b19e233d41428093003e02140c9931d04aa0dc410885670a8233a418e87868acf5b8c8ee421183620842203c4eb14ea2f0218ed3510e2e26a212ad629286e4ce475b421199ea329c1998cc2836300ac04983030a3200ac12a87c9051a0a140498eb72a460c0c17d8107003e101cb6b8233028a084403e825b1cea163c28781b123be159c3d1831d17f615ba2b3c3251ae2159c22896e903ed084617d82ad2dae051475b95230f923c2c108966904da18e4c288d8129a6193c18e801f0b1e143c5d09015040e01ac185841f14ea27245df91668423051475b8107003e09749b4831b0ca62bc43268d1b0421194e00f8431236610d2203c02b04aa0a140498eb706060bec08382c506cb1cf42c742a784ba4da412b42558ce219b401580930606007c142828d028a09541d786c50de626044d48d710af21eb4342882a84ab00ac0498303028a0a14b6b86710cda0bec083801f0e7e03c415394d50d464ce451b8205040e01f4203825500d50a9e119801f0eee4484b2d8b0121ee0814106820f054e4ce461d42b782b2080e3798980836733d480796f680c30ebc21a80e90df234aa015c07700560c0c10185811d6e007c03081b3050a0a3415b808304b659a433086530bfa109c2419719083a5cdc6b884c7064a1e6c2d981fb27b60c441b28a4d1be225f488a46619002510473a46538ae23bfa15bc58100ee00ac18181b300c20a14785826d04a20adc4d792d119ea03a4526971925660c4215bc061036601dc13682510b02080c0158303051a0ebc00f831b0ca617f424197191a5619343308787056e49c47f4466192fa2afc2098bc10dc657cc16a8d3a8ca73c2c21a80e909c2506c4158653222a3a74323465392fa2afc38d8a4d205a02cc63341b384d21604c28865313a2018403b802b0606080c00f828d04ba06cc190831f0f3607f46b885b3084a01220d9d66930a2194c00f8661056e1cf49ed8eff040e06cc1f0841b12f200b2330c6610622212c67f406180ee00ac18182030b022e3c0308269050a1ffc4d7880119ea39d45268dfb06211ffe75b82c1057e06bc57793db2e31018603b83031d6e) (ReplayFast.packedGroup 6 0x583250dc05f14352b4e56996f324992be602397fc8387086c05981c295ef5d5c6244af587c20122577d3c32f7634d2574c8bd09f12b9e9a28d490b1d2b86a1f83e895b7458c16d909295b33f6c0ba909a8c2f185c83d4ad79ace311c6dc81231b8d275e03381668a133124620854516c5042e28f810b0af628f42f285088cb7164432d81f68fbb1f744eb817514f52b4e303860d23191c9e7d780571fe51bee39a8727108e00749bf469b8a62186c34d86fa95a309ec14847838f3a1e943c14ac9a25a119489b441590761052563d18f291e105a560d77b227d275e6d789d68ef31de43e449eb8ef627aa55ed7132301065e5cc8196956751dc960423d847a01a40164a959bfa2a52558d1a11f990dae1b58382856b4acc15a4aaf86560ce46924aa79caa33d2511ca23194d2a860ad8190953358bc7ee4a95a08659744234a8d8da25a22543d1cf226915a62b48ab695071e6c3d195649503474428447d98be61f62403c85512de064237ac8072c1e1bd49944a6394c645f42f7917e94c717ac2f4918094b300c4a7a42b5856a068a529cea9234d293e86d90e508da4092399d1090e6644ba520ce890621089647d8224942723ec5098221162928ae97883171a91287e6a38d508bc7178c87c4a1391f608945dc49dd9ab627722b6c56d08b127766cc905c93af402c804846d1f65140e01185031b652756a198a989307180c20b44dd81ce13724b4cf8d22512556a4c90e6922f467481f4865ac8a2c5a112c2290449211e83989dc8fff073c0a347f38b1200aa3b8c09701b91d863c087608ecb2ab45b047099b6a0e82359cd832a29018614580608c5f01ec4eb462d965a150459545d78e16504a2b5c79b2411157639d87391a7d1406016850d022512ae1b88e8913a90f160c48043030a04d482d42a584220c2c67a412f825e0a92187c9fd085d0a9ec1c847109550a7e4c5872f0c5e27820dac8210a71018603080eb8162145c03b406180c20f6403080eb083a109c13481b52bb2211c01541b5836a3cbc01541b580c203ac20e8269084e211c4fb40eb80c203ac2938517005503ae00f80eb00563c9c33690670ee218cc13640eb80c2145c4fb406180c219bc280830f0aba17ec1468285003e121cb6b86c70a1a15fc43281a303a206d4041829f2cb6250a030c5010aba1b5c030825d0aba140418796d70bf63c2c142801f01d60a9c4cb91151f46245c75e42a7acd2255c7d1895481d70a3403082690aba0c3c28d85010a1a0974b6b85fb29a60f14182966912ae43c415380eb208e107c31640eb81d65e1a153c5832cb503ae61584e5021a0cf42a28a79016630d2030c55d1c22193c280830f0bf6534c75b828d050a007c030825b00fa020c51b96d70a36143417c829d01d60a9c4cb82c52242445489181090bae160c62884e520aa1c242b587651299175e087906f1f3e14e44a483fd1ba10a9eb3488eb1cea0a9c614895481d75b5c07583c581e23a72075d0f12cd223ac73a82a7185240b489a80eb0e164452153cc0b07890186785826d054e10c47cc93691e1617ec28d806105f20c6c7c04501861e157400f85d70d6614043edc51b0325140600f855d0bf60c3c2eb8675125a19bc35981b504ba400c1428b8f222a162c28046b38cea17ec496866f050a096c801858b010a2e3c2809114836b09b421a843109be06d22ebc55d1e5e0c3e2ae86d1061e020c03e825b0c7652ec00f98471b0a4cac37e855d0bf60a3414285d708c219bc4c584fd0d7e103c30186e508420ffc24389650ffe146c2c58d4d062244bcb2c8cf3226a504c75645d7861e020c03e825b0c7652ec00f98471b0a4cac37e855d0bf60a341428f0b1c223adca69867305764acc2eb858313522bf418884170a365e1c8558cda8baf611c2eb46739ae2134a2ebc5fb29a63c2c00f850d0a3640542c78c0b03be3c149548ed4861f1574368863b04da10c430f855d003e0c3c337840e861f18ecc23826d08623cd44d0861f26d210d4a5d801f1b0a1574146828509d6175c9b280b7061e56322ebc43509d610c41fe84a30bf6534c00f850d0a36498402490150b1e06ec48b86730d663d442eb902d22ea1fcc95691948d67336c2eb91328ce7146c87886731ea10e166588385129234ba339d7870baf212c0d6455d93ee006401580850cea5b3c14689f70032021498e802b0ce619bc8108193050a007c3ed826d10ca5cbc09d858b0afe04ac24387c90056007c4c185d70aba25a435949f78c761cb23edc01f0486097412d828726d21cb421a8431003200ac30f8f350fb619bc3398f6d265e46bc9e047718d861d9c3b88d368a03140418849eb8cda1ddc52740cb8412032a0e8c6f503a1272632e8ca29373168c4f549a98f8e386a295c2410a5526761068a86866b1a645154179866a05e23bac39d1c5904e63d581388ed71dd43b540cb83f6032a2aac21d0aa9264607d899c92f3317ca39441389be104a4adc26d1e6a10ca432c5f5107f18cc0d1441390ca2ac2035c41f00d50a7e379829e86cb101cad3926a834f101cb14926a803300ac2bf807708260c0c1638285005619cc3378675093e12642498487003e162c00c808304d2096c2878365034e25944a180f1177e44520d3c2fb003e255c0d3894301e246f4a2e401980ee0bec0158675093e1264249801f086a20fc31989430032)) (q (ReplayFast.packedGroup 6 0x494221cc341004d070e06781a10872070c40b88ab11ba12cc3c78926881b18e441f44098432086c10e8ac283ff01846d141a78b02370a093c6cd0c6a1cb206cc0d90d0a132c10681ff098e102430d861308ee128c0c78127034e0494256834f0bb2169c14082892f7a0a2c930916b206a43d48ac846d081917661948ccf199a2e142a18f488b4f17642e985c922ce27a46cb89f5071644ba256c685099607fc0d38125024e0ca406c84c70812186c3098477094646ec1a78cd103fe08340c78bcb1b861184bde89b50b1647ac08d838f211a424c14083a106ae24ec843440d811a3b1c49d88a506ae1fecc278df2834f11dc34284c707d6102426580c903fe0364106818f024e0ca40d38db1081a12b446788a704524d8c2d394051199233e5368dc10f8235a2466cd690a5e2eba453cdc11792359429788cd11f512b61948b29158a2c9429787bd119e21fc47d8b0a881b1a1426581ff098e0fac23b85b30f6a2c9c6b38227077221e44658bcb0a5e37120d3d4730b6616042c187b50ae214246d881a71ad215145d741a78b2e0e9455683b910f221d446581a7034215543ef814d179d069e6dd852f178d049e06c8685098e184c30f826c81b31a1426580d9041a07fc263840d08ee17640938041005a021c1329314824f069c2568685098e184c05881270e591eb61458302824f12b40d385c90ba61a1426384cb024e02c43d684770c3e184c10685d9202e07fc10385d50da2146c0c8932b2a3e0b04145837518520cb488a47ad8d0a131c30d86132f81049e34284c7081a11dc25681a7099603642ec87ad2b1200f445381271451250e8b485ed227d1eb634284c7081a11dc26580d903fe081c14587ac895b1a1426580d9041a07fc263840d08ee099425689432b1112b634284c7081a132c0ff8265041a03642568943832217644b744ad88ee172434284c7081a132c0ff80d904ca12b4a6790630c3e184c2e9820d0bb2405c0d385d52886547c0928dc32bb20b044148cda922735cc3dd8de8914f0d4cac444ad8bb212b425047ad914e510c0f441a7834e1a1426580d9041a07fc263840908ee099430f85d30b92176480b896b28e6250a283c40719a112b6020896b010d04a60948302834f15fc0d341298252510a0d3c685098e186c28381a70f5a3c2a0d3c5c908ee1a14263840d18ca132c06c820d03fe081c30f85070bb217542e989131902418c64f8a471436510c25690171992049c08381a70b6642e43cc85e0948f1a1426581ff1226327c23b84c70c3e184c64085c918ca418c2e985d5041a176413290171992291c16097c72a3d327e2ea85c917f7160436d4a47a4d60a045238bfa99031a14263840d08ee132c06c85072b1200f4398896d04ca176451449138d0a131c309840d0812132c06c84770a0e17644899589007a1cc41a6896d1451244e2e48c6520c608340ff85d904ca244c6408f369227174c13285c9041a17641018c6520c6327c4cb8912993f099410685d903fe3206094819098cb15fca674c63a656611c32f498d896e583a48cc8d70fd522de00f84910082017c5708b9d097e056c11892a1131a416a26dc91925b50a8e30388910fa222dc1f986250a82136a007c2a3001d317e2fa96eb0c7a35147854b81835a2e0202dc0e72c8d0166ac494eb00b2016c51e4c5b81ce353a62ac23b2a2531460b0831e849f220c4468885251a1fbc12740038006257a624c5f1079531068ee91992306476c4fd91d498133d1c889828705f63cec1838c0884e702ac28c82468007240c48592a50fda09cc0018072893b16fc2dc849c986b49e4a834c318346094c8564c238bf6362a610c01f18c91576116801f14b651bc3269322876715741d94c11826e304260fc22d026e0d4c0c88c11845a007c1cb937726a6030442a47ff826e340c0ab822d003e31949bb471b88da4b7404694c285fb1c6c0fb4105820a1ffa0d9c2fd03651aee2f986ba922f245c81c45919f0643521b7c59106dd244e827904d23fe48048f891e90bda190c01c891284830904a8080a71ed1303e1818c0d880e33d25fdd77f2cc2449478b8ce50c8a244a5f5cbeb17f5302e4ec933897f747ec7fe904a93bb0bac19046f3a5c21bca4c9c9dd13252f6e3d587a30f36004400a8b4097731e6c18b88468aa72de42a94929815609bc148482b81b624a44154b83970614da5d0c1ff041a0642192cd7115760c92502c2cb01ea28125cec05f083a021a394c6ef0e511e36073878c9733126465a40cb942a016400880cb03ae0ed25c8c5e90c4e244496d4b7d8506197a260c431096e10d219dc4c106760ce419b8b7c96f303ec3e186310c6e42d212ac25509951c4eb1c85470e252dc6b52850318a923ee47d83b896b31e6cc3d4b5584123b6a5a8c7730ed21ac480d4b4f8f7e1c3a0e3d11b08d24492070c1f301c2071a5a4d1bd0e161c1c8bf4b45875e3dec1aa4b2d836e2ae493681e0827f04fc024436f86de325a421c3c310852c6e58d8b2c968316845ed46f58dea61aa59dc43727692cce11185450dbe0cf47ca4b2d89c20ff42f38def09992c6e27083fd0f3a1eacb33430f861e10d258cc41f2abd2c56322827296230bfc2f04b098072565a583cc5b27592c167bb8c9f1ced2c0e19883371949269631a89a4930b064c1188984960307dc18b87ce95ff01e498e4afd85a6) (q (ReplayFast.packedGroup 6 0x54c41d18eef29f2171c7678ee901160efc73782c7059653ca1d1c3c1011a1f4a109c269042605bc07e8ef5091a13ba109c2130f62134441984cb04e6134407e820f04021ebc735886b08e6146428584811e02063c29d8f9a84e703f42fc89b102df05bc13380fd0c4e0a1c783860910863c34b0482890506241c76e8ecf25a619146cd85171e2505be3138273101a102407e820f0f62084c3d082010f5e05bc20e84290e5e3c040c884cd0a7a0f645f18ef482df189c13980fd050e0e8c20d8f01109638e477480511d6601cc3f2888f251a278cb9d8efb29ae05ba421c28d0c4f39ac313828700a200c4030884904ce210c07380710fde243478382870c12582478648498c4e01b4204880d01fa083c3d78849083618ec29e8f01204221ac13a48498c4e01b41d146278c4e210e2048ef48c4f03f414383ad1086106c20e8e5f1c6218240308e6308e617a43138b91120e390496994f929ee3942421c2130f621024266880d10671a0407e480d8812091a3b2c6091085102603084088d97145c07e44098d9603f420c8425084e0a1c121826d1e020a1c1d78f071e1a38e477485e900a210247478eb302ea2454a9893430fd61bf4406957506a9102678382870c123c0407e88df0a3a3b4c5a28f1308120b1c66f46cb81fa109c100820f031e194e28c80fc88131c0c7894307881247f43b242478f4208042d9416f850e3b4c1838ed681fb03f4145824701fa0a04771865302de3b8a329c03910d905be23a8f0c81fb03f40b780b11dad05be0b78f0702de549c7718247050e00e478080d3ab46034a1d1c653050d05ce2f6983881fb05bc783817302de0a1c121826d1dc603f40b9824701560eb414894f9160a17b414383af07461b2c17a835502d242f471c46cb9c7257fc4468edd1d1e3bbc3fd808d24dd0e8e7719535050e182437e941282e709940b78f071dc6091c05583ad052253e45828039050e182478085d71dad03f612383ad106653e47868ee301562c1401c8eef1dba3c4c32180fc82df099c7718287075e3b5c1348e3902de05cc780902112c21f945e9888f251a107c774973b13c60c1ca97417382de0a1c1348e3900a2099c76b82471dc60ebc77a886b2c3a289c0308f0c82df099c76b83af0c7605cc19681730c7609a471c82671dae05bc76e87a10f5e1cac1d686cb1e0205f45d18baf07022f3a0b9c26904ce40820b7c16f02e62474769828704ce3b5c18383a3059a545a1d1c3af194d05be134817305e23b5c17b8f13123a3b4c77188491cd6231414383a31c7221bc0b7886b11fa3ba248ec3ad075e0baca1b48fd9dae1e841d787af083e40843958bd2918b11d41458f0c90df0a0401c82871c723b3ca8882670fea3b5c3f389611e0105ce123826904ce3b8c1438e8f1c723b5c028817305163c342f88475079521b676790751e1921ae8d88ef4909302ac12347cb93aa3412340cdad07b229d2302c051122a1c0c302464182325052302d33d12bd0d8e2f988c4809b17bc34780330fb22564bb487570ea6220c44688851022013214bc5412f4d042e23692dc811f077404e8561261e396c2ed810a809b24744a7821910922bf40cf89470d1e03d411d803b077a252c14b83630c8a209c02689370c0a1e52026c04d011e1f2a14bc6e10752052c07a823b00760ef4436886f10d6218449881f911fa51fcb3b95570c0a190414b8680937f03dc559485190a21ada49bd7df126e59da4c5c21d19f92486ae68523117e234c2a548b7835e26fa3ecc7d92bf9228e07380310fde1fec037800925c920de08d838905c520261ce8290831b19b433a80fb031a202462f80fb0cda17d4133898b292d202633a85f525de32d43d7820f0b02142c29d97a91e0251cc03b89ee831b17d49778cb51e52419c40482670c2606342c08acc90133ca461146f5869e1cb20d9c705036512fe322803107e104768af8469228a457c232916922be11b4230903b023a142c28c851721363f6c8bf8f0722ee45c4ab7842701ee1a342e484bf29be454c29184fb117a248441b88a2897f109c02c850b30d61bd480088b7097e304a08ec51922be426c036846d2076145c2308a1b0b9a45fc783917715b2284c8a9850b22e203dc08e96871296202452388bd0a423e1208ec51722fe142c8b8868d01ee45dc7838033148e148496284fb118e20444a5811d058e06eca8782c0948f10640228ae100ce018c51e94e8946f615c96282c09427284c2859170942700cc07b806d22ee2b642918a12943700cc036846d207628c4285841922ee45c48a98ad90a4603dc509d5870fca5432324c15b0e0219224fac7590d6d032ea2194eb0286032a31ac3930c6912ce36584b2936b03ec60549a787863152065c273019526762f889a692c300d47f542b792c20ada281c0150a0525b6139896c842b09cc10a41ff8cea07fa4c6c7ab177124ee210898c8adb01045ce41af835e37e218eca13044b168c11240a5814a15b2115c22b0639249e16390c491f724b45e248cf841e2672466c37b185d229e163914e81b7184c06d48a592ea428a41fd2f51c490cd62fb833486475af419144c9807a13223c7c04319191d3623e8cbc8cc308fc857463581f628da30dc3ad1a3d176650f86608b4f464cac041b7836e1d34b9a4553869231a2259c34f073a154a256c7c70e5e268455a447783e6) (ReplayFast.packedGroup 6 0xe423a83d3054211447b7847d08f615c4277447b8b2a367a228cf15147a0f9c2f7847505423bc42ca847d0ac237721f3c3e70a163b921f3ca851de23b9420f8f1508f6171c2998a7d0ae2139c2288dff09ce25dc38e986b15262a4428c8ebb133224741f389f895271c747af8a6d1e422a4c7c785f90c2a18f2549d8431f1529f62ca85971c1611ec2e38a7d0b2a11ec2e3983d30d62f54565858301662d9a53eca7d0a323a44548c5990b2a03dc7818eeb1e86610c71d94d11e1129f67af851914da3ad47c58f2102ea05dc72c825f1e6114ce53e8894814b0294406853303c12a1678a8a3d1dca1664a7088a114fb230cc204a6d8b32165c57d4a3d81623c3a135c26b1e71107e058841f147a3d6401c8a851ece3e740588f150a9a57f47d288830856223c5494a3d81623c5420c84251ece3e94c218f9c883f3c5420f8419084a109c781850b0b32165c51e889514fa29b47b24a7d8b2e164c38194e30a9260547af4a3d8b2e164c46188d7303a15243818f8e883f3b9454a841f1e2a17bc2ca859314fa11d41508a3d154a3d6a51ec039147a220c4478f150bde0a8423a8a7d152a10ac2cc859707ea0fcc51380090b7a394c584895103761d445488a8d09c24a2a54acf150bde16542c98a951eae29f423a82a11eea2a962b0847d151a13846ed4a959e2a3b9401c8a85147a1534c1a88829527289c7324a918b3216542c984e309be15dc6fa4a8d8b3216542cb98311b912a1653e8f150be60a8405885990b2a107c5468fa5150a3dd2546cf150be60a8401c80b10b3216542a68f9d1ee22a1623a84b70ac211f46e54a7d9e2a00e4c1280b11f2228f4441888f14fa3d7c20f8f8f0a9a3e2a53ed4e3144e3e3c2158e5894db0fd40298e6094d716642cb889d255a224444195c107e915362cb85930a99296e2f995fd25f222142df890493e71884a3549bfa5c6538a2a6c9f32bf902c6c138f1500c2296c4df828b0b2e164c76f80b11e063b6416b87070a9a3a442a488d1117a60742878efc8a9b165c2c981bf02ee15349d5811e937f0a2c2ca85fd299e0fa4977850b005e3b7c71d8e911e063bf416d8175137d296e249884e948f1f1c14947d7b00e03dc3eb4a3d8be24ff2513c5990b2e600a50dc469301d284e0308279052128067d68fcf08ea3f724f7d11d205611cc892462fa22e11d4892455db0ba2b020f4c011003618ba0d4c2272f99055e52d81a90ab904d609a8d0302ae4c8c116839b184207a24e8d62b083e108434e49a3aa2a014cb4549658f7e2a444c5496384ca49824a7cb8f1539092612d8249010d192684d803b228903f607e8648811f03f4047494b81fa385217ec0fd05f9251e07e8c2280b303f402c493781fa317a2cfc0fd0b3d028e07e80a2924f03f45a8491d81fa2e0a486c0fd1659241e07e8b00882b03f420a436f81fa0dba47ec0fd1f2d0f1607e83c486d703f41b548e781fa2a5232dc0fd0cb5237e07e8a7c870703f41c148c581fa42a2437c0fd20b51e3e07e878e83b703f40ed486d81fa249a435c0fd18751d3607e874c909303f451e466181fa1982282c0fd0a09210e07e900689ff03f427f483b81fa3ee23fbc0fd0fed20ce07e8e28905303f46fe41d581fa075232ac0fd0ca9203607e8f4c8cb303f432c445b81fa116a3e9c0fd15251f3e07e8c3c8ed703f43b547b781fa2d923d8c0fd14011ebe07e8aa48f5303f4535402181fa00823d3c0fd10751e8607e87ce8f3f03f43db473781fa1e9a397c0fd0f3d1c8e07e87228e2303f4388470181fa1c02358c0fd0d61186607e86188b3b03f42ce459b81fa166a1dac0fd0769092e07e824a83ef03f40fb41e181fa0782367c06105211b2e07e80a304fd1b0600a814515191a8e35190108ca7378c3298d108cdf239c6f04653969a3362313c21b043a2c32195cb8706562e5a294cb032da5132e397863713c1127e2c184ea80ff03f40c9807f18791126118896a88530e7429444099782531c4144209869e0e4c104425381e6094a1d7c7a530210eb622491aa84a706ec39b40d981fa1dec2fb80d904a646da06cc25d04d2145c3bd80b112c627442fb851b0926127c2bf80490cde0184142896501b20a1e35f89a281b3064c2fb863d01b236b45e9911c84a70184b9b8f0b0c9e092caa242478e06427a109d4bd2a1a1514a82420f8da25d72104c0fb0dde255cc36966f04a61b3c3608a848403011cad341b385920b54844419196925a44890416f8c1230d208ec11d22f9043607e80450922416a035c42b00d503f60868213050e090c1368653042604340b780fd041e0eb43d08201075e1ebc397850b0a2e14ec780819128e6091c2bf85812ade547c2e682c50ca61024109810d0f520eb410482ff16220c442038c091e8a06cc796440981fa1464109810d2976084c0b780fd041e08043d7850b0b0614ec780819128e50e8e04686432841084e365821284e74d3408f421384ca3c4c71c810d1e0e0a1c07e85191d1e1814780410d84e605bc07e820f04020ebc3d78213021a39ac77a8f0d091e2be414584ef1d1e160cbe582671dba06340df8ba71dae5b145ae410d89a2084c134827302de03f41d68e6b1e1a21ac1458edd031a043428c8b548427084c134827301fa17e40b78287046e0eb41d7824704ce3b5c7358e39253201442bf83e925de13a400a8e8f0946)))) (q (q (ReplayFast.packedGroup 6 0xa3e130826b08c20f9c45988310be20f4c1e78883111e29b4131888084d711841f380af0b3216542cb8497091622cc417826b0b6e16d421f92a307e509ae2cc85950b2e60a453583f500121102130c0590a92107c34b826110620184058c0b10efa09ac07d89728163578c78580b084d7251c3b3824a84c3016420f8697015e16e4130828f01f625cc05885d30c223c2c5f0876703ed02c64b985f72a8a02c40d142618a923e7420f85970b26098473282631e4a29b444a88d70a9a3b0c2a5817704d509862a48f9d04c2107a2dcc41f0a9210ac0308f9d1cca09862a682611d85107e2a48087083d152613483e7010e01642a48f531eaa392c28a82611d4515262f8808700b214cc23d83d51106223c513850d1cb10f4e1f380871166209445685f1144e223c44197b107a5107e057828d1f210fee0578461092e11fc7ac980f1e950f9e04383e700b217fc0578a3111410f9e02c808707ce109c45043e780b2021c28e85111d6a3e2c1308e58810f02bc02c84f1010e0f9c2ff88150a3a124475d956f133239721f3c41f1dc9021e20f80af0b2e164c1fd88bf1122234c536854907ce22cc7518f1904c2392c2a594e3007a01740b48f570856021a2a4c8bf1122107c02c851d08a3538c44d8f5687f7107c2cc85950b2e601c27384f909ee002c07985bf0d120fec44c88950fc2235c05780590b2e164c2a485331d46232474d85ff251e1244760956f0e1638d474f8e7d05d252dc1828447aa0e3a5220fc5990b2a165c20f84f909ee0014329441f8b32165c45f88c3112222241f983f50b6a5702186c5b907a902be18680af083e114454280390b3216542cb844709f213dc329c00b0b7254a41fa4447950a02bc20f8451007216642cb88bf11862244444844707e50c36057841f00b2213c2868533150a3ad47c58261054239647c7842b143502be02c884f0ca602bc2d7850d08fa16b42998a85079a11442cc84b70ad235ec01087a70f6224ec4e88061061a3ad47c58e591f2205d423a8bd0861b213c0578653096e11f46bd85ad0b5e15a401087b100c214cc5428451061a3aec7ce847530110c3642780af0ca612dc23e8d7b0b5a16bc2b480210f6201842998a8508a21d6c76184750ae20c323adc84f015e194c25b847d1af616b42d7856900421ec43d3806112762a142289809302e11d4732441f80b214342998451150a00e47538f610eb63d7c20f8f648eb72a142998ea70ca6213c23e80af08a2286c270842b00c2393c7b3981708ea2a347af4653815e15c42288a85061a11ac23a8f79015e01842c18a7c861b0c34057884f08a216642ca8dcb0b06138453e430d8afe02be186884f015e1d6c228847d15210c362ca8593015e36dc2ca85930b3202bc54a8df4815f15dc02c80af0f1614342cb85931baa16646e683fd252e25dc53780590af25a8438e89f3061a1b64b088d930ca51e2e277884e815f114405780b3150a11d43ad8533109e01642cb8593003e1e2c5a184ef00c20ff45498ec31ece113c1508fa50bee27ca057c75b0b262b742288a850b261d6c62684750b32315c4e9859718ba14cc4278039077a02bc2778a9300c20ff42b08ec31f223d9c3eb82a100a63e942158e648f1716642c98a3d18ad1d6e2c5875b00c21e2a3adc75b0f1715ecc1e475b8a662a1422885950b2615ec6ed88b508ea3b0c7b3858d116a164c2ca85971c12016435387910f16388428692c50e3a61ac3ad82a11a42387c4978bf2952b213c26f8ddb15272a14228846b08ea01847bc4a918b2a164c6ed8c6101662d2a542c3e71dc928f66e680b31671286e50d8451147a29f62ca857f0ae2310c6cf80b3164528f650d84510b2a164c6228db70aee36840598b24943716542c985830af636da4dfd2bf29b926665138261112a60647c548a18a22209244dca6d144e3c641318e4a8c9f147402c454d8a2a0162228c4511cd214ce28d805889cf1a4407f954688a30f9c739803b00b2143473f980711862224acc8e8701b23a2c2f883d4883f17b49c8980687cf145c02c42a1937e5812058c64f049501661508e6d00b2142c05842618b2e164c0ba8fe3144d02c602c884f251e3c247818f152aa6234445e981d1df9023e063818503121c0202ccee5083e0f9c4278f1500b2098472e803501623aec047982512b23e2c4418561111e4c1451384b71ec102c672e803501623e742288e7b1ee111ee01a803b1c69098602c841f07ce14cc23d8e531cf638d478a803b0a9a398442785970b262564c1288831112396444788d70ac215249828707096e39147278a6d04c238fa23dc84f1e2a00d4bd7847b110660944478a2709ce226c7558ca11d69226e73d98488a673c540588e3b006a11ec2289825305d139e7ad8e7b1d4d023e0588f9d1d763dc401d845080b33c0c427841f07ce3c5402c81e312da53ac21584211dd6610c784405980b202c4761808f1d56286c44d9576811f213c20f801f007a0f9cc0f808f0a3d016678a884f083e007c01e83e70162165c2c9811500762564c12854d1112235c2a5816900b210ac7d28f8f08a23dd4047981e88f7165c2c997af02ea4032228ca1b113659b220fc2a11cd90f9e42782a101623c54230849508fa3a2c7398e791436228495688c311064b2c734981d30450a86150884e87a7143c46442a19e2a107c51e85ef07ce) (q (ReplayFast.packedGroup 6 0x45408b84370156147c27d88c1113e5384251887510d221f400f84e908320f7c1f08539123a06d44fc814904de09f4a7893d518f107b62b88ddc82db14842c089130ae207ac354833d131621dc480887d10e6207c43a83a504320684ba6864b253e048c39c944509e2045c96284fb1182227ca7081ed02da1bfc27984af054107b68b384a709520fec68941eb837635d46f58ebf275a21f443b881f10e624046ef85df0c965d344a28739022e1a349328a0683734c642ce40f9819e0f4a05ac0b5235a1f1c21285f904ce0fa400b863113c2176c0dc825d01f106e621285f907d2005c6ab40f9884a02d431881eb09d202d48d687c7084a17e41f4801104ce1cac20a94cf25de064c5ed92750b42005c4f085db0b06005400984d1079a16bc2b880f9099e078421b9349033206e40f6861b108e0dec1968a9d15e6336c60b94a501662074454847881f310942fc91ad25de0fa400b80b504ce1f1c4f085db0b02142c2c194cf03260044395841524ea168407c84bb0cbe0a0413c86c105760c44a728c4083d710942fc80b50c6246b42c180f907d2005c94786c90fee092c3688b4707420a4208cd39917f102d621284ef023202d413384250bf250941f4801325de09fc28b81ea8233109427480b504ce17e431e86130c22552c1f4801525de046461f85370a225a2208cc267084a17e431e8615016a03e4947829110120fa400b80130892160c308954b284a1344311839306f60fa400b801525de190435382ed2006164c08c96431775164e2c9859b164e0634b2193bd0c9f2f640598b6a8b270c1c2c983b110f221f4498881f0c9e1efc373870e8c9f322464e8ae5180e1d7c63e464185fe5a2414e8981029204642cd8c9b180a2c1c63d459b874a0c1c59380cd031a5f449de887d03f2311c0cf80b31a8506363df87bb1c5504661838c7f1abe2c9c61c8d2f0166067c20f40b5884a13bc2c084250bf20fa400b826700264a3c97794cf01f218f43098615031a13bc2248119005e2afc2c1908b15e6166488c9783205644941df840705020e841ab90eb016a08e404586411629063621285f92a96193c36d4119884a13bc2fc954b17f6099c21285f90c7a185497783e9002613bc00b84490c22183ca12801502320634801894e831b101c27785ad0fad046613384250bf2533c94792ef07d2004c2778583002e112460b8cdb016629e45c640f984ce10940c680f9084a17e4977908b0162427c1f480170fc6005400994cf2f6a50942778449292a1bbc36082c12112212c1668b8481f310942fc83e90fc602c400894cf25de4a3c3f897b50b365284a1280f9296a1bb4a4a84ee81f3064c425801509de168c2c194950dde1b04160811904ba03e208cc0150d820b040c9884b0dfa00bc4cd8b850aa22d8cb27869f0b323c5c46881190e4903e6547912101f22dfa3f8c42503191f8e212864f1d6d015602a8a1912291f86239903a8fbf0af47b182c08faf07dc1b487228f630b6c84e47a785123a4a3cbc23728411e562ce87a708611e46042931c8f175acc9ed840c8ecf2f645f284d5159d1d8655d83208eb70e349cc46c38d8640ac13484270922528c39681910512303a361c50b015609a451a86c308c255bc2ff9127223e449489186530b8e446448d91208d87145c24682690e5a109c0c88da48ca7449488d846d2055193e2c084ee816302c43618eb6831b0a2c0c645c980c22e62170c2e11bd916e66e993ac8b6f00e401a8fac8b6b1a3c16997688b333f2caf98fba8b2f1da43b981f68b2b09446284593915e2dcc639454d8b92172c4d24549968e4caa1f6c1fb07d914fe2c08761233514f63ac88511b3514ce3df81a8882b1e8c3768414899b1334106853c89f315146ce44f7a0324274236909289cf0ef41df9236892f4b1483241c7838e445a245c1771545023e021808f20d1032e4b680ca88f7030402444518462272a223c77f0026006c01180a3136a556a220cb6d16c20ce45ad443facb2517419c8864809b5d8c5da85430a7d0006000804c883f000459b43fb80021e521f9c00111f10f9e00087f083f300040fc43d380021f7a189c0010fc50c3600087968543000447b428f8a56391a127c0510c12093a135d0cd11c902be2758a3e810f334c5198c4a80b30d3c1a4884680033c0c5428059007600042cb859302ea152c46b888907aa17c4057828d1e1d000671d884f04d202bc000828f02d23c2402c8a850076165c2c9900d2b3100060008eea80b300040578059010e09ac4648ea31d4e17fc20c8a3084d7021c3278ee4810f021c2868058810f000405785950b2e164c29988c91d6a3a9c135828f02d2021c2a5800515d22342135c5331d6a11ec71a826b1d82021c0be82671d3d09ae2998e3508f63ad4043826b02fa3a7a147c42100be5622135c0590b2a165c49f8883251a22f427c84e701e63a6c73e83050626111a131c5f70c265542130c01f12dd021e2cb85930a9616542cb88d111ae22f4444830d09ed00060438efd0002016428a8e908003098400082a11e1109861f38ee480030f9c130828f00020fec44e889108a100060578261051e11fc13584610002223c44182631126227c2cc8595305216dc21f4263a37e3de2000c0af04c20a3c23f84610b3216542cb8a2714da0fd41f98009000216d41eb8883255a110472982631e35) (ReplayFast.packedGroup 6 0x1ddc3b6877b034e006449b8219025209b43628351132104a610c802b0f021dec0d3801901f61ddc3b6961302521b14af586f71321086601587810ef6069c00c8a6101b5069e3bb876d0ef62d4c2d0402b8ce200ac33682b680571624338802b02b21e0407d877b0cda42b412d821919a2069c1854219a6d6466a015c5890f021dec015863b0e51036e13582190b1a01840ff80db0f0203ec4f586750ef60a342c091211b862bdc108904b01662ca2135c0db0f0203ec4f5877b0a7d086606d878101f627ac3bd853f0f02018406d80fb13d619d43bd90b91b86589415241ed8456173c61b40db81b607b43c0877b0fe507b631d80db83da1ddc3b6859d0bea18f43bd85890b0215e410c850f22422d4c14980db1056131c58e91f523da148c6d842198b0216243bb876d0b3a17d431e87810ef610a4203826a83db16048cd41d98f361e8c3d593f10e45074628d908a816b123c05a41cf891a02d20dac0310bd21e320b6c6092c122444a7b41259efa2fe2090c4eb061d045e0e781d903c100162c08b1b00c2168c2908219080a100c28b80050dfa160c36886cd0d7e1bb4092801f0a1a146c0d1853b08422c6451b82051352237c7f7977f07420c44899908d04be4c4c89440058a1a048400281d10432145c0308117084215fc962851b293a42340b682f32116265c1448a7a8243045c10c857f0ae22c6c0904005822e08642bf857116360014090d7c3156e41dc72d85ad05f9001610c81170842145c03081b5000a5bec090817502ee36a424541218432145c08b842104be01842028b1b16325dfc2d185210a96234446b88bd111224241ea850d000a06d410c8517022e01842028b1b163214840e3811d22821274b354005854206d410c811708420454a4e851703a200140f58354800b108412f811500c2101458d8b192efe168c29082c705e60ba428691330506001409088ba836b086408b8421022a52740e8857f0b0215c40f68bd9022a212c353832903690a8610c811708420454a4e81d10a2e0184353857f0b0215c4b0b81ed05420aec0dac2f322663f340ba81b48577045442581b48543086408b84210afe52740f5899684bf00ecb164121896205d454c4005800a42642a588d111ae22f444483d51a190016002854b0961001646d88d710222224002812083a3160c0f581d106f6086408b8421003e10142c0825f06aa0c440ad8717234e3a2454d425f83a20dec10c81170842007c28b84030afe16042b880610db21b1c17482f50346527412f8283151509f67448c2884bf0dec509829109ca4904aa687dc83a307440f5c50d258907462c1851b0a1a0dec10c81170842101458d801f080615fc2c0857100c216b40e887a30f561bc40f58207156e097c4ec8af504fa0a0c30d427d8db20be40d197a10cbd097e1bd886b04bd07ae10c81d10a6a1eac3d181170b5a2c6c2c081e12d260dec0f5872f04bf0be418841eb83c20ddcb6e866083a3045c2d6837b0432108491d8b1b003e145c201857f0b0215c4406853b0a06097c10281eb0f4a1a543a581a30db2211c0e8828306e107ae0fb837506ee1a64b8886571efd045e00f82190a2e100c2c085830b661e6c3cc850d0a3614ec28192c5040a07ac08b8c1b04be0dd434c97110db2503c0d1425f86221b1c24b82f8822f145c60d811683d716cc3cd850d26524b141bd8bc3022f14342d9879b26524b143da85830a2e1a9c2bf85810ae22c6c030852104be313c4cb81b503d635cc08b8de884bf03c482b41d18a1a4b1428d858300c207445c792728433143400f82190db2247438e82a1040a50ccb50815f0b02097c636940f0589097e286801f04321b6448e85370f561e8c28d85170b060a84a19857f0ae22c6c030825f04fa313c29b87a3235216b410280610a420aec3d783b285770b1c67283d11106223c45e8fe70576425c885916f037e281489882f3223d0aeea599111220a422488685f125d203dc50190d104b243fa12fc2190a1a146c28b857f0ae22c6c03082bb260a0fa412f83fba2863a6481c43e9a11e406423a909c84bf145c12f8037007640ba12fc5210b4601848d485170a360b1c1f4817707f610c4bbf825f07aa220c45e84152966444423a9028882b45cc23a903684bf445c12f83b287f70fa40ba842b14010fa62a588db11ae20443f7888913860fecbbf842b24c201cc1f443fb800a4d5c7798120800b00141ea97b687d34984a8d87268577143400f82190db2247429b87ab0f46146c28b91a90542057c030865f057610ac29b87a300c21eac32f801f04f617941418af487670fa48a142bb886209ec73a42198a1a14dc3d185170b061c74150815b28665a842bf85810ae22c6c10c950308ae0aec5c7806107650fa68a0913b220627ec86b43b386aa49ccadd8731183a0c441d091148577146c2c182a102b615fc0e842a18a1a14e213ed30516f909e6118949c8433143428b96a10e3a4e2421841ed8b0607460e8832912fa18ec4d441d18a1a074496285810c8e313c3538571036a07b410c811b02da1b3435f92a9146e007c0d182051fe1086665c8cdd0ec6335a0f6c647189e0e84846811b19720ecc66e41b597622f743b18bd482db2e3c1aa908a822f0cf44c58877120221f4439881f0f7e1bf410c8521071a07b40d0974d128a192c94f8123288a05b427886a70d52))) (q (ReplayFast.packedGroup 6 0x26c1348fcb004a17dc03888e1034618f4394832d089702fc225432da242008c0098bd90b061b1c0ba814721150a1e11f85f70c2601c43948267004a238412e81a30d32400c14340b98dc2259204dcc27013a413a038c23f0c26006c4fe867104ba03642fb863d0de609a439482670d4e188c07891211f964474038945d024a219418e85470b761b846914071a23a4484038908b02ea15fc3b34071865a4474044883501360fa481580e701721fd43f3807100a246145ef9186813700940118013013602640f18b89028e0bdc2c08c2922290cb6373809d184d0a1e3638b8e847f146c368863b04d21b8c2768729050e0cb438f87190caa176c00f823f09a218c412e863b04ce17dc3388a09114a07f4a468dac850f007c143423f8da208fa125c39b052108fe11f86e304d2036413384cb0a36036c24a824b052113b6133872a84971b2400f863b04ce17dc2c5857f074213b42a4824a89971b8c134851b0d92007c31d82670bee036c27484ef0496160c5a383a106221a8a11fc6310e321c7c133823f1066132a371c63b0e522f2a0d4c0cd129a06a437188748d071a0c12a472b9f96218c890472984d2099c3ed47278dc216ea392c2ef12591a5636d83110d2a0dd21d6c4df075916ee5a785bb19f91c8e36f89648e3b44dc894846f225d1c5670989491b111aa67ee915521ca4274b9d95b32a3919ee8018b8e88c7089c10e8ade84bf097c84741c188c64c144c940fd846203f206fc0df038114be26893d8861b204c46589310abe4ebc029830c82af04dc0ab43c982b63382186c7bb074a1c542978b330dbe17acaa186070d52240c3e8888f104e0f2448f867b06191c5e8708fd922ee316c8bd42a984ca0aa2387d1671faa42548b691690c0a437237fcbaf160e2e8a37dc60928251bce2fc841b2f91111609b84448de31f0c5bc987c82ab04dc6b1411382aa044a376d08b1f7642144b0909884d704dc116935304d50b261e182c90d2203fc41144c58042131420b413982722aec5f346e980c224da015c02b249d1b9e030904e894f207c43984a72bad157e1118d2d19f901fe0d080b3294a249440b878511ba157a03cc01f026a04dc1cd822d00f22e849a9807e8dc7210449482988d83006c229844d02411a9637486a487cf03bc40183e684ff176c15c827e8d7f0624119405b88e2016a35dd1c5111a1fec0df926f001a3daa19dc33b18711a8e5228a42834f1a9c38381a685a31a3c16887590d751a1639d91c8875b0eb4766467184ce2732331c6450cc50b36b1b911c85972a7416682ca8cc318245c84659a0320b6481f4463a0f242ec90e84632419114698e901f08a1195e9d6965f253d11de3dc847728a9190609b80b68c6f0e4c15684392e46165402189d923ca25c20f7c5d303dd1746b9885d08c5b13ac27684910861186e275979f09dd185614083028a830e3470342978a8251c49ac829683d3007c0f4460b8d32252a2efd43d276117466618381196516de30c8aff04ad169619791208b3f176c5f386548897112c26f84a08b3711bc8e044ad8b9a12b2185c47d0615164e3a58a108a9b0e3c2ef44cf8ba215320e1c4d5038500a601484ce806f339401b45578efe31b21b5c20706d5154e32c81a28a9732a4277453f9eba21b229ac1fd119d14a67ae86fa8a072d040fb44f9858e2902279c0fb0de5133e1a38c30843717dc49340e18436038215ac0fb0569131eb6d8dbe853f049c14f44ab81f612aa1b5c1fb06d512c611f88de895f211c18d87d6859b0b3416c90888597427c88982cb153912b62ed869914fd12a60d09250894f02ac59d929e893b181c799449789f23692245cbd928ae0cf43718bd688f3145c18144498c5a2cc203bc5fd00c20a2c977851700ee0c0c2038cc888830b6484e40d38bda034a214d6531e3e2e3419c8bfe8443089c1108bba865f10a46838cc3065e3652214caaf14450ede0c683b68677319c19e8b6a828318ec21a4017827605140a0833b0882005c194832d0dde154c625851b292a1cb46e1825d22ce3344b3489e9066e046200bc4410676051409d8329007e005c00a801109d213bc3e3842904ba18c431b89e10d060cb437785a1185a1cac3a5955a88830cec0a2813b14c10cee2248047008601847958043008e11240308013067613842b884592c2d0cee268813b028a0ca42248479157e0cec0668b8f02820c1c5c584eb2f3e596c2d288ef100603b40598441182e0cdc61c4449828a04ec194897d089211e631d83ba889304ec0a2897d06561bbc19484490a365252224c13b028a25f419581411b86154c5f4432bada614a41954429895a09b220ad39910fa182c6ed40af88c202ba1c8c8710721001e741800688071a3429184fa830b06140c481e087d316dc7e78031205d0f469a4829087674984134896319ca29c401b43a38e6a1a0c342840e806f40bc01b908e85a71bbc4c4424b8d7e25d4125400185a600021a8c3c104310c8e3dd8d170aad0c3eaa59388861719ac32e874c85fb099428c8269058b145c15242bb880e0c0c66842b795760c8a152c303149a1cb460642a1b08e1b92149d08d222a0b2c880426b832603ec222803d1451086601885e90745069e3968a4a82532c4c49f40dba0221a8c3a7402b8b3e25ba00cc6710cda036c00c878101f61ddc3bd813d17a5006601585890f02) (q (ReplayFast.packedGroup 6 0x212c08c40638c461ca411f801300ae018c13484d104ce1a9c18e80b108520bdc425406380ae08fc39482670acd015e28d80570026018c2d7800480c7007c2fb823f00ae004c13194250659015e28b801f00ae08fc03186970efe4e22031c23f0026588ca8185ad061e004c2fb84e10c66154a02bc5a3047e17dc2ab8729002609a4131825d04ce0b1c00f839d05160e4c144804900c6138c05c8305063e2174286808910962f6402b80c38c5e40aa02bc0572032423c23a86a880af280402b84e71f5639bc870405787d2030cbc186a9122a015c23a87e5134e4502061d029206e248481840b9847e1ca40788013003e0e741c9806309c2138c144828b0e5209a411f82670bee44847e5908b02ea2f6493985ad1af6167c2ce8e8c80c708fc2fb85570e5209a412e82670d4e50948018bd309da2f3c5d18685175d00b69848fec804b007c833401380261624134872904ce00948908fcb005a06e45ec402d803e09a42fb80130ed208fc3b98711004a099c28b842f2242036439486a70c46309c373861703ee1b742c08579223a0c749829457019e16ec02640258e5208fc21486d7002709a400f802d00c6009411f85f70aae004c12e872904ce070417b828915ea3b1411f802d01371ca40784067acd203c2016c23f005a17dc033802501360bdc03180b903f600141028207274a099c8908fcb211605d43948125223902e631186a70e5208fc01682670bee0974033966922423f2c012809b05ee422c0ba80b900c6155c009828915ea17945b880c3080a14c454b40c3944a10ba05cc987132a26f405c898e8137155c36d828107425b1c1028aea80cf099c7e59121037208fc3948bff005a1ca4353862316d62fb43918bba80c7009411f830f05ee17dc13396bb04ba155ca129003005a1ca41838bd3047e1ca4353862309da2f345d78727172900b6012823f005a0e6c187402d84d2145c0128289003e10bc0308025047e17dc2ab80130b1600b4033804900c5019e08b80671001018e00f8583004a004c11f872904ce07542bd85e510ba018c4cb906308ba1f242cf4063a242413c087402d840e0834031880100921402012c517005a09a401280fb002608fc13385f70136030c0e894250c7a552c18798450c263edc0a1943b3055074607d842f0f1e212a067c23f0bee033c21794250c1e188426640cf8c260ff431e40c38a2e026c0168583047e1ca4353862317fe2fe46008acf0186596c5f686df0e1a24d44788ffa81871ca4c108bca81632fe45ff965b17da1b7c852409b805a160c01280ab047e1ca404d812517f22f945678ba5019e4a1204dc02d04d2160c11f826701360c3c6d6814301b5026e28b802d04d2160c01280fb0026099c217878f01b6162c53a402d8136145c01280fb002608fc39482670bee036412e81c10d8e00b42068bd31d9218dc06181330e3a595a016c729004a145c0e885f704ce08fc07d809b04ba070413480d9284a03c463788eb185210bc009912f22661c7407d87291f9a05f45ec80c3005a100405841d1850600920e0c92d2a0619ea04dc025050608fc28b809b004a09a4217830f0bee18f43948267222a04cc5e584ed00861c9445b409b84ce08fc2fb86130c7a108c7e580612242145c394809b1c1a146c8458175064d026e0128283047e184c2fb863d084603ec3948267222a447404d932127120ad43c58725040e212c5ec83ad016315fc092409ba24249042bf8bbe804b145c012407194f2036c2398a48804b036404d8071004a09a4394826717b202c48908fcb037305d40e840b18e5200945ec8269047e099c4be899704ba255c2c1851b24821a8a04dc29100e2009483185712a9901c6038802501f608fc39482670bee026c31e806104ba0a44058892d2a06400c7738b8f0b4a2fac08740b18162418c698865d2bb902c608791210916459a04dc269047e1ca4309842f28e6370c8b34071847e009413480fb002617dc03885d30c263dccbc989aa80e309a411f872904ce17dc31e842f07fa19c453a80f12239009628b826901b217dc11f8025125a1c9434c80fb002601242bf84a10aee1f2403894250c7a183c388845f14be184c15990a680e303642fb863307a1009603883d90a3a0092038c0d9047e099c2bf87c90a36009417c84a1002608fca8187b704d238f422f4025847e099c17c830e802701c413480b1047e06e42c0830f0b0601c40118025002617dc30790a701b20974a12809b0e52099c5e99003055a155c28b857f0ae204cc0e09656837308fc14387c9047e0a1c18780250bee097431e942501361ca4133833528e62f4c80182ad0aae06e4899857b02650cd604d872900e208fca198bd2850f008c01285f7047e552c12e942501361ca413386d7050e1c443a182c30cf50a1e394809b0dae08fc3b585f704ba50940128267171e400c9388334813709a4038809b0163145c217409b8e5209a404d84ed1795026e28a82870afe01c414391a904ce1ca41349121047e145c21780b10136125c5ec428784ce44840388025047e1ca414384610a9225e41ec85f7284a144448e45498e5209a40388025047e17dc2179425099751cc196c50d12390a1e038826704d2145c2178dc3223901c611f872904ce17dc30986f30c7a036403883fd050e448404d832d0896043a196c267047e1bcc30980d9050e) (ReplayFast.packedGroup 6 0x88e4e48ee683e7250488a85e9110a1f44bfd9132821744dc00990d50b3644a2077c02d135102d66b380b5054a36fc59382290446371c0858dc327ae23d443f88ef1006163c6d185c3129220641bd838b065234e46688143057607cca2980ef015601b465b81df2caa0d14b8642bb84460a9405a810b0b1e371c6d18b271b7e170c1c58cd10286370c4a483291b7208a49eb837b11de200c15d87390f724ffc64293d9060611ac28b913e82170a946df8b270452088c6e380b51b7211842c58c471ace2b5c5108657015a4f4419193990c8617bc26b810b252a110a15dc2a51b7e2c9c11482231b8e134427793d70b1623d4623887f275a359a111c2a50b1213bc593858d188e16246d182a51b7e02ccaf490350512088c623912f0712359a111c2a51b7e163462385891b4657a4059903505120a34141916729d2334436b8b5905760f34560879304450aee14181c1227e5334180804513620d3cb4189b50b9a41942634223af320cb20e7c223039e33f2152c0b51b72160c623857f0b02368c6e38d67024708740918657071a11b49e840b58ae202d20e7c87910fe0c3205acd67016a15e42bd8a20816b2c9c6df93990aee57a2037c23706a1004e0379137002601bc89b80eb0bfa02d4247806125de0b12037c51700de14640e782a480df01bc89982fd1f9a0b3c89a8a170a320aec69d908d0de605d41b18ac4859f146431182a480df01bc28b8519054b44e489a913305fa3f3484682a50c0a096486a406fa2660bf47e6841b084a44ac89780530a32145c285908d227244c40198175108a1a3407b852309f6231c45f87ef112201bc26b83f4857744bc895913305fa3f34816850b0a3244c484680f7005a05d489c88a3118e100a009c013225d0ad62de83f0854f11d425f429382fa3122145c17521190a1e39e93f10b1d0a1628e913e83ff05d483541b3872a255a0d3d7671acd05ce08384ae827b08a425a40138026160403086751b85004e03085fd01d604f402383e50cee0a2c0098a7102e6145c1434173aa06141a009c28b027a018402384d101d6004c15d413d8bfa0184c0241198662522a043c29300ef06cc84582cf21fd00660308077003203ac043407780ee00b4887401980ee443c0168077221e006400f85f501d619d4030866d09de1f1409e86e88033442407580190f020bec935980d03fd006603b910f01d601842c286e92f72006203bc0770cea03ac08c8061010f0a14145910105f6021a08cc45f0232146c844411980ee121c08c81bf0516440208cd107011a04648848173220617b41534173893201da08cc49300ef069c0758077220605cc142801f21d20184274828d094640a401c808b088a3adc785828b2202119c17d85fb1c2222e415a863f220e54f408c44678bb228cc3234445834e07fa0b9c06108be069c03b9103221205cc44687fb03fe069c6af80772206369c1458285220243a41c6885e834f069c88480eb21fe0a34814847108ce440c883851909065eac222806119a1069e22f806108c2188c07590ff05164404244910308d6441c328910d236e444c17d81a6891303ac51a8af90326212c17c81b31709117e1469028888b03ac16581b30efa44021e8c46f2efa3cac73d909c875b007c011801d100d0d8e1a98519032609a45384335942e29c20fcc19f03f10cb6897916b21ea45b43ac8662861f00e4ad542db93be0782008c01102090b5618a8f3c85872aac79a42b3859e0d8a156c94112563ec2143c0eb0f5909fe721918084c72fc4a4286bc847f25246f2421b97b2046c627401b9af615a422c97431cb6078400d80230a0501a602e8069086507ee02f852a83a317a48b541c18a3244fa0dcc523266a234446d888f1022270c1fc417b8422533467a413384fe41441614119817606ec92041178912607a07dcb8d088a305a06cc46d22c502e6286853a8163078cb5f40639f760b6c7ef402d8a3600b202bd61717b100b6133801304d200b47e5908b006602c4031842500c208fc131825d222e434c89291190be20f54441888f00ab278c286911e805b02c40098063084a018402b8269047e098c12e8267005a02e47e7908f2276435c02a850d228102e642580b91f763f7416a85f126fa033e2868fd6817333b405c888d07aa17c484e90e522aa01542869172817333b440887ef1fd61bb416a94b10a1a437a016d129225644dc7e680350be200b41ea40b18026018c212806100ae09a413391212266450c8bc85f10a36212c84c82d526fa026e286916e80c7146c1338063047e17dc307942500ae03ec009825d04360c3c04d8a0912ae44cc09985832a76077a04dc23f04ce018c04d912080c702c411f872917a6018c2c1823f0bee18f430880570e5209a412e82672cd20c84284829d0b020c3c392895702661a8c37f8bce8163018c2c1823f0bee18f430880570e5209a412e826701620c842c0830f0e4a255c27684e5222902c63948269047e1a9c31180b909da02c205cc729047e1a9c31180b11b8a099c00982691f9605ec11f8263284a015c07d85f70d4e188c2a280b91ac2145448e40b98e4e342a058cbaf179a2e54516872680c708fc2fb942500ae03ec394801304c6132a02bc0570e52099c11f825d00c659a400984d10d4e188c0588bbb01e236543898d8e8163004c02b82670e5209a4268837b0a36))))) (q (q (q (ReplayFast.packedGroup 6 0xa3413290f5225e250c8b5911d0c8a060ca8f8515028e459417782c92211060e01a8fd52f32061c1d3417baf3205ec01a8fd500bf017c0c1821504c2510a0c1d167084645a4132911d0e16073208bc18b022d05ee1e681fa822f0744ae540eb822a017489f97992b3222143e8856701d652e48a640eb81d605dc0eb40eb80be017489f8623128603ac2ae81cc81d7045c129846680bb145c01ec03d04d245a48b6805d227e459c381828d22d617ac075841d229a0bf4a8240eb80ba44fc01e916d02f6425202ec05d04d20994108405d807a42548b68959111223fc134916900ba45ac3d386b70eb24a4202ed79901d62f0452d403da2da07041e69167007a0174a2180610306108c8b48703039a07ee73d855c839b279c0c5c60904b643720c1c3cd04d210b202ec1c10a1e45948b3916d0be6007402e805f039a43748a694e913c61184208403d8a1e45948b381c1007a05a40c58187030625b4380846122da4474383868d0be60f3c44488ff11ae1ae499a82cd03f645320ebc265223907360eb81cd076a141217ec90911fe0a2417e8e9313e9079e84a803b0ba60f344ac888725a62674897915903ce40d4795843d1ff1079e0f3811687e310f41f845d985b2548438298368ba709a48b44557867a2f621a5c03100a24cfc85942498aae21920cfc3412cd1037e40f819f01be07e20cac34b2fca056437781952c9a017401f8248834b06945ab45cf88de00d4332843d8b7a10f20b6c16d22b915ce23e84b92e8615cc275430f8eb244d2072c941110e4b4c44687fb11064a9423a85ef061e3064a608e1d01ca5ae22e4c58d3075171688191411f0e151227fc4312662210a26dd47b07c90e561ca865f034512965e583d917b21364567435186a20c7a23fc47f2ffd110622091808943067c5af4275a2aa17148b94263862e196a0fac49b090a5c12026c04d04ea098c0fa8b7688db3eb42368fd288872ecc9e18b7488072cfc57694ab161d0b0623984db26210ad63048fc4807344941e6803901860ad452a42a383da4f2c18e40a181423a920a7c4b700ca4b1423e84ff0b5a13aa01cc039205502b616396be8013002488b40418942100a004cfcb015a447400482692242145c5a440099f96053c0568009224209a42e4911b008211844f782c10a2e1cb4a2b404184d2448c3158903251a223c05a841d22320a8c32290eb00fa010412d90d32e76278cac08305223e128c1408cfb1dc10a8e134953f2245002689082690c86119489185e90b9e10dc25291190c0e0a8c312889d1206110c4478009123d173e20e80b48b9b0f64a2b42e3858e5c420a7cfcb0b924492056cfcb0a321b0a027c5cd165e0b8c01885830b9a313c07280ad1ae60ca40b48353069a0d1c5398a7719b6379c6898cfd0dc221e4430814f078e013c028947c85c717342c18c4f0b9e09640c58329069a35cc3138cdb07120ec443c88591f9e0ca408a8941110a0b8c3e88fc51fb242cc7ed45cf84b2062c05a82670b9a01840b48fdd21ca0144bbf83cb228d173605a83c50a320184b0b43c5878a023a19ac63b066905061b181408b874dc44be45bba07640fc80c8fad0c0a40922afc55f0d9203ac5ac8b792bb5157e36485670de1070e5d98ac317b2070c5db42b382b2177a14bc7bd052d00061598000875b00541d644c5867a157a103c207098901e61a680788b7303ac1484509868214222d2ce271bd10ace01d82b2811f078c0474019803244422cfc5672c2d086611b8218800f11cc0034409858e10221b2c2c706c902be2b380ae8b3b0e342dc44f9866e20da160c583090908ae1bd84f883db173c11582c103d9004612b80110c3116163ca80248ad7283c84c42a18542103a2b3c0610169155ea2e833d0249154e8a482d9211d152611997a103c1151600991288a6300b4136452b87ba1e1a19ac363086105ee13282690d4e04545e0833502f502c67918e93020e02c2189c3ab019a0c4a245c3ff0ad50b3e84d80d3210903a6074802108610b061138adc84bf33b412f40fd8dae03f20f5c4d11b865f7453a40fd81fa0a24167858d2a1e1a640f582c0859f1d0c16740fd8b1a122c07e950f2ab609648c78cac89171b24369858d2a1e556c047828901d60ca43b487730af21434962835505064ca4245986b0f56197c98283fd096e370c39986b488b7197c250409d813a116ca8190708a4743cc4a8401f803e1932099c01f026504e600f81388057007c01544ad803e12b2284c01f0c6d0ade00f82b68747007c1d14507803e1d82282c01f1981140e00f8d6c881b007c2064501803e2762192c01f064913ee00f898489db007c40044e9803e2082273c01f0ce5024e00f8092853f007c14f4413803e104a266c01f2005132e00f89fe8407007c10144c9803e1322263c01f11f512fe00f8e16895f007c6b544a1803e188224cc01f15e1125e00f8a1c8927007c5c4448f803e42b2245c01f0a09122600f89f8890f007c3e94483803e2aea238c01f0f9d11ae00f91cc881f007c2074467803e267a22fc01f0e89111600f897a8807007cb5243f5803e21321f2c01f12e90e9e00f896a872b007c3a04351803e21721a2c01f10a9068e00f81a2865b0f645ec430d82ea3eb210ec21d076d0b3e1418372858b0bcca8141f9874e07e2077c0ef148d0aee23a803920e90a96adc8eaf09d5) (q (ReplayFast.packedGroup 6 0x443a0ccc021082d03de07b83c682f70d34064415f85f649ac064415b828603220a9c4990191053617c8087019104a6631840e8247197c30081a2823f0bfc16580c88143130c0504117880e040618180c881f70bc44ee40c9998603ec064858119ee305c2bf8cdb024615c467740fb8b060322071d32b005a49d2070c3fd30d5032607180fb194e0ea467880e10f7a1bf4064965919a2433426885670aee162c1ec8cef182e112c08b8ce9154e054c080411787fa057c00f842e82032bcc4a980cd18e1038e07d8ca7075233c407087bd0dfa03248668af304522e345c78547029615dc2c58cef182e581c4a988ed01c649ea07dccf101c21ef437e80c92cb233448668af30452159c2bb858b07b25e7c6778c17089633a455381a12c0e23d407d8b8d068e4dc40d8826081f72bcc0a6831318e1038666180e119ea157c67b80c9219a03ec1c6810081f733d4070855f19ee032466890cd09a233c42b381172739038607080c90b124332070c37b0192334486684d119e22bcc114856719ee038407d811790fa15dc2c58c17094e33ba07dc3b71985038667b8cc306f60324b2c8cd1219a2bcc67880fb07924e74674887d11e2207c2c58c171d0203842aa857719dd04062c58c1681f733c4661837b0192596466890cd09a203547a8934a8193330c0808b8d19e21f0457980fb19ee1d6c60b80c9273a21f44788116819308b409b85d118224ddc3d980ab01924a1207dc10119e21f04579822927320dec08f88ef11ea200c43f83b9065231c49ec80ab01f602cc2c48cda823f1f0457982290b51045e579822927ad040667887c115e608a40b4811719ea047c6748f510b5623bc47a8803020221fc0a681690f822bcc114832929ca31c447997d1062601b41bd8199016a157c67b85d1281e27dc2ad840e823f05a4678811f283653944a4411f822e33d40b48cf10f822bcc114856719de16a447488dd11ca0ca4a728c6928664b14b348aa919ee13c430f873904ba1564c23872d086e164c2074117938233c2086c15b27d5035e0048fca81ab3ffc2f384cf0889034ebbf811d0c52242c44583d51d5a1712068d4e92a1e059c08640819cb615a40c240378a2e00da03dd1791fba09d481e403da28e00ee09490e480573f1c86790fb025243ba006c20d05a9002e00480610e5a064401e800b001a0b1c2a982cb088211bc6f3851f0afe3be4976979f28b9003601e800b00c20644396800919ea0bfc0069143211e05dc0428bfe801b0034268802b213e0f4477b8e0e80570034531803b07aa222446b802b22f646040bb846f0a9e05ec6f3402b80760f5444287d1111223fc2ec400d94c645dc8a2917d213645fc324846f14065da40bb80d101aa03cc34485210b4656e4a2b400b807a06440308a63001200348bb9145213645fc8b481d712b2280cbb484211106002c07985bf0d12454c44783f707f2128c29082a4801b00f4030872d001200342a9852d088200ac23a82890cb100ae0048a0b08420b1c16589d51df2170a006c03d032201843968cf506060dec0068421227e45ac0f3916c801b00f40c8872d19ea0c0c17f80090eba3c74144802b001a3be4a199688805700dc847909904b60b3a006c03d03221cb467a8303051201845318009001a45ec8a4903f02ee00ac4f2400d807a06443968cf506060a2401b806114c6002403d903d205e40e4818895914064dcc06997691106003400587570ea61a2c952888f123e0a0406b8271204d01ee01e81910e5a33d41818289006e002403d817714b6450a03dc03d03221cb467a830305120184531802b13ca047c89d880b0c0e2412015c2ff1e3a1d7418181bb269a020403d83ed1742007c140839d022e02a4118802a807b06440308a630e5a0024213841d039a06e484a8a0b229a45a401e81772a0a40d4042890b101e0f6413941b983221cb40048061037214b40e8844083af426c16c917e837307340c8806114c61cb40048cf5060606e48be909b02ee17342d18281299a154487d87e111aa19143ea41b999ea1074004806103ae455484e860702ee06e4285917283af0c0c00481d187b2379c2398289010a299c5ff41cd883a06440308a63001245ec84c8a0f22ee45443038625121223fcad780558a1645ba004c06d00120734845803b2242018489285f107aa220c442888f0fa2096c13490d3224618242cd9337223a2d242108055223107360368009039a17c4890806103a2108421591192246181c0e383cf13ce220c5a4888f0a2a447c4f1825b21a5071e1e680c31cf6071a0e8c06d001207342f8911d08de0f3c44287d104b609a48698fa72245073603091248317134c4bf81092b1e5c7a092d659024a0cdc43241878346060e229844d09d63e820bdc5211df1045e5d083ed0a3e11c455083ad150202a2075c7671be20cf4065cd7f09aa2c5a02fc56f11d603c202ec26d005f459c0178269212a45a4075870b03ad00be01e8285005e0f3402e8c1b22390176017806122ce017402f91690e16045a02fc02d0079017601e805d005a45a202ec3cd005e0184311817b085900be01e805d04ca00b412d911d22d243743048183019611848b385d700be00ba0c1c25b21ba00f4016916904ca447402e979901a6459a02ec05d227d00be1e6802f2f3200d47ea914d21ba183401e8215019603141418289005a) (ReplayFast.packedGroup 6 0x1e8c3d5845a812b106411480f504aa2b641268fdf1f923f14347809484ab298c870917722f22b4c8a8910d22f643e411b83bf0d1e1914799424d94c62b640ba8019042a422484f90910472191434783bf093903d607a82479fb63f643818fde81eb298c11e90e122ee45e484c9151221a45ec87c83bf0d1e03d4322808b0f2d08f656c8175048d08a63278ace844f444c84f936f229108967dd95091fad085687c90fd210e390c8744001a2fa00048a2420f841e3eb42398fdc841f0824239917d003345e400c827f2139082680c903f205240ec721903884075e4406441cf81ce2b3a086c257017e0432008c5b70021069e79a8431034d041612783d68207041413381470bc2040c3d18eed0685072e27085ad11cd07261d0822d070506c611e86172e41034620c85af0a6e0342029d58107ee014c7f0418d831a0ee20d5c28b1f99068686090a12a0e3efa0cec31b06320fd410180bd15a1065613d849883031cb40948515258a497a0a5c1810d0e052a0c0c7c90b6200140cc414b862e23140fb83a10af64c5a077c0ef02a1050618d83f48233379c2ab8d72821b120c1fa40f9875603341f340df88c60ec206dc67f159e0334112839f0531035621981b109d502de26884350866596c1fe868080f301e463f40298f22503c014407995c601e464d8581192a1f0405b858d0abe15e4602837b192616242548c86816f01e464d80b70b1a301205bcc9900f2326c2c08c9515c602dc26884d9033a321a05bc0791936160464a80b701921f0419c96cd10fa23c457182270b5102de2b384b304e209ca03cc0db180a160c64a80db180a1d4403c8397021a02dc1c58194816f1d4403c80db180a0e5c0d5940f021a02dc5bd80d518ea08241a486ef019257ac19b80b500120a7c351927109d9035608686fd01b630143a88079072e02dc5bd8ae3044e0cc4499887910fa02d4409886111e218ec89a862b12064a3406f8c8f01aa4f5a06fc3310296150c08c824d0301036e57181bb01b6072464a40db816e2dec57180db0192072c2bf8c8681b7037c05b8b7b01b631d4198966310ea052c571822713e227b41d2834f193202d407c81cf191d03e657185711636324c64581a101f1037e0a080b716f6036c63a83312cc621f40a5838d15c6089c05a80d715c644840ba80df18f60e4c88a4141816e2dec06d8c750662598c43e881f0192153410a40db871a2b8c0a08567192a11dc9cc80b5190e134406d4141828232641a486ef09fa02d20a0c0b716f60cf44f889ed039e323c2b881650df214ec7018c92816f02dc63a87510282095464a95b50169050605a80b718ea1d444dd8c95041e3014042814109a21d6a05bc0b5010a08a432080b7180a050464384d109c61d6c64a4229816a5b5c64c83330ea2095464a8583180a598c43b890101921abc4a282158ae2324a107cc1f0b0601e464a40b795c602dc3208115180a02cc2ce419d8afe06742c48c9a833b32542b3858b042a30120cac195019101e664d856718f601e457189ed13e231fc602867d09a2136410a8c8680f32b8c12a85a318f608a463f83810b16321c26c93d7163e23d4194887f00f22deca31819d019106561a7820e80f308b41a98641026e01e40ca858b019213bc204419d8736083a06ac4d9033a02d406a8c8684e731fc64c827313822dea139cae309b21624643427184e209541a6979484e31b5c12acc9b021b2b8c64c810d16f60aac63f410d839231fc086834d019202d44d6808502aa323a086c137045a043412a940718e909561999362821b0e1c0868c82839330142b381c9190e31fc3ad84d1042b036c05a41c989b21d6c63f41c5abb203220cec4d71915036e9d6838d10fa129c2bb8c92803f02d431c84d100e210bc309901f032605a400f85a326d6471c2288c770f3a128c12a8e7b0ace0cbc2688fcb209e1374815401f8512007c2688071085e06741fe80db0ace0974247832f22423f2c827902b01ce112200fc4d100e206742b381930896007a0cec193022a4f2c1bd81690339036e2688193022a407c9e5837b02d2036c0cec43f10ca517453a8ed105463f2cb8d846110fa207c0e281c9033a039c01887e881b701c43418453003d01c605a826700e201fe28c937080e302d4138828904ce109413482150736146403880db206a2b3c5b580b3065901c610a8267005a09a42fc80b5084a106c138863b05020a2412e839b0a320bfc14e839d07260b1c1bd862304e603c40cf82b1081a018413a830500e2212c1468bd90ece4204227843717762fd403f8b6a851b0f74240832484eb212c567407184e6018413a8acf02ee01c41ec8c9084eb09cc93082751fbe1c1c4258285977a2db46018b07175509d648780e7208201cc3f58867067e1c1c81f4273a2423f2c4878acf01ce40aa10ac0b50c7609c4144802d04ce109413483cd0192058428c80c90b3208544878acf01ce10a4815427184ce00b428c811684a7313c56f84d518b108562b59120842313a495441fb8abe1f0c25983990f41032e0658d7283cf29440c689b91b2100ee8a3803b22f9076614887df03b241820ebc09309d507460df89bf29c105860e08bc08257145c92f401f8256098400f978082bb05740b0850503bd07361cd80c883730e7406441b18862123421940d589be0352000c2f305e20b948bf909b0002))) (q (ReplayFast.packedGroup 6 0x2f64773816d149e1d648358031207d014e8be830f22fd0006064832900020e6c12c834f068201e40d2817b0506031405e81110b06077c7ec909902e243e4870829522f25dbc8bb80ab03560eac01984d128ae07ac21a882d2e165c3c0bc85c907e61d542d240339fb242640b58171006643e4870829522ee18248bc976f0356026c27584a300a6454420c84b703a2450c6b996470a461eec0d4405380a6268c44c841f0c3a02441ad8b14822302d400080c9034a05ec0628135069e09640f880b7013613ac05e80c1026a596c0b183fd091214142188511022107c62c1800082f70d3c12c83290b16160c0bd90e122ee45e47ec9039036a45e412581f11a6615ecaa6417b8b0605ec0efcdc309de026a0bdc39b03be04d42c180cf2cb6026c27583fd02f5069605a80c9000209640d290e122ee45e47ec90992ede00cc83541a5865209641a781a50b1a02ac03c834f026a0ca42c1831d016e07fa0dbcacf09a208840ff41a5826a2f2c2c69261034a43848bb91791fb25dbc83541a5849609bc1cd81df026a01e42c181e72cb62fe40bd80cf1292036c1fe8bb282f75cf429c416d8a8a44dc23a902c80ab069486a4001816a05ec064834f04b2015400081670082125421a809b090a02dc870917702da45e2020c34f060e0ca49e68079159e033405584d109be18b407683eb0ffa200c455887b107e110a000c0550b1203240bd8259000201541a78167036e033c04d926108c20104870917707b247048a1404183561b3c930852b08c22b645df8a1304ee0104104977f1f763eb435d8fce841305d484291c1211d010623083db083201044bc41b788c22dac2c881a50b120c9a0d2c5650a89059e1ec8d54812b08540ba901880ab00040bd807901920d041a78259060e01541198095050653a4a8781a5036e10d404d804503d6059c43741b7aa1e03241a084eb036e1b5c1808b590f061cfc0fb848b03ea18042608f93072907d6a878045090a152a0dbc4eb01920c1c1a783412a1e06940d581b722f23af40e88045090a60ec2a580990f4a07d20e8c4c12c7506de0648bbf036e163a0d2cacf17b2069426c8bf8834b2b3c06680ab065207fc07686d710060c045ac878311de21ec39f81f7107e1ed4bb0409580aa05ec064834f04b20ca404a80a50136033e05b90e122ee45e47ec81b5207102965678bd917f21364052409580aa05ec19484d1014a025481c80cb861a406204ac0c900020ca40bd80550d9e134405281ab09d6128c1a7825901962b6404a8751019e3f742f48ecb1fa63b9caa682e90ac208947ef40cf95b2128c0ba909d210a17a476590930982171c773909105d2560411e909f111e240c4af40958466096419487c90129032e25180c921c245dc8bc9099041218240df84c10b8e3b9ca7c915105d20d5c029917b11321d641c840958d9e134405281ab09d6128c9308bbf2cb6284c0b183fd0862032c04a8fdd1f763f4c23681d08197088c25c8ee7097609041f18486814b2fe44a48bba80ab00040bd80c904b216040fc828329d2015421a8013008a60ec193809b185218d43d298110196094c1c681a48137314c7ea4055a9d202ac2c0807901920d3c183832909a213843b881ff035601547ee8fdb1fb23f1c7e286450bd2182404d8fdf05d23f241ac8e97019d026e381853c80ab03240d58581069e089c870917722f2426487c823700a21824bb7864500660154174910d06b23a5c04d4055a13245e4a878581060245ec75e8055228611a43ae85af1d5e15c428f915d0b5a029202ad0f90c8a1214c1d915d01120f047f28054844f032456c8175213a421484386450bd2182411382e921120d6474b850d212d089e0ba909d047a427c3ac8e2a835706ac89941ff959e0334076880310f606345dd41f98b0249840fc84350026089c81c90191f5a28bc81d81ff2049089e19382271fba3f542398ebc844f0854870917722f206d48b3421595b205d484e9085036a42520fcc6cf0b02138433581f920723eb48168095064d07e61148209035602547ee8fbb08da07e2104d1792266426469981f9837e313a04ac1ab02ea13dc75e40199fba3f342368ebe800305ec03c80c9069e096417282f305020a2493081f9012a0854387820908c200645ff80011f763f7c7e483d90b6a3f3a000c0c924c20bcc172824d08320004113817521c21bec8a14227a13e296c847401981920bcc1a7926105ca07e410a870f048e006406482f314c6089c870906b22ed089e06482f314c60b941ec80010e06089a104c2f3069e498417281f9042a1c3c531837b065202cc27582090946095c12a824d15b23f747dd8fdf1f923f1c7e28fd10c8a3ae4347823b0c120914334425789d610641fe84b70e2a585c7338d7327ba378a126c24d04a9085605b871684130bcc172837b09a202cc00cc0f508320062059cacf17b202cc5b0939916d102562bf80c905ca0bcc14481f9050205ec1a0834f012a306c21884e10452006428f85ad0ae21a6c40696171bcd0066179824705e60b94000823d0032085415d914283f308247d6409581920a24930839305020e7417982e506f605ec03c8341069e09641838329012a0aa438783eb041e35cc6278bd9076e21f46f384c504ae2c6c6878b2b1a7a03340fc4257898a06946eb83e12cea15c46ee8657138e10dc27884e90a76) (q (ReplayFast.packedGroup 6 0x306c26882590652498c49193b326460b147b993270a1a5e24059829d06d23cf416f82170462216c42c87c903ce23c44588879108616a49e183b101c235f2059c16901ee4c8c02484312efe364c1bc81130f46125c994869d082e08c402584eb081611840528fad205e312481e40a584be01bc1de83d50796220c7dd8fc72eea3802037cfcf228e423c86b913d2282440cbdb869100dd028634c83552e2230943d4801d266102666b98bd9189e037c42b84f88043096408880210ea2016412f800105021dd4b308abd1e2e11d4b7f402184b2044402c86012efe306c00082c705020e841ab8099014a02cc11980210692259a010c43106ce00841b483570222097c16383550f920c1447e82b9118a1e545d680a101ba068c103859f011218fc290802b266620f441c87f91116236494980bb12ba06848a1811b14ca153a059c2c7074210c46aa85ad0b5e1384294816b06aa05c418288fd0142167c10d8fbb02f24262052c11106ae0264163926312cd0266b308abd0f9a3c5a02cc51700b101d6263820502cd0166000805900260d744d7807504b20b1c0528283008a02cc387849b018e02642c0855f016d026604c8ad50622191c1bb83af0d5502ce2428045083212443e5950f018e26344e283df016603540fa84db0b1d02ce0228491018e0264a7480d109c216bc18a879e814b000402c801300c60d7403a8259022202943878215039d029602c80010026467c1ae89af14c601d412c82c7065210644ea848d03f20294b2d86fd06924bb409a405980ea096400082890502016411980b301cf1c3c0d284a517f102ce088837b14c60b1c2688419091a035407a80e70dfa0d2439a92ed03f613d425d8c970d1202cc0b8813522f2438487c916f15a6191411b83c31e6504d609a8fdf1f8a3eec7e889db1fad04d60ba909705c24242088c5bb2071039e20c80f501aa128c2468a63058e0d543bc830501ce1d441cc876f2536241c2b9811102e203648bc90391d964572088d26102c603da07ad2612ad61a7c07a811081cf0e8438488c505720f7c1f24059a4c2298c2c080590e1e04d42dd81a5159e05ec07391e70dfa30044d989b71fb63f747ef8fc50c8a1ab4c2a41a5a4c21c3c09a85bb012a05c47ee8fc51f8e11cc3304059858e10642d684e10b5e069437e83490e6a06a402c969311cd06a6ab5824d022106962d6848d08320b1c2c083a106aa05ac1828171031a231428585712e8603648bc90991a66086a06cca6302f203647ee418da4c255ac34f80f581ea09320bdcacf17fe039c123417982ea08f40b7908482e32b648bb416b97fe08a448b40758a2e01d20b3cd09074101d6991892324c6096400082c700ea26bc0b382830936543c3a382bc82cf498c16389af25da004c8cf93b3124605a493085b902ce036c0b18e9282cf1604118831103d220a413b83e11ce101d60b482c705120a04930811125da03dc03a80db02c61c3a06dc0db0269058e20c820b094601cc7ee8fd901b33f7c7e8891b1fad01cebc180730fca223ca8a915722a24364302909080eb05a416392ed01ee49849d985a30462072c387813501b201d42a88fdd1fbe3f147e38fd70eca234209ac717207101d62dd80d901ce154448c807481ef49847ed909b21c643ec81d9171046e014404583c301ed04469308a63058e5a3c55e956b0d3e3c5c09a835707421604088813d891a026a09ac08b2ad62a3cb478cc5162a1c3c41e88390832225c3f687d10426593a098c06f22b90446160870e81b703642e6409b883213acb2784a30d6502465d6969280b7016c56f8c59019a04f202dc38f043e2d5c85b8e048083163c27583a307fe117c3d44019a07a3f74872916b00b6451a000c2650192000417a82f105ce00648bc910d226645ec0489179226645ec3ac910d0d1e08ec7ec917714c60a4481c825921c218240da804122ce11f477340918506178a020cd33046a457200cc0c900020bd41788041069e024400c964106820d3c0b480db03c6026c0888589177d0446021828305e20b9c1b981af0f4a0f64209949f1835026e0f186bf00860bd417882e7277e026c4378b590a3229a421a850f2d82527a06dc14305e20d3c0b482e7028a04c406d858907b22efc2188e891ce21014b2d40db85223b9c28c8c1b2c2e10c427583fd021d006605a858101920004020834f04b20bd417882e70652006404881670137078c13e93be812344d42a28fcd06fa44e401a8a5a80330324029814302ce0a442c08ee70122026c06c80191d7e293c5fb8465036a40ca06cc9170e063f7c87381b52301026e03c8581012247f4148826f1d7a2fbc270809b1b2a063443a884118ce34d42a0409b922e1c0c06c91808123047475e405382da004c89a854521aa0df41f486fa808302d417a82f105ce014c048828303c6010c35f8079069e09641a68341008260049df94e9013621bc04b80992cea1cdc5ac87830a3212bc54485350245024602982f106520a44137825900f20d3c1a680cf17f202942c483d903ce306c06d894909be2eca029c2f10b02014c048834f00f2026c24d8d548137078c18380ab065260045ec8327159207fa048c3c50a323552029c58105ea0bc4173829104b20d3460080531fba3f343ac8fde80a7014c048903d21ca0d2c8c0409180a6160453180911aaa161c19380128123) (ReplayFast.packedGroup 6 0x4f43874021a1c6169c8a9401da26a00842a2401baefe49847dd9085213a426c80c908f049e2502002c7b12301000e0028001058e000c04783d9092a306a006cad5182a03349424003800a00041638003003600ac2c0855f0d7e003400e8a1506aa16242bc850f062a4b142dc8121175a152200ec001058e041c4c68431068e469c97685d5265216e41b5801d030900ae00d843107d6306c2688003000a096400082c706520034083898d00560c1c50a95a70a36014c2dc8ad5062201e4c30826f019a0db450989df07562bbcbc481f70f6a16b435f87c9182a07841a48949250a16a40a48a0d11d20f4c1fe81bd186500ae00082c7001a0014083898d003610c460d818906a60d1c8d392ed286e17542ed86a12652277c07497890f9207da006c01b07d25dfc001800504b20004163851b00a625a45588b9b07aa222412788ff21ca434416890e68007000c2c0837b000a0454194801b183613442c4857909d61304b0b8d73189e1054337400386f6001408a8001058e0ca41d0807900060c1c50a802b053a0804ad3836705ba306c218986110b6216426883eb11e222c443c93c301be00ec35f81e111fa283400683552fc60ff43da85a91af900ee06f84d11aaa13846b98c33139e100a015c00500020b1c001881b00f20e841ab828106f6045412c8329157200f460d83e90082146c384840b0a1e1184015830506aa1bf4b5a8eed0d4a048c3018047282600ec81d40479f9e45148a390d7205e4504881913d07861a4407f821880570fa4bbf802b008e0f5444192a5263e45843e69032808f3f3c8a1914521ae29940b7404188620fac2688d5509c21164b0b89131ae6313cb66887d103e22c49e1864b1b9500f6023851d0205000e00082c7074200140c483470006041c5cf92ed06ce26342ea818526521464218801d975a0662001c001058e05a41d08357000a0a0412c8ab90036306cbbf801d0a361c24205860108c204ec020803d0c06124c280804b009a000c8a1404d80760f2c15a40419f5a4094a4c902e807b00f48bc91430f9a43e201ec0030076279c123870312a900ee8be87cd21f5000e7e79145228e435c8a490ef232e29940288002803b0fa4bbf8c1b000a096400082c71aaa13840409617009e3eb481d9025020a40ba00dc519000b096400082c700b210c400d801d000a16042af803b06aa00f42c082c70abe0d5418b8c1b0082527c25e85968083160424a85790a3e186c429403d809a36f201dc005003a006c02c8c1b00020b1c93193b3264600ec1419491007a57d415e403b800a007400d80591836157c9318001135e16042188495293e1dcc3b494e901fa12f435884fe800b007400d80592efe306c12c8001058e0a0c03c805b000a00ec11980410692229c79e80912e2101061198431058e0d543e48315062e1c0402095032f12018c1b74041858e147c78e971f092a31ac2b182868077134416383291aaa1384a87803b06921f1cb88853e80770c1c05582c703fe06ac56a831106c2191c066873d0a664c1461c811b2d45001621882c7135e36f40028055092a1b3402040059d5a2a1c4d7825f08625dfc1638d5509c253a404e803b0dfa16bc002850d082e180c069941280770b1c1aa803b040a2b1a02dc2c724c64ecc991803b007a229cafa9710807b20a4529403b84be0b1c5438ead06e20c44010cfcd21aa093c1ea401d8036016412c8021003a160401d82330abe16042188001058e00f434c800d088e016c031cbad1d49016e16d883a807b0b1c02a8dbc8077498c00d801d0042016412c8001058e16e401d94c70e86284c3b9858480774c8c0b49345007a53e4b0b858924810076010801b00b210c460d825900020b1c00e85b900b600ec1198063069202841b694c680c70034a8183550f925e243658a2b04c5016e00d805900023ab45438dbd003a008460d825f0862096416385b90076015437e86cd096201043018461282501561aa804da31e596a01dcd5503f10076010801b00b210c41f58c1b09a2096400082c7065205a493189232a063dcc2dc80792f1209bc577803b03ce1f24358804d108e1e84976801d06da13fc07080af00aa016c60a404d858e3dcc01d81ed264605a4353804909a200f41888361045630541ba8ae7052e0d144a487a30172137c6bc403d82da015201dd32304f208c4074402180b2006c21883eb18361344bbf825900020b1c3008111135e014c03180210ea216042af803d04660d541828315007616e4137830b15b63b2c5778078807b498c4534021935e0b1c1888a13114e1d7478e846b01260a9200dc28900421dfc0108059009210c460d825900020b1c14083a10166006c1b38369014205fc1a48497058a3dcc0a58074803702cc00082c707420d5c01082810d4e0164024837b0862306c12c83291b2600f437e872100361c24205850d08c2137c108804d20723eb4812902f01965262026c25f2efe01340b8806f07aa279c37d88830b7a59c4867404d81ee0294037804b1306279a00dcd550b5e138400d9617013100f616383a106ae0dec2688355058a3dcc182918f0a1a02ec384840b08c24cbc015804b007a013481c403d814a05c403787cd007a3f72052d77f014a03da05dcd5509c2115cb0b8bd9189e244c6b98f3706bd02ce00082c700f20e8414080210d4e0dec02c843107d6)))) (q (q (ReplayFast.packedGroup 6 0x1e44136843500f2069c26884512dae000c055828320fe006c00694912dc500360f3800c80373f342a29137225a43b401a846920e9000e064808504da069c218861f07d610d4268936900f24dc4bbf826b0d9e09bc577801b05ae008c001826104f60092001c751207e053c0014023862209dc130401ba26a151489b81f32059005e000807e8023000400880090326448c892911717fa071c1f840118002002482440058002005c396851b000200140048011002e020c042825b0e5a0a0414483b314e2006ca728c2d05a659a42738699004610b479581ef010a1cb437e8009024e103c0498603024a45a4a09913e80471cb4b34984708421b940c182a08037160c0028001002e1cb4004801109fa1a4c37589a105120a04538808501c610ec1d08c1d0afe04a419585710e923caa00bc011000a00040048085085100461408289000a0004004806d0022005c01f825b05d60bdc37a85190c02006c078819f01f60d4426584cd0dee060a00dc2f70c0201e40c882eb04960c1c1c9839d06f603c40cf80fb06a2132c18f84cd0f3615fc21b81fd08aa114c2d984d10232006c6b740178002149c00b80050002002c176801105020a24004851704b6020c078819f06a2132c19086930dee1b640c340178002149c002800100160bb4008839305020a24125839d00120dec00b825b00f2008c078831f23160c82011c307001201b4268842109c2138c08c80f12866585c18f84370292006c2b88c39162e128407c401b876e21f440288b124fa4f945678b3503362cf200bc517001500460428005800a00041408289073a10ec00d84290ea23f2c89290eb2056008c32280312f1e445c20c80170a3a144c0c88010802f212c3bf801680370004002839d07320a041448193203e4c741369049086a10c49b482c3096e02a41304005800a0a04000801b086209b49b4861f1e6a06040158001000a611c0718289003609b42188f350b421ed407782a300f20fac21a84d1109600cc26f8acf019a2f9425a8bf8806713ac5ec84b72c2d00ae00080050502006c13684311e6a187c9b481810325006e0008a71000900468919125004617a420c801c800b0a2400282c70002006c00884292246008601c91168023000400282890502006c13684311e6a00443e482c70326407c9e5931d0742056454f85e102fe05cc09d81b080370a041448005058e000400d8419004210a4011cfcb22464494875902b223a17a41604021803610641e680110002064c28e81c10322173200dc011000a0b1c000904904da090c03c801b0a3a144c5318191085200767e5912322424464170911e80371f24163837b10962b3c0668bff032217fc36d86b117f219e414d8bba802f3f2c89191212056449c52c9118802300041bd8005051209b403c82c7002210d42188d5502a23cd4554960116424b141cb801b022a206c0a3941b002e010200dc84b0a1a006a008c0010022256c22885170a32212c00d40118a32000400282c705120a0413680111096145c00dc19117fd004627184e126e21e4480f93cb046213ecada801101520e844869254800b032400085270192001417b800110964dc4176826d0512006c21a843126d224f430f806511c6015a00dc517000900567e59123224a44742e79116800b03241cd8001032203241c98289050200141759675028a00542ca92d10ab60adc28c925e802b09b479a8519086100169b8884b023e0a741424003a2c63b2c8c04001816a09940018005018a00041638003005600140f18259003600842c1977f04be0074218843509a20ca42758bad07fe0ff4200858d03ba2124011834913ae229c79e8015096236f4255838480470b1c0ae835480430a24002401b800600140f1802b00020b1c1ec82830512004c00d84190b06163428b81d30162008477685a506ee5cc2010c2c706ba02dc058401b800a0f641448013008a0a0c12c800303c602ac0158001058e0ca421984d10b0601e42c680bd0a16145c0e9848914c60d748cf801b0dfa3bb409a83771701006e18e81ff2cb600ca002c0030b16008c0018005086a10c4010801b04b2000416384eb09822eb420084ed2efe0fa4b0b801d2e42163450f40238006079400dc0030b1600041638259000a006c010843509a200ac001832909d61304b0b8d7317b2008c0d5858d071608fa011d6171ae60c74194837b076221d4434858d0af625246f28ddb06460fbc1cb8d408043160c001400580060f6412c80210a32004c0dd857b0a2e0444000800514c64984148954d0e362b6a010c02103ca000a010c517005609640888a6307b2000c00082c7072e0a042c180210dfa0d2401d92ed057a0afc0798023021215ec34485db03aa1174b4984a3007a0134023841901cd011e09a8046809b43848bc81311fb1011e9308bd900e613dc236807a807b05c407b403b951e5a3cab5803b012a5a341078bd880430e5c93083d9058e0d5406783050e1e127c20c84a3004200ec94d816301b243842d3915080771064930956b031a026a015c003026e08b40f48c2100020b1c0018259045a04dc2c681e902aa055c57a8281097e00ac3208f73025500ae2c682c702ae04dc9d9822d031e05643ff81c9050206ec0888abd1e2e3a14b30850b058e08b409b818f06c649840ab81592766160c0b487ff0502072407b956b01b6) (q (ReplayFast.packedGroup 6 0x16412e8049001203c4013807300460c9408f8eaf0005002606b9125222e43ac153902a800f080c002c2670001000e77c924e8003000c03080010776003403080010012000c005825b010601f439680e3000a001c0a68a710d3200ec269806f040a07f41068377007d0036001806100020eec0058061000a000408b814d04da000c2af80070dfa038c4258011001a06b49f8851708624da423d897f1e6900467e691350a8a24fc44287d10c550036b7a838b07122dba005c0610002071400140078006001c03080010e5a001404283350a623cd49b284ad2b1a1b34014400780c200049b84003801a01840018057002a002c006806100060004009807d04b60044003802f018a017c28240078022002c00680610026096c00a81bb00060014000829101e20194a7c801722ce45e48bb903922ba0924bb784a3000e1c6a00bc0672cb5005600680610006015c0058015017a003403080010006004c12d8e75006e03c200ac00d00c2000c02b801100c20014148800b001a000400181bb00261084213825b01e250ccbbf8039006e53e473a96170112005481c8b09228500562c5810e8023160c005400d80c20004006911d0012000c00591210b0602da006c061000200240069121000a445400880030016162c275965b07fa013c218926b0a3a01da006c06100020024001800b0b1a138c00680ab04da01e4097884b036d003603080012242449489185e90012000c00581bb000a0a4481585752a9a446c329808d17b2379c584884b1692147488b400b80c2002c0018001002e0034030800b00060014000826d00ae445400a911d0066448403483df07c202dc1b285010b0200d402e400d80c2002c0018001001a005e02b8008801b0184005800300ae018400080050006002c136824300f213441839115001a094400b80ab050600844258043009a011c541828e80432b3c06680ed06122eea00bc061000a000c000902b2246005c20c8020801b01840009123224a17a40028003001609b479a807b08621244022800d2a1e0d94171808680f701840008005000609b479a902b002f44542188519002d002e00580c88027004c06440118022032200fc2c7003d01d616381d880e7067c064406f858e062a036c0fb019101960d980c880c70b1c099405d858e1a5202dc2c70565016630a80c880af0b1c2144055858e0cba029d86d0191013e16389d4809b0b1c40d4047858e2332020d4cd019100fe163883a807b0b1c4be403b858e539201cc957019100de47580c8806b0b1c4964033858e5b8a015c3f50191009e15880c880470abc064401d85d6032200dc1450191002e009807d04b600040048003000a006c078819f12ae23ac73a800b00ba119c05f801d24821574075856d099100768998ac91e6d002e009825b000200140018009003603c44758e75033e1b3c13d800b0b0213cc19097ad05de14642c481911e56515c08791668017004c12d8001000a000c004801b01e223ac73a86cf04f6255ca7c800b2cea4ed426682ef0045002e002801304b600040018009003603c44ab814d053a0074000800b000a096c4ab80371852042c89a401da2ce45a400e90948037004c12d80010012000c00284210036009c141907f005623ac73a9675012e02fc28382ef004616043c185248047046401180318a8a28e489b402b81e20022013c42700121b3c01385810daa03c447586c51cea162413d81d6804f03c40cf895729f2585c08c84e30a36596c01191328037004c213977f04b6000400180050016053400d97ad010611fc14e8427001203c428482af1cea02fc08c96a3023a5bec00ec1770e160a1200dc14d084e1b3c7d494f92c2e0534213807d0012046426f84e314ba08cc414860b1cea067c044965b2266450c84c9039037e2c22009c011000209b4001800500360a0c009858d003a10d421883e9034e4da430f80270056140c04f8277014e585c7d1932f02ca076a013c13f0b1a212c0a6822f033a0c6c0a787c90b96585cbc48bd90afa196a009c00100360a0c008826d00060014009843107d2069c9b4861f004e00ac01886d50d8a06540d14031800209b4218861f086a4da40d3800500460bbc49e932f00ca585c08c402ba26a151489b816d07e1009e1368013034e0a0c0a68049004e0c640a094f90146585c1198d550231004e28c801280470644c368c2a8027212cbd6801309ca10e4078401b802200041368003000a1b3c00d84350862069c9b4861f004604b406080bd02820532011c50909a202ac000826d048601e4011884b008641fc0128c290b021b54362810d072a136c27540259f9a05f48994023860e2b3c06680ed0ffa210449c878906762eec5d4837f2779006e002800130a500460009123224a17a47e5826d000600148908011050640ac00d81bb003a445c9b480c314762c2484580890a0500760a1847880370004002800300220a0c8159123222a005c28c8020802f212c84581bf16d50046136824300f21b3c0558011025a030405e884b029a2b3c0a08bbb12b60c242974011a24a43ac32286cf224244547e5826d0022005c21891171e6a142400d81c70bba49043a88d55177d006e88a884b2f5a139200bd1230bd2003423c4011a24244744ad80b70a121604614400d883214740c885130039000e00b8005000209ac008808526e2) (ReplayFast.packedGroup 4 0xc2009c005000218ec0018007005a003403080710012057c0078027081a002c148827b00a653e4b0b807302b6006c0158a830022295cb2d8c29226500465ec92410049003e00280010c76000c003802d00c201c40788008801b09740004009a22e2ff4004400b800200b400180050201001e00280030002001c98e819302d201c4030802d032e057c083863904ba002c006805b281e123a006c0010c760152005c0d7222e434c0e390bc80134454892912702021d640e389510b821f62001c001005a000c08a8001000a18ec038806105020a24005825d0012015c1f4819701ae449488b9127018640ac87582ad21a60ef411c87cd01ca022c4468051001d00260308001000a0a2400580030c76007c1408071032e09740b48009203e18e431d813b00aa11440ac848f064a19c43608261009601ac795801902c2459c1498fd4801701840008071000a18ec1bd8003022a0a0414481cd0372001c12e8639003a002c0788595099a01b4283879b02a60c7c0fe92d10d82113422984550b66134408c8a01001a05f41fd400d959e2dac4e781c310fa0872005c3e9224a445c061907521d5002606b9117018642f4869400380060004002863b00e20184140828900124dc402b4003800200b40038005023e000431c81b9039a18ec03880610082))) (q (ReplayFast.packedGroup 2 0x134b0b858b007900368929115222e449c5fe81c70eb2199a005c001005a000c00281168013004c14180050002000c003802d001a0184038800902be003c013840d00e6014c005815b002200549df879329d2048404b8682802b010c01380010c7218ec03080bf005639ec09c40118b0215fc3c980111852) (q (ReplayFast.packedGroup 1 0x140008061005a002c0af825d020e003414180750159003600480070002001431d806100e2000c016800b001a2e4c0af81070c7218cc1488063014e) (ReplayFast.packedGroup 0 0x2d400182690001000e00480070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38413 : (runProg 6 (evenMask 217) (s38413,get4 s38413 0) p38413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h56 h82 h84 h86 h88 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38413 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3394,Z6829,(R u1 Z3 1)⟩,⟨(R u79 Z745 79),Z4388,(R Z7680 u108 108),(R u79 Z745 79)⟩,⟨Z1798,(R (R Z5055 u56 56) u120 120),Z1798,Z1798⟩,⟨(R Z2593 u82 82),Z5834,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨Z182,Z3620,(R Z7029 u108 108),Z182⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4632,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u110 Z1955 110),(R (R Z5462 u87 87) u96 96),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z2829 u56 56),Z6080,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z429,Z3774,(R (R Z7216 u18 18) u82 82),Z429⟩,⟨(R Z1339 u82 82),(R (R Z4839 u36 36) u72 72),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u106 Z2112 106),(R Z5599 u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3083,(R (R (R Z6214 u18 18) u82 82) u108 108),Z3083,Z3083⟩⟩,⟨⟨Z590,(R Z4042 u72 72),(R (R Z7292 u18 18) u82 82),Z590⟩,⟨Z1504,Z4967,Z1504,Z1504⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z5730 u96 96),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u110 Z3223 110),(R Z6635 u108 108),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3458,(R Z6896 u108 108),(R u65 Z27 65)⟩,⟨(R u15 Z763 15),Z4450,Z7712,(R u15 Z763 15)⟩,⟨Z1851,Z5125,Z1851,Z1851⟩,⟨Z2645,Z5865,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z233 65),Z3666,Z7058,(R u65 Z233 65)⟩,⟨Z1238,(R (R Z4698 u56 56) u120 120),Z1238,Z1238⟩,⟨Z1973,(R Z5510 u96 96),Z1973,Z1973⟩,⟨(R u113 Z2956 113),Z6126,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3842,(R (R (R Z7233 u18 18) u82 82) u108 108),(R Z483 u42 42)⟩,⟨Z1389,(R (R Z4862 u36 36) u72 72),Z1389,Z1389⟩,⟨Z2189,Z5643,Z2189,Z2189⟩,⟨Z3110,Z6271,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z622 15),Z4088,Z7572,(R u15 Z622 15)⟩,⟨(R Z1549 u96 96),(R Z4991 u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5757 u36 36),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R Z6686 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3536,Z6923,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4504 u56 56) u120 120),Z7746,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1893,(R Z5151 u36 36),Z1893,Z1893⟩,⟨(R u49 Z2701 49),Z5970,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3701,Z7134,(R u86 Z290 86)⟩,⟨Z1285,(R Z4738 u72 72),Z1285,Z1285⟩,⟨Z2015,(R Z5538 u96 96),Z2015,Z2015⟩,⟨Z2995,Z6159,Z2995,Z2995⟩⟩,⟨⟨(R u106 Z503 106),Z3875,(R (R Z7251 u18 18) u82 82),(R u106 Z503 106)⟩,⟨(R u84 Z1422 84),(R Z4889 u72 72),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2248,Z5676,Z2248,Z2248⟩,⟨(R u127 Z3152 127),Z6510,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z692,Z4120,Z7611,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5012 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),(R Z5784 u36 36),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),Z6741,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,Z6992,(R u65 Z126 65)⟩,⟨(R u84 Z1005 84),(R Z4582 u36 36),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1924,Z5183,Z1924,Z1924⟩,⟨Z2753,Z6019,Z2753,Z2753⟩⟩,⟨⟨Z357,Z3738,(R (R (R Z7183 u18 18) u82 82) u108 108),Z357⟩,⟨Z1311,(R Z4767 u72 72),Z1311,Z1311⟩,⟨Z2061,Z5562,Z2061,Z2061⟩,⟨(R u63 Z3025 63),(R (R Z6192 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z3992 u72 72) u87 87),(R (R Z7270 u18 18) u82 82),(R u79 Z555 79)⟩,⟨Z1470,(R Z4910 u96 96),Z1470,Z1470⟩,⟨(R u110 Z2326 110),(R (R Z5711 u36 36) u96 96),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R Z3201 u46 46),(R Z6583 u108 108),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z714,(R Z4316 u87 87),Z7641,Z714⟩,⟨(R u106 Z1753 106),Z5031,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2537 113),(R (R Z5811 u56 56) u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3328,(R Z6774 u108 108),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3412,Z6840,(R u1 Z8 1)⟩,⟨(R u79 Z749 79),(R (R Z4410 u56 56) u120 120),Z7690,(R u79 Z749 79)⟩,⟨Z1808,Z5102,Z1808,Z1808⟩,⟨(R u49 Z2598 49),Z5853,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z194,Z3637,(R (R Z7040 u18 18) u82 82),Z194⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4640 u56 56) u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u110 Z1959 110),(R Z5479 u87 87),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2912,Z6094,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z446 65),Z3797,(R (R Z7220 u18 18) u82 82),(R u65 Z446 65)⟩,⟨Z1355,(R Z4848 u72 72),Z1355,Z1355⟩,⟨Z2135,(R Z5606 u96 96),Z2135,Z2135⟩,⟨Z3088,(R (R Z6223 u18 18) u82 82),Z3088,Z3088⟩⟩,⟨⟨Z603,Z4052,Z7352,Z603⟩,⟨Z1512,Z4973,Z1512,Z1512⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z5741 u96 96),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨(R u63 Z3234 63),Z6652,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,(R (R Z6904 u18 18) u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z767 15),(R (R Z4460 u56 56) u120 120),Z7717,(R u15 Z767 15)⟩,⟨Z1860,(R (R Z5135 u56 56) u120 120),Z1860,Z1860⟩,⟨(R (R Z2671 u20 20) u36 36),Z5871,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨Z244,Z3675,Z7098,Z244⟩,⟨Z1260,(R (R Z4710 u56 56) u120 120),Z1260,Z1260⟩,⟨Z1981,Z5519,Z1981,Z1981⟩,⟨Z2966,Z6136,Z2966,Z2966⟩⟩,⟨⟨Z488,Z3848,(R (R Z7238 u18 18) u82 82),Z488⟩,⟨Z1394,(R (R Z4866 u36 36) u72 72),Z1394,Z1394⟩,⟨Z2198,(R Z5654 u96 96),Z2198,Z2198⟩,⟨Z3119,Z6424,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z646 79),Z4104,Z7588,(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4999 u56 56) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2478 u46 46),(R Z5762 u36 36),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3256 127),Z6712,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3553,Z6974,(R Z87 u82 82)⟩,⟨Z936,(R Z4538 u96 96),(R Z7761 u108 108),Z936⟩,⟨Z1900,(R Z5155 u36 36),Z1900,Z1900⟩,⟨(R u49 Z2717 49),Z5986,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z300,Z3716,Z7155,Z300⟩,⟨Z1289,(R Z4745 u72 72),Z1289,Z1289⟩,⟨Z2025,(R Z5542 u36 36),Z2025,Z2025⟩,⟨(R u106 Z3003 106),Z6168,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z512,Z3880,(R (R Z7256 u18 18) u82 82),Z512⟩,⟨(R u84 Z1429 84),(R Z4893 u72 72),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2263 u36 36) u42 42),Z5683,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3164 127),Z6531,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z696 u46 46),Z4140,Z7617,(R Z696 u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5017 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2525 113),Z5790,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z6751 u18 18) u82 82),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R Z6996 u108 108),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4597,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1930,(R (R Z5191 u56 56) u120 120),Z1930,Z1930⟩,⟨(R Z2778 u22 22),Z6031,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z375,Z3758,(R (R Z7189 u18 18) u82 82),Z375⟩,⟨Z1318,(R (R Z4815 u72 72) u96 96),Z1318,Z1318⟩,⟨(R (R Z2079 u72 72) u120 120),(R (R Z5574 u56 56) u120 120),(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u127 Z3045 127),(R (R Z6198 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z565,(R Z4002 u72 72),(R (R Z7275 u18 18) u82 82),Z565⟩,⟨Z1480,Z4917,Z1480,Z1480⟩,⟨(R u110 Z2330 110),(R (R Z5715 u36 36) u96 96),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u110 Z3209 110),Z6600,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z718,(R Z4352 u87 87),(R Z7647 u108 108),Z718⟩,⟨Z1761,Z5042,Z1761,Z1761⟩,⟨(R u49 Z2542 49),(R (R Z5815 u56 56) u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3353,Z6810,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,(R Z6864 u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),Z4422,Z7697,(R u79 Z753 79)⟩,⟨Z1813,Z5106,Z1813,Z1813⟩,⟨(R u113 Z2622 113),(R (R Z5857 u56 56) u120 120),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3644,(R (R Z7044 u18 18) u82 82),(R u1 Z211 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4678,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z1963,(R Z5497 u87 87),Z1963,Z1963⟩,⟨(R u49 Z2932 49),(R (R Z6103 u18 18) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3811,(R (R Z7225 u18 18) u82 82),(R u65 Z452 65)⟩,⟨Z1366,(R (R Z4853 u72 72) u96 96),Z1366,Z1366⟩,⟨(R u106 Z2170 106),Z5621,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3094,(R (R Z6228 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨(R Z614 u108 108),Z4072,Z7423,(R Z614 u108 108)⟩,⟨(R Z1525 u22 22),Z4978,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2401,(R Z5748 u96 96),Z2401,Z2401⟩,⟨(R u63 Z3239 63),Z6667,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,(R (R Z6908 u18 18) u82 82),(R u1 Z36 1)⟩,⟨(R u79 Z791 79),Z4468,(R Z7726 u108 108),(R u79 Z791 79)⟩,⟨(R Z1868 u108 108),(R Z5139 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u84 Z2682 84),Z5954,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z258,Z3686,(R Z7113 u108 108),Z258⟩,⟨Z1265,Z4720,Z1265,Z1265⟩,⟨Z1998,Z5528,Z1998,Z1998⟩,⟨Z2980,Z6144,Z2980,Z2980⟩⟩,⟨⟨(R u106 Z495 106),Z3860,(R (R Z7242 u18 18) u82 82),(R u106 Z495 106)⟩,⟨Z1400,(R Z4874 u72 72),Z1400,Z1400⟩,⟨Z2229,(R Z5661 u96 96),Z2229,Z2229⟩,⟨(R Z3123 u108 108),Z6471,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4108,Z7599,(R u79 Z657 79)⟩,⟨(R Z1627 u24 24),(R Z5003 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2500,(R (R (R Z5776 u36 36) u56 56) u120 120),Z2500,Z2500⟩,⟨(R u127 Z3261 127),Z6719,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3560,Z6982,(R u1 Z91 1)⟩,⟨(R u84 Z951 84),(R Z4548 u96 96),Z7801,(R u84 Z951 84)⟩,⟨Z1912,Z5163,Z1912,Z1912⟩,⟨(R u113 Z2732 113),Z5998,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3725,(R (R Z7175 u18 18) u82 82),(R u15 Z315 15)⟩,⟨Z1295,(R Z4749 u72 72),Z1295,Z1295⟩,⟨Z2030,(R (R (R Z5548 u36 36) u56 56) u120 120),Z2030,Z2030⟩,⟨(R u106 Z3007 106),(R (R Z6176 u18 18) u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z530 15),Z3885,(R (R (R Z7260 u18 18) u82 82) u108 108),(R u15 Z530 15)⟩,⟨Z1436,(R (R (R Z4898 u56 56) u72 72) u120 120),Z1436,Z1436⟩,⟨(R (R Z2268 u36 36) u42 42),Z5697,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨Z3177,Z6544,Z3177,Z3177⟩⟩,⟨⟨(R u110 Z704 110),Z4172,(R Z7626 u108 108),(R u110 Z704 110)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5021,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2529 113),Z5794,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R (R Z6755 u18 18) u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3604,Z7009,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1046 u22 22),Z4608,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1937,(R (R (R Z5428 u56 56) u87 87) u120 120),Z1937,Z1937⟩,⟨(R u86 Z2797 86),Z6056,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z379 u24 24),Z3762,(R (R Z7193 u18 18) u82 82),(R Z379 u24 24)⟩,⟨Z1326,(R Z4822 u72 72),Z1326,Z1326⟩,⟨Z2083,(R (R Z5581 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u127 Z3056 127),(R (R Z6203 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z576,(R Z4018 u72 72),(R (R Z7280 u18 18) u82 82),Z576⟩,⟨Z1494,(R Z4952 u87 87),Z1494,Z1494⟩,⟨(R u110 (R u106 Z2375 106) 110),(R Z5721 u96 96),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨Z3214,(R Z6611 u108 108),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4359 u56 56) u87 87) u120 120),(R Z7662 u108 108),(R u15 Z731 15)⟩,⟨Z1785,Z5046,Z1785,Z1785⟩,⟨(R u49 Z2547 49),(R (R Z5825 u56 56) u120 120),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3370,Z6815,Z3370,Z3370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R (R Z6884 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z759 15),(R Z4430 u36 36),Z7706,(R u15 Z759 15)⟩,⟨Z1845,Z5114,Z1845,Z1845⟩,⟨(R u113 Z2633 113),(R (R Z5861 u56 56) u120 120),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3651,(R (R (R Z7048 u18 18) u82 82) u108 108),(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),Z4686,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u110 Z1967 110),(R (R (R Z5506 u56 56) u87 87) u120 120),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u113 Z2947 113),Z6112,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z465,Z3817,(R (R Z7229 u18 18) u82 82),Z465⟩,⟨Z1381,(R (R Z4857 u72 72) u96 96),Z1381,Z1381⟩,⟨(R u110 (R u106 Z2180 106) 110),(R (R Z5629 u56 56) u120 120),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3099,Z6255,Z3099,Z3099⟩⟩,⟨⟨Z618,(R Z4082 u36 36),Z7567,Z618⟩,⟨(R u86 Z1535 86),Z4985,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5752 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6678 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R (R (R Z6912 u18 18) u82 82) u108 108),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4492,Z7739,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1873,(R (R (R Z5145 u56 56) u96 96) u120 120),Z1873,Z1873⟩,⟨(R u84 Z2689 84),(R (R Z5962 u18 18) u82 82),(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R Z270 u22 22),Z3691,(R Z7123 u108 108),(R Z270 u22 22)⟩,⟨Z1274,(R (R Z4728 u56 56) u120 120),Z1274,Z1274⟩,⟨Z2006,(R Z5533 u96 96),Z2006,Z2006⟩,⟨(R Z2989 u42 42),(R Z6150 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z499,Z3866,(R (R Z7247 u18 18) u82 82),Z499⟩,⟨Z1407,(R Z4879 u72 72),Z1407,Z1407⟩,⟨(R Z2237 u108 108),(R (R (R Z5669 u36 36) u56 56) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3127 63),Z6487,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,(R (R Z4112 u56 56) u120 120),Z7605,Z669⟩,⟨(R Z1631 u24 24),(R Z5008 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2511 49),(R (R (R Z5780 u36 36) u56 56) u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),Z6729,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,(R Z6987 u108 108),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4574 u36 36),(R Z7825 u108 108),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1919,(R (R Z5169 u56 56) u120 120),Z1919,Z1919⟩,⟨(R u113 Z2743 113),Z6007,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3730,(R (R Z7179 u18 18) u82 82),(R u79 Z341 79)⟩,⟨Z1304,(R (R Z4757 u72 72) u96 96),Z1304,Z1304⟩,⟨Z2045,Z5555,Z2045,Z2045⟩,⟨(R u106 Z3011 106),(R (R Z6187 u18 18) u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z3963 u56 56) u120 120),(R (R Z7265 u18 18) u82 82),(R u79 Z544 79)⟩,⟨Z1452,(R Z4903 u72 72),Z1452,Z1452⟩,⟨(R Z2316 u46 46),(R (R Z5705 u56 56) u120 120),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3195,Z6563,Z3195,Z3195⟩⟩,⟨⟨Z709,(R (R Z4178 u56 56) u120 120),Z7636,Z709⟩,⟨(R u106 Z1749 106),(R (R Z5026 u56 56) u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2533 113),Z5805,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,(R (R (R Z6759 u18 18) u82 82) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3616,(R Z7017 u108 108),(R u84 Z175 84)⟩,⟨(R u86 Z1058 86),(R (R Z4612 u56 56) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z1946 u46 46),(R Z5445 u87 87),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2806,Z6071,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z421 1),Z3767,(R (R (R Z7197 u18 18) u82 82) u108 108),(R u1 Z421 1)⟩,⟨(R Z1335 u82 82),(R (R Z4828 u36 36) u72 72),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R Z2105 u42 42),(R Z5587 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3063 127),(R (R Z6208 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z582,(R Z4034 u72 72),(R (R (R Z7285 u18 18) u82 82) u108 108),Z582⟩,⟨Z1499,(R Z4962 u87 87),Z1499,Z1499⟩,⟨(R u110 (R u106 Z2380 106) 110),(R Z5726 u96 96),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u110 Z3219 110),Z6623,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u15 Z741 15),Z4374,Z7670,(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),(R (R Z5051 u56 56) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2570 113),Z5830,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3378,Z6819,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3395,Z6830,(R u1 Z4 1)⟩,⟨(R u79 Z746 79),Z4400,(R Z7681 u108 108),(R u79 Z746 79)⟩,⟨Z1799,Z5056,Z1799,Z1799⟩,⟨Z2594,(R (R Z5835 u56 56) u120 120),Z2594,Z2594⟩⟩,⟨⟨(R u84 Z183 84),Z3632,Z7035,(R u84 Z183 84)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4634,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1956,(R (R Z5467 u36 36) u87 87),Z1956,Z1956⟩,⟨(R u127 Z2846 127),(R Z6083 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3793,(R (R Z7217 u18 18) u82 82),(R u65 Z434 65)⟩,⟨(R Z1340 u82 82),(R Z4844 u72 72),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u106 Z2113 106),(R Z5603 u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3085,(R (R (R Z6215 u18 18) u82 82) u108 108),Z3085,Z3085⟩⟩,⟨⟨Z593,(R Z4044 u72 72),Z7332,Z593⟩,⟨Z1506,(R Z4968 u96 96),Z1506,Z1506⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z5738 u96 96),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨Z3225,(R Z6636 u108 108),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,Z6899,(R u65 Z28 65)⟩,⟨(R u15 Z764 15),Z4452,(R Z7713 u108 108),(R u15 Z764 15)⟩,⟨Z1854,(R Z5127 u96 96),Z1854,Z1854⟩,⟨Z2647,Z5868,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z237 65),Z3668,Z7095,(R u65 Z237 65)⟩,⟨Z1241,(R (R Z4700 u56 56) u120 120),Z1241,Z1241⟩,⟨Z1977,(R Z5511 u36 36),Z1977,Z1977⟩,⟨(R u113 Z2958 113),Z6131,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z484 u42 42),Z3843,(R (R Z7235 u18 18) u82 82),(R Z484 u42 42)⟩,⟨Z1390,(R (R Z4863 u36 36) u72 72),Z1390,Z1390⟩,⟨Z2191,(R (R Z5647 u56 56) u120 120),Z2191,Z2191⟩,⟨Z3112,Z6283,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z630 15),Z4092,(R Z7573 u108 108),(R u15 Z630 15)⟩,⟨Z1553,(R Z4992 u36 36),Z1553,Z1553⟩,⟨Z2454,(R (R (R Z5758 u36 36) u56 56) u120 120),Z2454,Z2454⟩,⟨(R u127 Z3253 127),(R Z6688 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,Z6959,(R u65 Z66 65)⟩,⟨Z917,Z4506,(R Z7749 u108 108),Z917⟩,⟨Z1894,(R Z5152 u36 36),Z1894,Z1894⟩,⟨(R u49 Z2706 49),Z5978,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u86 Z292 86),Z3703,Z7135,(R u86 Z292 86)⟩,⟨Z1286,(R (R Z4740 u72 72) u96 96),Z1286,Z1286⟩,⟨Z2016,(R (R (R Z5539 u56 56) u96 96) u120 120),Z2016,Z2016⟩,⟨(R u106 Z2997 106),Z6163,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u106 Z504 106),Z3876,(R (R (R Z7252 u18 18) u82 82) u108 108),(R u106 Z504 106)⟩,⟨Z1423,(R Z4890 u72 72),Z1423,Z1423⟩,⟨Z2249,(R (R Z5677 u56 56) u120 120),Z2249,Z2249⟩,⟨(R u127 Z3154 127),(R Z6515 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4134,Z7612,(R Z693 u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5013 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2520 49),(R Z5785 u36 36),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3291 127),Z6746,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3577,Z6993,(R u65 Z127 65)⟩,⟨(R u84 Z1006 84),(R Z4584 u36 36),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1925,(R (R Z5187 u56 56) u120 120),Z1925,Z1925⟩,⟨(R (R Z2775 u22 22) u56 56),Z6022,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩⟩,⟨⟨Z360,Z3739,(R (R Z7185 u18 18) u82 82),Z360⟩,⟨(R Z1314 u18 18),(R (R (R (R Z4810 u56 56) u72 72) u87 87) u120 120),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2067,(R (R Z5563 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u63 Z3030 63),(R (R Z6194 u18 18) u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z3994 u72 72),(R (R Z7271 u18 18) u82 82),(R u79 Z556 79)⟩,⟨Z1471,(R Z4911 u36 36),Z1471,Z1471⟩,⟨(R u110 Z2327 110),(R (R Z5712 u36 36) u96 96),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R Z3202 u46 46),(R Z6584 u108 108),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u110 Z715 110),(R Z4336 u87 87),Z7642,(R u110 Z715 110)⟩,⟨Z1754,Z5032,Z1754,Z1754⟩,⟨(R u113 Z2538 113),Z5812,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3342,Z6780,Z3342,Z3342⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3413,Z6846,(R u1 Z9 1)⟩,⟨(R u79 Z750 79),(R (R Z4412 u56 56) u120 120),Z7691,(R u79 Z750 79)⟩,⟨Z1809,Z5103,Z1809,Z1809⟩,⟨(R u49 Z2609 49),(R (R Z5854 u56 56) u120 120),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3639,(R (R Z7041 u18 18) u82 82),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4644,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z1960,(R (R (R Z5485 u56 56) u87 87) u120 120),Z1960,Z1960⟩,⟨(R u49 Z2914 49),Z6095,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3799,(R (R Z7221 u18 18) u82 82),(R u65 Z447 65)⟩,⟨Z1356,(R (R (R Z4849 u36 36) u72 72) u96 96),Z1356,Z1356⟩,⟨(R u110 (R u106 Z2167 106) 110),(R (R (R Z5614 u36 36) u56 56) u120 120),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3091,(R (R Z6224 u18 18) u82 82),Z3091,Z3091⟩⟩,⟨⟨Z605,(R Z4064 u87 87),(R Z7365 u108 108),Z605⟩,⟨Z1513,Z4975,Z1513,Z1513⟩,⟨(R u110 (R u106 Z2392 106) 110),(R Z5742 u96 96),(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨(R u63 Z3235 63),(R Z6655 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,(R (R Z6905 u18 18) u82 82),(R u65 Z32 65)⟩,⟨(R u15 Z768 15),Z4462,Z7721,(R u15 Z768 15)⟩,⟨Z1863,Z5136,Z1863,Z1863⟩,⟨(R (R (R Z2672 u20 20) u36 36) u56 56),(R (R Z5872 u56 56) u120 120),(R (R (R Z2672 u20 20) u36 36) u56 56),(R (R (R Z2672 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z247,Z3680,Z7101,Z247⟩,⟨Z1261,(R (R Z4712 u56 56) u120 120),Z1261,Z1261⟩,⟨Z1989,(R Z5521 u96 96),Z1989,Z1989⟩,⟨Z2969,Z6139,Z2969,Z2969⟩⟩,⟨⟨(R u106 Z489 106),Z3854,(R (R Z7239 u18 18) u82 82),(R u106 Z489 106)⟩,⟨Z1395,(R Z4870 u72 72),Z1395,Z1395⟩,⟨Z2210,(R Z5658 u96 96),Z2210,Z2210⟩,⟨(R Z3120 u108 108),Z6428,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4105,Z7591,(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5000,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2479,(R Z5764 u36 36),Z2479,Z2479⟩,⟨(R u127 Z3257 127),Z6713,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z88,Z3555,Z6975,Z88⟩,⟨Z937,(R (R (R Z4542 u56 56) u96 96) u120 120),Z7774,Z937⟩,⟨Z1901,(R Z5156 u36 36),Z1901,Z1901⟩,⟨(R u49 Z2719 49),Z5991,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3719,Z7157,(R u15 Z305 15)⟩,⟨Z1291,(R Z4746 u72 72),Z1291,Z1291⟩,⟨Z2027,(R Z5543 u36 36),Z2027,Z2027⟩,⟨Z3004,(R (R Z6170 u18 18) u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z518 15),Z3881,(R (R Z7257 u18 18) u82 82),(R u15 Z518 15)⟩,⟨Z1430,(R Z4894 u72 72),Z1430,Z1430⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z5684 u56 56) u120 120),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3165 127),Z6539,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4146 u96 96),(R Z7618 u108 108),(R Z697 u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5018 u36 36) u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2526 113),Z5791,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R (R Z6752 u18 18) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3591,Z6999,Z139⟩,⟨(R u84 Z1016 84),Z4600,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1931,Z5192,Z1931,Z1931⟩,⟨(R (R Z2779 u22 22) u56 56),(R (R Z6034 u18 18) u82 82),(R (R Z2779 u22 22) u56 56),(R (R Z2779 u22 22) u56 56)⟩⟩,⟨⟨(R Z376 u24 24),Z3759,(R (R Z7190 u18 18) u82 82),(R Z376 u24 24)⟩,⟨Z1320,(R (R Z4816 u36 36) u72 72),Z1320,Z1320⟩,⟨(R (R Z2080 u72 72) u120 120),Z5576,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u127 Z3049 127),(R (R Z6199 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z567,(R (R Z4010 u36 36) u72 72),(R (R Z7276 u18 18) u82 82),Z567⟩,⟨Z1490,(R (R Z4918 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u110 Z2331 110),(R (R Z5716 u36 36) u96 96),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3210,Z6603,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z726 15),(R Z4356 u87 87),Z7650,(R u15 Z726 15)⟩,⟨Z1765,Z5043,Z1765,Z1765⟩,⟨(R u49 Z2543 49),Z5816,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3355,Z6811,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,Z6866,(R u65 Z20 65)⟩,⟨(R u79 Z754 79),Z4424,Z7699,(R u79 Z754 79)⟩,⟨Z1814,Z5109,Z1814,Z1814⟩,⟨(R u113 Z2623 113),Z5858,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3645,(R (R Z7045 u18 18) u82 82),(R u1 Z213 1)⟩,⟨Z1141,Z4680,Z1141,Z1141⟩,⟨(R u110 Z1964 110),(R (R (R Z5500 u56 56) u87 87) u120 120),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u113 Z2940 113),(R (R Z6104 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z455,Z3813,(R (R Z7226 u18 18) u82 82),Z455⟩,⟨Z1369,(R (R Z4854 u72 72) u96 96),Z1369,Z1369⟩,⟨(R u106 Z2171 106),(R (R Z5622 u56 56) u120 120),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3095,(R (R Z6230 u18 18) u82 82),Z3095,Z3095⟩⟩,⟨⟨(R Z615 u108 108),Z4074,Z7436,(R Z615 u108 108)⟩,⟨(R u86 Z1531 86),(R Z4980 u96 96),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5749 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3240 63),Z6669,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R (R Z6909 u18 18) u82 82),(R u1 Z37 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4476 u36 36),Z7731,(R (R Z810 u72 72) u96 96)⟩,⟨(R Z1869 u108 108),(R Z5140 u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u84 Z2683 84),Z5958,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨Z262,Z3688,Z7118,Z262⟩,⟨Z1267,(R (R Z4722 u56 56) u120 120),Z1267,Z1267⟩,⟨Z2001,(R (R Z5529 u56 56) u120 120),Z2001,Z2001⟩,⟨Z2983,Z6146,Z2983,Z2983⟩⟩,⟨⟨Z496,Z3861,(R (R (R Z7243 u18 18) u82 82) u108 108),Z496⟩,⟨Z1401,(R Z4875 u72 72),Z1401,Z1401⟩,⟨Z2231,(R Z5662 u96 96),Z2231,Z2231⟩,⟨Z3124,(R Z6474 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4109 u56 56) u120 120),(R Z7600 u108 108),(R u79 Z658 79)⟩,⟨(R Z1628 u24 24),(R Z5004 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2505 u108 108),(R Z5777 u36 36),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3263 127),Z6721,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3561,Z6983,(R u1 Z92 1)⟩,⟨(R u84 Z952 84),(R Z4553 u36 36),Z7806,(R u84 Z952 84)⟩,⟨Z1913,Z5164,Z1913,Z1913⟩,⟨(R u113 Z2733 113),Z5999,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3726,(R (R Z7176 u18 18) u82 82),(R u15 Z317 15)⟩,⟨Z1298,(R Z4750 u72 72),Z1298,Z1298⟩,⟨Z2032,(R Z5550 u36 36),Z2032,Z2032⟩,⟨(R u106 Z3008 106),(R (R Z6182 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z531 15),Z3886,(R (R Z7262 u18 18) u82 82),(R u15 Z531 15)⟩,⟨(R u84 Z1440 84),(R Z4899 u72 72),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2295,Z5700,Z2295,Z2295⟩,⟨Z3182,Z6547,Z3182,Z3182⟩⟩,⟨⟨(R u110 Z706 110),Z4173,Z7633,(R u110 Z706 110)⟩,⟨(R Z1735 u36 36),Z5023,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2530 113),Z5802,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,(R (R Z6756 u18 18) u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3613,Z7010,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1048 u22 22),(R (R Z4609 u56 56) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1940,(R (R Z5432 u87 87) u96 96),Z1940,Z1940⟩,⟨(R u86 Z2798 86),Z6063,(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨Z406,Z3763,(R (R Z7194 u18 18) u82 82),Z406⟩,⟨Z1327,(R (R (R Z4823 u56 56) u72 72) u120 120),Z1327,Z1327⟩,⟨Z2096,Z5583,Z2096,Z2096⟩,⟨(R u127 Z3057 127),(R (R Z6204 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z579,(R Z4020 u72 72),(R (R Z7281 u18 18) u82 82),Z579⟩,⟨Z1495,(R Z4953 u87 87),Z1495,Z1495⟩,⟨(R u110 Z2377 110),(R (R (R Z5722 u56 56) u96 96) u120 120),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u110 Z3215 110),(R Z6612 u108 108),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4360 u56 56) u87 87) u120 120),Z7665,(R u15 Z732 15)⟩,⟨(R Z1786 u36 36),Z5047,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2549 49),Z5826,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,Z6816,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,Z6889,(R u65 Z24 65)⟩,⟨(R u15 Z760 15),(R Z4432 u36 36),Z7709,(R u15 Z760 15)⟩,⟨Z1847,(R Z5116 u96 96),Z1847,Z1847⟩,⟨(R u113 Z2634 113),Z5862,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3661,(R (R Z7050 u18 18) u82 82),(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),Z4688,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u110 Z1968 110),(R (R (R Z5507 u56 56) u87 87) u120 120),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u113 Z2952 113),Z6119,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z471,Z3820,(R (R Z7230 u18 18) u82 82),Z471⟩,⟨Z1382,(R (R Z4858 u72 72) u96 96),Z1382,Z1382⟩,⟨(R u110 (R u106 Z2181 106) 110),Z5639,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3101,Z6263,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z619 15),(R Z4083 u36 36),Z7568,(R u15 Z619 15)⟩,⟨(R u86 Z1543 86),Z4986,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5753 u36 36),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),(R Z6679 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,(R (R Z6914 u18 18) u82 82),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4496,Z7741,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1874,(R Z5146 u96 96),Z1874,Z1874⟩,⟨(R u84 Z2693 84),(R (R Z5963 u18 18) u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R Z272 u22 22),Z3696,Z7127,(R Z272 u22 22)⟩,⟨Z1280,Z4732,Z1280,Z1280⟩,⟨Z2007,(R Z5534 u96 96),Z2007,Z2007⟩,⟨(R Z2990 u42 42),(R Z6151 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u106 Z500 106),Z3868,(R (R Z7248 u18 18) u82 82),(R u106 Z500 106)⟩,⟨Z1410,(R (R (R Z4880 u56 56) u72 72) u120 120),Z1410,Z1410⟩,⟨(R Z2238 u108 108),(R Z5671 u36 36),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3128 63),Z6490,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,Z4113,Z7606,Z671⟩,⟨Z1659,(R (R (R Z5009 u56 56) u96 96) u120 120),Z1659,Z1659⟩,⟨(R u49 Z2512 49),(R Z5781 u36 36),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3268 63),(R (R Z6731 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3569,Z6989,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4576 u36 36),(R Z7826 u108 108),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1920,Z5178,Z1920,Z1920⟩,⟨(R u113 Z2744 113),(R Z6010 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3732,(R (R Z7180 u18 18) u82 82),(R u79 Z344 79)⟩,⟨Z1307,(R Z4759 u72 72),Z1307,Z1307⟩,⟨(R (R Z2051 u36 36) u56 56),(R (R Z5556 u56 56) u120 120),(R (R Z2051 u36 36) u56 56),(R (R Z2051 u36 36) u56 56)⟩,⟨Z3013,(R (R Z6188 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z545 79),(R Z3974 u72 72),(R (R Z7266 u18 18) u82 82),(R u79 Z545 79)⟩,⟨Z1455,Z4907,Z1455,Z1455⟩,⟨(R Z2317 u46 46),(R (R Z5706 u56 56) u120 120),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R Z3198 u46 46),Z6571,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z4180 u56 56) u120 120),Z7637,(R u110 Z710 110)⟩,⟨Z1750,Z5027,Z1750,Z1750⟩,⟨(R u113 Z2534 113),Z5807,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,(R (R Z6761 u18 18) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z176,Z3617,Z7020,Z176⟩,⟨(R u86 Z1059 86),Z4616,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1951,(R (R (R Z5451 u56 56) u87 87) u120 120),Z1951,Z1951⟩,⟨(R u63 Z2820 63),Z6072,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z423 1),Z3769,(R (R Z7199 u18 18) u82 82),(R u1 Z423 1)⟩,⟨(R Z1336 u82 82),(R Z4836 u72 72),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R Z2107 u42 42),Z5589,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3068,(R (R Z6210 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨Z583,(R Z4036 u72 72),(R (R (R Z7286 u18 18) u82 82) u108 108),Z583⟩,⟨Z1500,(R (R (R Z4963 u56 56) u87 87) u120 120),Z1500,Z1500⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z5727 u96 96),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u110 Z3220 110),Z6628,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u79 Z742 79),Z4376,Z7671,(R u79 Z742 79)⟩,⟨Z1791,Z5052,Z1791,Z1791⟩,⟨(R u113 Z2572 113),Z5831,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,Z6821,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3397,(R Z6834 u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z747 79),Z4404,Z7688,(R u79 Z747 79)⟩,⟨Z1800,(R (R (R Z5099 u56 56) u87 87) u120 120),Z1800,Z1800⟩,⟨(R u49 Z2595 49),(R (R Z5836 u56 56) u120 120),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3633,(R (R Z7037 u18 18) u82 82),(R u84 Z187 84)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4636,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1957,(R (R (R (R Z5470 u36 36) u56 56) u87 87) u120 120),Z1957,Z1957⟩,⟨(R u127 Z2849 127),(R Z6084 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3794,(R (R Z7218 u18 18) u82 82),(R u65 Z437 65)⟩,⟨Z1341,(R Z4845 u72 72),Z1341,Z1341⟩,⟨(R u106 Z2115 106),(R Z5604 u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3086,(R (R (R Z6216 u18 18) u82 82) u108 108),Z3086,Z3086⟩⟩,⟨⟨Z594,(R Z4048 u72 72),Z7333,Z594⟩,⟨Z1507,(R Z4969 u36 36),Z1507,Z1507⟩,⟨(R u110 Z2388 110),(R Z5739 u96 96),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u63 Z3232 63),Z6647,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,(R (R Z6901 u18 18) u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z765 15),Z4456,Z7715,(R u15 Z765 15)⟩,⟨Z1856,(R Z5128 u36 36),Z1856,Z1856⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z5869 u56 56) u120 120),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨(R u65 Z238 65),Z3670,Z7096,(R u65 Z238 65)⟩,⟨Z1257,Z4704,Z1257,Z1257⟩,⟨Z1978,Z5512,Z1978,Z1978⟩,⟨Z2961,Z6132,Z2961,Z2961⟩⟩,⟨⟨(R Z485 u42 42),Z3845,(R (R Z7236 u18 18) u82 82),(R Z485 u42 42)⟩,⟨Z1392,(R (R Z4864 u36 36) u72 72),Z1392,Z1392⟩,⟨Z2192,(R (R Z5650 u56 56) u120 120),Z2192,Z2192⟩,⟨Z3115,Z6287,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z634 15),Z4098,Z7577,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4996,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2476 u46 46),(R Z5759 u36 36),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u127 Z3254 127),Z6703,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3542,Z6971,(R u65 Z68 65)⟩,⟨Z934,Z4508,Z7752,Z934⟩,⟨Z1896,(R Z5153 u36 36),Z1896,Z1896⟩,⟨(R u49 Z2707 49),Z5983,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u86 Z293 86),Z3704,Z7150,(R u86 Z293 86)⟩,⟨Z1287,(R (R Z4741 u36 36) u72 72),Z1287,Z1287⟩,⟨Z2022,(R Z5540 u96 96),Z2022,Z2022⟩,⟨Z2998,Z6164,Z2998,Z2998⟩⟩,⟨⟨(R u106 Z505 106),Z3878,(R (R Z7254 u18 18) u82 82),(R u106 Z505 106)⟩,⟨Z1424,(R (R (R Z4891 u56 56) u72 72) u120 120),Z1424,Z1424⟩,⟨Z2252,Z5678,Z2252,Z2252⟩,⟨(R u127 Z3162 127),Z6522,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4136,(R Z7613 u108 108),(R Z694 u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5015 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2522 49),(R (R (R Z5786 u36 36) u56 56) u120 120),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3293 127),(R (R Z6748 u18 18) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,Z6994,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4588 u36 36),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1927,Z5189,Z1927,Z1927⟩,⟨(R (R Z2776 u22 22) u56 56),Z6023,(R (R Z2776 u22 22) u56 56),(R (R Z2776 u22 22) u56 56)⟩⟩,⟨⟨Z364,Z3741,(R (R Z7186 u18 18) u82 82),Z364⟩,⟨Z1315,(R (R Z4811 u72 72) u87 87),Z1315,Z1315⟩,⟨(R Z2077 u120 120),Z5572,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u63 Z3036 63),(R (R Z6195 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z3996 u72 72),(R (R Z7272 u18 18) u82 82),(R u79 Z557 79)⟩,⟨Z1478,Z4915,Z1478,Z1478⟩,⟨(R u110 Z2328 110),(R (R Z5713 u36 36) u96 96),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R Z3203 u46 46),Z6591,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u110 Z716 110),(R Z4340 u87 87),Z7644,(R u110 Z716 110)⟩,⟨(R u106 Z1756 106),(R (R Z5033 u56 56) u120 120),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2540 113),Z5813,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3351,Z6784,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z6848,(R u1 Z12 1)⟩,⟨(R u79 Z751 79),Z4418,Z7695,(R u79 Z751 79)⟩,⟨Z1810,(R Z5104 u96 96),Z1810,Z1810⟩,⟨(R u49 Z2610 49),Z5855,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3641,(R (R Z7042 u18 18) u82 82),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4648,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u110 Z1961 110),(R Z5495 u87 87),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u49 Z2920 49),Z6100,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3800,(R (R (R Z7222 u18 18) u82 82) u108 108),(R u65 Z449 65)⟩,⟨Z1361,(R (R Z4850 u72 72) u96 96),Z1361,Z1361⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z5615 u36 36),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3092,(R (R Z6226 u18 18) u82 82),Z3092,Z3092⟩⟩,⟨⟨Z612,Z4068,(R Z7389 u108 108),Z612⟩,⟨Z1516,(R (R Z4976 u56 56) u120 120),Z1516,Z1516⟩,⟨(R u110 (R u106 Z2393 106) 110),(R Z5745 u96 96),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u63 Z3237 63),(R Z6656 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R (R Z6906 u18 18) u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z785 79),Z4464,Z7722,(R u79 Z785 79)⟩,⟨(R Z1865 u108 108),Z5137,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u56 56),(R (R Z5886 u18 18) u82 82),(R (R (R Z2673 u20 20) u36 36) u56 56),(R (R (R Z2673 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z249,Z3682,Z7107,Z249⟩,⟨Z1262,Z4714,Z1262,Z1262⟩,⟨Z1990,(R Z5522 u36 36),Z1990,Z1990⟩,⟨Z2972,Z6140,Z2972,Z2972⟩⟩,⟨⟨Z491,Z3858,(R (R Z7240 u18 18) u82 82),Z491⟩,⟨Z1397,(R Z4872 u72 72),Z1397,Z1397⟩,⟨Z2211,(R Z5659 u96 96),Z2211,Z2211⟩,⟨(R Z3121 u108 108),Z6450,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4106,Z7597,(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5001,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u110 Z2494 110),(R (R (R Z5765 u36 36) u56 56) u120 120),(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨(R u127 Z3258 127),(R (R Z6714 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3557,(R Z6977 u108 108),(R u1 Z89 1)⟩,⟨(R Z940 u20 20),(R (R (R Z4544 u56 56) u96 96) u120 120),(R Z7788 u108 108),(R Z940 u20 20)⟩,⟨Z1907,Z5161,Z1907,Z1907⟩,⟨(R u113 Z2727 113),Z5992,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3722,(R Z7165 u108 108),(R u15 Z308 15)⟩,⟨Z1292,(R Z4747 u72 72),Z1292,Z1292⟩,⟨Z2028,(R Z5545 u36 36),Z2028,Z2028⟩,⟨(R u106 Z3005 106),(R (R Z6172 u18 18) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z519 15),Z3882,(R (R Z7258 u18 18) u82 82),(R u15 Z519 15)⟩,⟨(R u84 Z1434 84),(R (R (R Z4895 u56 56) u72 72) u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2265 u42 42),Z5694,(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u127 Z3166 127),Z6540,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,Z4156,Z7620,Z702⟩,⟨Z1712,(R Z5019 u36 36),Z1712,Z1712⟩,⟨(R u113 Z2527 113),Z5792,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,(R (R Z6753 u18 18) u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3593,Z7001,Z141⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4604,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z1934,(R Z5419 u87 87),Z1934,Z1934⟩,⟨(R u86 Z2788 86),(R (R Z6035 u18 18) u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R Z377 u24 24),Z3760,(R (R Z7191 u18 18) u82 82),(R Z377 u24 24)⟩,⟨Z1321,(R Z4818 u72 72),Z1321,Z1321⟩,⟨(R (R Z2081 u72 72) u120 120),Z5577,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u127 Z3050 127),(R (R Z6200 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z569,(R (R Z4012 u36 36) u72 72),(R (R Z7277 u18 18) u82 82),Z569⟩,⟨Z1491,Z4919,Z1491,Z1491⟩,⟨Z2339,(R Z5717 u96 96),Z2339,Z2339⟩,⟨(R u110 Z3211 110),Z6604,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4357 u56 56) u87 87) u120 120),Z7653,(R u15 Z728 15)⟩,⟨Z1783,(R (R Z5044 u56 56) u120 120),Z1783,Z1783⟩,⟨(R u49 Z2544 49),Z5823,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,Z6812,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,Z6868,(R u65 Z21 65)⟩,⟨(R u79 Z757 79),(R Z4426 u96 96),Z7704,(R u79 Z757 79)⟩,⟨Z1815,Z5111,Z1815,Z1815⟩,⟨(R u113 Z2624 113),Z5859,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z218,Z3647,(R (R Z7046 u18 18) u82 82),Z218⟩,⟨Z1142,(R (R Z4682 u56 56) u120 120),Z1142,Z1142⟩,⟨(R u110 Z1965 110),(R (R (R Z5503 u56 56) u87 87) u120 120),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u113 Z2943 113),Z6107,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,Z3814,(R (R Z7227 u18 18) u82 82),Z459⟩,⟨Z1370,(R (R Z4855 u72 72) u96 96),Z1370,Z1370⟩,⟨(R u106 Z2172 106),Z5623,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3096,(R (R Z6231 u18 18) u82 82),Z3096,Z3096⟩⟩,⟨⟨(R Z616 u108 108),(R Z4078 u96 96),Z7443,(R Z616 u108 108)⟩,⟨Z1532,(R Z4981 u36 36),Z1532,Z1532⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5750 u56 56) u96 96) u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),Z6670,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,(R (R Z6910 u18 18) u82 82),(R u1 Z39 1)⟩,⟨Z811,Z4480,Z7733,Z811⟩,⟨(R Z1870 u108 108),(R Z5142 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2687,Z5959,Z2687,Z2687⟩⟩,⟨⟨(R Z268 u22 22),Z3689,Z7119,(R Z268 u22 22)⟩,⟨Z1268,(R (R Z4724 u56 56) u120 120),Z1268,Z1268⟩,⟨Z2002,Z5531,Z2002,Z2002⟩,⟨(R Z2986 u42 42),Z6147,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z497,Z3863,(R (R Z7245 u18 18) u82 82),Z497⟩,⟨Z1404,(R Z4877 u72 72),Z1404,Z1404⟩,⟨Z2235,(R Z5663 u36 36),Z2235,Z2235⟩,⟨(R u63 Z3125 63),Z6482,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4110 u56 56) u120 120),Z7602,(R u79 Z659 79)⟩,⟨Z1629,(R Z5006 u96 96),Z1629,Z1629⟩,⟨(R u49 Z2509 49),(R Z5778 u36 36),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,Z6723,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3563,Z6985,(R u1 Z104 1)⟩,⟨(R u84 Z953 84),(R Z4556 u36 36),(R Z7810 u108 108),(R u84 Z953 84)⟩,⟨Z1917,Z5167,Z1917,Z1917⟩,⟨(R u113 Z2738 113),Z6003,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3727,(R (R Z7177 u18 18) u82 82),(R u15 Z318 15)⟩,⟨Z1300,(R Z4754 u72 72),Z1300,Z1300⟩,⟨Z2034,Z5553,Z2034,Z2034⟩,⟨Z3009,(R (R Z6184 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z539 79),Z3918,(R (R Z7263 u18 18) u82 82),(R u79 Z539 79)⟩,⟨(R Z1443 u96 96),(R (R (R Z4901 u56 56) u72 72) u120 120),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2312,(R (R Z5702 u56 56) u120 120),Z2312,Z2312⟩,⟨Z3186,(R Z6551 u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u110 Z707 110),Z4174,Z7634,(R u110 Z707 110)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5024,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2531 113),Z5803,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3322,(R (R Z6757 u18 18) u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3614,(R Z7011 u108 108),(R (R Z166 u20 20) u36 36)⟩,⟨Z1049,(R (R Z4610 u56 56) u120 120),Z1049,Z1049⟩,⟨Z1943,(R (R (R Z5440 u56 56) u87 87) u120 120),Z1943,Z1943⟩,⟨(R u86 Z2799 86),Z6064,(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u1 Z414 1),Z3764,(R (R Z7195 u18 18) u82 82),(R u1 Z414 1)⟩,⟨Z1330,(R Z4825 u72 72),Z1330,Z1330⟩,⟨Z2102,(R (R Z5584 u56 56) u120 120),Z2102,Z2102⟩,⟨(R u127 Z3061 127),(R (R Z6206 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z580,(R Z4026 u72 72),(R (R Z7282 u18 18) u82 82),Z580⟩,⟨Z1496,(R (R Z4955 u87 87) u96 96),Z1496,Z1496⟩,⟨(R u110 Z2378 110),(R Z5723 u96 96),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3216,Z6619,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z734 15),(R Z4364 u87 87),Z7667,(R u15 Z734 15)⟩,⟨(R Z1787 u36 36),(R (R Z5048 u56 56) u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2568 113),Z5828,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3373,Z6817,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,Z6891,(R u65 Z25 65)⟩,⟨(R u15 Z761 15),Z4436,Z7710,(R u15 Z761 15)⟩,⟨Z1848,(R Z5117 u36 36),Z1848,Z1848⟩,⟨(R u113 Z2635 113),(R (R Z5863 u56 56) u120 120),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3663,(R (R Z7051 u18 18) u82 82),(R u65 Z227 65)⟩,⟨Z1235,Z4692,Z1235,Z1235⟩,⟨Z1969,(R Z5508 u87 87),Z1969,Z1969⟩,⟨(R u113 Z2953 113),Z6120,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3823,(R (R Z7231 u18 18) u82 82),(R Z481 u42 42)⟩,⟨Z1383,(R (R Z4859 u36 36) u72 72),Z1383,Z1383⟩,⟨(R u106 Z2182 106),(R (R Z5640 u56 56) u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3106,Z6267,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z620 15),(R Z4084 u36 36),Z7569,(R u15 Z620 15)⟩,⟨(R u86 Z1544 86),(R (R Z4988 u56 56) u120 120),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5755 u36 36),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6683 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,(R (R Z6915 u18 18) u82 82),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4500,Z7742,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,(R Z5147 u96 96),Z1886,Z1886⟩,⟨(R Z2694 u120 120),(R (R Z5964 u18 18) u82 82),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u86 Z281 86),Z3697,Z7129,(R u86 Z281 86)⟩,⟨Z1282,(R Z4733 u72 72),Z1282,Z1282⟩,⟨Z2009,(R Z5536 u96 96),Z2009,Z2009⟩,⟨(R Z2991 u42 42),(R Z6152 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u106 Z501 106),Z3873,(R (R Z7249 u18 18) u82 82),(R u106 Z501 106)⟩,⟨Z1413,(R Z4881 u72 72),Z1413,Z1413⟩,⟨(R Z2240 u108 108),Z5674,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3140 63),Z6497,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z679,Z4114,(R Z7607 u108 108),Z679⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5010 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),(R Z5782 u36 36),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3270 63),Z6737,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,Z6990,(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z4578 u36 36) u56 56) u120 120),Z7831,(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1922,Z5179,Z1922,Z1922⟩,⟨(R u113 Z2745 113),(R Z6011 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3733,(R (R Z7181 u18 18) u82 82),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1309 u18 18),(R Z4764 u72 72),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R Z2052 u36 36),Z5558,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3018,(R (R Z6190 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),(R Z3976 u72 72),(R (R (R Z7267 u18 18) u82 82) u108 108),(R u79 Z550 79)⟩,⟨Z1464,Z4908,Z1464,Z1464⟩,⟨(R Z2318 u46 46),Z5707,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3199,Z6576,Z3199,Z3199⟩⟩,⟨⟨(R u110 Z712 110),Z4184,(R Z7638 u108 108),(R u110 Z712 110)⟩,⟨Z1751,Z5028,Z1751,Z1751⟩,⟨(R u113 Z2535 113),(R (R Z5808 u56 56) u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3326,(R (R Z6762 u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3618,Z7021,(R u84 Z177 84)⟩,⟨Z1069,Z4620,Z1069,Z1069⟩,⟨(R u110 Z1952 110),(R Z5452 u87 87),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u63 Z2824 63),Z6076,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z424 1),Z3771,(R (R Z7201 u18 18) u82 82),(R u1 Z424 1)⟩,⟨Z1337,(R Z4837 u72 72),Z1337,Z1337⟩,⟨(R Z2108 u42 42),Z5596,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3071,(R (R Z6211 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨Z585,(R (R (R Z4038 u56 56) u72 72) u120 120),(R (R Z7290 u18 18) u82 82),Z585⟩,⟨Z1501,(R Z4964 u87 87),Z1501,Z1501⟩,⟨(R u110 Z2383 110),(R Z5728 u96 96),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3221,Z6631,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z743 79),(R Z4378 u96 96),Z7672,(R u79 Z743 79)⟩,⟨Z1796,Z5053,Z1796,Z1796⟩,⟨(R u113 Z2573 113),(R (R Z5832 u56 56) u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3392,Z6822,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3403,Z6838,(R u1 Z7 1)⟩,⟨(R u79 Z748 79),Z4408,Z7689,(R u79 Z748 79)⟩,⟨Z1801,(R Z5100 u87 87),Z1801,Z1801⟩,⟨(R u49 Z2597 49),Z5837,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3635,(R (R Z7038 u18 18) u82 82),(R Z189 u72 72)⟩,⟨(R u86 Z1110 86),(R (R Z4638 u56 56) u120 120),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u110 Z1958 110),(R (R (R Z5478 u56 56) u87 87) u120 120),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6091,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3795,(R (R Z7219 u18 18) u82 82),(R u65 Z440 65)⟩,⟨Z1343,(R (R (R Z4846 u56 56) u72 72) u120 120),Z1343,Z1343⟩,⟨(R u106 Z2116 106),(R (R (R Z5605 u56 56) u96 96) u120 120),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3087,(R (R Z6222 u18 18) u82 82),Z3087,Z3087⟩⟩,⟨⟨Z602,Z4050,Z7341,Z602⟩,⟨Z1510,Z4970,Z1510,Z1510⟩,⟨(R u110 Z2389 110),(R (R (R Z5740 u56 56) u96 96) u120 120),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨(R u63 Z3233 63),Z6648,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,(R (R Z6902 u18 18) u82 82),(R u65 Z30 65)⟩,⟨(R u15 Z766 15),(R (R Z4458 u56 56) u120 120),Z7716,(R u15 Z766 15)⟩,⟨Z1857,Z5134,Z1857,Z1857⟩,⟨(R (R (R Z2670 u20 20) u36 36) u56 56),(R (R Z5870 u56 56) u120 120),(R (R (R Z2670 u20 20) u36 36) u56 56),(R (R (R Z2670 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3672,Z7097,(R u65 Z239 65)⟩,⟨Z1259,Z4708,Z1259,Z1259⟩,⟨Z1980,(R (R Z5518 u56 56) u120 120),Z1980,Z1980⟩,⟨Z2965,Z6135,Z2965,Z2965⟩⟩,⟨⟨Z486,Z3847,(R (R Z7237 u18 18) u82 82),Z486⟩,⟨Z1393,(R (R (R (R Z4865 u36 36) u56 56) u72 72) u120 120),Z1393,Z1393⟩,⟨Z2193,(R (R Z5653 u36 36) u96 96),Z2193,Z2193⟩,⟨(R Z3118 u108 108),(R Z6332 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4100,Z7587,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4998,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2477 u46 46),(R Z5760 u36 36),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u127 Z3255 127),Z6706,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3543,Z6972,(R u65 Z70 65)⟩,⟨Z935,(R (R Z4514 u36 36) u96 96),Z7757,Z935⟩,⟨Z1897,(R (R (R Z5154 u36 36) u56 56) u120 120),Z1897,Z1897⟩,⟨(R u49 Z2712 49),Z5984,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3706,(R Z7153 u108 108),(R Z295 u72 72)⟩,⟨Z1288,(R Z4742 u72 72),Z1288,Z1288⟩,⟨Z2024,(R Z5541 u96 96),Z2024,Z2024⟩,⟨(R u106 Z3001 106),Z6166,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z506,Z3879,(R (R Z7255 u18 18) u82 82),Z506⟩,⟨(R u84 Z1428 84),(R Z4892 u72 72),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2261,Z5679,Z2261,Z2261⟩,⟨(R u127 Z3163 127),Z6530,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z695 u46 46),Z4138,Z7615,(R Z695 u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5016 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),(R (R (R Z5787 u36 36) u56 56) u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3296 127),(R (R Z6749 u18 18) u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,Z6995,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4592,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1928,(R (R Z5190 u56 56) u120 120),Z1928,Z1928⟩,⟨(R (R Z2777 u22 22) u56 56),Z6026,(R (R Z2777 u22 22) u56 56),(R (R Z2777 u22 22) u56 56)⟩⟩,⟨⟨Z366,Z3756,(R (R Z7187 u18 18) u82 82),Z366⟩,⟨Z1317,(R Z4814 u72 72),Z1317,Z1317⟩,⟨(R Z2078 u72 72),Z5573,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u63 Z3037 63),(R (R Z6196 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z562,(R Z3998 u72 72),(R (R (R Z7273 u18 18) u82 82) u108 108),Z562⟩,⟨Z1479,Z4916,Z1479,Z1479⟩,⟨(R u110 Z2329 110),(R (R (R (R Z5714 u36 36) u56 56) u96 96) u120 120),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3208,Z6595,Z3208,Z3208⟩⟩,⟨⟨(R u110 Z717 110),(R Z4348 u87 87),Z7645,(R u110 Z717 110)⟩,⟨(R u106 Z1758 106),Z5034,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2541,(R (R Z5814 u56 56) u120 120),Z2541,Z2541⟩,⟨Z3352,Z6809,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,Z6861,(R u1 Z18 1)⟩,⟨(R u79 Z752 79),Z4420,Z7696,(R u79 Z752 79)⟩,⟨Z1812,(R Z5105 u36 36),Z1812,Z1812⟩,⟨(R u113 Z2621 113),Z5856,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3642,(R (R Z7043 u18 18) u82 82),(R u1 Z206 1)⟩,⟨(R u86 Z1122 86),Z4676,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1962,(R (R (R Z5496 u56 56) u87 87) u120 120),Z1962,Z1962⟩,⟨(R u49 Z2921 49),(R (R Z6102 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3810,(R (R Z7224 u18 18) u82 82),(R u65 Z450 65)⟩,⟨Z1364,(R (R Z4851 u72 72) u96 96),Z1364,Z1364⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5619,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3093,(R (R Z6227 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R Z613 u108 108),Z4070,Z7416,(R Z613 u108 108)⟩,⟨Z1519,Z4977,Z1519,Z1519⟩,⟨(R u110 Z2398 110),(R (R (R Z5747 u56 56) u96 96) u120 120),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨(R u63 Z3238 63),Z6663,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z35,Z3500,(R (R Z6907 u18 18) u82 82),Z35⟩,⟨(R u79 Z788 79),Z4466,(R Z7724 u108 108),(R u79 Z788 79)⟩,⟨(R Z1866 u108 108),(R (R Z5138 u36 36) u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2681,(R (R Z5887 u18 18) u82 82),Z2681,Z2681⟩⟩,⟨⟨Z251,Z3684,Z7111,Z251⟩,⟨Z1264,Z4716,Z1264,Z1264⟩,⟨Z1993,Z5523,Z1993,Z1993⟩,⟨Z2978,Z6143,Z2978,Z2978⟩⟩,⟨⟨(R u106 Z492 106),Z3859,(R (R Z7241 u18 18) u82 82),(R u106 Z492 106)⟩,⟨Z1398,(R (R (R Z4873 u56 56) u72 72) u120 120),Z1398,Z1398⟩,⟨Z2214,(R (R (R Z5660 u56 56) u96 96) u120 120),Z2214,Z2214⟩,⟨(R Z3122 u108 108),Z6464,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4107,Z7598,(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5002 u36 36) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u110 Z2495 110),(R Z5775 u36 36),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R u127 Z3259 127),Z6718,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3559,Z6980,(R u1 Z90 1)⟩,⟨(R Z941 u20 20),(R Z4546 u96 96),(R Z7798 u108 108),(R Z941 u20 20)⟩,⟨Z1911,(R (R Z5162 u56 56) u120 120),Z1911,Z1911⟩,⟨(R u113 Z2731 113),Z5995,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3724,(R (R Z7173 u18 18) u82 82),(R u15 Z309 15)⟩,⟨Z1294,(R (R (R Z4748 u56 56) u72 72) u120 120),Z1294,Z1294⟩,⟨Z2029,(R Z5547 u36 36),Z2029,Z2029⟩,⟨Z3006,(R (R Z6174 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z524 15),Z3883,(R (R Z7259 u18 18) u82 82),(R u15 Z524 15)⟩,⟨(R u84 Z1435 84),(R Z4897 u72 72),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2266 u36 36) u42 42),Z5696,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3175,Z6543,Z3175,Z3175⟩⟩,⟨⟨Z703,Z4168,(R Z7624 u108 108),Z703⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5020 u36 36),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2528 113),(R (R Z5793 u56 56) u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,(R (R Z6754 u18 18) u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3595,Z7007,(R Z163 u36 36)⟩,⟨Z1023,Z4606,Z1023,Z1023⟩,⟨Z1936,(R (R Z5420 u87 87) u96 96),Z1936,Z1936⟩,⟨(R u86 Z2789 86),(R (R Z6036 u18 18) u82 82),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R Z378 u24 24),Z3761,(R (R Z7192 u18 18) u82 82),(R Z378 u24 24)⟩,⟨Z1324,(R Z4820 u72 72),Z1324,Z1324⟩,⟨(R (R Z2082 u72 72) u120 120),(R (R Z5578 u56 56) u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u127 Z3051 127),(R (R Z6202 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z573,(R Z4016 u72 72),(R (R (R Z7278 u18 18) u82 82) u108 108),Z573⟩,⟨Z1492,Z4920,Z1492,Z1492⟩,⟨Z2347,(R Z5719 u96 96),Z2347,Z2347⟩,⟨(R u110 Z3213 110),Z6607,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4358 u56 56) u87 87) u120 120),Z7660,(R u15 Z730 15)⟩,⟨Z1784,Z5045,Z1784,Z1784⟩,⟨(R u49 Z2546 49),Z5824,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R Z6813 u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R Z6876 u108 108),(R u65 Z22 65)⟩,⟨Z758,(R Z4428 u96 96),Z7705,Z758⟩,⟨Z1817,(R (R Z5112 u56 56) u120 120),Z1817,Z1817⟩,⟨(R u113 Z2632 113),(R (R Z5860 u56 56) u120 120),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R (R Z7047 u18 18) u82 82),(R u65 Z221 65)⟩,⟨Z1148,(R (R Z4684 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1966,(R Z5504 u87 87),Z1966,Z1966⟩,⟨(R u113 Z2946 113),Z6108,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z460,Z3816,(R (R Z7228 u18 18) u82 82),Z460⟩,⟨Z1371,(R (R (R (R Z4856 u56 56) u72 72) u96 96) u120 120),Z1371,Z1371⟩,⟨(R u110 (R u106 Z2179 106) 110),Z5628,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3097,(R (R Z6232 u18 18) u82 82),Z3097,Z3097⟩⟩,⟨⟨(R Z617 u108 108),(R Z4080 u96 96),Z7445,(R Z617 u108 108)⟩,⟨(R u86 Z1534 86),Z4982,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5751 u56 56) u96 96) u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),Z6672,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R (R Z6911 u18 18) u82 82),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4490,(R Z7736 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R Z5144 u96 96),Z1871,Z1871⟩,⟨(R u84 Z2688 84),Z5960,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z269,Z3690,Z7122,Z269⟩,⟨Z1273,(R (R Z4726 u56 56) u120 120),Z1273,Z1273⟩,⟨Z2004,(R (R Z5532 u36 36) u96 96),Z2004,Z2004⟩,⟨(R Z2988 u42 42),Z6148,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u106 Z498 106),Z3864,(R (R Z7246 u18 18) u82 82),(R u106 Z498 106)⟩,⟨Z1406,(R Z4878 u72 72),Z1406,Z1406⟩,⟨(R Z2236 u108 108),(R Z5668 u36 36),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3126 63),Z6483,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4111 u56 56) u120 120),Z7604,(R u79 Z660 79)⟩,⟨(R Z1630 u24 24),(R Z5007 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2510 49),(R Z5779 u36 36),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),(R Z6726 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z113,Z3564,Z6986,Z113⟩,⟨(R Z969 u87 87),(R Z4572 u36 36),(R Z7824 u108 108),(R Z969 u87 87)⟩,⟨Z1918,Z5168,Z1918,Z1918⟩,⟨(R u113 Z2739 113),Z6006,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3729,(R (R Z7178 u18 18) u82 82),(R u15 Z320 15)⟩,⟨Z1301,(R Z4756 u72 72),Z1301,Z1301⟩,⟨Z2039,Z5554,Z2039,Z2039⟩,⟨(R u106 Z3010 106),(R (R Z6186 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z543 79),(R Z3934 u36 36),(R (R Z7264 u18 18) u82 82),(R u79 Z543 79)⟩,⟨Z1447,(R (R (R Z4902 u56 56) u72 72) u120 120),Z1447,Z1447⟩,⟨Z2313,Z5704,Z2313,Z2313⟩,⟨Z3188,Z6559,Z3188,Z3188⟩⟩,⟨⟨Z708,Z4176,Z7635,Z708⟩,⟨(R Z1737 u42 42),Z5025,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2532 113),(R (R Z5804 u56 56) u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3323,(R (R Z6758 u18 18) u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3615,Z7014,(R (R Z167 u20 20) u36 36)⟩,⟨(R u86 Z1057 86),(R (R Z4611 u56 56) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z1945 u46 46),(R Z5441 u87 87),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2800 u120 120),Z6070,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3765,(R (R Z7196 u18 18) u82 82),(R u1 Z415 1)⟩,⟨Z1333,(R (R Z4827 u72 72) u96 96),Z1333,Z1333⟩,⟨(R Z2104 u42 42),(R (R Z5585 u56 56) u120 120),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3062 127),(R (R Z6207 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z581,(R Z4028 u72 72),(R (R (R Z7284 u18 18) u82 82) u108 108),Z581⟩,⟨Z1497,(R Z4960 u87 87),Z1497,Z1497⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z5724 u96 96),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u110 Z3217 110),Z6622,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4368 u87 87),(R Z7668 u108 108),(R u15 Z735 15)⟩,⟨(R Z1788 u36 36),Z5049,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2569 113),(R (R Z5829 u56 56) u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3375,Z6818,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,Z6893,(R u65 Z26 65)⟩,⟨(R u15 Z762 15),Z4448,Z7711,(R u15 Z762 15)⟩,⟨Z1850,Z5118,Z1850,Z1850⟩,⟨(R u113 Z2636 113),Z5864,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3665,(R (R Z7052 u18 18) u82 82),(R u65 Z232 65)⟩,⟨Z1236,Z4696,Z1236,Z1236⟩,⟨(R u110 Z1970 110),Z5509,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u113 Z2955 113),Z6123,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z482 u42 42),Z3830,(R (R Z7232 u18 18) u82 82),(R Z482 u42 42)⟩,⟨Z1388,(R (R Z4860 u36 36) u72 72),Z1388,Z1388⟩,⟨(R (R u106 Z2186 106) u108 108),Z5641,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3108,Z6268,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z621 15),Z4086,Z7570,(R u15 Z621 15)⟩,⟨(R u86 Z1546 86),Z4989,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5756 u36 36),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R Z6684 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3525,(R (R Z6916 u18 18) u82 82),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4502 u56 56) u120 120),(R Z7743 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1892,(R Z5148 u36 36),Z1892,Z1892⟩,⟨Z2700,Z5967,Z2700,Z2700⟩⟩,⟨⟨(R u86 Z283 86),Z3699,Z7131,(R u86 Z283 86)⟩,⟨Z1283,(R Z4737 u72 72),Z1283,Z1283⟩,⟨Z2010,(R Z5537 u96 96),Z2010,Z2010⟩,⟨(R u106 Z2994 106),Z6158,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z502,Z3874,(R (R Z7250 u18 18) u82 82),Z502⟩,⟨(R Z1418 u20 20),(R Z4882 u72 72),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2241,Z5675,Z2241,Z2241⟩,⟨(R u127 Z3151 127),Z6498,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z688,Z4116,Z7609,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5011 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),(R (R (R Z5783 u36 36) u56 56) u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),Z6738,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,Z6991,(R u65 Z118 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z4580 u36 36) u56 56) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1923,Z5181,Z1923,Z1923⟩,⟨Z2750,Z6018,Z2750,Z2750⟩⟩,⟨⟨Z354,Z3735,(R (R Z7182 u18 18) u82 82),Z354⟩,⟨(R Z1310 u18 18),(R (R (R Z4765 u56 56) u72 72) u120 120),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2057,Z5560,Z2057,Z2057⟩,⟨(R u63 Z3024 63),(R (R Z6191 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z3978 u72 72),(R (R Z7269 u18 18) u82 82),(R u79 Z551 79)⟩,⟨Z1465,Z4909,Z1465,Z1465⟩,⟨(R Z2319 u46 46),(R (R Z5708 u36 36) u96 96),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3200 u46 46),Z6579,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u110 Z713 110),Z4188,Z7640,(R u110 Z713 110)⟩,⟨(R u106 Z1752 106),Z5030,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2536 113),Z5809,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,(R (R Z6763 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3619,Z7025,(R u84 Z181 84)⟩,⟨(R Z1075 u87 87),Z4628,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z1954,(R (R (R (R Z5461 u56 56) u87 87) u96 96) u120 120),Z1954,Z1954⟩,⟨(R u63 Z2826 63),Z6079,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3773,(R (R Z7215 u18 18) u82 82),(R u1 Z426 1)⟩,⟨(R Z1338 u82 82),(R (R Z4838 u72 72) u96 96),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u106 Z2110 106),(R (R Z5598 u36 36) u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3074,(R (R Z6212 u18 18) u82 82),Z3074,Z3074⟩⟩,⟨⟨Z588,(R (R (R Z4040 u56 56) u72 72) u120 120),(R (R Z7291 u18 18) u82 82),Z588⟩,⟨Z1503,Z4966,Z1503,Z1503⟩,⟨(R u110 (R u106 Z2385 106) 110),(R (R (R Z5729 u56 56) u96 96) u120 120),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u110 Z3222 110),Z6632,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4384 u36 36),(R Z7679 u108 108),(R u79 Z744 79)⟩,⟨Z1797,(R (R Z5054 u56 56) u120 120),Z1797,Z1797⟩,⟨(R u113 Z2575 113),Z5833,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3393,Z6827,Z3393,Z3393⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38413 ok38413)
