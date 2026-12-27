import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s24634 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119858042454056) (lf 57349) (lf 57349)) (node (lf 127005338443943) (lf 8560172032700990390284) (lf 127005338443943) (lf 127005338443943)) (lf 133605361344659) (lf 141304224719037)) (node (node (lf 10403029131) (lf 860290892048072712) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260774) (lf 127555697705016) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1892581) (lf 3326229)) (node (node (lf 1677910035) (lf 14966784056) (lf 1677910035) (lf 1677910035)) (node (lf 1116998273120780440) (lf 9003074060844199149628) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 9224444023324234301610) (lf 3539279)) (node (node (lf 15944730714125) (lf 1004423676739420234) (lf 15944730714125) (lf 15944730714125)) (lf 9445602264933595545760) (lf 16577880247) (lf 85772107743256))) (node (node (node (lf 4630585349) (lf 102266258800686) (lf 4630585349) (lf 4630585349)) (node (lf 15637749927) (lf 129752305074196) (lf 15637749927) (lf 15637749927)) (lf 135804250415303) (lf 2105583)) (node (node (lf 10537246859) (lf 1004413776973873164) (lf 10537246859) (lf 10537246859)) (node (lf 133053122240658) (lf 120959433146436) (lf 133053122240658) (lf 133053122240658)) (lf 1908965) (lf 3309863)) (node (node (lf 13745439023113) (lf 15570821224) (lf 13745439023113) (lf 13745439023113)) (lf 138001260109979) (lf 131407344877742) (lf 3473761)) (node (node (lf 103914654638221) (lf 76974940848136) (lf 103914654638221) (lf 103914654638221)) (lf 1630405) (lf 136905775554777) (lf 136349643374616))) (node (node (node (lf 4764917767) (lf 1785946) (lf 4764917767) (lf 4764917767)) (node (lf 102815948431499) (lf 129753513033766) (lf 102815948431499) (lf 102815948431499)) (lf 136354006220952) (lf 17249018049)) (node (node (lf 3422724115) (lf 1004423673115541524) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 120960372670546) (lf 100617327796375) (lf 100617327796375)) (lf 16040911015) (lf 3424567)) (node (node (lf 101715631349909) (lf 860290895269298232) (lf 101715631349909) (lf 101715631349909)) (lf 11658900736126696652828) (lf 16577880243) (lf 3178861)) (node (node (lf 1564833) (lf 120955406614536) (lf 1564833) (lf 1564833)) (lf 1908873) (lf 2056315) (lf 9150341751067296202780))) (node (node (node (lf 2751668233) (lf 122606687084582) (lf 2751668233) (lf 2751668233)) (node (lf 11611234445) (lf 103366038880306) (lf 11611234445) (lf 11611234445)) (lf 14832853149) (lf 3326217)) (node (node (lf 1220629) (lf 12819185706) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 7748515314347014651954) (lf 66524816023577) (lf 66524816023577)) (lf 16712016041) (lf 3195205)) (node (node (lf 1946378251) (lf 1004418178778546244) (lf 1946378251) (lf 1946378251)) (lf 532543) (lf 1135043461982863588) (lf 3424633)) (node (node (lf 15369347241) (lf 103363488743436) (lf 15369347241) (lf 15369347241)) (lf 1810629) (lf 2072701) (lf 136349911810076)))) (node (node (node (node (lf 155659) (lf 102266124582956) (lf 155659) (lf 155659)) (node (lf 819750800968704134) (lf 9003074034455920082956) (lf 819750800968704134) (lf 819750800968704134)) (lf 133055538421906) (lf 139104664527037)) (node (node (lf 13624270987) (lf 1004413776705437704) (lf 13624270987) (lf 13624270987)) (node (lf 63225878470707) (lf 108864268189756) (lf 63225878470707) (lf 63225878470707)) (lf 1990887) (lf 3391773)) (node (node (lf 3691175955) (lf 14966882372) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 8707836088069808390212) (lf 1531963) (lf 1531963)) (lf 8389501029) (lf 3293523)) (node (node (lf 51131384569877) (lf 1004423677276291154) (lf 51131384569877) (lf 51131384569877)) (lf 21744091205) (lf 9150697582724241866934) (lf 9297861658262689251352))) (node (node (node (lf 9463472261) (lf 102266795671606) (lf 9463472261) (lf 9463472261)) (node (lf 12416524425) (lf 8560172037099036901396) (lf 12416524425) (lf 12416524425)) (lf 9076798002144061472918) (lf 2056431)) (node (node (lf 11611119757) (lf 1044940126306500620) (lf 11611119757) (lf 11611119757)) (node (lf 31339772796967) (lf 111063962566726) (lf 31339772796967) (lf 31339772796967)) (lf 2007269) (lf 3260715)) (node (node (lf 48929945329673) (lf 15839518828) (lf 48929945329673) (lf 48929945329673)) (lf 9224227824150619963546) (lf 8255348851) (lf 3162467)) (node (node (lf 121508719730837) (lf 81372987424776) (lf 121508719730837) (lf 121508719730837)) (lf 1777863) (lf 141303956283609) (lf 9297996766251510611992))) (node (node (node (lf 11208302727) (lf 117659958689846) (lf 11208302727) (lf 11208302727)) (node (lf 129205167055019) (lf 101166478721066) (lf 129205167055019) (lf 129205167055019)) (lf 121510733439179) (lf 3219847)) (node (node (lf 5570256915) (lf 12819152934) (lf 5570256915) (lf 5570256915)) (node (lf 9076653869361651925142) (lf 120960775323736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076870068535266164902) (lf 3359035)) (node (node (lf 119309428007061) (lf 972882535221231672) (lf 119309428007061) (lf 119309428007061)) (lf 103916399599773) (lf 9224480056519836713138) (lf 3285391)) (node (node (lf 1564827) (lf 7969822176946659196936) (lf 1564827) (lf 1564827)) (lf 7181393995) (lf 8255332411) (lf 100066027552796))) (node (node (node (lf 92919001325701) (lf 122609640030271) (lf 92919001325701) (lf 92919001325701)) (node (lf 12684992653) (lf 118759201898546) (lf 12684992653) (lf 12684992653)) (lf 1827035) (lf 3293453)) (node (node (lf 1243008891927830546) (lf 882810541734133802) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 106115288719529) (lf 9002857885863061717048) (lf 106115288719529) (lf 106115288719529)) (lf 7315742763) (lf 3342661)) (node (node (lf 6107389979) (lf 1062957277017636932) (lf 6107389979) (lf 6107389979)) (lf 1581247) (lf 138555110105316) (lf 3187075)) (node (node (lf 125355869667460) (lf 115458116829196) (lf 125355869667460) (lf 125355869667460)) (lf 1810573) (lf 68727329366077) (lf 95668786282536)))) (node (node (node (node (lf 1204357) (lf 6863008545114027376684) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 101165002326036) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 65426915254355) (lf 9445872513900345131196)) (node (node (lf 7453250302387237781643) (lf 1062972116733624328) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1378164161762451474) (lf 120958896275516) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 7315726437) (lf 3440927)) (node (node (lf 12282175639) (lf 14966931530) (lf 12282175639) (lf 12282175639)) (node (lf 67624059232299) (lf 8707908156658962727000) (lf 67624059232299) (lf 67624059232299)) (lf 16980484331) (lf 3211609)) (node (node (lf 86322065875085) (lf 1062972122102333528) (lf 86322065875085) (lf 86322065875085)) (lf 178127595151364) (lf 66528440295481) (lf 94568200896536))) (node (node (node (lf 1155205) (lf 138550679928886) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 101166210285606) (lf 1400875) (lf 1400875)) (lf 5973401625) (lf 2023647)) (node (node (lf 95667109314694) (lf 1004393986301149204) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730989123407855654) (lf 129755660517446) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7047274567) (lf 3408175)) (node (node (lf 10330573028832560988180) (lf 882810542271004722) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 35738222026781) (lf 8255332435) (lf 3309923)) (node (node (lf 8117414157133615939732) (lf 97865662087176) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1777861) (lf 136905641107641) (lf 117657945423896))) (node (node (node (lf 11208417415) (lf 136352327729216) (lf 11208417415) (lf 11208417415)) (node (lf 1053944578930204810) (lf 111062083518506) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 9224371956382669815962) (lf 3293443)) (node (node (lf 12013707411) (lf 1004410480183771174) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 127558113624156) (lf 35737953558569) (lf 35737953558569)) (lf 8121032805) (lf 3326269)) (node (node (lf 6789122479188201341064) (lf 1099000916973879352) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 139101174472877) (lf 13724936103172250681444) (lf 3482023)) (node (node (lf 1826967) (lf 8707854069482969071624) (lf 1826967) (lf 1826967)) (lf 15772246155) (lf 16980599019) (lf 138548935098396))) (node (node (node (lf 1138699) (lf 1004379691844468744) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 134152364916786) (lf 1433647) (lf 1433647)) (lf 2883672) (lf 3457297)) (node (node (lf 86321931657363) (lf 1004423674591936554) (lf 86321931657363) (lf 86321931657363)) (node (lf 136901614297257) (lf 8560262128882793775160) (lf 136901614297257) (lf 136901614297257)) (lf 16040960235) (lf 3162443)) (node (node (lf 14698127515) (lf 1004413780866187334) (lf 14698127515) (lf 14698127515)) (lf 1581121) (lf 8121147447) (lf 3506557)) (node (node (lf 30239724216359) (lf 129751768203276) (lf 30239724216359) (lf 30239724216359)) (lf 1062970471896088716) (lf 14020088513050675216444) (lf 1376296)))) (node (node (node (node (lf 80273610948740) (lf 136350985551916) (lf 80273610948740) (lf 80273610948740)) (node (lf 57727112241161) (lf 115458653700116) (lf 57727112241161) (lf 57727112241161)) (lf 47834326425623) (lf 9445872510601273245884)) (node (node (lf 1946263557) (lf 12818939916) (lf 1946263557) (lf 1946263557)) (node (lf 133602945163411) (lf 108864805060676) (lf 133602945163411) (lf 133602945163411)) (lf 7315693637) (lf 3162407)) (node (node (lf 12282159239) (lf 14967046232) (lf 12282159239) (lf 12282159239)) (lf 103916399648923) (lf 16980484269) (lf 3318163)) (node (node (lf 121508719730843) (lf 1062977068226936936) (lf 121508719730843) (lf 121508719730843)) (lf 5839052807) (lf 66527500640313) (lf 105563317338136))) (node (node (node (lf 1105927) (lf 1572928) (lf 1105927) (lf 1105927)) (node (lf 10994736881380318601226) (lf 115459861659686) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 16711885015) (lf 1827007)) (node (node (lf 18253709320) (lf 1004403881905946644) (lf 18253709320) (lf 18253709320)) (node (lf 101717107957911) (lf 127556905664586) (lf 101717107957911) (lf 101717107957911)) (lf 16577798375) (lf 3227955)) (node (node (lf 119307280507029) (lf 1004421476105519154) (lf 119307280507029) (lf 119307280507029)) (lf 35738221912093) (lf 16846332147) (lf 3228009)) (node (node (lf 157234323734550) (lf 108860778528776) (lf 157234323734550) (lf 157234323734550)) (lf 14564237449) (lf 9445854497302812229816) (lf 92369446043676))) (node (node (node (lf 1122313) (lf 138552827412566) (lf 1122313) (lf 1122313)) (node (lf 59927477723179) (lf 129753781469226) (lf 59927477723179) (lf 59927477723179)) (lf 68725718605853) (lf 3211529)) (node (node (lf 12013756563) (lf 1004421475300212774) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 134155988795496) (lf 66524279136297) (lf 66524279136297)) (lf 136904835915945) (lf 3506497)) (node (node (lf 7969822190145161576584) (lf 1062972120223285308) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1135012671898730668) (lf 1675407239156768868) (lf 3277173)) (node (node (lf 12953329821) (lf 91268860657676) (lf 12953329821) (lf 12953329821)) (lf 1941707) (lf 16846315707) (lf 105563585773596))) (node (node (node (lf 2885902347) (lf 9127321608) (lf 2885902347) (lf 2885902347)) (node (lf 131403384971431) (lf 111063023042616) (lf 131403384971431) (lf 131403384971431)) (lf 876647) (lf 3195157)) (node (node (lf 85772108734610) (lf 12819251250) (lf 85772108734610) (lf 85772108734610)) (node (lf 136902151184537) (lf 8707908139066776682552) (lf 136902151184537) (lf 136902151184537)) (lf 16040943787) (lf 3342667)) (node (node (lf 14698111115) (lf 1062972120894373958) (lf 14698111115) (lf 14698111115)) (lf 106115557171361) (lf 16712130791) (lf 3441023)) (node (node (lf 10847144907794660253702) (lf 8707664920497642422284) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 63228026183699) (lf 139105067245757) (lf 105564391079976))))) (node (node (node (node (node (lf 155653) (lf 136350717116456) (lf 155653) (lf 155653)) (node (lf 100616656707719) (lf 8707836057283482812428) (lf 100616656707719) (lf 100616656707719)) (lf 133055538446547) (lf 141304224653501)) (node (node (lf 11476770955) (lf 1004406080123928584) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260750) (lf 129754720993336) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1925349) (lf 3424537)) (node (node (lf 1677910023) (lf 12819333180) (lf 1677910023) (lf 1677910023)) (node (lf 1116994424628641944) (lf 7748542345840383574084) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 1941613) (lf 3162451)) (node (node (lf 51129237069845) (lf 1062972121162809418) (lf 51129237069845) (lf 51129237069845)) (lf 1153027620231151776) (lf 16577781975) (lf 6862891440528599253016))) (node (node (node (lf 1409392645) (lf 1425454) (lf 1409392645) (lf 1409392645)) (node (lf 101716168335497) (lf 134150351650836) (lf 101716168335497) (lf 101716168335497)) (lf 9076798002144061571270) (lf 2105567)) (node (node (lf 11610988683) (lf 1004418175020449804) (lf 11610988683) (lf 11610988683)) (node (lf 133053390676114) (lf 127556503011396) (lf 133053390676114) (lf 133053390676114)) (lf 16443613413) (lf 3162411)) (node (node (lf 31337759301653) (lf 15571083368) (lf 31337759301653) (lf 31337759301653)) (lf 7010609527555859234970) (lf 3014764) (lf 3490145)) (node (node (lf 121508719763613) (lf 6789032397843495747592) (lf 121508719763613) (lf 121508719763613)) (lf 14564253893) (lf 136905775554745) (lf 138548666662936))) (node (node (node (lf 4765048839) (lf 2031736) (lf 4765048839) (lf 4765048839)) (node (lf 129205167038635) (lf 134151559610406) (lf 129205167038635) (lf 129205167038635)) (lf 1794139) (lf 141304157634752)) (node (node (lf 5570207763) (lf 1062972117538930708) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 127557442535506) (lf 135801968418983) (lf 135801968418983)) (lf 16577781959) (lf 3506487)) (node (node (lf 119307817394325) (lf 1004410481391730744) (lf 119307817394325) (lf 119307817394325)) (lf 106115557187757) (lf 16846315731) (lf 3244397)) (node (node (lf 1826977) (lf 127552476479496) (lf 1826977) (lf 1826977)) (lf 15638143113) (lf 8389615731) (lf 94568469331996))) (node (node (node (lf 9740061028098481635332) (lf 122607492390962) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15906218155) (lf 107764085456946) (lf 15906218155) (lf 15906218155)) (lf 139103053766813) (lf 3178765)) (node (node (lf 15944596496389) (lf 14966669354) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524279021593) (lf 8707854092572713254962) (lf 66524279021593) (lf 66524279021593)) (lf 1117020816129425576) (lf 3227973)) (node (node (lf 3959660571) (lf 1004421477313478724) (lf 3959660571) (lf 3959660571)) (lf 516155) (lf 138555110105330) (lf 3449251)) (node (node (lf 15369314437) (lf 107761535320076) (lf 15369314437) (lf 15369314437)) (lf 1941701) (lf 68727732084845) (lf 138548935098396)))) (node (node (node (node (lf 1161938600137375748) (lf 105564659515436) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1035927981531660455) (lf 91269397528596) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1089990970954113170) (lf 139104664395965)) (node (node (lf 11476885643) (lf 1004418174752014344) (lf 11476885643) (lf 11476885643)) (node (lf 63225610002451) (lf 111063291478076) (lf 63225610002451) (lf 63225610002451)) (lf 1990891) (lf 3473693)) (node (node (lf 5838921751) (lf 13289119814) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 8707908145663846449220) (lf 33539064487979) (lf 33539064487979)) (lf 7315693613) (lf 3342675)) (node (node (lf 51131384569869) (lf 1062972121699680338) (lf 51131384569869) (lf 51131384569869)) (lf 21743837188) (lf 2039929) (lf 92369177608216))) (node (node (node (lf 10000343173) (lf 105565330604086) (lf 10000343173) (lf 10000343173)) (node (lf 15637881001) (lf 8707773011286746021908) (lf 15637881001) (lf 15637881001)) (lf 9076798001593970114710) (lf 2056415)) (node (node (lf 774704907278172292) (lf 1062972117002059788) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772698647) (lf 118760544075846) (lf 31339772698647) (lf 31339772698647)) (lf 1876165) (lf 3309867)) (node (node (lf 48932092846101) (lf 16375513151) (lf 48932092846101) (lf 48932092846101)) (lf 9224227823600260169882) (lf 7852679251) (lf 3195235)) (node (node (lf 121508719730829) (lf 91268592222216) (lf 121508719730829) (lf 121508719730829)) (lf 1908935) (lf 141303956283577) (lf 105563317338136))) (node (node (node (lf 13355786375) (lf 138550948364346) (lf 13355786375) (lf 13355786375)) (node (lf 837765199746654346) (lf 103365502009386) (lf 837765199746654346) (lf 837765199746654346)) (lf 9224371956933029675210) (lf 3227907)) (node (node (lf 5570453523) (lf 14966636582) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 127557845188696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1908841) (lf 3391803)) (node (node (lf 101715631349897) (lf 1004421476508172344) (lf 101715631349897) (lf 101715631349897)) (lf 139100906021037) (lf 2007157) (lf 3375473)) (node (node (lf 1826971) (lf 8707745983091911983112) (lf 1826971) (lf 1826971)) (lf 1486246157188947978) (lf 8255266907) (lf 102265050841116))) (node (node (node (lf 10268778629) (lf 122610042732607) (lf 10268778629) (lf 10268778629)) (node (lf 15906349229) (lf 120958225186866) (lf 15906349229) (lf 15906349229)) (lf 1827031) (lf 3326221)) (node (node (lf 1243006692703223812) (lf 1004410480452206634) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 106115288719513) (lf 7969885253729721565240) (lf 106115288719513) (lf 106115288719513)) (lf 8255266891) (lf 3162439)) (node (node (lf 10537361555) (lf 1062972120760156228) (lf 10537361555) (lf 10537361555)) (lf 1564859) (lf 2023543) (lf 3219847)) (node (node (lf 15302197380) (lf 118756651761676) (lf 15302197380) (lf 15302197380)) (lf 1941645) (lf 68727329235005) (lf 100066832859176)))) (node (node (node (node (lf 1138823) (lf 7084369473998944649260) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 103364025614356) (lf 1384489) (lf 1384489)) (lf 48934106587159) (lf 9445872513900345000124)) (node (node (lf 1155085) (lf 1099000913752653832) (lf 1155085) (lf 1155085)) (node (lf 1378164162030886930) (lf 127555966140476) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 7852597349) (lf 3473695)) (node (node (lf 14429659287) (lf 14094426194) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 9003074076237361938520) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15906726061) (lf 3277145)) (node (node (lf 103914386186389) (lf 1099000919121363032) (lf 103914386186389) (lf 103914386186389)) (lf 1876165) (lf 66528306077785) (lf 95667712540696))) (node (node (node (lf 1220741) (lf 105565599039546) (lf 1220741) (lf 1220741)) (node (lf 32438747504683) (lf 103365233573926) (lf 32438747504683) (lf 32438747504683)) (lf 66526426882073) (lf 2023615)) (node (node (lf 18253709320) (lf 1004396185324437524) (lf 18253709320) (lf 18253709320)) (node (lf 93696104730989123407855638) (lf 134153707094086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7047274535) (lf 3506479)) (node (node (lf 10330573028832560988168) (lf 1004411580500721714) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 68723839311931) (lf 8255332403) (lf 3342691)) (node (node (lf 8117414157133615939724) (lf 101164197019656) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1908933) (lf 136904835801273) (lf 119856968712216))) (node (node (node (lf 13355901063) (lf 138551351017536) (lf 13355901063) (lf 13355901063)) (node (lf 1053944579064422538) (lf 118758665027626) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1810525) (lf 3318163)) (node (node (lf 14161191059) (lf 1004411579695415334) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 129757136912476) (lf 35737953558553) (lf 35737953558553)) (lf 8121032745) (lf 3350935)) (node (node (lf 7969714099905612644488) (lf 1004410481660166204) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139101174472861) (lf 1675407239156768882) (lf 3506545)) (node (node (lf 1826959) (lf 81373255860236) (lf 1826959) (lf 1826959)) (lf 128657491845258) (lf 16980599003) (lf 7084369465202851627036))) (node (node (node (lf 1812045835) (lf 1004384089891045384) (lf 1812045835) (lf 1812045835)) (node (lf 166030416928810) (lf 103366441533496) (lf 166030416928810) (lf 166030416928810)) (lf 843877) (lf 3490065)) (node (node (lf 86321931657349) (lf 1044940128319766570) (lf 86321931657349) (lf 86321931657349)) (node (lf 136901614297241) (lf 8707836081472738623544) (lf 136901614297241) (lf 136901614297241)) (lf 16846266603) (lf 3244363)) (node (node (lf 12550627475) (lf 1004418178912763974) (lf 12550627475) (lf 12550627475)) (lf 1441187619047702584) (lf 7986896951) (lf 3539325)) (node (node (lf 56628003282983) (lf 134149814779916) (lf 56628003282983) (lf 56628003282983)) (lf 2736202) (lf 14020088513050138345532) (lf 119858042454056)))) (node (node (node (node (lf 1089541) (lf 138550008840236) (lf 1089541) (lf 1089541)) (node (lf 57728185999369) (lf 118757188632596) (lf 57728185999369) (lf 57728185999369)) (lf 12618104419557713788950) (lf 210014909153342)) (node (node (lf 3020136461) (lf 14966423564) (lf 3020136461) (lf 3020136461)) (node (lf 133603213598867) (lf 111063828348996) (lf 133603213598867) (lf 133603213598867)) (lf 7852564549) (lf 3211559)) (node (node (lf 14429642887) (lf 14765514844) (lf 14429642887) (lf 14429642887)) (lf 138001394393267) (lf 1135037413930598572) (lf 3375457)) (node (node (lf 88521223348365) (lf 1099005865245966440) (lf 88521223348365) (lf 88521223348365)) (lf 1468229559387742214) (lf 13872496543863466033208) (lf 1245208))) (node (node (node (lf 1543577607) (lf 136352327729216) (lf 1543577607) (lf 1543577607)) (node (lf 102816082665643) (lf 118758396592166) (lf 102816082665643) (lf 102816082665643)) (lf 14564384921) (lf 9445859000902036996286)) (node (node (lf 1204243) (lf 1004410478975811604) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 129755928952906) (lf 135802102669491) (lf 135802102669491)) (lf 15638257863) (lf 3277107)) (node (node (lf 101715094462601) (lf 1004423675128807474) (lf 101715094462601) (lf 101715094462601)) (lf 68723839311917) (lf 16443662547) (lf 3309929)) (node (node (lf 1319067) (lf 111059801817096) (lf 1319067) (lf 1319067)) (lf 15637979273) (lf 9187586568371679461560) (lf 6715371533333206204444))) (node (node (node (lf 1677795335) (lf 136354072559706) (lf 1677795335) (lf 1677795335)) (node (lf 59926403964941) (lf 134151828045866) (lf 59926403964941) (lf 59926403964941)) (lf 8389369885) (lf 3227913)) (node (node (lf 14161240211) (lf 1004423674323501094) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 134156257230956) (lf 66524279136281) (lf 66524279136281)) (lf 15638257833) (lf 3522881)) (node (node (lf 7969822190145161560200) (lf 1099000917242314812) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1135012671898730652) (lf 139104933028083) (lf 3309941)) (node (node (lf 12953329817) (lf 93467883945996) (lf 12953329817) (lf 12953329817)) (lf 1663117) (lf 16846250203) (lf 9150449837458353291292))) (node (node (node (lf 5033385995) (lf 12818907144) (lf 5033385995) (lf 5033385995)) (node (lf 131403384971407) (lf 115461069619256) (lf 131403384971407) (lf 131403384971407)) (lf 942183) (lf 3227925)) (node (node (lf 83572884127876) (lf 14966734898) (lf 83572884127876) (lf 83572884127876)) (node (lf 136901614182553) (lf 9003074058645175894072) (lf 136901614182553) (lf 136901614182553)) (lf 16846250187) (lf 3359055)) (node (node (lf 14698373275) (lf 1099000917913403462) (lf 14698373275) (lf 14698373275)) (lf 141300197728441) (lf 16712130775) (lf 3473791)) (node (node (lf 10847144912192706764806) (lf 7969822179145682452492) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 1522266157846519826) (lf 139105067180221) (lf 9150449844055423057960))))) (node (node (node (node (node (lf 90119) (lf 138549740404776) (lf 90119) (lf 90119)) (node (lf 127005875314855) (lf 8707854071681992327180) (lf 127005875314855) (lf 127005875314855)) (lf 119861130453138) (lf 141304224522429)) (node (node (lf 13624254603) (lf 1004410478170505224) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664227982) (lf 134152767569976) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1990885) (lf 3473689)) (node (node (lf 3691192343) (lf 14966816828) (lf 3691192343) (lf 3691192343)) (node (lf 9150449853405433495704) (lf 8707773037675025088580) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 8389501035) (lf 3227987)) (node (node (lf 33537050976269) (lf 1099000918181838922) (lf 33537050976269) (lf 33537050976269)) (lf 1153027620231119008) (lf 16577781943) (lf 7084252369413516525592))) (node (node (node (lf 4630618117) (lf 138550143057966) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160359) (lf 7231925398996240449556) (lf 128105521160359) (lf 128105521160359)) (lf 8191327264458147414166) (lf 2105535)) (node (node (lf 95118293049477) (lf 1004421473555382284) (lf 95118293049477) (lf 95118293049477)) (node (lf 1089973376620322962) (lf 129755526299716) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1941733) (lf 3195179)) (node (node (lf 31337759301641) (lf 15838576703) (lf 31337759301641) (lf 31337759301641)) (lf 9224227824150620029098) (lf 3014760) (lf 3514795)) (node (node (lf 103914386137229) (lf 7231754255613330292744) (lf 103914386137229) (lf 103914386137229)) (lf 15637995717) (lf 136905775456441) (lf 9150404799263056248856))) (node (node (node (lf 9597689991) (lf 2064508) (lf 9597689991) (lf 9597689991)) (node (lf 129204227498123) (lf 7305793449980110340134) (lf 129204227498123) (lf 129204227498123)) (lf 51133398278219) (lf 3162371)) (node (node (lf 5570224147) (lf 1099000914557960212) (lf 5570224147) (lf 5570224147)) (node (lf 7010591510958326464662) (lf 129756465823826) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16577781927) (lf 3178809)) (node (node (lf 101715094446217) (lf 1004411580903374904) (lf 101715094446217) (lf 101715094446217)) (lf 106115557187741) (lf 16846315699) (lf 3309933)) (node (node (lf 1269911) (lf 129751499767816) (lf 1269911) (lf 1269911)) (lf 1044953874094915720) (lf 8389615707) (lf 9297933718055750565916))) (node (node (node (lf 92919001325703) (lf 122608834625599) (lf 92919001325703) (lf 92919001325703)) (node (lf 103915460059277) (lf 108863597101106) (lf 103915460059277) (lf 103915460059277)) (lf 16980353181) (lf 3195149)) (node (node (lf 10182728842672787832836) (lf 1004403883382341674) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11511056563710617518104) (lf 8117414170323392626744) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 1925227) (lf 3260741)) (node (node (lf 6107144219) (lf 1004423676336767044) (lf 6107144219) (lf 6107144219)) (lf 516151) (lf 136355885498596) (lf 3506553)) (node (node (lf 11544100996) (lf 108861046964236) (lf 11544100996) (lf 11544100996)) (lf 1613965) (lf 68727732019293) (lf 94569274638376)))) (node (node (node (node (lf 1106053) (lf 1409068) (lf 1106053) (lf 1106053)) (node (lf 1035923583082487942) (lf 93468420816916) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1761367) (lf 139104127525053)) (node (node (lf 13624369291) (lf 1004421473286946824) (lf 13624369291) (lf 13624369291)) (node (lf 63225878437907) (lf 115461338054716) (lf 63225878437907) (lf 63225878437907)) (lf 133056612319460) (lf 3522845)) (node (node (lf 10268893331) (lf 14966898758) (lf 10268893331) (lf 10268893331)) (node (lf 67624059232307) (lf 9003056050843736145988) (lf 67624059232307) (lf 67624059232307)) (lf 8389500973) (lf 3424599)) (node (node (lf 10478164998020038606868) (lf 1099000918718709842) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 178127595151364) (lf 66528440393833) (lf 6715371531134182948888))) (node (node (node (lf 1122437) (lf 1490998) (lf 1122437) (lf 1122437)) (node (lf 15637749897) (lf 93469628776486) (lf 15637749897) (lf 15637749897)) (lf 1777753) (lf 2056383)) (node (node (lf 11745222795) (lf 1098983321835044876) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508519) (lf 120959567364166) (lf 65424767508519) (lf 65424767508519)) (lf 1892455) (lf 3326251)) (node (node (lf 48932092846089) (lf 16376127604) (lf 48932092846089) (lf 48932092846089)) (lf 1548349) (lf 7852679219) (lf 3228003)) (node (node (lf 6936696433977169445004) (lf 93467615510536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1630345) (lf 136905641238745) (lf 9150449835259330035736))) (node (node (node (lf 11208351879) (lf 117660629778496) (lf 11208351879) (lf 11208351879)) (node (lf 1053944579064430763) (lf 107763548586026) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9224371956933029675162) (lf 3260675)) (node (node (lf 10134659219) (lf 1004400584578973734) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 129756868477016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8121032807) (lf 3506491)) (node (node (lf 119309428072601) (lf 1044940129259290680) (lf 119309428072601) (lf 119309428072601)) (lf 139100906021021) (lf 68727597867123) (lf 3441009)) (node (node (lf 1237135) (lf 8707773004689676255240) (lf 1237135) (lf 1237135)) (lf 15772377291) (lf 8255135803) (lf 105563585773596))) (node (node (node (lf 11342651529) (lf 134155384815679) (lf 11342651529) (lf 11342651529)) (node (lf 15906218125) (lf 127555295051826) (lf 15906218125) (lf 15906218125)) (lf 23623073880) (lf 3375377)) (node (node (lf 1243008891726479364) (lf 945860936517435434) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 136902151184567) (lf 7969903268128231079992) (lf 136902151184567) (lf 136902151184567)) (lf 7181262891) (lf 3227975)) (node (node (lf 10537361547) (lf 1098986074036666436) (lf 10537361547) (lf 10537361547)) (lf 1564855) (lf 8121147507) (lf 3391869)) (node (node (lf 15302230148) (lf 120955675049996) (lf 15302230148) (lf 15302230148)) (lf 15906611397) (lf 68726792364093) (lf 102265856147496)))) (node (node (node (node (lf 1204359) (lf 117659287601196) (lf 1204359) (lf 1204359)) (node (lf 31338833174537) (lf 107762072190996) (lf 31338833174537) (lf 31338833174537)) (lf 48934106488855) (lf 9445872513899808129212)) (node (node (lf 1946263563) (lf 860280996711710732) (lf 1946263563) (lf 1946263563)) (node (lf 102816619585683) (lf 129754989428796) (lf 102816619585683) (lf 102816619585683)) (lf 7047258181) (lf 3490079)) (node (node (lf 12282159251) (lf 14966997074) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 9003074085033454960744) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16980484325) (lf 3244381)) (node (node (lf 121506572230805) (lf 1062972122370768988) (lf 121506572230805) (lf 121506572230805)) (lf 1613957) (lf 66528306077753) (lf 100065759117336))) (node (node (node (lf 13221666949) (lf 1523770) (lf 13221666949) (lf 13221666949)) (node (lf 10994736874783114616842) (lf 107763280150566) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 8120901657) (lf 1958111)) (node (node (lf 2228236) (lf 12819005460) (lf 2228236) (lf 2228236)) (node (lf 93696104730989123407757334) (lf 118760812511306) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6912794663) (lf 3522863)) (node (node (lf 84122774184073) (lf 1004413779524010034) (lf 84122774184073) (lf 84122774184073)) (lf 68723570860077) (lf 7718199347) (lf 3178857)) (node (node (lf 8117414155484147122316) (lf 103363220307976) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1613961) (lf 9445854497302812360920) (lf 136349643374616))) (node (node (node (lf 13356032135) (lf 119861129461846) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 120957688315946) (lf 1417261) (lf 1417261)) (lf 8389369947) (lf 3326211)) (node (node (lf 12013723795) (lf 1004413778718703654) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 134155183489116) (lf 66524816023607) (lf 66524816023607)) (lf 13282196222757368004648) (lf 3375425)) (node (node (lf 7969822190145161576596) (lf 1004423675799896124) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 139100905906333) (lf 1675405039932162148) (lf 3539313)) (node (node (lf 8191210140627507527822) (lf 6567707499954620760076) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1663173) (lf 16980598971) (lf 100066027552796))) (node (node (node (lf 2885787659) (lf 1004393985495842824) (lf 2885787659) (lf 2885787659)) (node (lf 166030416928806) (lf 107764488110136) (lf 166030416928806) (lf 166030416928806)) (lf 876645) (lf 3522833)) (node (node (lf 702645114753925252) (lf 1062972119015325738) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115288604825) (lf 8707854095871248138296) (lf 106115288604825) (lf 106115288604825)) (lf 15906726059) (lf 3260747)) (node (node (lf 14698111123) (lf 1004421477447696454) (lf 14698111123) (lf 14698111123)) (lf 175926223028284) (lf 7986667575) (lf 3359103)) (node (node (lf 56628540203047) (lf 7231925394598193938444) (lf 56628540203047) (lf 56628540203047)) (lf 2736198) (lf 139105067245805) (lf 138549740404776)))) (node (node (node (node (lf 872488965) (lf 9298140892434703007788) (lf 872488965) (lf 872488965)) (node (lf 12416524455) (lf 120956211920916) (lf 12416524455) (lf 12416524455)) (lf 12618104419557713690646) (lf 2105595)) (node (node (lf 9887652997285959254020) (lf 860288693293219852) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 102266796662930) (lf 115461874925636) (lf 102266796662930) (lf 102266796662930)) (lf 15906709733) (lf 3227943)) (node (node (lf 14429905047) (lf 14967079004) (lf 14429905047) (lf 14429905047)) (lf 103916399583387) (lf 16040943791) (lf 3408225)) (node (node (lf 103914654638229) (lf 1099008064269221996) (lf 103914654638229) (lf 103914654638229)) (lf 15503909063) (lf 13872496543862660726840) (lf 117657945423896))) (node (node (node (lf 2617319431) (lf 138551351017536) (lf 2617319431) (lf 2617319431)) (node (lf 96218878664843) (lf 120957419880486) (lf 96218878664843) (lf 96218878664843)) (lf 136903762043033) (lf 17249050873)) (node (node (lf 1543675923) (lf 1004411578487455764) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 134153975529546) (lf 101717107859607) (lf 101717107859607)) (lf 15638257831) (lf 3309875)) (node (node (lf 119309428007063) (lf 1044940128856637490) (lf 119309428007063) (lf 119309428007063)) (lf 68723839311901) (lf 16443662515) (lf 3342697)) (node (node (lf 1319063) (lf 115457848393736) (lf 1319063) (lf 1319063)) (lf 1908953) (lf 9445854497302006923448) (lf 7084306414808068325404))) (node (node (node (lf 2751537159) (lf 138553095848026) (lf 2751537159) (lf 2751537159)) (node (lf 59927477723149) (lf 7453367404769078444074) (lf 59927477723149) (lf 59927477723149)) (lf 1567320846287716380) (lf 3260681)) (node (node (lf 14161436819) (lf 1062972118746890278) (lf 14161436819) (lf 14161436819)) (node (lf 35737953443865) (lf 7231970451485188653106) (lf 35737953443865) (lf 35737953443865)) (lf 16712016101) (lf 3547567)) (node (node (lf 1269787) (lf 1004411581708681284) (lf 1269787) (lf 1269787)) (lf 1135011022429847708) (lf 139104933028069) (lf 3252619)) (node (node (lf 105563922071704) (lf 97865930522636) (lf 105563922071704) (lf 105563922071704)) (lf 14832722117) (lf 16846250171) (lf 117658213859356))) (node (node (node (lf 5033517067) (lf 14966390792) (lf 5033517067) (lf 5033517067)) (node (lf 131403384938639) (lf 118759604551736) (lf 131403384938639) (lf 131403384938639)) (lf 942187) (lf 3277077)) (node (node (lf 85771907383428) (lf 12348547128) (lf 85771907383428) (lf 85771907383428)) (node (lf 864792845495894168) (lf 7453367414664683094076) (lf 864792845495894168) (lf 864792845495894168)) (lf 16846250155) (lf 3457359)) (node (node (lf 8043618171440365453450) (lf 1004418179181199434) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 869299194305118368) (lf 16712130743) (lf 3506559)) (node (node (lf 100617059377319) (lf 8560117989505461846028) (lf 100617059377319) (lf 100617059377319)) (lf 1522279351986053138) (lf 141304224719085) (lf 9298023796645367906344))))) (node (node (node (node (node (lf 155655) (lf 100067101294636) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 9003056020057410568204) (lf 100617059360903) (lf 100617059360903)) (lf 133055269986450) (lf 139104664527069)) (node (node (lf 11476787339) (lf 1004411577682149384) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 107764756545596) (lf 1466419) (lf 1466419)) (lf 1925351) (lf 3375389)) (node (node (lf 5838675991) (lf 13154902084) (lf 5838675991) (lf 5838675991)) (node (lf 1116998273120665752) (lf 9002920942854914785348) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 7315742765) (lf 3277139)) (node (node (lf 51129237020685) (lf 1004421478253002834) (lf 51129237020685) (lf 51129237020685)) (lf 1613893) (lf 16577650871) (lf 85772107743256))) (node (node (node (lf 4630683653) (lf 138550143057966) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 7453286327881157722132) (lf 128104447402121) (lf 128104447402121)) (lf 9076798002144061571222) (lf 2056439)) (node (node (lf 10537246853) (lf 1004423672578670604) (lf 10537246853) (lf 10537246853)) (node (lf 1499191) (lf 134153572876356) (lf 1499191) (lf 1499191)) (lf 16443547845) (lf 3244331)) (node (node (lf 31337759285257) (lf 15839256684) (lf 31337759285257) (lf 31337759285257)) (lf 9224227824150620029082) (lf 1990771) (lf 3539297)) (node (node (lf 121506572181645) (lf 8707493781512778776584) (lf 121506572181645) (lf 121506572181645)) (lf 13356277897) (lf 141303956283625) (lf 7084387477402337886232))) (node (node (node (lf 10134560903) (lf 138552827412566) (lf 10134560903) (lf 10134560903)) (node (lf 102816082649227) (lf 97867943788586) (lf 102816082649227) (lf 102816082649227)) (lf 67626072694859) (lf 3187075)) (node (node (lf 3422773267) (lf 11140587558) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925158) (lf 134154512400466) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15503777959) (lf 3277113)) (node (node (lf 119307280490633) (lf 1004413779926663224) (lf 119307280490633) (lf 119307280490633)) (lf 139101174472891) (lf 16309182643) (lf 3342701)) (node (node (lf 1269903) (lf 134149546344456) (lf 1269903) (lf 1269903)) (lf 1663051) (lf 8389615675) (lf 95667980976156))) (node (node (node (lf 10268778631) (lf 122609103093823) (lf 10268778631) (lf 10268778631)) (node (lf 130303739125901) (lf 111062620389426) (lf 130303739125901) (lf 130303739125901)) (lf 138553297944732) (lf 3244301)) (node (node (lf 10182728842672787832836) (lf 860290894329774122) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11511308765289750265880) (lf 8707709980683172020280) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 7315742795) (lf 3293509)) (node (node (lf 3959644179) (lf 1044942878508122180) (lf 3959644179) (lf 3959644179)) (lf 516143) (lf 138554908754148) (lf 3539321)) (node (node (lf 15302230184) (lf 111060070252556) (lf 15302230184) (lf 15302230184)) (lf 1941725) (lf 68727329366109) (lf 94569274638376)))) (node (node (node (node (lf 1138821) (lf 138550008840236) (lf 1138821) (lf 1138821)) (node (lf 1035927981128999046) (lf 97866467393556) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 48934106587207) (lf 9445872513900345131228)) (node (node (lf 13624500363) (lf 1004423672310235144) (lf 13624500363) (lf 13624500363)) (node (lf 1378133375436873746) (lf 118759872987196) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 1876069) (lf 3359007)) (node (node (lf 10268893319) (lf 13557555274) (lf 10268893319) (lf 10268893319)) (node (lf 33539064422427) (lf 9003074065242245660740) (lf 33539064422427) (lf 33539064422427)) (lf 13429788191944845590572) (lf 3490135)) (node (node (lf 10478164998020038606860) (lf 1004423677678944344) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 178127595151364) (lf 66528440295513) (lf 92369177608216))) (node (node (node (lf 10000375941) (lf 136351656640566) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468488) (lf 97867675353126) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 8120901719) (lf 2023663)) (node (node (lf 11745222791) (lf 1099000914021089292) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508503) (lf 127556637229126) (lf 65424767508503) (lf 65424767508503)) (lf 7986815079) (lf 3359023)) (node (node (lf 10330573011789929414664) (lf 16376389748) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 35738222026797) (lf 7986896947) (lf 3260771)) (node (node (lf 8117288054694580748428) (lf 8707628889501600137224) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 14564253833) (lf 136905641238713) (lf 9298023787849274884120))) (node (node (node (lf 13355835527) (lf 119859653066816) (lf 13355835527) (lf 13355835527)) (node (lf 1053937981860438154) (lf 108863060230186) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 9224371956933029609626) (lf 3285391)) (node (node (lf 10403094675) (lf 1004403883113906214) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 134154915053656) (lf 1515577) (lf 1515577)) (lf 66527500754985) (lf 3522875)) (node (node (lf 119309428007049) (lf 1062972119954849848) (lf 119309428007049) (lf 119309428007049)) (lf 106115557073053) (lf 13724936103172250681444) (lf 3457393)) (node (node (lf 1564823) (lf 8707809033486695284744) (lf 1564823) (lf 1564823)) (lf 14698504331) (lf 16980599027) (lf 1277980))) (node (node (node (lf 756688309476966532) (lf 860264503768612872) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1062952877763674252) (lf 129754318340146) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 2883676) (lf 3408145)) (node (node (lf 1243008891927830532) (lf 1004418177033715754) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 101717107875993) (lf 8117477220718175928376) (lf 101717107875993) (lf 101717107875993)) (lf 13355992207901063725098) (lf 3260743)) (node (node (lf 12550643867) (lf 1099000917779185732) (lf 12550643867) (lf 12550643867)) (lf 1564847) (lf 8121147479) (lf 3416479)) (node (node (lf 1368103) (lf 127552744914956) (lf 1368103) (lf 1368103)) (lf 14832672909) (lf 14020088513050675347516) (lf 105564391079976)))) (node (node (node (node (lf 1204363) (lf 119858310889516) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 108861583835156) (lf 57728185999399) (lf 57728185999399)) (lf 65426781003847) (lf 9335178535360133824700)) (node (node (lf 3020005387) (lf 9395757068) (lf 3020005387) (lf 3020005387)) (node (lf 133603213631667) (lf 134153036005436) (lf 133603213631667) (lf 133603213631667)) (lf 7852630117) (lf 3522847)) (node (node (lf 14429642899) (lf 14497079384) (lf 14429642899) (lf 14429642899)) (lf 103916399648939) (lf 15906676909) (lf 3277149)) (node (node (lf 103914386186381) (lf 1099000919389798492) (lf 103914386186381) (lf 103914386186381)) (lf 1630279) (lf 66528305946681) (lf 102264782405656))) (node (node (node (lf 1613957) (lf 138550948364346) (lf 1613957) (lf 1613957)) (node (lf 10994736881380184383498) (lf 108862791794726) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 1549304248486510616) (lf 1958079)) (node (node (lf 2228232) (lf 14966489108) (lf 2228232) (lf 2228232)) (node (lf 101717107957927) (lf 120959835799626) (lf 101717107957927) (lf 101717107957927)) (lf 16040927463) (lf 3162419)) (node (node (lf 101715094462613) (lf 1004418177570586674) (lf 101715094462613) (lf 101715094462613)) (lf 68723570860061) (lf 16577896691) (lf 3211625)) (node (node (lf 8117414157133615890572) (lf 107761266884616) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 15638143173) (lf 9445854497302812360888) (lf 9298275989428408090648))) (node (node (node (lf 7305658333200028598407) (lf 136353804124246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538124898317) (lf 127554758180906) (lf 33538124898317) (lf 33538124898317)) (lf 6241869853) (lf 3178761)) (node (node (lf 14161207443) (lf 1004418176765280294) (lf 14161207443) (lf 14161207443)) (node (lf 31339772715033) (lf 129757942218856) (lf 31339772715033) (lf 31339772715033)) (lf 16712016103) (lf 3473729)) (node (node (lf 7969822186296669536392) (lf 1044940129527726140) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 864795044787617948) (lf 1675407238955417700) (lf 3178869)) (node (node (lf 10805813401) (lf 8559955859918876213260) (lf 10805813401) (lf 10805813401)) (lf 1810635) (lf 16846315739) (lf 9150404801462079504412))) (node (node (node (lf 5033271307) (lf 1004396184519131144) (lf 5033271307) (lf 5033271307)) (node (lf 96218744414351) (lf 108863999754296) (lf 96218744414351) (lf 96218744414351)) (lf 942181) (lf 3178773)) (node (node (lf 702645114753925252) (lf 1099000916034355242) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136902151184553) (lf 9003002001051137835064) (lf 136902151184553) (lf 136902151184553)) (lf 16040943819) (lf 3293515)) (node (node (lf 12550627467) (lf 1004423676470984774) (lf 12550627467) (lf 12550627467)) (lf 175926223028280) (lf 16712130803) (lf 3383707)) (node (node (lf 10846928735012546469894) (lf 8560090967907697573900) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 50033618214931) (lf 139105067245789) (lf 102265856147496)))) (node (node (node (node (lf 1409359877) (lf 100067235512366) (lf 1409359877) (lf 1409359877)) (node (lf 11342766217) (lf 127553281785876) (lf 11342766217) (lf 11342766217)) (lf 119311441748167) (lf 2105591)) (node (node (lf 95118293049483) (lf 882810539720867852) (lf 95118293049483) (lf 95118293049483)) (node (lf 133053390700723) (lf 118760409858116) (lf 133053390700723) (lf 133053390700723)) (lf 16443580645) (lf 3260711)) (node (node (lf 1253401) (lf 15570108479) (lf 1253401) (lf 1253401)) (lf 138001394393259) (lf 16040911023) (lf 3440993)) (node (node (lf 121506840682645) (lf 1099008066416705644) (lf 121506840682645) (lf 121506840682645)) (lf 126458200121478) (lf 136905775554793) (lf 119856968712216))) (node (node (node (lf 4764803079) (lf 1753174) (lf 4764803079) (lf 4764803079)) (node (lf 129204361732267) (lf 127554489745446) (lf 129204361732267) (lf 129204361732267)) (lf 16711884953) (lf 17249050817)) (node (node (lf 1812111379) (lf 1004421474092253204) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 118761349382226) (lf 135802102669479) (lf 135802102669479)) (lf 16040911047) (lf 3326259)) (node (node (lf 88520954912905) (lf 1099000916571226162) (lf 88520954912905) (lf 88520954912905)) (lf 68723570745373) (lf 16577880275) (lf 3506539)) (node (node (lf 1319055) (lf 118756383326216) (lf 1319055) (lf 1319055)) (lf 1777801) (lf 9445854496202495295672) (lf 92369446043676))) (node (node (node (lf 1677795333) (lf 138555109113976) (lf 1677795333) (lf 1677795333)) (node (lf 12684992683) (lf 101167015591986) (lf 12684992683) (lf 12684992683)) (lf 16980353243) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 1099000915765919782) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 8707709977384637136946) (lf 66524816023593) (lf 66524816023593)) (lf 136904835899561) (lf 3178821)) (node (node (lf 1946378259) (lf 1004413780731969604) (lf 1946378259) (lf 1946378259)) (lf 1135012671898615964) (lf 1135043461982863588) (lf 3375481)) (node (node (lf 11611218053) (lf 101164465455116) (lf 11611218053) (lf 11611218053)) (lf 14832722061) (lf 16846119099) (lf 119857237147676))) (node (node (node (lf 9597722763) (lf 1004403881100640264) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 120958627840056) (lf 855780147877691534) (lf 855780147877691534)) (lf 1594336947366314084) (lf 3293461)) (node (node (lf 85772108734596) (lf 12819300408) (lf 85772108734596) (lf 85772108734596)) (node (lf 1116998273120780456) (lf 8707854098070271393852) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 15772246187) (lf 3490127)) (node (node (lf 1286173) (lf 1004421477716131914) (lf 1286173) (lf 1286173)) (lf 1153027620231151800) (lf 16577880279) (lf 3539327)) (node (node (lf 96218610196615) (lf 8707709956493916209164) (lf 96218610196615) (lf 96218610196615)) (lf 1522279352254488594) (lf 141304224719069) (lf 117659019165736))))))
set_option maxRecDepth 524288 in
private def p24634 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1946328800a8c9b1934005464b8c96002a322c64500150c4e1b18312862b0d8c18a4c35843e30d25adc46916b5318e10f8c1897ff0da45ff4bd788d62f5a601c36b18052f362768bcc975b151c5d64b2f88c62cba5a8c03316a10a061b78280889711a422542c786da0b1a165c36d05950b361b682cc86570dac195432586d60c92191c36b064510ae235842a885311ac214442788d6109a162c36d05890b261b682c896570dac595442388d6108a212c46b08490dfe1b4837e87030da41c0437d86d20df2228c46908a11136234844c889f11a42274c3985e630e260ec4a518393186254815a977f07645df4b6788d62d9a5b9c36d16e5317e0988c5d8e3e1a0e3b1868298b700ac07d802b1821316636186958e4a1a540dc42838412083c260828298af30940764c55893e138c629c4890ac11c3e392870e8d831d8c3604c5181522f0a627c16f0359082e104820b001a12040f54c4d8aaa0e3c625c6e70eb531260608c26988f07641c14c4583b60e0a621c67f0eb531060268c3b041930fe26284bd0b6d16fe02485be84fb18ec13e81d4987b0154263839e987702bc056801898730db42be8111059130de50e8a91030a27b261ac02d181a12040f4418d82c60632619c727031a1a3636e868c98630db408882c4985f1c7c3b0c7630ec130b625e84e298570124015806e8b8312ac2e04c298c3e189c3074c27804e03ac612c681071d30862a38c20984705b404f81ac984303742034c1f971e0dd260ec03104da07a2193c36b064d306e0dd81c502a13066016804900dd1ab636986ac982f070c0e88150982b30140eb81c50361304e0698408982300540374c0f88d61102606c049041d302e234846b0805302626284c10c75301e11d8324980b075c0a84c038baa0c9a600c4e904b22e025ffc63f07012ff6258803f09aa2fee0318bf98e76197e38c865e969712f410546af96961aba194c36b06512fde1b585d506512fd60b781b297e713fc0478250850b0dbc1424bf186d207641be4bef895207b25f6c9db13c209644f84beb892a13525f4c28117cf147c28e848c97cb103c21b4be380ea08da1c8c25b07212f861cf83c497bf12541c7483b843a0b24108482f942226cc0948a7c8f431e8441d882b05c220ba41dc2d305b620ea3d0c7a10f2a0b543cc4bdd806603d25edc6270c3a16f25ecca3504322a8a5ebc113084d2f561b585390a7a0caa5e9c02517752f460dd81c502a52f3e1b585390a7a0c925e6c07d046d2f2e1348bc0872312642748075004a08dc35183908dcf1c643734bc9837607140ac4bc7895600dc0f54bc58952158233fc7190cfd2f0e01881e4978300c40f64b2d8c16158a353c1870d3b2db45c486818dd219c636986808b8300dc0f44573898e2cb20aec63f0c2904261b383090e361c843bb87510d1e1abc3ba86710e9e09cc13a80b5016e148c2928231096600f403a801d09d2124411b86ab0d4e1c643ae86510e5a1a74005847f03f604242b981b90c3605742e0832884e70d9c1394bbf86a618fc1c14bbd8a1a148a5ddc49907192d1e24b8b4697731adc33b4bb7973618f431d4bb588d60e7a5d9c12901d52ec603e82348d6f1da435b4baf942a04a454f415b806607aa0abc157037a056a5d6c0dd08150ace1b282b2975719643704ba9894207a21bbc36106ed2e9e010838c974b013c1cf429980322ccc14c82c897471b545d0c7770d5d1a263b78688973f044c0ac4b9d96961bea5cdc5d10b9e12325ccc4f70a410e161b48384972f127c2d784e2972b118c1aa861697270ddc5c8c46f171f1b64391c7250e452e360178b5300312e2e2a380dd054106de29b848d0af215920dac1b5037606da5c0c47f1702143a5c4c0c101d92e1e25a8043073519663b58658970b047c03145bf80aa0f122ddc5bf0c3e16ea5c1c5e70a1d2e063a087690e512dfe0eb815496fb02ac0c8819b03a92dee18e81d496f30e342878b778dc61d0e3ae874296eb065c0554b718bd2155a351cb710d45193e32787590aad2dce2c3811d05911bc63788b718ed21b7a5b7c13f026a07525b6c49b16d7009c1c84b69818603b25b3c587023a109a5b2c1b908da1a3c3bb871a96c714ac06183fe8cdf02dc3b6876f0cdd19f63a4867c96c31bc43b4866296bf167c2d3863a96bb06fc0de82850c5e0b2a5adc5d3089903fe25081e681f303fc00880f896b3020c0554b5789ce143a5aac48d0a4214e431d4b53819e03340ea4b51843a07925a7c6b70ed21d5a30cc36f0505185e30b861d0c312d3630d85250eea2d2e3bb874a8dd71da437846478c8e1baa5a4c7690d452d1e2f4850e94bb13a42738a5c8e0f193c383473789aa19263248736968b135423d854e8d77193c35d4b43874227925a0c6530d552cfe37887690e811a6e3b5869a8def278413589f084ff0dbc13f46538ca61bda34cc7690d311b1634c87690d892cf63ae86a6967712cc26a4b3981a603f205cc0b9166f1c8459ac7510ce1046e08b811b00312cce08c811500312cc6087810d00310e0e1b48382965f174c0b8844c965b01541074b2b868a07641c1437586c20dd22b4c0d10541158e2b484850ac52ca60688b278a7a0a82592c1bd038a06ca591c1d702220562590c1bf038e06ca58fc6250c3a05bc1934b1d8c4a188c58dc04d00a2075258cc02f01f92c5e12e825913b5) (q (ReplayFast.packedGroup 6 0x360c16882d70f31360e3c582d30fdd36060168d7f895207aa6bec36d06de0124104441b8866106a6bdc3630b8e1cba69ec1bf038e34f22a0c5450a8117ce2e385f29a5b006461d8d2c9af31864142823f040212326bbc11302a5350e6a184709aeb076c1be4d73807a00840318bab071535c609886830e3e11c26b7c17b0bbe113258ec1630b8e0c4a059c71b0e42195459a8181016515d61a78382856b188458e8284821715d408582b49adb0bdc6b64b2b850a33243108b2a8837041c2b7841a9adb19041c24b8d81062e3262ec2db18b935ae16d81050ae20ad26b4cd6915f2165c58a4d698b26166457d4d6789a614926b2c11d085531de2e28c7698bb041462e4d6382d606b206bc0db01ae07526b0c1b317ea05b41284c5d886a31726afc36b02de07526aec16f0651356e24d838d1896153a6acc0831ab1347e68f838c9ab313d41274bf7869a2fda6abc4650c2933660b78c028e9714f42b245cd84e62e8436a8376862b173418a468b8e5e1d2a343c6870d162e8459a874f19b1355665c8ce09aa728740d289ec9aa302bc10382849a9f1c1c1ff41b9837202d2633c431020e319c2384d479a8e05d414e4d4d807a07ea6a3cb8b1a8e0a7a6a5c4fd04a135262e285f29a8f15142264d45822a0b126a1c3f30dfa1c826a0c0a91a7f0d245fa4d3d815206b269dc0d105391ac608e8428879f30ec1424315846609cc358831482f30f3c0bc844e9a73005407a4d378d221c02365c2e9070a187c3108d2a8d1b1a340c746b18d961ac269ac14901f134ce2868c97992e11ba698c03d0966301a697c02f015534b611e86188e5719243954d2983fa0a0413f862f1a51194e1fa83f30962194c1e54d2b83fa0a14694c1cd0595349e0b3831299af0d0c66b4d258cd61ba2691c6e90719348611b803d0ca21aaa68fc4d51a3b19243704d1b80b207bc265822e9a3318b430a4d178056319400c4d15893e1592689c11102a93446241848b0ac9343e25481e69a1b07940f3800f0906093a685c4a1178134260168d07894a07b264acc9506ed341603080b699bb1284115815a99af337411d8383037606fc66b4cab8c5232aa681c1bf07051936081810105221aec3264cd382c6334a680c16b02da0062669c33719a533fe0b881b283732cd40dc474b8e96148a5fbc16f17ed33f6253856499db1c6c3908ba1166a1d3c1398ced016933ee30f86270c2933e6335874699ef08846304cf58afe18ea2a0c5410c7533ce0ec8bf4995f32bc1bb4cf18c2e33be0198bee99db096c2914ceb806607b2674c6210509339e36c8ce58e4611c2329c6530d25338e012809c99c3116c2374cdf8c7e311266ec23b0c3a188419481c71955336e390874f166a1c6c5d08cd98a4a09d410c80b698e30cf46384cd799563356314832899a7171c18a4cd189ea0932667c0f301e20062332c09d09aa19243324c87990e148a666c50307e131762388c5d0265332e1e383f2999309fc142851d04a12cde59b8470998f2e843364501847e1402662c62f19872ccc1654cc183b60bd41c24cbf88b632f604d8cbb88de32e63908b35016932de08882c8996b04143484cb3890a0a82658c375195f325405a4cad8bb205cc14d832a995708ec30c4ca986ea1dce36d85228d1b1a343b94ca7837e07340a94ca582220b2a651c04904193286127832a98ef31dc2374c9f897a083264ec4a503cd326e0b8844e993305ec2ef844e992f20ec3904c958ce61b62649c02d03d5324639186b2991f1d3c2924c8d98960e223aacc4b0ab11b6e36d87549917191436f4c89805a31aa643c471190b1c8c3a94c838df619b2640c269178531fe05b86758cea149263ec7070dc931ee1a182a298f307340ac4c778be61d6438e4c7588de2cdc05b4c738dce1a4a638c45b18df2e441ba4c6d806631ae25081ea98d31cbc38d4c678caa1c6a632c045008e0752603c6510d252fa60ed8384817302e42374bb38d2a1cca5d8c0b51727148c33ac6750ea92e26009806e9707126c6264b7d805a07925aec9a1138a096c4d64b4593de2b5c12d8a5690771d3c29146cf8d9e1c9a3bfc0dd0a8e0a8a3bec9c5093226da3bdc00d002a03f23bcc5f1092e17ca084c36b021109f61b7827c8eef00bc5be47759076083214cc36d05311dbe2498b448edb0dbc5f4476b803e2eca3b4c49717051d8e1b08b928ebb00845ef475186de301a353c0270d4d1c962768bb08e3307045ae46ff804e2e2215ac365056909d61b3827485630d94158437386c20dca36ec02707151a4636e86908db71b7436d46cf8dba1b3a35ac6dd0d6919d636e86748da71c9437f46738e4a19ca005c6d300151b4636986d08cd71b4c33546618da6198235fc6d30d7d194638c86508cd31c6433447098e321c223a7c7510e9d1bf63a886fc8e1b1d8c38647598ede1db2365c76f0d951cbe3bb872e8cab1ddc32a46fb8eee1bea364c7770d911d263a487588e2f1d2438b47138e921c4a363c7490d8d1c563ae87148de71d7437946678eba199a388c76b0e211ca63b487288c8b1da432247038ed21c0a30dc77b0c351cfe3bf861a8e671df430d47318ef2186a397c7750c3513be39f84ee88ff1cbc23f472d8e5a11fa395c72b08fd1ca6394847e8d2f1ccc23f46938e6211fa0dcc69303711a4634b81b88d1f1a440dc46558d1e06e2005c6550015) (ReplayFast.packedGroup 6 0x38d2726c4990711392e2f3885c8c9f193c3724e498126070c0e5846901c2061c0d784450fbd38f671e80ea9afb096c6be4e478186309a722c45710b9390e24c8b789b57074c27f86350c32318425480330c720744311863108d203f400b801501a20f4c243848b0eea159417d8dab045d13fe234808f811e13fc1e94e4181a238fe29e82a29c7b19f4372838a9c77008c061868117a538e62f084669c6f004c0554e3589522f023d9c4690f6538ce2358469175938c616683009c5f00d407d4e2d81a203ea715c0eb1887310c2ab47b38f66115c3c34e298936309a713c43f0ac5216623588588d031a0407347118e221b82712c6670cb5388e1aa8614991f323c1bb4e2188de32166428524991f323c36b4e1f81a6102a70ec4a502b5386e27a851a9c2f11ac2348e169c3314ec6054e1781a610126f2c52d01820e3c36f86e90dca1adc3388de49c2b12946494e1384d63272708c26b1c1f12946754e0d8fc611543ef4e0b8bbe05ec19447a7867a0cdc3d34e0983b60be41c24e07892a38162cc821709a9380e02181f89c0312f46f74dff88fa0ffa189c5310a6a0c4a384cd6f07a51af638486bc9bfb0ff4003839a9bf7174c2254df9823e11026fbc0730c8937d60a6813d03a937ce18b82a296d31c3c0c2875b0cfe2da26f8c4e904b62f8a6f7c2b7041d37b62598d4c9bd712c426a4de9856e0a82385c70b0ce203aa6b2c5871ac9379e1208177064537963a482930dfe0cdc2ab4dcf8b622cb26c5c0cb0a6a0ffa5dcc4a30acd2676094806292d30024149495789d2143a4a0c333101523b62d8856491d316c42b146bf97d61cec37383888d2f0a4c35f869691cf120c6eb48a986d60db41b4882910560cc43e4489f888a0ffa44ec0c1004e03ac5dc8290912b082c154836d10592206093878c90df1b941c742879bca1d1428741f59bc624b41b5836d053e12140fa8bcb113107d66f08de3113e0db41b5829f09160dbc14e801704a621bc45a85270176140c1438db90c5a189430881f511d223b44b488e683eb13a40fa85e9120507d6105836d06de0da4412883d106207d416a87290eae1542437cde1116a0dac1b6829d053e1214245836f002e094c29380bb1b16227c6f182871b72241c4378bcb1102244a437c20b113a2254114822b09d221bc4ce88a89103140c105862d0c4a18444b4894111ce08a411584e91102255c4cec75d096631ca4b4c02706d60da42f4870f106e20f43ad83311b9d227e44f8926915b09846d0489f9b622262143c2870936125c44f8db112d10a1e1b5836d050e12646d988ad1b6226726f2c6e716d9378e1b5836d1b652dc605d8c268e1f14ac5b84287850e1c3a6f0c36b06da34ea6e4c5950aa935f6274876892cf01dc2768966933301dc4b3c4450795232604e845916ad0c1609580ea841723246be820b060a21ec00e8898860b082c182802112ce2322182c3e5120d082e10583051bc226644908927119208746be82131bca1cec32f8dc9120e21ec47f803f00c604b46f14dc9919237244854de5919208741098dc9120e242c258849109aa23fc2cc8de38762245a4ccc30507c6241a479c6ab0cd236b2105c8c906de0db41054305919235f443d88c906da0dbc6f18de511920e1c6f088f3174e3724485899911920e1c6f088f3174e1ba43308ddd023e0c126f2cde11241378e109820a860b23241c38de111e62e9c370864906da0da447f821d060a162c6cb89209bc323241b6836f04422d2a6ecc53b080d37162f38b569b6b14ec2464d87823e309a4cdc21b00421ba437086610c92018c16d8bea933312c4010836d06d21ba437086610c9237745f5811f0b161e824b3cd7d10f524f60a887a092630dac1b6836f049a371412548f39bc2259c24c8999127a24c4479894d84c636d249ec36d06de087410549319bc2259c24c89990936266c6e48d7d06d60da44a68931127a37644ab826b1b0d378624a89069afb087c6be46af8a461abc13a4ddf8e9215526c1cd830fd5377601f80629bb716544214dd986d60db41b4830b106620a416a82d3078a210c21f87969baf122c2b04d9f823e367a6eac00d002a03ea4b6c03f024e018a498c36b06da0dbc14f829d09120054108470f86d60db44b68db31261106e01084b1007e139c1c686df0dd21b8432387290cc2106a299c4ff011e094a20dc649073614d4299852f00c6135420d870f0e65374e39584d49ba313a43944dcf8cfe03b2672c21d02b51b0e67286c29b7703046dd8c430ed536ee2498dba8ddf1c1c3774dcd86da0da417e4dcb8926164c5fe4dbb8a5a36ea6e4c36d06de371e26380550421371624380130421370e09680629b8301f427683ca9b7f01dc04e4dbd8dce0e3a6ddc5930aa9157e29d855e9b730dac1b680dd0a8e0a926dbc6b50e7d36861b5836f1b4136d61b5836f19a136ce29e829e9b6312941368bc09b5f0cc441b4dad80ea02726d5c1470b7936a62f085669b4f0db41b481490b620c026d2c1a716311f2e3e687cb06661f426d1c59310853686041824a9b3f162c1804d9d830e1f3a6cdc4b11b3300fc1cd4d9789622faa6cac2d51065364e29a80cb07f9364606980fa8f3f1e7c22a87a29b1f0ee42de4d8d8bc205fc1ad4d8b86d60db414f829d090a00440f54d898a5a15526c3c60906b136163f882d11071304e29d8c129b07))) (q (ReplayFast.packedGroup 6 0x162c380859513220e644a7461b8dbe385c4c584ff11ea111c234821318c2267c295872909ca0f4c00980170dd219ac36f87030c8e00cc10981e503d609542408dad176a05fc4bc80f50c36103c4c881470292224410d894e888f11ac25984b1088d20561c687d587aa25aa20dc4571039031606287d508351f7e1f089608fab0f8401289088e0311ac2c98beb1b2e12cc22346f184aa383a2e5c0cb0525106e062841b07ce24a220dc8b7018a248c20d8491122224bc677825507c2172c378441b818a106c48889230922172c1f0892309221bc61c689088b97139c03b856f88d21ba4371866b0add106e2a588b7018a18d40e9825504ba096c488890511c600cc0d480fd03da079400b84830956084c127828516a2087c0fe841a8adf1d0c04e850f02fe38e20fcc4b3007a08640fc444792f230f446e441b8c4618c42db84e700ee248c24880c5116e385c22981d108d6070c07c80fd023e056406883a90836172c1e5844709de1bc42b7809b0faa11bc1b28c688de3026c3ee45cb8df21bac33086df071a25746ee888488371244434896112e6222c20d893689df026c3f0446d89ea0942208c377171e11b2062c0c5116d0f2623584b3096222c461e88bc8193216c22b87e0818b0f2448e80c501920ec431186310b6a18ac311846910b6115442f83e30c1d032648e83c9018a032470b83b108d611a4208870113251046491862b0c4611a42c98987088a0f8c3078e4b132104c609885950b26252a098c9930b322542064c923130a04c406485950b26251c4bf83998292303a098c6230c620ec42da40c981920ec44bf40c99c2e25f423583a112e2103c42b40c5923a0f244918e171212125401280c5019225f44c2852b071e1b7c394846b096612c446a8c3d12e1032649184951c2e245401289990de20e3a062c0c51c2e2452062c47d026224240128923092a0e3c36f87030822219c3ef888907320ffc06280c907ef34dc1f943998b96009424a838f0dbe1c0c32386e907ee0e6403a84ee87ef186c1d48970873311ac1fb8399001625c401e8c3d11a913be04984ee8fbf0efc09844ef87e2140c277461b88fa11e46fe439987ee0e6432244118792139c276861b133e104447b4739966e02da30dc91d0262242423e8025124612541c786df0e06313427684e71246165430d8149129e1044472461b88fa11141ff80bb0126070c0e58bdd036638441f844eb88d612cc25888d1187a2572098c91d0792248c31186310b6a04c44af896f12c6164c27584451c2e2582275c46910b5105e61e83c4826318c41e486230b6a24744918495004a0e3c36f86e90dc61a64330874309d6186c2ca859312fe252c39c87df111a086401e8ded111a00940498063020a04c420b83f08fbf00ac11481e51c2a09546e289908e7311ac46c8c3d1029194e23588d9187a25d2275c92309d612cc25886fc89d7248c4c98025092a0e3c36f86eb130a194c32386310c4616d430d858f0b32254439c8685091213ac1cb87df11be20561e28145044630aa3efc42f170d13ae436869912461bf44bd872909da13ac39f86b5176a0eb401c8893043209cc0fc4739932611ac2348701931a111421788548dfb11ac46f8c3d12f5186e30d89851c2e11a44c6844510b51a1623584691c3d194e235846908fa149c4cc8e1f1319186e01284950c56188c234838f0dca1d2430d885b08aa115c2a7885f0fc2149c296852b0c260d3472e89368c371254235846901a6102c29385548867084c5f544178d0a140c41d4411894a098c67543f988d612cc25888db187a25da1e4c093124622dc2088417086625941f88025092a01dc234838f0dbe21042518923092a38644c486530792186c06583f912761ca429e84ad0ace1bb6288848c8c371c0c70c89890c4618c432283fd0c3614d44bb893b007e010c594874b111e236c1df82b70b79194e1fb86450c3625dc207803f131e0efc447461b88d630f446d83ad007a223a2f7ce19122914c6012809d0cd6348a219c4171c3210cc22289148867386448a809307e2070c0e58469086638440d9895303161f7a219c46901260fc42518503082e152c0e181cb092a00941c786df0dca1bac38187171332397c23e84eb07fe031406484330fbe11740d985e1065a17bc2b387710a7a218c34a443381260fc472d8816882f38644be895f092a00941c786df0e06105c4c184a30a62362c49a853d0866159a298c531130513be1f986d309dd14c64c08455108a10ce28c8cee882f024c66644119c32248c315862308d611a41f183b1076a0e84208897d12fe260472d8971081e215440a845508ae216471187dc8823386448e84111316261c44589730922007401f84b1082e14c43768433073514c637985308867196c39c806308661352298c6671191105e1098c60882301dc2358469088a215420b886512f225d41fa84e70826104438086fd13321a4430d86f5019214c46a74417881e105c435899108e21244273871b0df61cbc2988652902f11a440b845b0a32217272fc4451b1523263a188c89cbb034415148c980ee139c1e588c91cb7095467748c980ee232272cc2291925395e2548e549be714f46f94e55805a07b2692c25b1b5a34945dd4e5388d620fa728c46b08d21014605801509122ed2386c1a901f11a3e386868e98bf317c2364e4f84d2) (q (ReplayFast.packedGroup 6 0xa7c1c182b70c72074c14147f3890a07aa37ec4a911d91a3e311846b0c62305c434465389960f122e2c58b181d133e235890d187a232a256c34d0c25107606880fc85070c5c141430581860c121e4c21f1b010e9e00a82a0824712c425983a70ca6048c45742b1843a2f1a091c3c9004e12c425983a70ca6048c42d84af08e611ec23582b10dfa16c41c786df0dd21c0c33884ad187a17144668e3310da030c1ff83fd184e03b40b281070d1e1072256c3c9004e11cc09184b109660e9c32982b10dfa16c41c786df0d6e11ec25688d3099e1714499853d0542005410e820e8b8b194c23580c11bf2309a267c2a7056e24cc060829085630f2401384b109660e9c3298123095e11cc23d8c4d099e0ac41d488d28563009c1c786e50e92155c62682cf10b611ac61e821d0b8a1cc436087f312660ac415b87ea8fe7009c1c786df0d6e03041488d6b184d171610e84690b8a1fca42dc46b10ca30f443043a7896212cc1d386fd085a216a1d3c4b109660e9c70c886c874f11ac1d384eb886220fa1d3c4eb094e048c25884b3095a132c1d3888f03d200dc0f5821d0186007c10988d301d6229c3dac6590cf10e9e09184b109660e9c4698223178d13ae27584cb03d211cc23d80c3004e309c1c786df0e0610c41fe4123899607a40e881c3024603840aa84b10966194c433812b0c62132c31185bd0b321ed2091c4b30962219c091888f079203840938c170f3521b623588d7187a25ca1e4c86d116d048e43a84b110da0f242598867077213ac71984b1075e25cc45580c310ca10b4257847308f60e3c61386df0dd2048c381867107fe0ff4076841d02ca1a3a455c027077213aa43ac4b30962219c43683c910ea234c0e88631059212b4455821f181922ae25984b110ce21b41e4888f024e22ac3cd48af876213aa43ac4b308e611ac61e83af119a21d41d180c1024e309c27548ab83a218c416484b1096612b460b83af11a601b460648a7976a00e4031488f88d6221c61e887490db132c435c0e103d121a62db844090b7152c25884b30c4618c4265885a90cf11ac4a28c3d119d216e2da8da30ca521661118c0c90af00bc07d481d8106093a1ccc5b107311e76235841b885e10d43ce41e983d20fa420d47418a6a1c062588b808837031444d43f9892237420f4c0c50c56188c1fc81e90c1e18542548bcb113507a645b83f9018a106c0f4889b0e0224a448e85ed12091c0631a862b03a6188c0e58269034a2f2c6408b51050a0d7c1ae8483090a33041748bdd0ad2005c65041e9913618c431187410e0216dc2de84a903d2051c3e2c0a901f11d06019862303862fbc40e862303861f12380c623038609a41c287010ac61d0240ec3810e021d064cf881d132d07a63a080330c46070c1c2822f0e0231840f4899f132e09a440ec5ed12b51d063a085630c4633bc25486310b7a159c244853d087e207241dc01501522c6240ec0330c7218d40e981d10386072c31880f901f600543ba861904c2097c0d947418e82188c0e188af133e265c2f6895b04d21f160d2838506bd1d0631181c3070a1c063a085e70bd622ac38089588e83229c4ca85e912aa1c0613481a506bd1a160688cb319d5111e150832a883722dc1fc80c51246106c12a889b12522474134826109222414471844707b62442223c4e916ae01f43a08b490dd62f341e5830b088a23ec71989148837188c01989230c622fbc20d85b7125e24042ca885e883700cc5f78b5119d6123c241848509561a1448e892f088e106c4948909119624541c484b30a5615be36f85070e51111e0e98635050a226c49488cb122a069405084b30a5624141278c0111c5106e234841b0f890fe60628db111350f7606585350d2d031606283d9018a248c22383f90e0213fc459849107ba22ec012856e8e030fe406284ff1166111c4608701118a20541ea88ba8fab179c42f4701888e0fe425480c509fe22cc274825b12460f2424883d5117600943ea8b790a4e36a21fcc447018a0f5c1fc456f871a13a412d8075004a15ba219cd1d17d50fe61ea8923092213fc38083f911e223ac70b88ef17a61b9437087490c9210cc295883a886713fc49188f7103a10cc630483b8bce153a30dc30907210fe61ea890912460f5470b83f9103a12443ea85270c36263429a8391127e0c2472e461b8952186c2b3481d89fe248c31c863503a607443188469095a12cc25886fd0952186c2b3848b0a7a0f4c0098bb511a618643ba47d589d2205a1fcc4e909221f5440a83f9131214ac40bcc7317a51f56274825b09222584275881712c91c061ea8923092213fc2c58e170faa1c04475896109d625944b7825b09d2205e2f3852b17011c0627f870111c51f5630d85628e03009412d87010faa13a412d802509222de41c686e90cd6116c6d647d58faa265a380c0251c2e20544c4852b0e0120566be8b7717a51f56274858b09222de438085e10a4e2f12380c4e909220e3436f84cd0e51111e062892303a2070c23488c30066111c2478495092625ac4cf8c6107ba186c2b3856309160f4c00b80fb05f601b421f81588c3733bc31586230c2a0d546d580f8888f031422380250fa9111e49180c5102a0f5437086490dd219ac4618033088e13fc47a846912d6186c26a858b0e02267c2548cef0aca09542458dad07a605fc00b80fc8e03) (ReplayFast.packedGroup 6 0xaca08ec5870239382601088bc932f174c4cb49858b0e26124b6c4c712d933661a68cd88c9b04143264c85990a11c25bbcb770711381e6d485970b322b62701c13b03a91d5624d80270ea937fe506830b141d1dce3b983769bfb1e3c21a880291f7130447d4df993662a0410c8a3091eb164c47a4c8b8182322a3aac755071937b629685569ba304a450e4dc98a56155a650c9bf1596086451d427984f232826e2cb3102b135960138b82946f00fc01e8a368a8f151c6b243dd86160f726d5ca4b04b62a5258bc257162e29623d5c851086a1eaa06bc0d7080936a653e8acb0b2a2b3a60fcc1f08e11b6e36d83749b471214151454981a61522367cce10d9e334a6c5c06d045d36160e281cd01222cc2021c04303f535e61aa86290c4211946bc473d8ce21cf26bec1bd070535ae1a88d6a9af3146430a4d6b8a3205726b2c0dd081135661a8815c9a9f0e140de82ca8b9714b42e54bc58a762f126a4c229043e0b2a69bc4bf073d348e27c8252999b005c1514cc9802600341018b3300ad0a66436829899832f8425f83c4996709bc193825298bb14643084b7b913e0fc2040c08100fe07524acc3e3078909ee31b863504f209ec4ac4af78c6e18d462e8af716f5328627c824e9913022c0ea4b9f88762e7a63bc00d03d931a606980f498bf0e140de82c898bb13e41264c4d802602bc6644c3380622d62488c2db122130be36986d898571224245852082330b241638119041924464ae8c2f086a244260bc1bb07052ed631486211aad2ea6278851a823b04746b2854705992e460ff805696af0bec310862f09c22d5a5bcc54709191b2e17486cb0e3307f438c49118d86317468d891096eb046c2144b718a7615925b4c17108112d5e21f85bc966f05c40d74b2f8162075258ec45f089d2c4e1a6861095ef021c127499f820a317a4cbc4631935265608e82cc93271ca432b4991986611ba431c01702da218a4c7c1c505990ace08282b2931b113c2258175080d262e5c883728d8735ac21a86c292b325640ea459d8ae20b6c2ce49898bda17a457b49878bc61cba4c2c11d0595260e5a488c0930318a4310834d0c2925fe25a8e0292cb03644b2468d82ca1a346a4496b92d6113a4becc3d174a09fa4bdc1ab06bd25e603687a092ef0144107497581022dd24b9c7b3068a2d624b8c22916f925be22f860e92db01541064951815a25424acc1c712b209fa4b5c17b02e20d724b2c319054525862b881051765257e02480470599257621a847092b7003471b4959863a022c6644955863a09424a9c4e91c852546041827e929f0d1c151494799ce0dca4a2c025127f12cc471493b8b2a2c4a49cc017015524d624184810a4124ce17b8562922315c42ce490d97562e9a480c6e70eb923ee13c852091ef035415048f58a5a2e0a478c52d11df030414948ed828a316a475c03303c92396004809c874f030406242b7856e0e9c6f7475f8ebe166a471c4951a3d237e5f38d7891bb124c6e448db892e2da246cc45518ed223e25b888e91af12545b548d58966381a469c025071d234624c8b56856b02bc15a48c184b62302436c11910d9233e10c8dec919b0cdc58e48a5805a2292464c2671ab123162348b2e91870d641af816f0655230603a84e9046922f624d838e9167332412548b1806606a407e48af96a603f2358c5870d6112e625b84b90c7515d60ec8574856715c415948ab894208ba453c08300fe1862452c22d1751228e0b8844c914307140de81ae913f13dc1e9488f89e212742464875809e0752436c2030595218e07d81ae90ab08b464447158a820a8a382c4451cbe117438a87048f67020c12847b18c4218a430746538c7a16d2205c6411c110e660ec8380818b14b414840418732010470c840b0ca622944c383e1099603144c78e4907aa25fa329c0411c32194c3d883e113111ec6267840f1ca5194e267840b0082132c3d8840f08a611ac0e181cb0f661f740d780e1018a194c22283d511411ece22b86528f63114c20580411c320e640e181cb0996228c06280e1035e0ed407081d10386054c44581290f65194e2358469081e2152205c3e500810a0e061889e8083132c0f4804110ea242424a83990506312449c428390ea24241cc84951c66391c4c3422385d60552020c39901c207440e187b102aa38644658909004e133c24a838f0dd219c443a840b0ca61b9438986df0e06191c091846b122a103c0618be507360fec1fe87dd0b16010429a84570446218c1414869885e1ffa205c17f01ce02ec06180c1081621a449b47b190ea133c235888f081621b43d8440b88d611a429d840a911f21d4484849516e121d670c8399123221d4329805918e921d608f88cb0ca6012448484cf092a009c1c786e10c92038423581c3039611a422984351b2e084c43a885508ae1f740d780a700dd21d6267886d881e2452329c399099e0e5c32948698a7a37a22f7c53d0ac10e661cc83b112110e661cc85ee90cb12a44324867895200c4432c21d03d50e664328399116e030c1cc88b7004e12541c786e90ce216c42358df901d5219646588651202086c1e4887c90cb133c24a84cb03d2009c1c786e90cc224044b683bf10f921860d380f890b7361441645c5823e171231cc4451bfe2662141c0e702ca195438d846e8447188c0e1804904460adc6f782ff0912)))) (q (q (ReplayFast.packedGroup 6 0xe247acc6e50dc21d24324876e8ccb1b5c3a78c710a46199429240ef81de0b324b7c5d312dd3d5e3318dac9eab19244678f51854e3d427a9c58706012cfe4ab8b3f1b811996284850d06ce1b6436a87230ce62e84238846f016e02d413982750bca007410c807509661cbc2c786649ea313546cf80629e9f2cc40a94875893e159a346c05310e9177e26e84d70919116622c868c82f705ec2ef8d6f18420c9a7a6cd01035d3d2e0eb8c1b03593d2621186b10afe0a82000c001000e03aa7a3c62f0c4216da756c355036939be01a8d909c0f097c743499d803e2672261c4bf09852e4620d88428d2f030429686968c1b36c4306438b804a0e2a31bc6371d59266e10a899a92e702bc5c8427b84f625ca58ec5d31639234e24d88d28aef15dc737496186ca258257bc2cf1c0d25ce27c8af68533160414c431584ca25ca0b4c16906292e8e1ba8ba304e93d1628287289e870bdc7934cff83b233fa681c6211a053d0613f8621037e0e1233ac67501693cfe4a58356991f0b7c2698c8e8b5314343d145a18b4216a431d4681804e1a0261bc62f0c4216d2340c681071d0a461488c369e7b0cdc41e4f3b908a0cf43e74f39824e04ac4df4f37877e3cca79ac3e903593cce270822e8c2718a43094f318afa0b2a486c02112193cbe31386129e5b125446b84b118e5063619b818c9d7718fc75d47118e220e2a762c2fb1d893cae03081f09e5315f41634db58b76210a584c49b092e2c2265cc16f06450d8665c847085cb0d941b082e49b5f36d46d7410999b60422793c64106fd3c96110820e9d1b3a3436f490d921a018a791c6270c3a16e2790c34f0701010e25a80429e3f16dc78ec6270c213c6e1288f0d868a3c3278cc4d318fd3c5e0ec8d6c9e07076c17581111e060b2278acb2105092ffe0ec835317fd305e31f8347182e300a789c6450cae018a788c3370be53c3e0e281bd03613c3658f8c469e1738fc3bf80d916b5344e1798d129e13075c6af4db5867a1f2a6d7cdaf0f952cde0eb8b368a7f14fc20444f38692313a1cec39d1b6a3b92278c4f109e618ea099c435020a0b6c0994b2f81022cba770cee107053c1e2518ebc9e0b145c289848c9e07187c1c24f018afa3bfe31e85bc863f0c7c1bd863a9dfb06fc31086189df7117c5ad4ef99d820f4a77bc01701f53bd62de863d0acd3bce31786210b793bc62ad855d09192c461a78bf0927724ec5884eab8c823aaa777c25f17dd3bb63058e7a9dd7097c4b84ee9849e092c27e83269dcf08a46c04cdf86a2337a772c57b084d11b627a846c9dc7126c6244ecf89163b3a770c1bf05093b7e130881c9dbb009c060812b1c7925a61858969046d11b6236824d010e0a1262bc02718ad3b6e3bf8b729db317a44a9443d822615ec21e84269daf115c237426789ea099c3d94ed585b220aa612c11112ed07ee29681fa962f30940014995865a2c5c5f645878b0e2652219c4330eb923ce4798df09da72b6c4f9825b14b53b4612185dd06553b3e11f876c9c0b12cc7024ecd825a37726e1c03d042a370a765cbf909a93b2625385669d8f14ec22484089d8b10fc7514e778afa39da62cc10518b20aca761c2f51ae9063e0b18337031d0e0632083809d83120c24585669d7f02a40d9460d86d607040e4836904d60d5c30683589d7b14ec2b348a9855222a275dc351070533d62358cf49d73336419385d90acd3ade5248a5f061629ca65ac36519693ad60e081cf02a53ace2c0830705950f361e6898c9d6317540ae4eaf86a23a22663c4810912159a644c24b010e32220f8c1f104ea331c05b4ead8c5218d431084b9172d3aae176857d0b7933b667684709d17032c7454ea989b2137c2464b158932125424d8b149d4f121c24184e29d4b15f41644ea380da055a70fc023030a0272015cb53005622bc07d819516dd0a4670f89d3031227820fdc4b30552085c26a87350d321adc0fd800705213a8603a86449d3f103c6cd4e9d91a6312c6e443ff8a560ffa28fc36f0a3e18ea0bcc45f02f13a6e0898e9983ae054a74bc5390a76228a74ac17b0bbe0c9a1c0c2f903b60e02749c5d70bb61232748c2551d0d3a3e01880aa9d1b191c6cd4167969201e411b81670c893a2e29a82909c9311947244e898c7e0dfa1e5c4e70795266e259803d0dbe266c34c8d4c9d0f00dc25581ec9d0b03fc45284a119d608ac0ab4d4b86da15f431d4b1b963608422a1c58308510c7e18f8d4a8a7f150c29f863a9d07097c740c22b01fd39fe29c85370c7539f62d78b2c9cf712a42b3494b8baa0caa4a4c94b12920752673cce706ed39e62bc8577091939de1798ca4992b325405b4e7589ae13745cd4e7385c20dda306c60d035d39c672589029cdf156c3294e6d8af610a237fc49b0dfe14b462144c3898618ea735c229178d39a65e881ae9ccf29fc54185e71509399607980f106de30ec0ea8e6382da333a730c019187601241424b9180ca2e4272fc2ef164536de1b38db704e9396e08881509baf128c6eb851a9ca714ec2014e4b90722034197883492831204243851a901320244a0880e9c930d5428c86168d1b0cfc04d868c9c8713cc28d4e39815206d2077c111060d03a60208922800703bc00180e89c6f323c41c4e23818603045704e1f830e062c5094e17803e0e3a387c4970e1d236e01188da91f713e447d42b385b6) (q (ReplayFast.packedGroup 6 0x1b1e0208b1a8d1f01046a5465d808222ba31dc04116dd12e602084b88a8301042a046358082357a318c0411719188e0208d168b8b0104632427d808209f2271c0410eed133e0208c0888d701045db442f80822d7a1c3c04116a90e160208b52860b010431d41d580820752172c78f08621ffa113c40d175902fe05f818101d907a62cb8b8283a7047c77141d18092089c64f4041808201646518c74839712d439441c38a6a0a4a098c42f107d048e24284e281d314b415483a7169e2372020c0e903a2070c020886b02460ef40ac41238c46070c074804110d6128401981eb070a18c40e88f75059611ac27084410f42048a020c131077a070c0e880e902a20104311846b0c6216e45c888bf0f3504c602080e90c4618c449185b70d1e04c2091c04101d2074c0e8862308d6070c0e586310b7205645c889488083048c020892301d2074c0e8846b0386072c0f4815912922e443cd88b909c231820f4c041077a248a091c04112460ef40918041124603a40e881c302b21e6c67b88be824703a42168041124633dc07481d1038610b40ac8041124622e43cd404181d2132c0f4886b0246328c48e804107c2250a020c0e9099621ac0f48123070e328c48e8e190fbe010410c84cb03d2049c267801f00c6197433e83050186049c0208219099e007c65180630cae197434c86450cfa1b1c46780e505ca0aac0b08b64870f03a426581e910d6048c651891d07c22212091c1c303a2054402081231c3211ac01384950b8a21fc1c382171a3e11022e2c495038607440a88123099611ac10c8ecb0b8a11042c584328b8b074c0e881c30396266c4a44387804e21fc445888d11aa1cf418240e981d2084c11581e9043a232c31a8923092a009c1c3812310fa2464267879d125e22f437486e10cc2192403185c509a91e7670c85b1122a303c0618d868c6b3dfc484462b84c22074234c483178103a60748bc7121103a63ce80e9190200c46bf86230c56184423444ff84c22f0a234cca3123a11a4628846681d30e1c3ce80e90c6a07a44918905112221c4441888909fe24a443b889309d2221c2958f84910712540138ca3123a11a427388870186235c374867101da05fc0c28467110617843058e9d1125221e4458e191c66394444989371e5a221a494c4691afe1bf4007848b07a5241631a892303d203a4494846b08d2241405d8405122924163ae86e10c921254091846b184e047c482844092531254091846b0186309c3ae811f0dc2110432489058b1601845f548738a560fe23cecf731c263074651891d0386072c0d684a508d2119c28c81e681d32f1c0e881c31ee6054c31a81e90f3a248c311846b0c62258c442841b0252210c3c585b5043203a23cec635124612547b98bc710e60e3468e8bc70c6a11ac3ce841711951e767b98bc703a2070c0a9863503d224143ce8f811119241649181231ed62faa45bc01517c1226e24485648c6b12840f58031002203fc5e38f730c6a226c48283bd059e07440e18153116e0d3c18349058386074431885af0b66054c482834f09e60bf47c382cd0a4e0a8a482c2cf116f0cb4651891d08d2119c1a8898b1071226e25081eb006203fc7b98ca3123a18ac0e886230386072c23481ad0706226c0a983070b5e3174233489b8c46070c1c184a103d600c47b981cb0c6a004407f8bc70c560744235863108d216cc18382ff023e0b345d68f8905460ca41318905116e2424494889b122a061471d4f898912138a31ac1c303a612840f5800d01fe2f1c7b986350c4612f464f86191d0608fc1c1848d0a4e3e242d98c2c9f1307440e18153060e16bc7c3c58b125e22dc6b289089f0b124409187290dbe235c4844f838a7a39ea7c0c9230432246268fc58b1a3d3b2e491842d099e048c0e8846b038622dc0a9899d08363b2a700c2251c012eae1178bc69233248c43e8909123200f424a8e171756267269cc00d1a713dfe65183e112393df6006820c9ef7166447141318262210a7bcc0c101d53dde37587030c713dd6250822102b522ee5b686df0d6e030445d4ddf85b60b646ee48bb8a5a0e9c24d8b6d1c521b9416d8dde90e722ec013802110e522ee45d801f11093c9625e8f2499ef074431181c30c62318467b84e1045a0b2c0ac83850f4112ee25d839e8ddf103c7b786ef1b2522fe0e981d10386072c45f4f7399ba21aa3dac7b501cd3dc60138b169edf103c5c343ff879600241ff4f6d8aae11f45a34f6b843221f245fc949111a049c45f48b988d62e442d78f6b117204b44394f6b825204ac43f4f698fba10bc3f0499b93361d727b3c3f3173a148a651cca308d235c642084570f9d328e7b384530396070c65181af012635c47b4883906a621127b4c32d19613d9e2348f6588aa2102605c067003124de293852b0a5a302c49b4ca39eca09546514f6588d2210422a88451ae20d544064f638b5e158a6b8cd711ec611544224f6388d221026b8c4530386072c0d9862b0c460fac30a4ca399d6128443547a7820e35c2267c03d007e133a3c2c2f30afa39dc2de84bd194608340ab8b230ef51e0e3d3878306661e127b0c5110a2a39e2701c00f0026022c037814b1c0525a63a580d1165239dc07d47578a5a125c2f484e90aae1d5c5a486b712d13d7e2558cea87fb030c1fe4f499e92045c2124f5d893e16bc2f74f5b8b26) (ReplayFast.packedGroup 6 0x30445c889eb153e2b3450d8acf07162df464986df0dca121435b8749080e0e9c55f8a690e1e0a8c1a18a8e8073385401c83bf0e123b1a4afcd2514911c2670a8039075a0efc1da8c11059e0bf4358857d005a324c0378483090a257c20382a31f320f5c3844f9987e2114c208839b8ec6213201cc3ad077e0ed41e08059060e39fc1cd8039005a01ba7c8c4a31f212d4e12f8b529df318f42db4e898c123a22091c1231a293b1e0168f9888933b1c22480171df13e666358f97992612a42dd44fb98561cf227bc4f709f533fe1a78cfe9f2b1bcc44f868e8823104441c4f879f0e009c01289d29cff39fc3c587ef05c2210a19fc33f067220f2604c6410ae913f6320857d181113e627e84f917593e4e57b884285b30b643ca4f919d82146a5afc63d16bd328e1b68ca28f5b118c0da439b9506277c53e8a75150229dc0128499071a12c436f8647073637f42698c9508621eb27c7c6270c3a16d27c6ca8f04ba27aa091c48902451f760e386188f0f1f7421887869f1707040d64da9890a146a57bcaf71b522a042c98a849f132f9c1424f8793c6008c50a4f858c4e18a42644f8197d6330a608c011182125f64b684c712f9353e6d6809d00ee2942604c2ed1a9d24c60de81ac80a324c402844d786da135a3d3c4310f4d1dde0eb877684cb0994604469d804e1a7205fc023017d3b3e2418ece9a4b009469247f380661fca223c44711fd30ce1308c329677098c59d488b815a222a306ce110c1925ce0878972999b0c5c242825f0906333412844cf83de133a1cec39d1cd931661b28c589d7305bc75c48f384b623ca734c1d71cd12e260078b88853705cc14d4e3d804e38f27bfcacd14d22b3c3ab8a529efb29045588f6f1589037e29e80de9ee72ccc1644f6b999e2dba3f9c7f31cb90a6e14d83288fb703640ea44478416085443d4177802e05dc22347d38fb60b643e94f599466085c5494f49986e0bfa14dc24305360c9a79ecf3d10653cfe08d84269e5b022c129480b9a1208ba2c1c58306090cf6407833d10153c261ef844c81bf14ec06f4ee186361c5276dc73d1a293b5616f8842867b0cf43e14ecb8c52185275ecf3f06bd133e10584ce8e5b072439647cd8f9a0cec3e84325865205cc2a083249d3b0a844614e7f90860b8c16f8798880310045ad47c186d607523decef10c211eee3e087bb05aa1ef2029c05302260e7a739c1e703ca12047be4c538902314a6e8cdd115911ff660f87fc8d1b1a3442182df1da936ae54989b5043228ca5f6c9df150609745394995932a36ac5f64e6596e61e823c4c7830f11394602b8d009c77238412c89269c6727bc12e8ad69c3729344f1825b1549386624a849115492b065248a8304b6277a2e5ca6b15aa172c5604dd19ba2270270bcbeb0591255604589549c071c341f84df5886a210a5e5c8ab17952e5e25c8b9698870cac2ec8c429b0f12846754d5f8c5e18842dc4d4b89422f2a2eec5d90bba3aa235ec7b108d5172e2e586bd1b250c7618e878e9a3f13c428d4c3f987e16dc2be82109a2f190443b42c38586150267bc24b049a003c24181ec99eb0ea461e8ce99db62d9a66ac017016121a639e856509021622401c86910050b0e16182bb045d328e5f58304993f189c18d82c899130134107437988763a6a18fc379063d2cbe0f281e7001a2cba632cb8b1e91160e67a8583091931762458250909b1e6c218884c98a332b41958c438bba123260ecbf307e124ee6b4893a981f18f44b74c0983562d623f0c85f08b61f825f5c5850b02123227dc4fb06092ede3cd86c310592eb62d185ab060911b62368280971f037c61d431d863a07525c6c5fb0c060c125bfc08701612dbe0eb81ac96cb310c0764b5f9cf216da5aac139028607525a9c37d06fe06fc67441fb8b2a124c0fd4b4f844203fa59dc4a51c352cbe240820e963710fc2dd49439286146a555c21d1785262e31e861092c7071c0df81b08c63189c30e85b689c704a470b86810dd2001c330899c80a3020c697808309c6066c0288630929303442a0429b853612324a1ce7908d524de31f8ee0925f17f439e49298b263d6470449238e7a123248ec14b0276020248cc14b02760752435c08710d5245609385a8921334040ea490581a2006246ec5e70bda2a5a46ac4a71d79232e0b781ae917f2cc45bf48b99d26112a457ca8f13d62b3c56688db157d1cb6316844e896b29fc0c389de87f71bac38183cb00120fea046c08d011218ea1ffcaab147612d41ff45418a820a82379c4fb07a50ffe5668abf156a2b241ff8ace88ff1dfc64c8bac87ff125c27384450a561cb423f86f30e0e0ffa449c177003122460bb888d82e600623c2c36d0222075226ec95d171e39ca26bc2f30afa10fc31e8eff0b72135c26e84e11de211ac28e87849117091c0bb8cd50c31222618b877e910f014402681d4910b098471a43fd8a560ff2441c493167521fe32e819103a9045e2138bd7022e03ea18fc369057e0af418f887d8116075243bc57b087216f2438c3ad077e10a2346c7eb10860b543f7404180821a32261c041098521ae0208e028b4301042d0481d80822cba278c04109e114fe020853e8fbf0104784431f80820c7a3cec0411be91e3e0208c888a3f010428f402b808200aa06bc04101ad1c5602087148eef010473240818082020239ec0411cfd))) (q (q (ReplayFast.packedGroup 6 0x1f040da4fe78ae61e6a7f2caa1143a1a745354efd86fe3bf41be411b838a073408d47d98522339c3ec4fe39a0206ca7f0c80f08b61f0a7efc0cd08553f762168fc49f3714641ffc3ff1f362a427adc4931eb5396e67388509aa30bbc72d4cc59cba15a408887de8b03165444141198912160408c42079aa2081c6624c0b80d6302a7edc06d1c293e867598fa080a7014c0ac4fd98066197279ccf3916e53f5e06a829c9fab337c1814fd38d820aca731ce6313d53f4610c8a0a9cc704a44d040579cc62c8402b4d2d83fe34b22bfc57f022d3f3e5498593152d16d61b685b505fd37be0088de99bd212246f74f859f0a12327e6c01910d63f027e5c22900711afe24a86be87030e0428b8e589f9312c44714fc786d60a727dfc23d1f811eae5518a1f15b23b8c536402b805606b23b9c7730f5505f60be820c9f733ee40da4cad8eda32b47e04baf975e26da681c27f1a060a027d5c1bd08550476220811d060137f62298f4a931f2fac14b898f18050e0613583809aef37f4643438187d63eac7df81db1d860e047e2842d1c3a35dc0984fc58a06321a7dfcfbf07ce38e47e1c2910f9d3f0661d827e9beb37d43cd4fbf87ce3eac1b4803301f2076459087c09cc7398c7344fbd8ef6197466a80fc9f772e941424f2d83662fd47964fb981f6033c0d94fb7813e02940eb8ccf1e9d3ed6196842d059e251e4a388389f6700cc67285489cc306d414883ff1cc13d4e7a9844085bb2a4c4da8a8705ba28ca47acf87152e2a4c5478a8711ea29827d8c9a9136e26c434e89c69f5f0f9c0da4b8f84fe071c0e68b8e9f5b16fc108484f9952213a7d5c2cf0a063e822a4c2810eda09fc3178629187603442a44fa9946626d46b98a8696973bdc07d8b3301a20b32104c209169616fa290c5210609184e31086129e5f187c7974fa7836a0c62077c0ef05fd3cd679a84269f4b04dc0ea419f833e06540ea4fa38b0e3ce679c8b669def003c77b4521899e148208dc09102353e863b988389f3f1e6c26e88388a8b34ec2b485451ab90c860ea83210ae93e7665487d89ecb3d944224f9b8f9e116c28c88449f3310f45b382fe9eff044c2138f3d8c3e3cf27a5c76310711e663cb87a306661e6279ec6270c5e160a731ce6303653cee2b482a1021a054a79cc5471c161dfa79ac6270c5e18cc2c140d981b20a82722c4c30919244610381110eee3012403cccf18091fbe421880712221e423ebc7ed0f720cc43f747d39c8a3d2a3ddce9308a10b7e0d48c2885a31eec3e982df05a21f5a76cc07f16a936a66d481b29d67210c41c82d5105918465cd86109ca301040ea808700313916052809f1b5f2cc4602487d810e21f249cc0111271029e05380a11661209e4138233109536a65908e509b4714cc1374afb802a02c406a4af59e6a06c24c4c98915f617ac57a4d83952e2a542f38a909a732884506825b13a533c64ef8a4904ae29ca351c6a3179924c62ea8356905f33c40da47af890a07b23d4c0a5013e330a3c4c03118d50b5e16b8d828f071e0c3c487af06621ea20bec01502f915ce4178573126134be06a82a098f333bc2dd405380a60f12628c3d91b092c666978017163130660e081cf02b13036401868d14f92e760df8c7895f3086c71941318262210a4bbc17706b924c653e8f391435240625c848c90932fac16547cb92021a82388c305098616220bec01302fa221a163cbeb058d10de38884368f172a94543825d13c515ce096812b1351156624a849915f107c60f885728aa7156423b85528f0f148c5ce83f488b3143422c44c58f0e210c68784c485bb12cc21942d785ae1e64168879485af0b7416b882a8f0f343c3c345738ae625dc736478781fe16ea262c0ff15ed10965b385730846109426289768aeb0354151447f8c820e621ffcf3b10710e6e2458da8863336bc79e87ca8573041442441f188721ac20d1c4811819066621c8e6c82f70ae418c81d480df0714498404b834606640ea4049804e3b6201cc3c10071011e0b98c5080730efc02380491efe00e4014806f0c8215d460c84fd008a0164619827f03e1011e0248f9700720f6c1f583e91efe02a40248c1905fa00e46408ee70c2e0b3c014806f0096011c7368c110afa0b343c5847f02f60ffc1cd87870fd7116c722478b8afa0b346d18c928b6b18cc31285b48b0b06840cb81d480930ed402442d990860b6442187eb05b61e2a024c04906060efc6c08abe880f0a8c615871480933dfc1b6803900522e24608806f166601242c28407058a330c30f862f06fe0d0c38a4407807200a403780490096304470a8c931dce12141df83e907b61ac45c8840707fd02e60c480b88b0b00e4014806f00922e245998c1104aa0c1c73f8eb3058a330c5408a750546189c2c2849504d229cc7cc8d391e0a28445b58a830dc61d0c6c084ff150a29242748b469f3300e427f8d5c9eff2f0c01c47db9efe2b3412c8a52875f046c21383af0855035606a87da9cc3284c5438a970d3a298262dc6330c4a16f2171c6330c4a16da16cc2e305b12e4e25184f10bea146a01ccb8900712afe57b8db48f830e1407d470985ba1e6a06cc0d901aa1f0414f403998b6360401c83bf0782304402c802d0e1230dc73081f18fe220b40f888228e1f2e4c05b470986063e4a01ccd811c2a0efc1d686b100720f0475582a7076a) (ReplayFast.packedGroup 6 0x14b40608b648ddb158c2fc86ec96af3fac262429d853a0a7c00b8c5c967739d44c54b1589d208da36dc6db0a492c3e3d088fe961b18847654b0b963a32641ae493786a224da028c27700a1281e5988a06870b04e407980f103ae281c00980870eee0e12503c251049e30ec3ef4a0188ca06d24fbc3b30239011602280b0931b26344e149d7876204724c7c3e3023926360948a1e92df119430b478f964a2fd43c7496b96660c024a0c94119310af630185fb0579250625f8b9892630fa430b492f8bd6237456d48f595a617a456a489b864e189c7c78e309127007401189a890eb125c2488ad88087010c4dc46f392de1bcc307486983263e92427cc5510ea169c27d47d99dea16ea3e6c8750bee10ba13fc21d04c209fa3ddca1f1fa226a23d7c4e9050d1dce14e829f00221eba385c70b16c51bb64348304870b04e41c28b5511261e3a358c60f1262185a327c481113518762e9898c8b9703542e545f5962a17d45868497161517d62488493161d0cf63128d18850f125c143405382ae31b40ad848100a50896112833c8b9734bc61585408b6328044eb8a071dc627da2d1c49b0c9d1626313861d1725112e6b78bf304a2176c2254583864e3b447c2453f954a2b6c537869d144110ae5538a4d14c63e84552441795222b545698a6b1f4229521c1c03103d50dee10c8ad8867f28bc6c98a3884c71ac4632411d823a08a41314225867e1f3208ec119082e128c1bd811d0856159429d848b0c12098c28182cf07060ba41778b670ee60894547898f1c9510ae2fa85fd0c12128c131811909c20bdc2d1855b078a1bb41b58e70870704741bd841704c604641c183010856383c75a442b84c6047420b84a30aca14dc29d837b07060c045eb892f0456046463b8cc08707128c2b2853b091617f4304850305ea0e0c0de8f351722321a15ec5110b0504761bd84170c0e17f430484a304c60b3c21683a90b62159429b853b07d614fc08e8149036a1f6208ec11d08820c0415e842a8a7f0bd41c18fab0881105e131837b082e13847ee8576882f0464707837b0232098c29f82ef05ea3f7420b8e9b07d63ad45e88503059e129411583d9163a14447bf8b8b0b120cb47ce884f08ae3d2a2c4c8f51806392a20bc1191c1e0dec1f3811904c614fc7ee8eb5094a2f0420b8fc5036a1eea29fc5031bea321a20bc5fb0c06129411581ed078a0034261839e844b089420b437b82320e6c5dc83e707d60dec08c839b04c6129459d8e0f03da390c5d480110a7e0bc474e82a11cc114fe08c839b04c60b3c321853f05de3a742a08e608a7f140c3b98c8686f7098c17a82f71c2e0dec174836902320f9c1ec8941073612941158e0f03da390c5d48d1f002225ac1618589081a14fc40685cb02fe3d9442345cb86ba217418485ca8a833f1c2a04959957a2b542228ac691733ad46e646ed89e239122bbc5770ca615e428a86ec911b053c01c48479fca2b523ddc2911ed1157e3048dd68a3f271c6b98a428a27086451c439d934208644ec426382323272106c431108d046613581188237046c73641198a320462101cef11cf2147a08cc203070204641ce806d041a158c21f8b57173a098c30c420d80da08342b1843f09c23ccc5ed8bc904c60ca47208c391b8e25621cec3e302321eec27083810abe080c251826303be144c44680fb002a03341ce88b905023cdc77948b9998e1384281821f17c210b4643488d87023fc43ddc5630405157e101855f02320e0401985631772331c77b80f901f60a6400a82111e6601641f38e971eca31d22afc3e30f76080c5dc853d0232158c2708ec1094606dc663838104c609b42af8f291e7221b410f8be08abf2ee45e7856309c23c9c2c58cc704263eb42af83e71f4d157e2af8a93096628ca3ddc2030ac610b41c08bb91e4e098c1368bcf1f5e0c6460f88388abf3e1c54988e3150d0a6e00b829b04a504661c0826304063604251815b041a046477e8bb9179e3c1c1368cc707b20f9c45c855e841b389c0ab41198406128c0f5800d1b02098c1c08503198e0834782853d02322f3c3dd82d71d6e20d23ddcf2718aa0b646fc8d768abf38e414883191c1a2a4228bcc530abe1eea101c51904050ffe1918de71119080e7f783ff1c2e0e04101851702b63f6c0ab43ff9fde385c10183bf07ce0e046ba851702b61f4c1ff42039fde385c761838100da080c5e48b9d02ae09b413181df0a2e0f9c1ec8fe31b0a02443bd8fe9120a0c8c7cdc3191d6629ca101cfef04da0f9c70b83810a060ef41018f9a9fdf0e0428c8fef1fe30f9c793826d036a0ffa7f7ce1d1fd610fc07c84e11e8e0f9c2818f3703de098c1368b210c321abc4114fed84ee2dfa7f1c1d701e62c947f1806702b13fae27085ba8b03085c2c04ee18c3a3b827d0c2590ead10060ba840099e70d1467942c38c3e0b0a434c61f10d121fe017887e873b10e41ce4f599eb229ca770c6291dc11ef631e87bc92770b3c49d4f9b9d863e6a101c06d045e077c76181d71fc6080c7d04d5582863ef242ece0d08ae026c6aa885c9fd3144c4248299040a3c127e1c417045d385e1f38e171fd212946d88ceb1f853fa613680f91f85385e1f38db11c2e06d4019836903b21f0270bc3e71b6206d470785190c860e042898033164a12947ee80fb1b22034479a8e1717221e8453e47c19642)) (q (ReplayFast.packedGroup 6 0x1c5e4da8a7315262a5c10d859519621fea1ffc3ff015e1c5a3c2cc611f25051e0a38c610ea321547638f928e8b0c04183821d169518ee01780a90839177611783c5098e2ee2235ccfb161a11aa2e4c61f0c4e18bc14c4405887a10121eec09307ca07d41ee88ad0b9224b447c88e112063e845d845c981260f940fa82690b910f7663083dd045621540e781c10bba0564270836d06d22c3a2eec3bd07bb17747738cef04da22147278c61005e01b41b68b291b22240c47f820b0c4a0db431983690f42363c49088f911c2249c4898e1909660f722eec20b03de33bc630822f042609b4442836d16520da4017892111f2238449385dd09661244274811f1b220c04489858b0a6a374a2eeccef18c2084c136820b124221ec493803d09220f9448689068b9336840e48369034a3af2279c98915d22b942f38ae6851b17241468d2689470dac0dd81c702de3f62087c0331c8212a4716841d021e1d2a19ac5e91eb50cbe0c48c5684c7098c61042f9948228b44ec8d251469012e0eb806b00ce04ec0258f4c83a3075c5b78d6318162f4209ac135107a203c1978836826b17844048335067620ca086c43f02ae3b147cb843f0782055c17c8157059e132c71b401383ae10fc009810d026a0f040a94135802610fc09a815705f2055c16780a71bfa228209ac3c10219043e0868013087e16bc1e08156821b075c009843f021a055408781d7069213cc61180a51661043e21f8013021a16ec72b8156821b0434087834912e1043e0eb801302de2bd2086c43f0026043c74c810d194e0be417d81d71a2605bc59781e71786343c2428b6f1f1e30dc1a68e9d050a3432087ce99021e075c7db84f28027004c17d88eb026a10fc009816f0692074466c83270bb239ec7c741d185e60bec0a281d71e7612140ad4135802600ae0798500802703cc078843f02de0dac0eb802b008a004c3c2863b026a023403f85dd1cee30e42be829703a21f642dd84a709460fc22eec36b02de1e1431d802b03ae10fc07880f3008a01fc590834919e6023400981350e8a2fdc3a883bb0f523c8c2ee884e8f530dac0bb88c30912122c242853d1abe250c1f847858e8a075c1b5816f087e03c40798045164615141a484c509c21d462dd8bdb17aa05da3a2c1d706d605bc21f80f101e601141208e8518f101163118dc4805710fc0b781a90e8a15143a88327165216ec02281a7035203cc078816f06d6075c61d824700563712022c1a90a8a03cc0eb80450c6a2cc41208e84808b2e7404380448ea30dac3148bdb1e4617643e6454582de1514191474581e603c421f816f06d6075c73b8b230f0a221c61d8b7f03a22f6c6ae45418b2a1dba15dc61f0576150238bccab0ea1174679e84228b6f15f477c455981e224e2280c22b18d5117648e8b88880701d459e86670e8637c404e833712ad0b2e10e830685330c142d08d11036d03ee28c829901f62a0a14cc29901f6272453a4299815203ec165840304aa17840bf829913fa08fc2168d42853314641aa826f01f60b2c28c8559080609542f0817f08ba143c3a286e70eba0a6411f83bf13451176273829988ba119407d8355036a2bbc04782991189117607d82cb0a3215644e4835508a606d422e8463811e0fc222ec5e102fe110c462845d0e2e3642201c0fb080629f2202cd110aca06dc29d8f3e880702a428c82cb06aa119467d8b25036a3bfc5c88427053300cc6c8423f80ee234467c8ce281f72ffc28c82cb06aa03ec3d0863d1e3e14645ff80fb05ae1e8411f835513920a642ea85f70152368c1f8429997fe03ec14c87a0847f156c2ae863d06aa237c0548b2104de17dc11f8202840b174428040fb88ca2ffc2018e7f01f611044c2820516e614641aa86171a2214f4254848c88070b2c1aa863d0afa16dc2ae82990bee2e6c202820518c2100a202c57d0f522c94798440387063ab214cc63d0a320d546ab40fb85963c04054829916ce2bac5ff8e7f13920b2c63b80fb1c5a3514102821f1baa2f8214ccbff1cfe077c5ff85191cfe36440f087ad08c6100c20280170531118e2318b951d2e15923d6c3551e722dcc13087ad0a8d2bae5ff81df1cfd27ee648827285c31e6c42182e11071272628c80a90f8231da491cbe71a451f06724803506aa02a42328b2112462c9419e8cfb094e35e416583d5076a0ec41d0842918c2331407d87c10176076469782c91dfe1e842b28b9115e62bc45758aed1392149c4fd849109ce12c401f8077003a301a697c21d09920b342358300998b2c940eb8159043a36a2491c53d198a38b206bc0d703ae1102308c63d09b2137c30842cb9c9202a41aa8465164a2c847568519161a33ec62e826f09c20884115828505962ca466c8d111245346630f8f1c999317441294c7786aa2802632c1c91f150f7627483dc98bb0d540548e4918c22802480c5ff0bee1cf448049239e5a094c0eb8ef68c9f193c254892298a71ecc6294c2b8602332418345cf8c1e30ac2e885cf1d51314e4aa81ae82d32034411884102d220d24afca8313be257c53a4c2b8c62183a437c0770a611c165308a8b151a1c1454847178e2e006c4374bf59b5a33e44ab40d985d6076c06c4bcf9eca3d2a5dcc3c519ea3eb25ccc065199d04d609a8776856f121424082b697272e2c6b78d4696cb29fc50889df14ea297c3538a8496c7) (ReplayFast.packedGroup 6 0x2812395c9ff030e2bfa38bcadf030a27e2385c25d0c451c16061870a8d37008c00f802713490ae608382b88c7732d43b3859c8c4717a424b8f6c8bbb164c51f41d380722a5c53081d3150d168e2d188bc8b8b061448145c195b214b453645b5823a04642e04549892e155c6258bd28a8b2ddc4ab44f39426096450644bb8fea14343f2446b8de60fc2119c7970f2608cc3c8443d936629d453b8a811d1a1d721c9c393142a123c6468a1b091e164c21e8a1b072628542c9846b091e1294510854b0996333450688430aaa16ec2958a190efe2e2c18482f1072232044e9446b894a288450985e90aa5114622e826e8897124c646443d9b12283a213c499030200745d386df0a4a1d4c34a80bd00763a8220bc2a7074d1016060852d1c550ffe4e48e8687df37844a443af8042370a15dc62f05750e661788038870b0d1c758404d809a3fb2192c62d1dc1015e0eb8056858718bc161432386d60c92190c3690b690b7623080a919fd0afe43e824e84072fe44ce41a7806a2ce20cdc63d04062d7a0a3c0970c890336011838d0dd219c40668530826b008c70f8185019b0024073409f843616640968bfc80a318a4451889e809f360c49788f4805f027c67783dd1786361c6758483009e30cc76f8051026a08a4066838510ae36c404f804f1866069c67584831dbe01445e1813507ba33bc6c38229019a0e140178d910106112c16781a50f6603447868617179d03360cd81a503221ecc04183dd005e051c06880cd0ab23c3444d41479876281c00c83cf1656010461b8c2a826b013c04f8ceb09063b7c0288c33034a069c3d98d871b6233bc09a814710ae16ec30b80d11a8a2c7c74a83991d662f3a0a3c09f19d6120c0278edf00a22f0c1df88aa826b066c0c8808307ba00bc2ac83850089013e04f8bc3009e0b740d28135028e20346768822828f340c10e8bf0826b0c8c04f8cef1b620b740d381a50c2e33ac2478d8717863a1c01782bf043a05246c8832101a232e409a814686430c8c15f814910ad0afe1d7832305ba066c0c8809f19d62f0c1ee88ab110e0afc76c8cce857f027c6778db11b0e33ac24282dd034e06941d78bc311560c8415f8e5d02fe120c0178d9105c218c445183ef07a6105c7258a9511ba1c121f7c0a105b90c861ee81910336221c0d2802f197215146ae8905058201fc19042bf89e6185c72e82be875f0efc191c2dd033606940c8804f013e361c5e18cef07ba00bc1918229043e17145f885bb14fa02845cc8623120a35143d0432385ba028404f819b0322361c74383dd0646333c02083c48647027c16e8cef1b620694027802f1c5a1f6c54742dd813e2c62027c09f005e013c49c80fc809f10b404f8d87178636c467781a7034a185c02783231bea084c743858b0b76087411482f7026a0b72191c1a5005e38b465c404f8142066c216809f1b0e2f0c74383dd199e029c5cc887f009e0f1204fc08104d2027c76187c4813f027c3e2427f952229ac1858a54813f02a41ee809f028209fc0178fbc840328cc4da803d040109fe040809f0452087466e81e104c209b4134802f04fe3ecc3b6828112a202bc29d84890646069c1f78d3510c210145f04323961a158c17d87c4840b1b7c37486e10d3219847aa409f815203e4054809f07ba00bc6aa83e5040a00bc04080a904d2098420e8323013e177426580930ce908160368080840326d454a8a8703ef126448640cf834e185a04fc26104e202040f0821304d20954017809f0a923b3c3b6896905023f044a8853b036e122400a80cf084e0f4c1008a7314c2292c5458a330e4a0aa4352869b12fe07dc544803d1a6e0ebc4da4201813e098404081e1005e1db42448cad04da09a410082050f590806017854909760a0204fc08104c2078413682690442087c3e28201042600bc04f80fd083a034c02383ff0b1610f461e82050632298454a8a4b15262a3454484e9092214d4258872b1bd508161ee8b9b08d61ef41ef851d04090ffe04f802f01fa033c10080d3084e107402381ff1a5209547cd83ff173a114430c43ff9a5200bc20e8f9b0bc203f40698017023e084c0a183ff0c761c5c5378a6d13622994248803f121a0f9453147178e821f343d487850e2d1ea654087a914ad1f365418a590f530c2c4218d9510511c5e24887168f0b133442147418a4e14b429a8565158d1c5e5c08c0109ca139c1e98a508c77298454a8a4b15262a3454484e909221d0225dc56308a30fa458644279d263c2422843ff80da2e7c61e84bb045d027e1ee81910336027c667804112e50afe75b883682b72fc46048302828f2a4c54a8a9714962a1c5468a33071212cc43986de81031f141ee802f028e33740ad88ed029204dc0a08bc7090221fc04083ff1882013415f80d317ae2f821ffc14701020f740a0813710fe056c2408bc7029223b466e826104d23e8c5d283c481030f740a38141026e21fc0ad848102923374630826104d232240408d031e920a02040c147026e00bc1ee8141010220ec6678fbc82fb109c7cc861f1889051e31d802f18d6318458d814704d235d4630826104da0f74049878502861c5c1ff838309020c8c3d686171a32069c22f8cb70fae05f43d447ad81520c623d4c68d1bf10c8e251832287ff00bc1ff88431aea1ea43468eb71502134c3f647a9986232dc4888d190631))))) (q (q (q (ReplayFast.packedGroup 6 0x23fc45a81cf038221ec223812702a2082c43d803d1206241c1b583690f0614640fb892682bb073c0e0823302ba05541168038846702a4632415d920608cc0ae8c33113108ce47f88b506de0dac299890f06da0da44a68c33045a249c44c82d10eda16b4496411b8236095c4908927023222d408b88ff039e0dac0e0836f114a21ec0a881270465095e08d80df1bc20f74105836b06da2484481889911f2249c08b8257061623fc15481191021046e11880df0a06046c1ee826f132a33bc6f08903125a1d5c47c41ad835a1f0c0aec5c51169046e08d81171241046e28180df039e0dac0e0836d06d2248445a890311fe215408d887b02a223e409382d70f4236cc3088798823708c428189031c76241c24c820b06d60db418582a901822044147832f04de1ae448d8b3d07be1d0448740df823622d4490832d0416057447c811701bd0576483836b06d236e46f18913125a030c24d8b6d0dca1d2462b8d8d1b91045e1158116823724846f088f9065a082c66e80df91fe0aa406f4117839e07041b6836919ba215417e82ff0b66054a06fc36d06d21b6c415408b883e3762043cbc709560ac401b8e8707c2046c244848b0a7a14dc29c853b070e27242ad83e5010e34d407c80fd0ef6045c17780df04be0a6c5868fbb0115037e13789270c021bb469b808b959a29045628a6f0dde2ac2043c11b070e3a1c2ad83e10a72356429e82b1010e0c042c38f5317222b32043c3e5178e046c1c38e870a7614f41f0815d042612ac72c82b1006e021c12f8601171e249c27d40878a760cf4586826f01be022c043879d0849037e2458b3104a60f3c14281c701bd0e1e08d853b0a720f845e3856305f60e1c07c88a31eca2b4a1c3c8e9178e046c2b185ab07de0f9429d85370a7a122c24483e102ba084c2558e59056200dc74383a304be2e3c4938386874706d41d143ef92662f1a1d1c35b0849046e25586fd0ace0f8474383a31ab212ac5e380370aca0f941ea83a105f616ac30a832d04be046c5668ca910990e8e31482b1017a189c2558ec917360e84264415d87c20f945e3815d07460bd467980f8874705741d18d3507dd0e8e1f28e8708ea097c0ae823b0482090c15880bd02de2c8459287df07de12ac7438e2f01a232cc1d185d90b050fbe743847504be05741f284ab05622f1c01b80bd07de0bec07c816f164a38b475c889a87df3a1c23a825f02ba11dc12184ab0c8613b4313862f17d60fbc251c4a3064d13b60ae847507ca3a1c11d824304be0dac01b874502823cb47de4477806e3a1c3e0841d0946300a0aece8708ea097c1b58bc7042612ac72c82b102ba17545868617175a2dc41d8842482bb0f94743847504be12ac72c82b1178e057446a88e9042610920aeca210e5606d454a8adb02ba2b4a23ace8707ca09bc1a484ab0612396412a8477034e0f8423a89d1135e269c4e784ed07aa273223ace8707ca09bc23b834b06920ac41848255178e02f456b89f114b22904259801d00ea17fc355873b17c611d407c821302920bec56684d50b26158c56d45ff8562290401e8bc70426197c32880bb170a2f72276c4ed179a2d044cc4477817a2b5c51084ab1cb2271452c8e8707ca09bc1a5834305620c245e3821313e2290423b8ac511aa2b6c0c085eb87622b320c0c03d133a164c0c044778562290401e84b300ea007c5e382131d0e0954061864b0ca2191459e86a10e76195c5f188cf08ea3d42212c9c514422a545208ad3159a2b1400f803d031204a44ce80c30f69105e3c080610f7106065fc863a82bb17ac3e840bd817a08ac5e38aa4817b21544e283bd017a08ac5e38cdd08ee105c29f8cdd0456215445c84250b5e08ac66e8855117203fc280800f0f1209bc0c08563161a33ec077815d126e305c66444178c6e08ac20b80ff0a02004438b825515b62b342ff8129152a0e2c37486710cd604d238bc6370456105c05e80ff04aa126c5668129019918de115878913e111de20b80bd0a02003411587891e4a38041538637140627e409480c10d0211dc44e4637845603fc280801b017a105c12a8acd02521b7437486710cd62394073441799ba28820c0c4a1045616bc31b40bd99ba28841de822b178e215456680bd03021c5c4e5876b023e14b45b68d650dbe162c35b841706051dae77189ca8e2f03043b5867d0dca382455241818e2e060231bcc550c6e3a9c480418184561e240c08a948e2f2b6c66e822b10aa22e4212cf630c0217e45cb4373884a25f205ec22b0f1202f41b98a7113f21c5c0c38e7d15c50dce66e822b10aa22e4280801101fe1e241b98adb0bff38fc1a58f5c86e71cac1b98b01030a28221b9cf5d0bfe17dc5cb40bd84561e2405e8181830a27c205eca9514de21544e28501001a00441158de91d0603fc00d8789178e1bdc0c082cf154a249452c8a4116da00f436f8ea1017a030c34a8ac50db21dfc1b9834310711dc624d8de48c77086444145e38a5a1a747718b6d1aca04a436f86b7074e23c40b1863a8b4714b400f85a316da35942f187710dbd152629680c10a922f4c7148c570dbe060435b83a711e204143668cd28f23009c2d143fd881a0ff23b8c69d1dc61adc478816312c20e9a366c6950d9917ce0b185f30d2a1dc23c2c01f16c51db612e84e700ee2d1c67c8e1e8e830964185807d16291cae3958189030a) (q (ReplayFast.packedGroup 6 0x36ac0048213178e2f6412e8bd30dd21b9437186710cd61d243a181350f763184385824a826b018409a41f3842e247c51f800904262f1c5ec8e1315ae2f4c36f86b703e623ac3dd823f04ae295a11fc21303ca003c0f3848311d61eec6878217199a094411f85c1061223ba12bc4271a4907ce5e986e30e861b7c5a48499007a247c010825504be295c1c884e91182255c75083090b8e07cc05d8b4d0e5214bc29382a314d9085e0048213178e2f6410c84950eba1b7c37286e316921d243a182170f7623ac70e8c6104aa29041258257073a0a6c6d5825f145a0be440a83911182255c343818c853717a45a3847d0535095e109821704ae1eea10bc00904262f1c5ec8219054a092c10b89d91b6232045208dab0bd2134c3aa4217854a092c0048213178e2f643ae86df04320afc6d58e131482018402e8ee3145e0aa4061821711121dfc30d8a2c8553008410982a91d42079c6668a2c857f12540c280611ee10a960048213178e2f643ae86df092a08642548d0f07060e741528a3901860aa46d5818500c21a02154c02104be28b402e8ea0854b00241478df9042612a41c1839d1a1e09545e38bd90eba1ba43358671092a086429d8049194204a40668a3d1dda04d46d540cd830e0332147c21b042a28fa10bc5131585012629d86fc8013270c10989ab042e37e402489c71a1e00241c089c48013270c1098049138e35fc018839d1a1e095463087bb178e26dc24a8bd30dc61d0c0048dab04be26b4692839112ae061c2e3866f0be100261098bc7136e2f4c374866b1a1e095424a81851c3e002462b40498426270c5e389b70a960a3c3dd8049002200c41ce82a9138a2f4c15286e308fa149c296852b0e8626c44de82a306120e444d688891b5609745a342a99386084c4d582170b6a37e2152c9c30a960a3c3dd804900620e7410989ab178e26dc24a84b317a61b7c37286e30d6e0fe439487490e8626b427389bb054a2fcc0f3830911e226c4666870b1b550a9612a82a88093084c5e389b703d607942528255138a0a944d0826104d226b40248daa854b084c4d589c303d612944e281e504aa2f1c4db84b317a61b7c37286e30e921d0c15283f9135a0aa612f86231b550a9610981e503d612944e28bc7136e2f4c36f86e50e921b8c3a182a5137a095423e852d168e26c46d5877f04be0c241c889ac851f084c4d589c3042e37e45e389b7049623ac0198e1d04aa271412b839d17a61b7c37286e30e921d0c15289bd01a60934147847d168e1da46d588b113810a964e18493135612cc2958873135a097c6d585e90537134c2a7428f842626ac4e18bc7136e009424984b31942164c1c58d5b1e8a1b7a12bc08111d509360a48d908497271c1bd8a42847f28bc4d8821914d908ce00c824103d9082e10e82b703d507de06f849d0b4e167c26c84f11de2347a0faccb71ded073e1108c2c8393037c15f41c1992a21420d6c8d718fa0a0a0b9c0330ad234ec06880fd1c5a12140eb8d3f19d505761b3873282ab08ec445832902e6077c00c81ff1f81054656c8a1f14da178c551411b84aa342a08bc595144503a603b84e71a61037e06f83e101be3a1c08c81510c5a0dac31283690c1e03a418c835b120503a60a8892d01be03a447f8e870232249c48d85e7022e24842498255023621ec0e081c902fe02a40d9889904be00745fa88e082a305540a8890301be3a1c1b581c103920da408c833d1d7e0c620aac3e101bd054606f83e10416037c0a889171bc623e40e7863307420f5448584290e5a394c377891282a303a447f8117023621ec7278899003a248430689270922037c743825f11c209546d388e91b9e22d42f0891b030e2fd2074c0e902ba22d2074c0df01d224841dd887b02aa054449682cf04160db41db8de1122e306447c8597025a0aa43d2415d81d224840aa80e106da0da40e780df07760704167893c82ab05440748921059e037c3128633076e16e20a8c0e9124205442d6891701be0b3c10581ef06da0eec6f1844710f6306447c812d05523ccc3c6415181d2248416780df06da0da41dd83b718321e82074c36b06da03a447c8db309960b3c0ae40e989960b3c06f80e90762316a074c15101d2132c167820b03de0db41b48c6112f208ba0a8c155041503a610582a9116a03a40a8415583f624b20a8c8b50416085c26582cf02a103a626582cf01be073c31281c106da18cc1dc8d8f122e05542cc812b0f49037e105836b06da037c0d688ff03ee07d444c88f907ba22b415488b511c203a44968e4f12060c2c414415183de073c0e0836d045e21ec0a8888083ef07dc4968de311f206b444a88fe83ef241c01281ad11fe037c24a820b0b0236f439d415d82ba24b20d6c0df0996046c10580df0966241c24a836d06d221ec01e82190866367c486415d85c6376a08dc229111a3b9c19040df8236037c483820b06d607040e4836d06de248448188e10a66243c0ae8cd11b42093412589271132122c00b825d054a23e40fb82a911fe33740d641f784ba0dac1b683691022204c1988333047d05761b7836b0a66243c4818907041609540ae83dd1132009403b81f702fe0274331866b0d6e1bac3a38de1022e253447c88ff124e0aa427383cb168e3a2c221892d1826244a0fbc15d19ba240c0ae820b11fe378445488f882bb08cc08b815d022e) (ReplayFast.packedGroup 6 0xf4a183cbbf0f420b7c1a6815101f61784743817f150a284453a86ff0ee6297a15ec2df02a22efc18387a10a2a0af42208b9114f90c1e16f8f6106d10b7e0a8846501de185c7978e1709c23be2128c8a103ae054c0d781c700c905464c7896f065a0b3c5df82df02a210b44a341519c922efc4c7846501de08744b7834d07fe0fc45f98251114230a411481511cd20c04166877f16ce2e445668a53159e2a7c4f5881515910b7e4c7896f069a11946148e4901de08ac1ff821d045205441288bbf00620f6c5e089970902121416f836d1f6a329c18082cd0a8e0a8c5b388b685bf0284053896a8553047c4864205807a12cc102415182a2275c154857702a10aa627080ee82a303bc0a884df09b2169423283b682a30ffc724863d055203bc178858b04a2084c2f0817f045208743b985f51f620c1c16f8150860f2854553878514c50b7e35f802108f612cc6ad8a4285531754589425181de263c15482df060e094432943079c923d7c183898f12de06741dd814505be064c23280cf07e20224667804119ba0f12183c98f05522efc18342df931e05245df82df05520c1e019874485bf263c2328149019e0ec41f8863d1dee1bca154c2df1a31094630884df09b216940d483b681ff340418e40ef98ba23ac62e80ff08d60aa43018475177e31741a6861f0c4218f43028c8103ca079c00780110906121412882a3168a3b4c6ed8ac1060e03bc0eb8e730fba06ba154c46518ba11ac64e8e87055111d662e880c88d725bc1f58a00819f0694067445d9cca1102228c041199d112e5b08dbe888f126c45e8b830dc211ec39b4333907220d41998844885f0ddc61783f487db075c6118f4e80d32dbc0b681d080cb01a4032824a823b0fb408e442b899600221cfc39f0f350cee406833b10890e7e169882c852f328c1cf84c111f62f9c14b8c428853288c2ca8a1e884f32c441c44258a96185a06fc0df08b9107e06f85c8808b037c022408d81be0232203c0df10f9100606f864e8533037c14c40d781be035a1f7c0df0ba10af606f82bc87bb037c3c7417b81be05ea1ddc0df10d10ee606f85ca876f037c35e43a381be3f5a1cfc0df0a41067e06f819e873b037c7bf439381be3b6a1c8c0df1ca10e2e06f8710870f037c2ba437b81be16221b7c0df09f10db606f858486d7037c27b436981be2e32161c0df05850d6e06f8b54867b037c5d6432f81be221a020c0df00810ca606f84c2864b037c435432181be168218ec0df10390c2e06f8714860b037c39e42ff81be1b1a17ec0df0cb90be606f877485c7037c21742d781be0c120eac0df03a90b463f58e0c857f005c688856508020f4a15dc0df080e005c57d42a999020794007846a854b1ecc60e429b81be21f4129425784ae10fc329425784ae0bec6874257887e3bfa127c4d704ae30e41278e3f051f00445f7424f849e095e1798b1b169e39da127cc39052e39ea0f9c00f03e5092e06f81d7121107ce00b8fbe83a734b41e7417d85d23aba0a5c0df0972133c117413b85c232dc75941359a22093a025c0df04f60a1418e40098426002401c802d0096052c03381f304960a0427f8eeb11da00e40a78ee71cb2085c05d84811cd604d470a813b023e074c06e817d073e095a125c00902963b9c1098039029e30dc1254217842e287a12bcf87115e095c075428793c6061454342578cee19f432386e51efa0e3c4f18aa7153a236c543424b842600240a5802d009600e403381f301762df472c84851cd63b9c09a8e1511da053c138811f0c42092c1758cd7188a0a7c6408eeb0f563e1c10b80eb184e19dc55289e313062932125c00902960b3c02c8f190381052e10980090072019c6c0814b0c5e18847a38ca50496095c5f4868c84af084c00483ad1b022df412a8bc71c2a17d45408a3114ea2a0c5428a7714fa0e2422586df0dc6191c3a18f6f053629ec7ac8b8b04d2097c06c424b877e00220a5c21300122df46c08e15009600e402c8281050a13fc12f823b047a071c7ac8d751ed60c640a5861681b317d45408a31150a29d44ef8a5f150629242598025071a14b42748c72809700241df80d900962afa06cc0090426360206ac43b1841012e06f8213001200e40338b7d04aa3964247814f11da39ac7738e15005a047c06c80d50f56085c0e98c811dd6092c7c38919009622441ad85e104ae03045318a6f14e21ebc5234257984e2a9c2028a6283a723b401c814f1dce396408f8e6b0f56085c2478b7d1c2a00b40e98287003202ec6138aa7154a10ac53185e909fe3e1c202424b807239ac0338e15190202c402c808907e2052e2298c7481ab037c06c80091cb21214109803916fa03540a5801705420c9415d82a3126a0bcc182834b0c85052e06f80391cb212144b2824b1231035606f8213001200e40338b7d1c2a052c01682870032095c06a428781be21ac22842578426002401c824b80ce02c206cc213001200e40338e59090a0bac12582a119aa0362125c009042639ac773803911da047c3d582130072102c2698842847f2a9c6248a70842f0e4c51141d39cd63b9c47681d3142507ce06f8fcc826b123c72c40818c6a3132004c21300122f1c5ec8217026a27bc6d88c8109fe00c45e18ad71b56295c6bf825509d2092c2f48081050e1eea09ac2170012084c1478df9026a16d456b413583e6))) (q (q (ReplayFast.packedGroup 6 0x14b4353879116da1a7477186df02421adc2f988f085930f841e2429985323822161c2f307310afe016803302ad03a600e849101d10af611488ec8577129c5b8424d806609320d1c0d30a76068a15ac4a907050a663748661075d0a5e0568e26851f12a43a5427d8c0e07dc6eb42799c0a34745ef426b8ada170c2a6872f0ebd099e29483f884c718c42ed85d70bbd095e539818914fd093e1ea83c4848f097c677422383b635b20bdc17b070d07d606d8b6883c70b5c18d830a838f102c01c410f8046061c08741b584d6157a0d8cadb0b2a2b5a0d6c1db0222088a0c0c2190301068e0198e7b015a03f20cec44d16b6331c749419790aa324c0d1800882ef08744b641159d9e3e02087cf770cc636fa06ec1ff0eed02c621a8c84802b14f400a84a90ac9005608a86010bf214f400a868f051e0a8200ac6010aba14f42fc80b1022a06b40ce80dd002a065c68740dd8a7a259430580b10c1215742fc8115035a06745f380dd16b63bcc3178257021e0e647278db302ee2dea0cec53d033a343a00ac2a1002a2e2c47b8ee5078a0ca45f041978aca15f4178819d0fb104560d684a90a7a0d2c15180170c163c2c14f86090aca065c72783f081bb03743bf826312821022087c53d062e37cc00b89228163182429e80b1069606c415140b18a7a18240878011129e003c006860b1c9e06b41f880ad036a12a472a8d0f038e07741de8e3f0a7a259430085f9058604541b5829717ce08bc058817a838f093c2b241b58c1214f415081b18022043a0d7c4210715043e254860b1c9e06b41f8853d0c0217e408782a11726005c44f8298821f06b4727860b07e214f42b2853d12ca182c300843918422d6c0878e3f06962fba0d6c3b10c0214f40d6829f0bf2129c0d7868f0ac906be1d9853d035a0a7c2538601015a2f9c15d85651d56135c0ee41ad86963a1a0cec4e11a29066e00487f0832f18047ca410f802e0f4c7ca8483057d033e0078862815b043c0678d0f0159043e06780ad021e181c3048cef1b6206d2032cc151e1e258c032416b826e1dda08ac6010bf20b5a087c465022a033c0568e3509520ffc72a81ed105e003430085f9060a043c14c82d70aca15e42bd8be082a30e7c426411582d612dc056849f019e1884317811502fe11944c0815107660eac1de84e107e20dac5f9848d0a76108c5c88acd13d62a7c6928a5282d702b40b58e4f176905ae0b58465015a12a40678cef0c5218843178115177e05fc4c088a11cae2fbc1ff814b045e0034007801104f238fc16482f90a3a066c3d0895e82d7033c0568bef08ca05ac4c080ad002238fc00786210c5e04540678bbf19de0ffc10e88a107e20b341b5805106023bc46ec8049097e150a0b5c465015a393c5864151815a033c71a4115815a033c71a846503ae033c0568cef07fe20bc0e381af166e180417d816d1a222dec200410f85c60e4a06cc8d7003e0812067c0cf01f602b45df80d901de00cc2548d11036e1d12077c0ad019e03ec06c855d19ca033c06c80ad01f63bdc2ad855d0a320d54087802f19b209bc491836f067a094c2fb8f1481b302a463b40cf8a32075c4e4835508ca02a471c8c5d1af2350413783f101e203cc0e98532815b392423280cf015a05440778bbf0bc205fc06c81150c2e0c1c1ff834d0ee605ac3d081c70f422f040d0819709020bfc03688aa82d729d45428a110dfe297a08ace87015a033c0b580d902a203bc5df81150c0617ec6d88d071a121dcc0e3800d02962d941088f330f41045606784a5178206d206cc0cf015a0364743811502d72fdc1a688c90369045606780d9094a02b40a880ef177e36c46838d09038e06d4450800d0022180c0b582a3091621245a78c3f05c204520b5cea505c22d9208ac0ef02a2071c109817f14ea2a144ef8a1116ca26cc24d88d30efe138c36f8a7b14fa1c0c1fe844081b3033c056815101de2efc2f0817f0c2e30a418383ff069a33dc06c8bc11a96121408a8a7514fe2a145088a810dfe297c3bf8a7b07b614ac0d68a78822b045465b82e0822b0a8c08a82e11a92301206cc17f038e0b844af40cf815a05440778bbf1c1e185c6148307019e0d341ff8ceb03c633dc2428e5d01b221b40fa816a81b333ac24084a1033a064c17f88ab00da1e8406c416b920a3dca056c0ad057a075c23280ef06aa077c30981d302d603c40d840ad848e0af4232815101de099c3d8827d015a0a0213ec0ef02a20af4232824704ce185c5f9827d038e075c2348c5284fb069474383f0848f0af40eb846502de2fdc1a68247063a06c415a8cce84cf099c16f8267057a075c232862f0c4218a43098369034a064c07880f31f82314413e436988ca184c19682bd02a203bc5df81c70126109a0e3c1d7035e22840e3806518350b7e15e815101de11b4056c61903fe0734056806d100d099e15e81d708ca13d41338d6112aa383c0d742bd88ca054407780fb057a18843d8851d0c260c7416f8d290e32383c62942df82a20af407782df09c23d1a16fc15101f60af45df87a108ca188418e86130f620f8c1f58e110ee62d9215ec15101f60b7c15e431d8baa12b216fc46502a203bc69581fd18523cbc1a6846c857b11940a880ef057a0b7c183c63d0b9d0b7e15e82df069a0c1c0d2846502a203ec0778e8707e22fcc30c80ad19d6078c2418d91118a) (ReplayFast.packedGroup 6 0x143469984531ece321c5d887870d160f1c21682e501260e5c2b580cf07e20e545ba417388fe0bdc3f84171993205be1e38f6682db32fc3f3416b80c2071c4d441538ae20b6c2cd414581c2354208ec4e105ee345a08cc03d1e2504567378029034d044e0f7842a821b00a41bc40f1931e04640788e5701e203ce1e08abe81e3046407884a519d6055a078c119094a33ac7f340538c82014a001c6710005039610c806281bf00a412840dd89c204646eb80ad0abe09f44fb8e8901ba037c317888f0a7a04ec50882570f9d037e27081191bae17f41c940dd823233ba06bce590586120442c40a580520432046c41d005238b2044c52b039501a6014806880cf00a474c4017802e00b4044802f04d2288c046803919262f1c08f80671aea123c06f80190176309c553408d802e0224134822900da3d0c1be837f037a187c1df8871011902261df8adb0112029401c8c93038e2f1c0cb80670902083c56789f314862a9c5e986df0c8e0eb45598b87081a200a052c855045202767f58f928113005c044806d0452087c4c288551d5602365c88ace811300e464981db05d63c0c0d6848506fa034463d4017877e02245678971114a2bdc54285bb15b60ed41d68aa7156612c440c850d002e27cc0128f7b0426002401c88eb035a30d200bc8a512e216ec01783e914463b7442f86bf14e2185c3d88c290c7e084c00b81e28113229456c40819a5208f408a406f861636d202bc20b001a37ba029ce790b79014613a8d2104e5011601487d280831e0422d87a280570d3c58882f50056360414b804080572c4417a8bc705d600ac01481d7069e308c790837104aa05fc08f8e391a7a118405483d7189e07441d1814f0876035c1de85f50fe2210c022805109a616c2028c5f500a2284c5118053004a0e3429886e900ee1b4451585e90681014e2698a2880a31a6c06080e50cf619f433386e51b7e2dac5828afd1606236c583404580a601140288f7115b9014e4ea8f7113e9014653880451ee22a9446d8ae0808b28944378a26808300a40eb815307da0294037402b87022c42014c041005600a407880f303ae31b40f5802f1c3a3184240848301022c4402280570272044461281130b7600246064045805603cc01481eb090a120c70e802f178e01040788089008a064c0b681f504de094c1e7805107e10116014808101e638740178bc701e2075c0d9809d008a0fc40468052813b00a46368e1d18c202040158b1100821fcc0448c3110b60cb400480ad085a399c3fe40898056020458880ad01e600a40f5848309023874017804101e2075c6128c4103aa092c0c9816d04de094c103885b066629ca040c0f3005207ac2408c6d178e03c40a48137010231042df824a810300a4636800903ae03cc078802b008200bc70e81eb090604dc02b8145029202b46308bc707e22014027819305f20f14044845080af06a40cf826f18760a6a020c02b023200ac1a48041005e09ba020c02b02de00a40eb8241199e0cbc3f88c6d001100ae47580298052015c08e805707c200a404080f101e604dc02b81951b4a01040a281490056075c1e2839101b9020607880f3005204dc02b81951b4a01040a281490056075c1c0826f07220b2202bc04103ae015c040809d005e0f7406ec995101902764c780288103020402bc029008205140a481d7070202a410e826f0366015c0b883a108c50206014813701e203cc0eb8c3b02d60374040404180520be40c98145029200ac0eb809d0112333c020824e813b00a417d80ad0ac608740d482ef034a05cc7088145029200ac10980e1023e0fc47438e0707420954056817f013a0a8c18d81f3137e27044e285930fa907ce51b81f2863728fc4e1803d03e50a8e12a832d0dee276c6a989e513ba13a42f3852d13de124c38041f3803a353c7128062813b27cc4e38a5b156601d400e809d1c4a37720acc51f154d00a60f982a3005204e418d831c805307cc036802b01e6075c0ac83c500520f541f08d851c0e2c9218ec42d03de11c438d8ba104ea208a0f9c06d03ae2e7c0f942a380da00ac11741f380da00ac61e822e805700ac17a8b111b0d00ae0798501005603cc1d984e100da0ef472f84db042605fc5e480290546361c08c81f304be3acc4af41f3815a190c0eb8b9d077203cc5e480f1008a047c6f383331f5100ae079806d077a03c40eb802b179201146c3822103e50c6e4b98776861735a449d8a7c83ff00640ff83ce82f705ec15040b189a602c2103c00d040d005600a85ee86033a0426241cf8942073a029cbc700a5015e592805682b70d3c0ad42ff84b2100a17cc14107750bc67238a7a85c7320c05a42a383ae397c17f419186b202b41ab40298152028445f81d70322156402240178052005c0688939117e304213cc49504f109ae24084890af21f620fbc57d198506d6135872882970b8c4ef8ac10a0609546788a4914fe129467580751422061c1f18a7503ee06d45428b6511a61b7c0f381ed1a122d24375801102960e6c28d83bd054613944058309047207bc357414b8bf6180c0a583d90a222de453c896714f506d6252837b036a18245d4832083ef29d412a84a519d6284453e82f1036a395c68781f71366084c540849509c50bc653a8255094a33ac5088a850936079c684821309c626ca171c3e715810b7e3e588ce859b)) (q (ReplayFast.packedGroup 6 0x2ac49c808506ba01c4150830901b205ac5528a15146a297453184b30d2d05ae1c486df16921adc375816b02de14b44788a0b141a12cc1fc416f94ce291c5e684591b8105ae51088f114dd03665118aa7138e290c538802711ae00f46454019802609a45e180a105d22aac4b882cf042636c46a58e4f1d0e17d401783e901b205ac2598a23154e271c21988d700321b7a0b5caab1786084c5e084851d0e36c401780d9096605ac1c486bf0dce15343498505144214fc62b80bb054105ae0b58aa4814317841348013155625c45e182131b62352c7278e870bea00bc1af897b02fe032406c80a1154a2a9c0b5c5e7154103665208a430bce28f2064cad715b2179c56840a187121b9c36f82cf09661afc00c854d0d26141451089c5004e081200cca2315b6271c49584e30369005e1348013155625c45e182131782120c6d88d4b1c9e3a1c2fa802f00620c54619819d04ca05fc29f8fb1108e179c5118ad9154e03645214013805e004c50882691786084c5e0848509063a1c6a58db10062393c5418a8514ea009c00b8315149200640428a7917761b7c37286e10dd61d243248dc1088602842f084671ccd028653a8a811eb61dbc53e84cd07f221cc1df83a90a5a29ec21e822714bd00665248a75150a2a0c508817f015a06ac1a28e670dfe297c3d7829f1a52209a00bc01304d23a1c53a802f1c9e36c46a58a111786084c2fa8017136600640bf80ad0356138c7338ce7107900666d88013150600c4134802f1c9e3a1c6a581910612005c53a8a11150a26cc2d18a5f033a292427485f5174e1b8432486e50e921b7c5a48bc3179607bc540821306be02ac2f080710ede08e42c684cd04ce36da00bc01304d23a1c53a8e4f150a36c46a58a811786084c1f48e671eb60efc53e401384d22f042428bc31a9600c44ba8e4f0032004c05689391866005c75e82a10b6e01b4170401784d2004c2f08bc30032087c5e084851d0e352c6d8802f1c9e005c0b780470142298c53685950ea9028645d8aa303f628d2023ca0b143e07ec507401384d200645e1821f178212142418d4b0062393c0238631019206441af8013037602840fb40c99e2e13f418a89770155011e72780191a960efc7c9401984d2352c01889751c9e032400c808507d2011a07fcddb15b5011e1af8b0b01660b440cc40198142393c1348e87006200bc6d88bc301922f2c4ba81a1065e05fc6d78019008e3c5c1a280ff0ee605ac29f812f8a1a211207fc1fd166603fa023c03104d22f0c0648bcb12ea06440dd81fd16660a543158047065503261348bc1090a12045e18e871a9636c40188975005e393c05680ab010a30cc056812f00fe24e44ad8bcb0bea0fa418387b11852229c10881bd1d7a0b040ea81dd02ae10b42048c850192376c0df8aa6819310a40648a1c837f009c1c786df0dd6376c52d8abd12b237020dec63f02de317a0ddc39f107106d628281b4836712540d4c681000e24320d3cfcf10850236019808c833b33340f641738062140209fc50d1251015e10e805682071cfc5d986b5055609d207ec029166d029625884b31489011e64f8358806b00d405281d7020603f420e84a7028605041d98bdb04d604fc2518247008d04fe5e38cef0282050c1358ef307c2129c0dd8115033a075c3bd8035083a30e409f81db037e05cc108861911be097c2ad82d106322a42081c0a5028605041d985ba814b029417d8bc6814b10fc05283b502ad02960818035014a0bf2081c43f076a2e72080c10102061942040c1df03c207f404040df8152037a0d2c1630d29067e67a8dc683332b446ed8ad4832b084c64e40f781ee31a47ef84408327032c0e141858afe04c20bcc12d0f6d05ce7998bc682e308343d1416f815a3abc49c894e82db3d04140416b8fde0b620b0c6950d6609d2085c5ef11ce042a097c5d302f1048e29c8326821f16bc1158122810b0214747410b858e1e82067c127121902e6061810e8167033c3e7840b019e1e6c05c80f9025e20fc21884710e3e1c6c3608ba102c20bdc0b5882d01660164093810b03de3cca059c40b019e1e6c05c80f9025e20fc21884710e362e840b0816b105a0d9408380b282d71b2c27e882303de09d20b0c40b0f3602e441f843102c104be3cd812f059e0bdc3d3816b0ffd04be3cd84eb025e1e6c0b0c4710e422cd468287f0825f1e6c2c5821302c2208c36582b9107e10c4238871f0d0604bc02f8a1b077a0ea41d88a1f142e3f2450a4161842628443cd858b06ce05b4359875304ea09cc291852509d21244259883f0862319c676816102c608dc26a86490d4905b6391867308e204b405b40b988161e6c067864102da02e47a187bf00c202dc33686fb07ea0e5c6be8198817305b4067840b01f21e6c7a187f1038e01840b589b5030a02e20b6c40b0f36033c0b78347068605c40b98fe1103611bc3908b351a0a04740b64173819e102c0b78347068605c465f884482e31f8c3e18d330a1a114c0b882d082df1f3c0b7879b02e620d43cd816306c621144168351020a203404d81b882e73384393816f106a058c65a882c82df0bb421c8ce8819f1904623840b0f3630240678353108a05bc286880c82df018438740cf83b205cc196834506a635b43f38805019e143469988d9131e3e44229880104c605bc64d40cf8fce1fdc40283630b8e) (ReplayFast.packedGroup 6 0x132c552806f1442271400f8b6b0dbe1a640028a6f00ae2904004803d127e233c0fc80c71ae60a9c13889f100fe18ac62c864500f22962002c0db1c3201ac5528a2116d627140028adb0dca1d2449280ff038637b44f880171529001606d8e1900d62a945108b6b0dbe01bc4e2801f0a960014109842b00c2017403882b500ae09544f88a6f019a0304569864500ee0f5c55d40058a96036c70c806b154a28845b586e90cc21b7c34c806f059e271400f8925000a290401e893f119e07e4063899d01ca0a9c2b8827113e2048403f859b0c5619143b28a5900f21a52002c06f0a96036c70c806b154a28845b586e90cd6198436f8b49138a007c02b821d10ce29bc03889f10182095402d8ddd00c60334558800515a605dc70f8271152a097c6e7860b14b20dcc39284491575016e36f8647144201ac4e2801f0252016c5668645075201ca07fc1c30599036e0378a2100d6271405e808705622b5c56d8a41030217aa03fc0c301822b145c58a6e80df01ac4e28a8300de2b3403f821b077a2b5a03fc06f159a288403589c51506049c00f83b1025a1ba43308ddd07522ac2037c06b138a2884541801f00fe29046e186610dd2043c5d5806b138a2884541801f00fe29046e186610dd2043c03783a5156101fe0378ab11506036c1d58a21154a01ac4e284c700aa10b4093801f15ae166403f843681b701bc1d08ab080df0e5c035842d14422714541812700de2b5c06d8aa5021e041476e86e5042608545378713148212f40e7858b03e22f946108ac481b701bc1d98ad680df0e5c2168a2100d627145418127003e132c04f821b1bba372c2478e190cae2b6c3238d9b1d3e1034562853b1bb2394c1f0824f01b6113c30e8bdb0a2d01ae1da806b077e2b341068aa480d701ac566814f078610fc5418843041e06c2035c3c101fe01ac03683b5154a047c5108d7f004e2b5c5ef86e10c9210b456d806f0b263b8c72c888314de0adc52040ff876a2a9408f8a2101fe0f040048ee700ae2b6c7718a6e81ff215454181ab15ae083c2dd80fe83570ed45528a2107862b5c70c81ab15b6083e0368d80841b288401380391f962a0c10f822d148209e456b41ab96da1b8432481ab007208a410f8a830b0229020d5c11f1dc629bc72380d5158904b65528a21004e0ef456b8e190719043e36e8aa4820f2b5c08283bd159904165528021020a2b6c24d838d0dd2198401f890d02523b345108cdd1505041601f8021021e0ef45418acd025a3b3448686570cc211cc32386e91b321b742078a2103462b12039c07715760f545588aa5012e01cc70c8d9b07ae2b4c0828107082a106448680cd159a2b1410d8a21049a2a0a082c92507ed03d652089f10856031c1ea8abb07c22b4c2658059178e08bc0438adb01ea1cd40e885ea81eb124c7438255006e01dc259801d007a191405d810509aa1cec32f866900c636fc08f817f030e03d451041058b2617aa063c4b3003a00f44928e19154a238c5d3890d0dbe1a6446781050a461d343a986c10d2a0acc0638df68087353402140ab835602aa105c7a300c21fd2103c1870bce2d8a07bcf2706fe187c07b41fd83fa29d2102cb751ed107f61da89b281733a4405c41f7862e0a7467b8ccd03ce1b2c0c841bd837a1d7456b41f583aa16ea0b3c36708e21ce46768c87190a0d8438d872700b6017c5d0827304ea13a403a810102ce01447ab4101996a195446781010d41057e01e81f280a3058c0af805083e713a403a801d00c63c4c32b865b16921ca417f828d162907ae1a48e9482ab0d2c2ea815483c70b8c1fa41e188b611bc38e87590d121c6c3648363119a058c0c785c7012a17c4296864d0ca9077e0ea8c0e837f07540df80f1131618c4167861708a6077c21680b30821077e0ea80f1131639d47c741dd801224fa0ebc06d057e07aa0eac1d50166156c2ae80ad0c7a1f3c41c81d7065a0ce4198880d106a077c078861508a607720efc68f05ae0c8c1218e7883bb2f9c4118109821211ba0ebc0b3107202b43e781d50ab6157431e85e118de0dd422984570db21b5436b88410da62e843a781d705ae2f9c2138ca90a4a208c1f9809b09222cfc13941d78af60f3473c41d5816620e405687cf0baa20d419885d31082115c63741d18b2618ea032c02900c9070e0138770837f03c459d404586aa0112043c98f010d06f64c78aa4817b263c05e41b5843208120d9c4970a9106be0d782d6832f084c0cb415b8056056a0d5c0291b5d029e053806682c30d9c15682af02c106964228cbf0f9d068621b8acb143606cc4df419d8c7e2fa2078cfdd01e106666778ea282f701dc22a8bbd08960f2a08bc117142105be1b3869082d727046e789be82d328dc03140fb8bd2211206cca93043626d2064c3630349013e02788448143097c0ce408597a61b7c24a825b0f5e13340da407f881a2f82022c04501f501c66878ada803300c41348bc1090a004c00b8aab178625d40558939010a30cc03f83e900e23af4150801902f501c64ba8b0b015625441968071068e05a2038c80f0fc6217465e401985de077200bc2691a963a1c5e0801312e202845e182e9090a36c40178e4f002e2b5c56c89c31546287c06485a3035629b449c82a0802f004c1348bc301420ba400b85e1155625c45e084851b62352c7278e870bea00bc018801902fe)))) (q (q (ReplayFast.packedGroup 6 0x1e2c70d8aa30142298c296842d01e20014553859304aa141c05e8a3516a22d5c42140bd8b2612cc6e940978046027c21680f1000a084c05c80330042025c56c8b451c662a4c0508a6d0a5a14346ad8af7043a28fc21a8d72812f027c078800510ea2e9c36f8213027e3b4c4f9825d152e0284538802101e2001443a850d0a0e02f410e8a4309660b7c01e8817012e0a2c32240bd885a01f412a8b5715ee05e454240b9944626a450f813f1429027e011842d00fa09546778d0f13a6084c07880051cae3a4444989a9142a12641c686e90cc202e450f80bd02fe027c0618a110ae63f0c2cc840d0341030e10e81b5141502f612a8cef04ba284c72b8d0f013e0d7a05cc2551d0208845088dc31415027e2b182f7023a3f0a011c0f1004602d400240238172027c01180e1085a095409581291d0e02f44c78971000a2ebc43c8b5d138e096c12e81b3136a01cc4d840bd84aa13142b981fd042622946318af7150224fc51840b9813e008c070842d00fa028c05c812901e20954743842d1a1e084c2548005017a25c410e8baf131a1df44d584b3127e141c40b858b0a4e158205ec2551cae15ca05cc07f016b01f42d440a384aa343c070807d1d02037445280050ae616a204fc07d01e20014216800b13be04ac2d4407f81e20012005c25512e23a04005407d80fe01f407880ad04aa37d431e81d501661ac203fc07f06c1021e12a8e3480ff02b4078800504ba01f403f809f016602b4078807d01f2024c6fa808707620fc41e38d42813f095441c86b10c7a37d460f407f815a03e403e81d500fe37d4043ca1b1b3a2b2203fc3bf077a075468880ad01f201f40788441081a10b400282550a16097412d809307520ec460f8839070a0a9469c8e1b16ba293c5a28e8d16d501f622980ad197a1f3a03dc03d028d01de36a86c90db219cc05b80b503e632a203aced70e421d3c59a871b0d922e84393816508ae0d9c0b7827504e602d463a8cdb0a46388401d84b300ea0264248810103e501c602a8bc2806f26a44e380270b2a111a005c9eb13de268403b800913b200dc0c0866113e61ba43ae89e300160f8c4f48005092201c42c582ba80ef268400f8e6313d627bc03b82b107c6277c0028599043612445fe8b4280ef27ac4d08e63112e278c24a807713be015c62489dc80ef007c5ef86e90cc2125410d899d09c600ec0dc8183197500de00489d9007a2672005c3e107aa0ec403b89ed13ce111444b807f003e0ed401b80e107c600144f58e6300f60a440c1818900161c144f9400b888a225c00f80c317de3bbc12a89db00fa370437c86f50d5a002c3838bcd00760a0c366831280f7111400f80c301ce19dc37583fb0796104c03d81b880ef01dc1d8808680ef0ec455b807f003e030c1da80e11ba201dc1d9809f0562002408c8a3c813f0f8c0028ad109222b2453f809f07422ab2043c07f003e030c05c8187156a04a407386770c8e0ecc55a8ab91d3e0e84554407f876a27044d080b9137501c64d0807113b101e61d88abe80e7097c0fb4071896600f410184d480df1fc410e8af680d728ec2ee8a4280bb0b3c035805d078a0b0c104405d80ba0f12035c0b3059e0e5c4b68009085e1fe202ec0590012071c64a87f880b72ccc162405587b602a41f2805b04da001402a8261006209a4017825501260fa4051805d0bc206fc67d806b00de06245508a55004e254a037c1e3072e0d84216820480d7285450684990a8901767c1805d0bda0b443f18e0b031237fc425405d9542295413f8ab7143a009c3518bba80b70f94136800504d2098452584e9005e284c12a8a870932009c5dd80a90dbe1b8c37587430a1e178402d8a9105a2110c6e083db1515016e23383df08863704545405584da09a4498804f87d2013a01acd7501ed0016002802f13e200d44e283b5154a009415e8a83077e0f045668ad70b3201540ee8a4080ab00d44e283b507822b5c70c8005057a2a0c1df8acd0b3200bc4f88aa5004a087c6308adb117a1b943a48d8900b900d6037807100aa021c01a8a8280ab001403884a919de01bc02a858b00b62b5c0358ce5150616645668563083e3abc09d407180de29bc02a858b000a016c56b8adb0362164c5418acd0292093456280cb076206f403586df043a1adc18182a7018901be046800480d7016c0048a41000a00bc4f880c715ad01760468a6e80ab015456d805d00b62b5c552875d0dc219240358a830436365c5588005005e27c400e88e308f607a41d48acc80ab016c56b805d154a01ac541899b14821d7437086490436365c5588055000a00bc4f8801d11c612bc23c86df0d6e2d240198925034612a4562806f048e2a540388a6f01a208cc720407183260c34345406f800a33bc12a802f13e2296403a823517c609c4184819e80d701745528005005e27c400e803300b62b5c0358adb18c22194109893f148101ae02e805b15ae2a943ae86e10c921b943a48e190c76290402b8d8914dd0176002802f00b62b5c02e8a83056203d202ec005011a017401ac3b1000a0454255803300b62b3401a818519f900d608a82cf03ea00d476085671dee06dc029857f1ee6054202ec05b059e0ec46da405b87662a9426583bd07562b34558810700b602f4541405b842600146308adb000a0a647ba8a40800b01bc00280bd15ad001606d8e1900d6) (q (ReplayFast.packedGroup 6 0xdc08f87ab010610fc0028875085a00040138a63136e007c2868404804f0954740811f004e2db477186e9136229943308ddd0012134c05782eb1cb5020e00282551d0221d44d48a151446283c50b852d096215bc5d3403784aa000c74083a901e2001443a811f00ae0354004850702b200dc037c9a9142a35cc5054037801200dc4db8aa3014a2a7400f81690a56264a01bce4d004e1b7c374866102d226e44d580891379000e0788005023e00045088a8514ea125c7718a5f01aa0bc2000c0f1059e000400982cf000600dc55f8087000100de08d8000800700040188255000612840f640038002022c1df800500de09641d48001006209541f2808f16b2020c0bf80ad000626a450b8a15143e008425888e317de10a2001c00100620b3c12a80ab07ca00140018915136d000e0008031000a095424c8b6b0dd2000c09389c317de00da047c4f3149a26b45278499007e033a045c21300e101be1d48001000a284c54483bf152612444da80d9007e049c1f2890d150d0006002800b000201bc1d4800e80f30ea4005406f800a0004033806b001601bc03c825d077e268203cc06f00160efc4da406f8016001401f8015024e01e40378a9280f3049c00a803f00160014719806f892224341d8878a80cf284c12e89d2802b016457c80d8801f279412e8a88800301ac033800f002a0002007c00f04aa01644528024801f0014167806b143e005408b801b001e288a035c3bd00150096033800504aa26a44e18cef0036271c2ca800e8003006c0008b5d00e60092000c06f059e01e434d801b000a21d4031806b17a61ba43388f7900022d1403dc07314d9000610d8001121901ae4f78ddb13e500964d888bb138d006e167807900c62a8c6ed8aa6802b018c005825509522fbc5968d0f1d0e0054008801b042600944db8e1b13c628545508a63024e03047bc86770cf21adc37587030cb2377454c808b153a18e40c98a9b06122fca012c00504aa343c109800b17de006c5dd86e90cc201ec4e980251352047c6ee806a80f7018c596800504aa2fbc00d8bbb0dd219c424c8d0f042612a400a807b00df047c093806e80f73de44ee89b114d6061c0d4406f80c601f47488067136e2d7403989b11176158c4e34067877e002a012c2551a7201cc03389a9114a395c0128a2280cf34e40398a0f000a3a4450a84991f0e01f4031800b17a61b7c37486e10d6e198432483bd00ce01ae1d48a1680cf287c10d8deb1bbe10a47458bc51431018e0058063087e01f2031c0b3000a002c21682550a1a214c19d8c1e801f125c007875b0dce2f4c1c780211341003e2868552801b09dc0e4400b84aa002c74088a5001a33bc0ab80230146286a006c2550016361c12a800b114a3a040ab8573004627ac5678a1b112603c47488b09153e026c58b400b84aa01ec011811f014202d4743800d05e60bbc0888d0f11d6079c03382170016003c02b87ab09de012e269806e801f02d44c7800504aa01ec011800d05de343c47581e7042e002c12e82f300d6069a006c0b504aa3a1c4c780a100f6008c057804b19de12a46878bd1194e07b417d82f5001a003c0088b2700c606440478bd512961582047cca704aa04d47c48285049214ec1ce8cc080c709544ca8ee91166048c7c4404b84aa02d4057800901423a1c4c7800500f6008c08f85f500963e1c035878b018a0e3c374866100c600f404b8a3280d7002405a898f000a095474380a100f6023c03580731da62d1409f8b5c80d73e1c2fa8009000a008c08f87ab0186031c521806b088d031e28680b91ae610144e340c3936235cc51740af843a2cba047ce1b154e26dc5518a1500e636ec531404b8142095405a8e87131e01ec011811f006623ac5a88029026e0504675868504260bd4240848301860d7c02589e3154e26dc51a8aa3003a00f45fd81d080971784109804b1da62d144948b5c8097084c2fa8023023e09544aa840704f6072402581ff015e034c1c48efb0dbe023c38183f117c2114c206833f1ae631d2061c213131e008c08f878b012e080205ac0a100f6008c12a815719de2afa050c07b0046095403fc06d16f901ee12a807b12e2395c55f407b93d603c40028acb092226fc03d8a7d043601fc03c8af7159e2a7c2198bd308f61b943a4850d0aa101fe12a84c501e2001467781990ae602d203dc9eb137e007403f80f1000a096c52982551d0e2a7c0398bd314d21b7c37380a1159e33bc6878a1b043a030403d8a3a814309547438a9f137e2b2c248852d0b46286c5a880a1147501fe7c6807e817b027c1f840a18966141c349409f878e008c6a14047936e28d41eb80e9153500964d48c631f96011c5084023813e10b412a80f1004600e4452802d18c60ed47e5821315ee00944ef8a75150225145184025818600945538e1b154628d405081fb14c50096002802513de02f44f94025800a21d40128bd3018e2b6449f8a42818f1b943a480051b1202f45a280a114d9030e3c5809713c22a4c519802504f1025e002825d1c660cd44f94023885a095404b8e8109420c0411083b3013e008c12a8ceb018503164d0825d1369030e51189a9142a284414c8a0a812f027c011842d04aa3a4404b88eb042e079a04bc21301e2001404f8097138626dc4e380bd8a1a3d6a04bc023013e03c40028213017200cc43a8097154e) (ReplayFast.packedGroup 6 0x335c237871b19be088c4218571108a35ec41a401f8166210a005c0b3003607bc1388843003a1e6c17a800a803b15c41b2846f0e3a1d6438f87610d821a0c38d843505b60acc099899f02a6167429680c100be13440fc86a10d3e19fc3a486bb01da155c14989871e21006e000880c80330b3c4218ed505aa1ee404087c8802f02a40ec802b069e38e40198fb8801311bc38d8ba10e461c9c64b8e21197631d466d827304ea0074479830f062205bc0ae8009024a164417386c5119d005663a8c851a3609d2009c7a302e210d443b884280230cb40df400f86a206fa006c05504dd00261b381610205001e22d8e208007002400184a9000e2dc2004c00307920efc006800f1dce29f452f8a3114f61bbc1d68a76800f000c0038ee7001a01640fe83c910aa01542c58009150228c44a289de801f000c00881d51f050036009800d0b16001c02a800309523b9c01683bf0792075c00787a11d5e2f1447383bf00b20eb41f7841b0e71003e16282c700b607140e68487091609140078090802700342c58011851e000a006c00d10860efc0018ee71b0208b40fa8f82801b000c016800d1afd003e1e8848c801b003410f806d000612a4773800f03aa1e8468882c6801f000c2548ee702163ca40dd400d800e08b400184a91dce0efc75788431d82014a005cb5302d9001e72b8003877e000c4b888a515ee0efc0018971114a16ec000881880070ed41df88550016003403680031d8e035c61b828100b9000e006806d023e001c00183bf001e21540cd82cf076a016402b87ab00960702007c3bf10aa3e4a006c00710aa0efc02c80391f963fac57b82e10381001e02a83bf01e2002c1378855000601641a8834f000e00e47e58feb15ee1f8463a4007877e01b40d68006801721541df800b00723f2c04e400b84be21540018055076a0efc08f806d00d2324c10b8751064a302c05d87cf1c7a0a1a003c1970fe1000e1df82bd01e5000612a8001005e002c0018007001e00440a4813902862fb45608ceb11d6120c6c58955001a0d6a008c00f04aa0004017800300c6002c019801117da26545a88d3519d638b477b84831e363d4a008c001005e000c008400f800200bc00583bf059e004c007819d00f9003e0018001005e003c74880bd000200a40d2400f80260004001800f059e0014386819d025d004e00782550002004c014835f0bc200bc005811f000e33bc00180e10036009401088eb0426001443a838f0dd21b9437086610e9219241d48ddd155e150455940138002000c017800f00233a4404f8e02801f0b3c12a800119de000c002800710ea3a44017800b00661e2c06280150022003c01f82a90026000404682cf005e000c031845d0015004e5f88034802300040178078800f0004017806a80071bc4000c0070006000412a8e9100223e1c078800500c6004c53a8a15154e386c4f1878b12e23a040398aa314c6030429680171542011c05782cb11f6013418f4017892e081a009c007002203c400282550026005c4b88e811386287c56c8b451c66168c03d8a92802703c4009850d0009005e0028011000e000447e8a11150a277c5f68ac104b601cc0d98a5e8027001c74880111f0e1254000800309960e3c36f86b704aa004c1098195001200e4002801904aa2cbc15380030072001c02b80171352271c1d389b0802f01f41054013802603c40018c63000e00440008005002e00665088a851366052c5f685a300e6297a00bc00300fa095410e84ba8027001c74880111f0e12541c786e10c921b943a480030046000412a80131462282c4ec88c71486263c4b8876f000a26ac042825d0b4628b45198073145d004e008800b077e001c74880111f0e24fc2598495071e1ba433886df0d32000c011800b00fa000407883a9000a010c28385710e52004c00b89c702b227cc2cd81f9024202fc0b78766802f15c41b285290a5a1cc47e985a88027001400880071446019c69c852d00e6283a008c0071d2209546d880711782001410984a1002225c410e801f1c9a1b7c34c80131352287c50580b9004e35ca009c01104aa2f040038e91002636c4002801f1c9a1b7c34c801902fe01c410e89710942123c1098017138e2b64521815909c6009e0b381f8802f007c009801700e2084c04986751eb60d8200fc01104aa2f040038e9100e208744b884a10126285455389b7154628d40c08360802736c4003800300fa013a008cdb1000a001c001807d00022a1400980fb14e5001e001807d04aa3e44001807d04aa38d4031856280070954743800304aa00040788e351a1e084c72b8005023e001c10e8011018a1e2c24c890d007a28cc12e89d88023000c12a800101e2343c08f84a91c6a395c109800705de07b40088b2705ea08740058049027a05346e7819111960d7c30085f91f0e01bc0058dcf077a018c0028255003e2a8c70d89e3153a28d45318aa11c46124413d8535030e039c18281af0a0e19dc0e58a98803f002c21680050932030c0608681003e05ac0c389a0803f35cc04d89d8800f018c0028a1114ea2fb44d98499121a2cb400384b50d01000e12a807f1d2203c408f82550006002c0ab8031155605cc0f2800905ea007c0538255003208947d4401f815a0064498400381e2000c12a8e81075200dc08f87ab0106001443a823f04aa000c0788e810752))) (q (q (ReplayFast.packedGroup 5 0x2c44ae84350fd21c7c0be8761103e00640a984530849001600d800b0006337c4124003800203c400285090a0a00a41b380150006116c6708007197631d438d872719b6026404a8ba10d9201441398275020212cc0af40158052178400a40038052000c3dc801d0d661d4c13a81130a49005600d80f1005630241a782dd1086003411882730d661c8c237895d0f3d000e005801b002a210c2058c091e860cb41a180030f261f1c410845b0045000e00a884305ee006c604801d0d661d4c13a852503de132c001822e802b006c00a802b03b63b0c17a832d0686005c00e86b30ea609d429281ef0996362a00ec72319c21f3a00bc00b0f8e208422d801f02c6207c4c8800302890056013895d0e362e8400e801b086a2c4400b845b002a00a60058822804f006c00e8b110bc2002c0788793008200142378e210e362e84013858f0029007600d85e101e20ba400e8795000a15c4013871b08de010416e879e804f002c3c98367003600046bd872f0f2e17941a18108803b002c21a816710450066005801d103d005e00581670f8d002e00d800b08a6006400b802188a6006c3e7845708b6210442285d31ad5006600d8055004e00640568d710015006600d802700420554056883901e2077c42180290db20ddc1ba82cf05aa00641988081105100a601380210016114c3698ccb01e2077c00d8b1d1bf60fc40ba82bb0f620e540e94027804e1f3c014842d00360084005845301be20e407880050016009c42285ed06ea1b5c3a786d90da619cc3cd842707e602dc02f817a8053009c078883900360084002800b08a6339c60f82cf065a17b4040800d0fa220c411d806505a61e62013c83918e22112010c8390042002c229801b0fe200943e780ef1eca02a407e87090f36018464a402581e231c422b884503be2102010c83910861fc42698ed51c6d002e078801b001620e4637832d004a0082005c00b08de1c843a787f10166359c42140258016006c3f88011001e337c42180b10f35004641c8f4b18de004476a400b8016006c36588390ec60b3c040400b905a002c41c8c6f0ec60cb416a8843037e0cb400d80f10043003411d83328017006c0058021004a003c7ea8eae804b11bc390874f166a1fd46b380b71086102c10540218036002c0ad846f0e4200843dc874f166a359c05b88430816105a010c00b0036335c23787210e9e2cd4138801f0fda359c682884308161e5a00fc46f0e3a1d64344871b0d92171c0c78f11031a1b3c46683370ef217c404c80c111820a2435586a90cfe1d240758555003b0074361400b801600845db801e804711bc38e868903c2038c0c640218036) (ReplayFast.packedGroup 3 0xf42cc84cd09a201dc2e6400d8016208c0018007108620e426e80050426006c000832d0696307c1ba86db106a1b642cc84cd09a203242e68c95007601da003c0031072006c0df80ef065a1f3c0128c6e800b000c41c87f1015a323c00887cf004a210a001c01b0006337c002400380062112002c0050006006c00383510f46003c0b38171086a04744214007800a000c00d80f1000e1e8c0078f43001a210c11889fb12b9003e00187a3000a1fd410580b11e5631fc39c88431062132c32082ed0025001e00d800501e23aec0ec800d046209cc3598723004211ba002c0030016006c0788825001e0d4442180050f26)) (q (ReplayFast.packedGroup 2 0xddc19683330012114c7b28e39011a07aa000c0031072006c002800710863e7c03680010f9e04340228131059e339a000c0050006001c4218f9f0016208c03682131072000407880751082117c0068cfb001e0cc441a801103160422008ccaf06c20b3c09d842d011a3a8a007c4dd183e0dd44da86db1746) (ReplayFast.packedGroup 0 0x580031072006c4118001108a31c433287cf06ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24634 : (runProg 6 (evenMask 217) (s24634,get4 s24634 0) p24634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [18, 23] [30] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h82 h88 h90 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4393 u26 26) u42 42) u90 90) u106 106)
  have u81 := (R (R (R (R Z4394 u26 26) u42 42) u90 90) u106 106)
  have u33 := (R (R (R (R Z4395 u26 26) u42 42) u90 90) u106 106)
  have u97 := (R (R (R (R Z4396 u26 26) u42 42) u90 90) u106 106)
  have u8 := (R (R (R (R (R Z4819 u26 26) u42 42) u72 72) u90 90) u106 106)
  have u39 := (R (R (R (R (R Z5559 u26 26) u42 42) u90 90) u103 103) u106 106)
  have u48 := (R (R (R (R (R Z5568 u26 26) u42 42) u90 90) u106 106) u112 112)
  have u56 := (R (R (R (R (R Z5569 u26 26) u42 42) u90 90) u106 106) u120 120)
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u16 := (R u48 (R u15 (R u8 Z767 8) 15) 48)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have u55 := (R u63 (R u56 (R u39 Z2814 39) 56) 63)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have good : Claims4 f s24634 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5293 u42 42) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z950,Z6998,Z950,Z950⟩,Z2128,Z3216⟩,⟨⟨(R u65 Z225 65),Z5986,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1177 u88 88),(R (R Z7509 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2525 113),Z3420⟩,⟨⟨(R u15 Z513 15),(R (R Z6356 u24 24) u88 88),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1443 u90 90),Z7732,(R Z1443 u90 90),(R Z1443 u90 90)⟩,Z2750,Z3688⟩,⟨⟨Z676,Z6616,Z676,Z676⟩,Z1655,(R u127 Z3057 127),(R (R Z4907 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5419 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1000 82),(R (R Z7093 u24 24) u88 88),(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z2223,(R u127 Z3250 127)⟩,⟨⟨(R u102 Z282 102),Z6072,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z7527 u24 24) u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,(R u113 (R u82 Z2571 82) 113),Z3505⟩,⟨⟨Z567,(R (R Z6390 u24 24) u88 88),Z567,Z567⟩,Z1492,(R (R Z2855 u103 103) u120 120),Z3761⟩,⟨⟨Z711,(R (R Z6717 u24 24) u88 88),Z711,Z711⟩,(R u104 (R u100 Z1845 100) 104),Z3100,(R (R Z4977 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z5567 u26 26) u42 42) u90 90) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1057,(R (R Z7318 u24 24) u88 88),Z1057,Z1057⟩,(R (R Z2291 u106 106) u112 112),(R u127 Z3297 127)⟩,⟨⟨(R u1 Z414 1),Z6156,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,(R (R Z7553 u24 24) u88 88),Z1381,Z1381⟩,(R u113 Z2633 113),Z3575⟩,⟨⟨Z603,Z6450,Z603,Z603⟩,(R Z1526 u26 26),(R u113 Z2953 113),Z3810⟩,⟨⟨(R u79 Z745 79),(R (R Z6802 u24 24) u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u104 (R u100 Z1863 100) 104),Z3124,Z5071⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5890,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u82 Z1108 82),(R (R Z7490 u24 24) u88 88),(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u102 Z2383 102),Z3359⟩,⟨⟨Z459,(R (R Z6294 u24 24) u88 88),Z459,Z459⟩,⟨Z1413,Z7591,Z1413,Z1413⟩,(R u100 Z2693 100),Z3633⟩,⟨⟨(R u15 Z620 15),Z6548,(R u15 Z620 15),(R u15 Z620 15)⟩,(R u63 (R u15 Z1563 15) 63),(R Z3013 u90 90),Z3860⟩,⟨⟨(R u82 Z903 82),(R (R Z6948 u24 24) u88 88),(R u82 Z903 82),(R u82 Z903 82)⟩,(R u104 (R u102 Z1961 102) 104),Z3177,(R (R Z5176 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5328 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u81 81),Z7036,(R Z964 u81 81),(R Z964 u81 81)⟩,(R (R Z2134 u97 97) u106 106),Z3221⟩,⟨⟨(R u65 Z233 65),Z6000,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1248,(R (R Z7513 u24 24) u88 88),Z1248,Z1248⟩,(R u113 Z2531 113),Z3452⟩,⟨⟨(R u15 Z524 15),(R (R Z6364 u24 24) u88 88),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1447,Z7761,Z1447,Z1447⟩,(R u56 Z2764 56),Z3704⟩,⟨⟨Z690,Z6660,Z690,Z690⟩,(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),Z3068,Z4920⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5509 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1010 82),Z7134,(R u82 Z1010 82),(R u82 Z1010 82)⟩,Z2240,(R u127 Z3254 127)⟩,⟨⟨(R u102 Z293 102),Z6090,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1343,(R (R Z7531 u24 24) u88 88),Z1343,Z1343⟩,(R u113 (R u82 Z2576 82) 113),Z3522⟩,⟨⟨Z580,(R (R Z6396 u24 24) u88 88),Z580,Z580⟩,Z1497,(R u49 Z2917 49),Z3765⟩,⟨⟨Z716,(R (R Z6734 u24 24) u88 88),Z716,Z716⟩,(R u104 (R u100 Z1849 100) 104),Z3109,Z5001⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5632 u42 42) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1064,(R (R Z7399 u24 24) u88 88),Z1064,Z1064⟩,Z2326,Z3320⟩,⟨⟨(R u1 Z424 1),(R (R Z6238 u24 24) u88 88),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1390,(R (R Z7557 u24 24) u88 88),Z1390,Z1390⟩,Z2645,Z3589⟩,⟨⟨Z607,Z6474,Z607,Z607⟩,Z1534,Z2961,Z3823⟩,⟨⟨(R u79 Z749 79),Z6824,(R u79 Z749 79),(R u79 Z749 79)⟩,(R u39 Z1885 39),(R u63 Z3137 63),(R (R Z5102 u26 26) u90 90)⟩⟩,⟨⟨⟨Z181,Z5930,Z181,Z181⟩,⟨(R u82 Z1119 82),(R (R Z7496 u24 24) u88 88),(R u82 Z1119 82),(R u82 Z1119 82)⟩,(R u127 (R u79 Z2443 79) 127),Z3378⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z6310,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1425,Z7642,Z1425,Z1425⟩,(R u49 Z2707 49),Z3641⟩,⟨⟨(R u15 Z634 15),Z6562,(R u15 Z634 15),(R u15 Z634 15)⟩,(R u127 (R u79 Z1589 79) 127),(R (R Z3017 u90 90) u106 106),Z3866⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R (R Z6953 u24 24) u88 88),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,(R u104 (R u102 Z1965 102) 104),Z3195,(R (R Z5208 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5340,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u81 81),(R (R Z7083 u24 24) u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,Z2192,Z3225⟩,⟨⟨Z244,Z6024,Z244,Z244⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z7518 u24 24) u88 88),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,(R u49 Z2542 49),Z3463⟩,⟨⟨(R u79 Z544 79),(R (R Z6372 u24 24) u88 88),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1456,Z7846,Z1456,Z1456⟩,(R u102 Z2787 102),Z3726⟩,⟨⟨Z702,Z6684,Z702,Z702⟩,(R (R (R Z1737 u33 33) u38 38) u42 42),Z3080,(R (R Z4938 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5520 u26 26) u90 90),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1023,(R (R Z7308 u24 24) u88 88),Z1023,Z1023⟩,(R u48 Z2249 48),(R u127 Z3258 127)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6108,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1363,(R (R Z7537 u24 24) u88 88),Z1363,Z1363⟩,(R u49 Z2597 49),Z3538⟩,⟨⟨(R Z588 u16 16),Z6410,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1503,(R u49 Z2929 49),Z3773⟩,⟨⟨Z720,(R (R Z6793 u24 24) u88 88),Z720,Z720⟩,(R u104 (R u100 Z1855 100) 104),Z3113,(R (R Z5036 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5736 u42 42) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1074 u81 81),(R (R Z7403 u24 24) u88 88),(R Z1074 u81 81),(R Z1074 u81 81)⟩,Z2347,Z3325⟩,⟨⟨(R u65 Z440 65),Z6256,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1399,(R (R Z7561 u24 24) u88 88),Z1399,Z1399⟩,(R u56 Z2658 56),Z3604⟩,⟨⟨Z612,Z6492,Z612,Z612⟩,Z1541,(R Z2987 u26 26),Z3830⟩,⟨⟨(R u79 Z753 79),Z6879,(R u79 Z753 79),(R u79 Z753 79)⟩,(R u102 Z1907 102),(R u127 Z3152 127),(R (R Z5114 u26 26) u90 90)⟩⟩,⟨⟨⟨Z194,Z5956,Z194,Z194⟩,⟨Z1129,(R (R Z7500 u24 24) u88 88),Z1129,Z1129⟩,(R (R u48 (R (R (R Z2479 u16 16) u40 40) u47 47) 48) u64 64),Z3395⟩,⟨⟨Z486,Z6336,Z486,Z486⟩,⟨Z1429,Z7679,Z1429,Z1429⟩,(R u113 Z2727 113),Z3661⟩,⟨⟨(R u79 Z648 79),Z6572,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1606,(R u63 Z3025 63),Z3878⟩,⟨⟨Z922,(R (R Z6957 u24 24) u88 88),Z922,Z922⟩,(R u102 Z1975 102),(R Z3200 u64 64),(R (R (R (R Z5228 u26 26) u42 42) u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5401 u42 42) u106 106),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z980,(R (R Z7089 u24 24) u88 88),Z980,Z980⟩,Z2204,Z3229⟩,⟨⟨(R u8 Z258 8),(R (R Z6046 u24 24) u88 88),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1277,(R (R Z7522 u24 24) u88 88),Z1277,Z1277⟩,(R u49 Z2547 49),Z3498⟩,⟨⟨(R u79 Z555 79),(R (R Z6384 u24 24) u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1479,(R u102 Z2799 102),Z3756⟩,⟨⟨Z707,Z6702,Z707,Z707⟩,(R u39 Z1783 39),Z3091,(R (R Z4968 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5535 u26 26) u42 42) u90 90) u106 106),Z88,Z88⟩,⟨(R Z1049 u17 17),(R (R Z7314 u24 24) u88 88),(R Z1049 u17 17),(R Z1049 u17 17)⟩,(R u100 Z2276 100),(R u127 Z3262 127)⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z6124,(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨Z1370,(R (R Z7543 u24 24) u88 88),Z1370,Z1370⟩,(R u113 Z2622 113),Z3557⟩,⟨⟨Z595,Z6432,Z595,Z595⟩,Z1514,(R u113 Z2943 113),Z3795⟩,⟨⟨(R (R (R u15 (R Z741 u7 7) 15) u16 16) u47 47),(R (R Z6797 u24 24) u88 88),(R (R (R u15 (R Z741 u7 7) 15) u16 16) u47 47),(R (R (R u15 (R Z741 u7 7) 15) u16 16) u47 47)⟩,(R u100 Z1859 100),Z3120,(R (R Z5059 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5842 u42 42) u106 106),Z141,Z141⟩,⟨Z1085,(R (R Z7409 u24 24) u88 88),Z1085,Z1085⟩,Z2358,Z3352⟩,⟨⟨(R u65 Z449 65),Z6276,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1403,(R (R Z7565 u24 24) u88 88),Z1403,Z1403⟩,Z2682,Z3618⟩,⟨⟨Z616,Z6528,Z616,Z616⟩,(R Z1548 u90 90),(R (R Z2991 u26 26) u42 42),Z3847⟩,⟨⟨(R u79 Z787 79),(R (R Z6918 u24 24) u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,(R u104 (R u102 Z1953 102) 104),(R u127 Z3163 127),(R (R Z5141 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5973 u24 24) u88 88),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1168,(R (R Z7504 u24 24) u88 88),Z1168,Z1168⟩,(R u49 Z2514 49),Z3413⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z6350 u24 24) u88 88),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1439,Z7685,Z1439,Z1439⟩,(R u113 Z2739 113),Z3670⟩,⟨⟨(R u79 Z659 79),Z6596,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1644,(R u127 Z3049 127),Z3883⟩,⟨⟨(R Z940 u17 17),Z6969,(R Z940 u17 17),(R Z940 u17 17)⟩,Z2102,Z3210,(R (R Z5261 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5296 u42 42) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z951,Z7029,Z951,Z951⟩,(R (R Z2130 u97 97) u106 106),Z3218⟩,⟨⟨(R u65 Z226 65),Z5988,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1179 u88 88),(R (R Z7510 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2526 113),Z3434⟩,⟨⟨(R u15 Z517 15),(R (R Z6358 u24 24) u88 88),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1444 u90 90),Z7742,(R Z1444 u90 90),(R Z1444 u90 90)⟩,Z2753,Z3697⟩,⟨⟨Z678,Z6624,Z678,Z678⟩,(R Z1656 u88 88),(R u127 Z3061 127),Z4909⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5424 u26 26) u42 42) u90 90) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,(R (R Z7094 u24 24) u88 88),Z1004,Z1004⟩,Z2236,(R u127 Z3251 127)⟩,⟨⟨(R u102 Z283 102),Z6080,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z7528 u24 24) u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,(R u113 Z2572 113),Z3517⟩,⟨⟨Z568,(R (R Z6392 u24 24) u88 88),Z568,Z568⟩,Z1494,(R (R u56 (R (R (R Z2883 u24 24) u40 40) u55 55) 56) u64 64),Z3762⟩,⟨⟨Z713,Z6719,Z713,Z713⟩,(R u100 Z1846 100),Z3101,(R (R Z4978 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z5570 u26 26) u42 42) u90 90) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1058,(R (R Z7319 u24 24) u88 88),Z1058,Z1058⟩,Z2295,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨(R u1 Z415 1),Z6164,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1382,(R (R Z7554 u24 24) u88 88),Z1382,Z1382⟩,(R u113 Z2634 113),Z3578⟩,⟨⟨Z604,Z6456,Z604,Z604⟩,Z1528,(R u113 Z2955 113),Z3813⟩,⟨⟨(R u79 Z746 79),(R (R Z6803 u24 24) u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u100 Z1864 100),(R u63 Z3125 63),(R (R Z5074 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5902,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u82 Z1109 82),(R (R Z7491 u24 24) u88 88),(R u82 Z1109 82),(R u82 Z1109 82)⟩,Z2384,Z3372⟩,⟨⟨Z470,(R (R Z6296 u24 24) u88 88),Z470,Z470⟩,⟨Z1414,Z7628,Z1414,Z1414⟩,(R Z2695 u120 120),Z3635⟩,⟨⟨(R u15 Z621 15),Z6552,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u63 (R u15 Z1569 15) 63),(R (R Z3014 u90 90) u106 106),Z3861⟩,⟨⟨(R u82 Z906 82),(R (R Z6949 u24 24) u88 88),(R u82 Z906 82),(R u82 Z906 82)⟩,(R u104 (R u102 Z1962 102) 104),Z3182,(R (R Z5177 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5329 u26 26) u90 90),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z965 u81 81),(R (R Z7054 u24 24) u88 88),(R Z965 u81 81),(R Z965 u81 81)⟩,(R Z2135 u97 97),Z3222⟩,⟨⟨(R u65 Z237 65),Z6008,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1251,(R (R Z7514 u24 24) u88 88),Z1251,Z1251⟩,(R u113 Z2534 113),Z3455⟩,⟨⟨(R u15 Z531 15),(R (R Z6366 u24 24) u88 88),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,Z7766,Z1452,Z1452⟩,(R u56 Z2766 56),Z3706⟩,⟨⟨Z691,Z6668,Z691,Z691⟩,(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),Z3071,(R (R Z4923 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5510 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1011 82),Z7150,(R u82 Z1011 82),(R u82 Z1011 82)⟩,Z2241,(R u127 Z3255 127)⟩,⟨⟨(R Z294 u72 72),Z6096,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1349,(R (R Z7534 u24 24) u88 88),Z1349,Z1349⟩,(R u113 (R u82 Z2577 82) 113),Z3524⟩,⟨⟨Z581,(R (R Z6397 u24 24) u88 88),Z581,Z581⟩,Z1499,(R u49 Z2920 49),Z3767⟩,⟨⟨Z717,(R (R Z6765 u24 24) u88 88),Z717,Z717⟩,(R u104 (R u100 Z1850 100) 104),Z3110,(R (R Z5005 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5692 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1070 u81 81),(R (R Z7400 u24 24) u88 88),(R Z1070 u81 81),(R Z1070 u81 81)⟩,Z2342,Z3321⟩,⟨⟨(R u1 Z426 1),(R (R Z6240 u24 24) u88 88),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,(R (R Z7558 u24 24) u88 88),Z1392,Z1392⟩,Z2647,Z3591⟩,⟨⟨Z608,Z6476,Z608,Z608⟩,Z1535,Z2965,Z3826⟩,⟨⟨(R u79 Z750 79),Z6846,(R u79 Z750 79),(R u79 Z750 79)⟩,(R (R Z1896 u33 33) u38 38),(R u63 Z3138 63),(R (R Z5103 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z5934,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u82 Z1120 82),(R (R Z7497 u24 24) u88 88),(R u82 Z1120 82),(R u82 Z1120 82)⟩,(R u127 (R u79 Z2446 79) 127),Z3380⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z6312,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1426,Z7655,Z1426,Z1426⟩,(R u49 Z2717 49),Z3642⟩,⟨⟨(R u79 Z645 79),Z6564,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u127 (R u79 Z1595 79) 127),Z3018,Z3868⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z6954 u24 24) u88 88),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,(R u104 (R u102 Z1966 102) 104),Z3196,(R (R Z5222 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5341,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R Z7084 u24 24) u88 88),Z970,Z970⟩,Z2193,Z3226⟩,⟨⟨Z247,Z6028,Z247,Z247⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z7519 u24 24) u88 88),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,(R u49 Z2543 49),Z3464⟩,⟨⟨(R u79 Z545 79),(R (R Z6378 u24 24) u88 88),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1470,Z7848,Z1470,Z1470⟩,(R u102 Z2789 102),Z3729⟩,⟨⟨Z703,Z6688,Z703,Z703⟩,(R u102 (R u100 Z1750 100) 102),Z3085,(R (R Z4952 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z5521 u26 26) u90 90),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1025,(R (R Z7309 u24 24) u88 88),Z1025,Z1025⟩,Z2252,(R u127 Z3259 127)⟩,⟨⟨(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40),Z6112,(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40),(R (R (R u8 (R Z375 u7 7) 8) u16 16) u40 40)⟩,⟨Z1364,(R (R Z7538 u24 24) u88 88),Z1364,Z1364⟩,(R u49 Z2598 49),Z3542⟩,⟨⟨(R Z590 u16 16),Z6416,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1504,(R u49 Z2930 49),Z3774⟩,⟨⟨Z721,(R (R Z6794 u24 24) u88 88),Z721,Z721⟩,(R u104 (R u100 Z1856 100) 104),Z3117,(R (R Z5037 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5737 u42 42) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1075 u81 81),(R (R Z7406 u24 24) u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2348,Z3326⟩,⟨⟨(R u65 Z441 65),Z6260,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,(R (R Z7562 u24 24) u88 88),Z1400,Z1400⟩,(R u56 Z2665 56),Z3613⟩,⟨⟨Z613,Z6496,Z613,Z613⟩,Z1542,(R (R Z2988 u26 26) u42 42),Z3831⟩,⟨⟨(R u79 Z755 79),(R (R Z6887 u24 24) u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,(R (R Z1923 u97 97) u103 103),(R u127 Z3153 127),Z5116⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5960,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R (R Z1153 u7 7) u24 24) u55 55),(R (R Z7501 u24 24) u88 88),(R (R (R Z1153 u7 7) u24 24) u55 55),(R (R (R Z1153 u7 7) u24 24) u55 55)⟩,(R u49 Z2509 49),Z3397⟩,⟨⟨Z496,Z6338,Z496,Z496⟩,⟨Z1430,Z7680,Z1430,Z1430⟩,(R u113 Z2731 113),Z3665⟩,⟨⟨(R u79 Z656 79),Z6580,(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R Z1627 u16 16) u24 24),(R u63 Z3031 63),Z3879⟩,⟨⟨Z924,(R (R Z6958 u24 24) u88 88),Z924,Z924⟩,(R (R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47) u55 55),(R Z3201 u64 64),(R (R Z5230 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5402 u42 42) u106 106),Z35,Z35⟩,⟨Z990,(R (R Z7090 u24 24) u88 88),Z990,Z990⟩,(R Z2212 u47 47),(R (R u63 (R (R Z3247 u47 47) u55 55) 63) u64 64)⟩,⟨⟨(R u8 Z261 8),(R (R Z6048 u24 24) u88 88),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1280,(R (R Z7523 u24 24) u88 88),Z1280,Z1280⟩,(R u49 Z2549 49),Z3500⟩,⟨⟨(R u79 Z556 79),(R (R Z6386 u24 24) u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1480,(R Z2801 u120 120),Z3758⟩,⟨⟨Z708,Z6706,Z708,Z708⟩,(R (R Z1789 u33 33) u36 36),(R Z3094 u64 64),(R (R (R (R Z4972 u26 26) u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5540 u26 26) u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1051,(R (R Z7315 u24 24) u88 88),Z1051,Z1051⟩,(R u100 Z2277 100),(R u127 Z3263 127)⟩,⟨⟨Z406,Z6132,Z406,Z406⟩,⟨Z1371,(R (R Z7544 u24 24) u88 88),Z1371,Z1371⟩,(R u113 Z2623 113),Z3559⟩,⟨⟨Z599,Z6436,Z599,Z599⟩,Z1515,(R u113 Z2946 113),Z3799⟩,⟨⟨(R u79 Z742 79),(R (R Z6798 u24 24) u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,(R u100 Z1860 100),Z3121,Z5060⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z5845 u42 42) u106 106),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1086,(R (R Z7410 u24 24) u88 88),Z1086,Z1086⟩,(R u48 Z2364 48),Z3353⟩,⟨⟨(R u65 Z450 65),Z6280,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1404,(R (R Z7566 u24 24) u88 88),Z1404,Z1404⟩,(R u100 Z2683 100),Z3619⟩,⟨⟨Z617,Z6532,Z617,Z617⟩,(R Z1549 u90 90),Z2992,Z3848⟩,⟨⟨(R u79 Z790 79),(R (R Z6932 u24 24) u88 88),(R u79 Z790 79),(R u79 Z790 79)⟩,(R u104 (R u102 Z1954 102) 104),(R u127 Z3164 127),Z5146⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z5974 u24 24) u88 88),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1171,(R (R Z7506 u24 24) u88 88),Z1171,Z1171⟩,(R u49 Z2515 49),Z3415⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z6352 u24 24) u88 88),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1440,Z7687,Z1440,Z1440⟩,(R u113 Z2743 113),Z3680⟩,⟨⟨(R u79 Z660 79),Z6600,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1645,(R u127 Z3050 127),Z3884⟩,⟨⟨(R Z941 u17 17),Z6977,(R Z941 u17 17),(R Z941 u17 17)⟩,(R (R Z2105 u33 33) u42 42),Z3212,Z5266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5297 u42 42) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z952,Z7032,Z952,Z952⟩,(R (R Z2131 u97 97) u106 106),Z3219⟩,⟨⟨(R u65 Z227 65),Z5992,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1180 u88 88),(R (R Z7511 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2527 113),Z3436⟩,⟨⟨(R u15 Z518 15),(R (R Z6360 u24 24) u88 88),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1445,Z7746,Z1445,Z1445⟩,(R u56 Z2755 56),Z3701⟩,⟨⟨Z688,Z6628,Z688,Z688⟩,(R Z1657 u88 88),(R u127 Z3062 127),Z4910⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5430 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1005,Z7097,Z1005,Z1005⟩,Z2237,(R u127 Z3252 127)⟩,⟨⟨Z290,Z6084,Z290,Z290⟩,⟨(R Z1287 u81 81),(R (R Z7529 u24 24) u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u113 (R u82 Z2574 82) 113),Z3519⟩,⟨⟨Z573,(R (R Z6393 u24 24) u88 88),Z573,Z573⟩,Z1495,(R (R u56 (R (R (R Z2884 u24 24) u40 40) u55 55) 56) u64 64),Z3763⟩,⟨⟨Z714,Z6721,Z714,Z714⟩,(R u100 Z1847 100),Z3106,Z4989⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5571 u26 26) u42 42) u90 90) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1059,Z7353,Z1059,Z1059⟩,Z2300,Z3317⟩,⟨⟨(R u1 Z421 1),Z6168,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1388,(R (R Z7555 u24 24) u88 88),Z1388,Z1388⟩,(R u113 Z2635 113),Z3581⟩,⟨⟨Z605,Z6460,Z605,Z605⟩,Z1529,(R u113 Z2956 113),Z3816⟩,⟨⟨(R u79 Z747 79),(R (R Z6804 u24 24) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u100 Z1868 100),(R u63 Z3127 63),Z5087⟩⟩,⟨⟨⟨Z175,Z5918,Z175,Z175⟩,⟨Z1110,(R (R Z7492 u24 24) u88 88),Z1110,Z1110⟩,(R u102 Z2394 102),Z3373⟩,⟨⟨(R Z480 u26 26),Z6304,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1415 u26 26),Z7639,(R Z1415 u26 26),(R Z1415 u26 26)⟩,Z2700,Z3637⟩,⟨⟨(R u15 Z622 15),Z6556,(R u15 Z622 15),(R u15 Z622 15)⟩,(R u63 (R u15 Z1572 15) 63),(R (R Z3015 u90 90) u106 106),Z3863⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R Z6950 u24 24) u88 88),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,(R u104 (R u102 Z1963 102) 104),Z3185,(R (R Z5194 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5333 u26 26) u42 42) u90 90) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u81 81),(R (R Z7068 u24 24) u88 88),(R Z966 u81 81),(R Z966 u81 81)⟩,Z2189,Z3223⟩,⟨⟨(R u65 Z238 65),Z6012,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1254,(R (R Z7516 u24 24) u88 88),Z1254,Z1254⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3458⟩,⟨⟨(R u79 Z539 79),(R (R Z6368 u24 24) u88 88),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1454,Z7767,Z1454,Z1454⟩,(R u56 Z2768 56),Z3719⟩,⟨⟨(R Z694 u16 16),Z6672,(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R (R Z1735 u33 33) u36 36) u38 38),Z3073,Z4924⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R (R Z5514 u26 26) u42 42) u90 90) u106 106),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1012 82),(R (R Z7293 u24 24) u88 88),(R u82 Z1012 82),(R u82 Z1012 82)⟩,Z2242,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z340 79),Z6098,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1350,(R (R Z7535 u24 24) u88 88),Z1350,Z1350⟩,Z2594,Z3525⟩,⟨⟨Z585,(R (R Z6398 u24 24) u88 88),Z585,Z585⟩,Z1500,(R u49 Z2921 49),Z3769⟩,⟨⟨Z718,(R (R Z6779 u24 24) u88 88),Z718,Z718⟩,(R u104 (R u100 Z1851 100) 104),Z3111,Z5010⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5732 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1071 u81 81),(R (R Z7401 u24 24) u88 88),(R Z1071 u81 81),(R Z1071 u81 81)⟩,Z2344,Z3323⟩,⟨⟨(R u65 Z434 65),Z6244,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,(R (R Z7559 u24 24) u88 88),Z1393,Z1393⟩,(R u56 Z2652 56),Z3595⟩,⟨⟨Z610,Z6482,Z610,Z610⟩,Z1536,Z2966,Z3828⟩,⟨⟨(R u79 Z751 79),Z6861,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u102 Z1905 102),(R u63 Z3140 63),(R (R Z5104 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5950,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u82 Z1121 82),(R (R Z7498 u24 24) u88 88),(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64),Z3392⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z6326,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1427,Z7662,Z1427,Z1427⟩,(R u49 Z2719 49),Z3645⟩,⟨⟨(R u79 Z646 79),Z6566,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u127 (R u79 Z1598 79) 127),(R u63 Z3019 63),Z3874⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R Z6955 u24 24) u88 88),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,(R u102 Z1967 102),Z3197,(R (R Z5223 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5397 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z978,(R (R Z7085 u24 24) u88 88),Z978,Z978⟩,Z2198,Z3227⟩,⟨⟨(R u8 Z249 8),Z6042,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1273,(R (R Z7520 u24 24) u88 88),Z1273,Z1273⟩,(R u49 Z2544 49),Z3465⟩,⟨⟨(R u79 Z550 79),(R (R Z6380 u24 24) u88 88),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,Z7852,Z1471,Z1471⟩,(R u102 Z2796 102),Z3745⟩,⟨⟨Z704,Z6696,Z704,Z704⟩,(R u102 (R u100 Z1751 100) 102),Z3086,(R (R Z4966 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5525 u26 26) u42 42) u90 90) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1046 u17 17),(R (R Z7310 u24 24) u88 88),(R Z1046 u17 17),(R Z1046 u17 17)⟩,(R u48 Z2261 48),(R u127 Z3260 127)⟩,⟨⟨(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40),(R (R Z6114 u24 24) u88 88),(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40),(R (R (R (R u8 (R Z377 u7 7) 8) u16 16) u24 24) u40 40)⟩,⟨Z1366,(R (R Z7541 u24 24) u88 88),Z1366,Z1366⟩,(R u49 Z2610 49),Z3543⟩,⟨⟨Z593,Z6420,Z593,Z593⟩,Z1509,(R u49 Z2932 49),Z3793⟩,⟨⟨Z722,(R (R Z6795 u24 24) u88 88),Z722,Z722⟩,(R u104 (R u100 Z1857 100) 104),Z3118,(R (R Z5040 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5838 u42 42) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1076,(R (R Z7407 u24 24) u88 88),Z1076,Z1076⟩,(R u48 Z2351 48),Z3327⟩,⟨⟨(R u65 Z446 65),Z6264,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R (R Z7563 u24 24) u88 88),Z1401,Z1401⟩,(R Z2671 u36 36),Z3614⟩,⟨⟨Z614,Z6520,Z614,Z614⟩,Z1546,(R (R Z2989 u26 26) u42 42),Z3832⟩,⟨⟨(R u79 Z757 79),Z6888,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u104 (R u102 Z1951 102) 104),(R u127 Z3154 127),(R (R Z5120 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5968,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1154 u7 7) u24 24) u55 55),(R (R Z7502 u24 24) u88 88),(R (R (R Z1154 u7 7) u24 24) u55 55),(R (R (R Z1154 u7 7) u24 24) u55 55)⟩,(R u49 Z2510 49),Z3399⟩,⟨⟨(R Z506 u90 90),Z6344,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1437,Z7683,Z1437,Z1437⟩,(R u113 Z2733 113),Z3666⟩,⟨⟨(R u79 Z657 79),Z6584,(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u63 Z3037 63),Z3880⟩,⟨⟨Z935,Z6961,Z935,Z935⟩,(R (R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47) u55 55),Z3208,(R (R Z5234 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5411,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z998 82),(R (R Z7091 u24 24) u88 88),(R u82 Z998 82),(R u82 Z998 82)⟩,(R Z2214 u47 47),(R u127 Z3248 127)⟩,⟨⟨(R Z272 u38 38),Z6054,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z7525 u24 24) u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,(R u113 Z2568 113),Z3501⟩,⟨⟨(R u79 Z557 79),(R (R Z6388 u24 24) u88 88),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1481,(R u127 Z2847 127),Z3759⟩,⟨⟨Z709,Z6710,Z709,Z709⟩,(R u100 Z1799 100),(R Z3096 u64 64),(R (R Z4973 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5541 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1052,(R (R Z7316 u24 24) u88 88),Z1052,Z1052⟩,Z2278,(R u127 Z3291 127)⟩,⟨⟨(R u1 Z408 1),Z6136,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1375,(R (R Z7545 u24 24) u88 88),Z1375,Z1375⟩,(R u113 Z2624 113),Z3560⟩,⟨⟨Z601,Z6438,Z601,Z601⟩,Z1516,(R u113 Z2947 113),Z3800⟩,⟨⟨(R u79 Z743 79),(R (R Z6800 u24 24) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u104 (R u100 Z1861 100) 104),Z3122,Z5062⟩⟩,⟨⟨⟨(R u8 Z147 8),(R (R Z5846 u42 42) u106 106),(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1096,Z7445,Z1096,Z1096⟩,(R (R Z2373 u38 38) u42 42),Z3355⟩,⟨⟨(R u65 Z452 65),Z6288,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1411,Z7578,Z1411,Z1411⟩,(R u100 Z2687 100),Z3620⟩,⟨⟨Z618,Z6536,Z618,Z618⟩,(R Z1551 u90 90),Z3002,Z3854⟩,⟨⟨(R (R Z810 u72 72) u112 112),(R (R Z6946 u24 24) u88 88),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,(R u102 Z1955 102),(R u127 Z3165 127),(R (R Z5172 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5976 u24 24) u88 88),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1174,(R (R Z7507 u24 24) u88 88),Z1174,Z1174⟩,(R u49 Z2518 49),Z3417⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z6353 u24 24) u88 88),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1441 u90 90),Z7689,(R Z1441 u90 90),(R Z1441 u90 90)⟩,(R u113 Z2744 113),Z3684⟩,⟨⟨Z669,Z6608,Z669,Z669⟩,(R Z1653 u88 88),(R u127 Z3051 127),Z3885⟩,⟨⟨Z948,Z6979,Z948,Z948⟩,(R (R Z2107 u33 33) u42 42),Z3214,Z5267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5327 u26 26) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z960,Z7035,Z960,Z960⟩,(R (R Z2133 u97 97) u106 106),Z3220⟩,⟨⟨(R u65 Z232 65),Z5996,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1235,(R (R Z7512 u24 24) u88 88),Z1235,Z1235⟩,(R u113 Z2530 113),Z3451⟩,⟨⟨(R u15 Z519 15),(R (R Z6362 u24 24) u88 88),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1446 u90 90),Z7747,(R Z1446 u90 90),(R Z1446 u90 90)⟩,(R u56 Z2757 56),Z3703⟩,⟨⟨Z689,Z6656,Z689,Z689⟩,Z1712,(R u127 Z3063 127),(R (R Z4914 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5493 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1006,Z7099,Z1006,Z1006⟩,Z2238,(R u127 Z3253 127)⟩,⟨⟨(R u102 Z291 102),Z6088,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1341,(R (R Z7530 u24 24) u88 88),Z1341,Z1341⟩,(R u113 Z2575 113),Z3521⟩,⟨⟨Z579,(R (R Z6394 u24 24) u88 88),Z579,Z579⟩,Z1496,Z2912,Z3764⟩,⟨⟨Z715,Z6729,Z715,Z715⟩,(R u100 Z1848 100),Z3108,Z4991⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5576 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1063,(R (R Z7398 u24 24) u88 88),Z1063,Z1063⟩,Z2312,Z3318⟩,⟨⟨(R u1 Z423 1),(R (R Z6237 u24 24) u88 88),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1389,(R (R Z7556 u24 24) u88 88),Z1389,Z1389⟩,(R u113 Z2636 113),Z3585⟩,⟨⟨Z606,Z6464,Z606,Z606⟩,Z1530,(R u113 Z2958 113),Z3817⟩,⟨⟨(R u79 Z748 79),(R (R Z6805 u24 24) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,Z1871,(R u63 Z3128 63),(R (R Z5088 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u100 Z176 100),Z5922,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1112,(R (R Z7493 u24 24) u88 88),Z1112,Z1112⟩,(R (R Z2397 u106 106) u112 112),Z3375⟩,⟨⟨(R Z481 u42 42),Z6306,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1418 u26 26),Z7641,(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u49 Z2706 49),Z3639⟩,⟨⟨(R u15 Z630 15),Z6558,(R u15 Z630 15),(R u15 Z630 15)⟩,(R u63 (R u15 Z1573 15) 63),(R (R Z3016 u90 90) u106 106),Z3864⟩,⟨⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R Z6951 u24 24) u88 88),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,(R u104 (R u102 Z1964 102) 104),Z3194,(R (R Z5201 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5339 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u81 81),(R (R Z7082 u24 24) u88 88),(R Z967 u81 81),(R Z967 u81 81)⟩,Z2191,Z3224⟩,⟨⟨(R u65 Z239 65),Z6016,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R Z7517 u24 24) u88 88),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,Z2541,Z3460⟩,⟨⟨(R u79 Z543 79),(R (R Z6370 u24 24) u88 88),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1455,Z7768,Z1455,Z1455⟩,(R Z2778 u38 38),Z3722⟩,⟨⟨(R Z695 u16 16),Z6676,(R Z695 u16 16),(R Z695 u16 16)⟩,(R (R (R Z1736 u33 33) u36 36) u42 42),Z3079,(R (R Z4930 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5519 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1021 u88 88),(R (R Z7307 u24 24) u88 88),(R Z1021 u88 88),(R Z1021 u88 88)⟩,(R u48 Z2248 48),(R u127 Z3257 127)⟩,⟨⟨(R u79 Z343 79),Z6100,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1351,(R (R Z7536 u24 24) u88 88),Z1351,Z1351⟩,(R u49 Z2596 49),Z3536⟩,⟨⟨(R Z587 u16 16),(R (R Z6400 u24 24) u88 88),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1502,(R u49 Z2927 49),Z3771⟩,⟨⟨Z719,Z6791,Z719,Z719⟩,(R u100 Z1853 100),Z3112,Z5011⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5733 u42 42) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1072 u81 81),(R (R Z7402 u24 24) u88 88),(R Z1072 u81 81),(R Z1072 u81 81)⟩,Z2345,Z3324⟩,⟨⟨(R u65 Z437 65),Z6248,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R (R Z7560 u24 24) u88 88),Z1394,Z1394⟩,Z2656,Z3596⟩,⟨⟨Z611,Z6488,Z611,Z611⟩,Z1540,(R Z2986 u42 42),Z3829⟩,⟨⟨(R u79 Z752 79),Z6872,(R u79 Z752 79),(R u79 Z752 79)⟩,(R u102 Z1906 102),(R u127 Z3151 127),(R (R (R (R Z5108 u26 26) u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5954,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1126 u88 88),(R (R Z7499 u24 24) u88 88),(R Z1126 u88 88),(R Z1126 u88 88)⟩,(R (R u48 (R (R (R Z2478 u16 16) u40 40) u47 47) 48) u64 64),Z3393⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z6328,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1428,Z7663,Z1428,Z1428⟩,(R Z2724 u55 55),Z3647⟩,⟨⟨(R u79 Z647 79),Z6568,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u127 (R u79 Z1599 79) 127),(R u63 Z3024 63),Z3875⟩,⟨⟨Z917,(R (R Z6956 u24 24) u88 88),Z917,Z917⟩,(R u102 Z1968 102),(R Z3199 u64 64),(R (R Z5224 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5398 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,(R (R Z7086 u24 24) u88 88),Z979,Z979⟩,Z2203,Z3228⟩,⟨⟨(R u8 Z250 8),(R (R Z6045 u24 24) u88 88),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1274,(R (R Z7521 u24 24) u88 88),Z1274,Z1274⟩,(R u49 Z2546 49),Z3467⟩,⟨⟨(R u79 Z551 79),(R (R Z6382 u24 24) u88 88),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1478,(R u102 Z2798 102),Z3746⟩,⟨⟨Z705,Z6700,Z705,Z705⟩,Z1765,Z3087,(R (R Z4967 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z5531 u26 26) u90 90),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1048 u17 17),(R (R Z7311 u24 24) u88 88),(R Z1048 u17 17),(R Z1048 u17 17)⟩,(R (R Z2266 u36 36) u42 42),(R u127 Z3261 127)⟩,⟨⟨(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40),(R (R Z6116 u24 24) u88 88),(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40),(R (R (R (R u8 (R Z378 u7 7) 8) u16 16) u24 24) u40 40)⟩,⟨Z1369,(R (R Z7542 u24 24) u88 88),Z1369,Z1369⟩,(R u113 Z2621 113),Z3553⟩,⟨⟨Z594,Z6428,Z594,Z594⟩,Z1510,(R u113 Z2940 113),Z3794⟩,⟨⟨Z723,(R (R Z6796 u24 24) u88 88),Z723,Z723⟩,(R u100 Z1858 100),Z3119,Z5056⟩⟩,⟨⟨⟨Z139,(R (R Z5841 u42 42) u106 106),Z139,Z139⟩,⟨Z1084,(R (R Z7408 u24 24) u88 88),Z1084,Z1084⟩,(R u48 Z2352 48),Z3351⟩,⟨⟨(R u65 Z447 65),Z6272,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,(R (R Z7564 u24 24) u88 88),Z1402,Z1402⟩,(R u100 Z2681 100),Z3617⟩,⟨⟨Z615,Z6522,Z615,Z615⟩,(R Z1547 u90 90),(R (R Z2990 u26 26) u42 42),Z3842⟩,⟨⟨(R u79 Z785 79),Z6898,(R u79 Z785 79),(R u79 Z785 79)⟩,(R u104 (R u102 Z1952 102) 104),(R u127 Z3162 127),Z5125⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5972,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1167,(R (R Z7503 u24 24) u88 88),Z1167,Z1167⟩,(R u49 Z2511 49),Z3412⟩,⟨⟨(R Z507 u106 106),Z6348,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1438,Z7684,Z1438,Z1438⟩,(R u113 Z2738 113),Z3668⟩,⟨⟨(R u79 Z658 79),Z6588,(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u127 Z3045 127),Z3881⟩,⟨⟨(R Z938 u17 17),Z6968,(R Z938 u17 17),(R Z938 u17 17)⟩,Z2096,Z3209,(R (R Z5251 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5418 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z999 82),(R (R Z7092 u24 24) u88 88),(R u82 Z999 82),(R u82 Z999 82)⟩,Z2217,(R u127 Z3249 127)⟩,⟨⟨Z281,Z6062,Z281,Z281⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z7526 u24 24) u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,(R u113 Z2569 113),Z3503⟩,⟨⟨Z565,(R (R Z6389 u24 24) u88 88),Z565,Z565⟩,Z1482,(R u127 Z2850 127),Z3760⟩,⟨⟨Z710,Z6712,Z710,Z710⟩,(R (R Z1817 u97 97) u103 103),Z3099,(R (R Z4974 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z5566 u26 26) u42 42) u90 90) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1053,(R (R Z7317 u24 24) u88 88),Z1053,Z1053⟩,(R u100 Z2288 100),(R u127 Z3294 127)⟩,⟨⟨(R u1 Z411 1),Z6152,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1376,(R (R Z7552 u24 24) u88 88),Z1376,Z1376⟩,(R u113 Z2632 113),Z3561⟩,⟨⟨Z602,Z6448,Z602,Z602⟩,Z1520,(R u113 Z2952 113),Z3808⟩,⟨⟨(R u79 Z744 79),(R (R Z6801 u24 24) u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u104 (R u100 Z1862 100) 104),Z3123,(R (R Z5066 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R Z5852 u42 42) u106 106),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u82 Z1107 82),(R (R Z7489 u24 24) u88 88),(R u82 Z1107 82),(R u82 Z1107 82)⟩,(R u102 Z2382 102),Z3357⟩,⟨⟨Z455,Z6292,Z455,Z455⟩,⟨Z1412,Z7586,Z1412,Z1412⟩,Z2688,Z3632⟩,⟨⟨(R u15 Z619 15),Z6540,(R u15 Z619 15),(R u15 Z619 15)⟩,(R Z1552 u90 90),(R Z3012 u106 106),Z3858⟩,⟨⟨(R u82 Z902 82),(R (R Z6947 u24 24) u88 88),(R u82 Z902 82),(R u82 Z902 82)⟩,(R u102 Z1959 102),(R u127 Z3166 127),(R (R Z5173 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5984,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1176 u88 88),(R (R Z7508 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3418⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z6354 u24 24) u88 88),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1442 u90 90),Z7728,(R Z1442 u90 90),(R Z1442 u90 90)⟩,(R u113 Z2745 113),Z3686⟩,⟨⟨Z671,Z6612,Z671,Z671⟩,(R Z1654 u88 88),(R u127 Z3056 127),Z3886⟩,⟨⟨Z949,Z6990,Z949,Z949⟩,(R (R Z2108 u33 33) u42 42),Z3215,(R (R Z5292 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24634 ok24634)
