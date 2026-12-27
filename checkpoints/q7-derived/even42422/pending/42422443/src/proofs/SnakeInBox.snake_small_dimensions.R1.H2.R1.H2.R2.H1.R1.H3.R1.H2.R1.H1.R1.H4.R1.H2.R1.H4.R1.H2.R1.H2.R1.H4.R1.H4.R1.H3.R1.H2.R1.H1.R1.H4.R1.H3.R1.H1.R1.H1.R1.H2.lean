import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s30400 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293521) (lf 57349) (lf 57349)) (node (lf 2214797329) (lf 105565330604086) (lf 2214797329) (lf 2214797329)) (node (lf 12396716473473078771728) (lf 1004423674591936554) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129722695729) (lf 1062930883168043028) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2885804043) (lf 3506559) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971407) (lf 8855446078252865290324) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798001593970114710) (lf 1004423676336767044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 828753594659766310) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12013707411) (lf 119856968712216) (lf 12013707411) (lf 12013707411)) (node (lf 136351858475160) (lf 1004392886252634124) (lf 136351858475160) (lf 136351858475160)) (node (lf 9298167940976811344028) (lf 1062977062656868447) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1007735) (lf 1099005860212703280) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 1753174) (lf 1269787) (lf 1269787)) (node (lf 1613961) (lf 1062930883168428052) (lf 1613961) (lf 1613961)) (node (lf 16577781959) (lf 8560027917512914272268) (lf 16577781959) (lf 16577781959)) (lf 3440925))) (node (node (node (lf 1409392645) (lf 3539291) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 123159664394326) (lf 1351717) (lf 1351717)) (node (lf 1089988771796639890) (lf 115461539381296) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 8255332435) (lf 9003001981259928535060) (lf 8255332435) (lf 8255332435))) (node (node (lf 237581) (lf 105562780467216) (lf 237581) (lf 237581)) (node (lf 62126769446929) (lf 122606552866852) (lf 62126769446929) (lf 62126769446929)) (node (lf 67626206978131) (lf 990900776048754758) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712114361) (lf 990885382684278826) (lf 16712114361) (lf 16712114361))) (node (node (lf 117108257235091) (lf 8855446045267516456984) (lf 117108257235091) (lf 117108257235091)) (node (lf 16980074653) (lf 909804096918732812) (lf 16980074653) (lf 16980074653)) (node (lf 106390194929471084095471648) (lf 9002641686692668473352) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958079) (lf 1044936275599687736) (lf 1958079) (lf 1958079))) (node (node (lf 15944730714125) (lf 123158187999296) (lf 15944730714125) (lf 15944730714125)) (node (lf 5436432453) (lf 882810541331480612) (lf 5436432453) (lf 5436432453)) (node (lf 1117024664621465828) (lf 1044912086343614476) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375405))) (node (node (node (lf 7231862348606289805445) (lf 3342697) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 126455515504774) (lf 8855365002464456196160) (lf 126455515504774) (lf 126455515504774)) (node (lf 14295916741) (lf 122607492530226) (lf 14295916741) (lf 14295916741)) (node (lf 66528306045013) (lf 90165322580004) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5301985295) (lf 7600923328666862616592) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 860278797419986952) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 1044946171204460618) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 891813885987192880) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282175639) (lf 131951865233436) (lf 12282175639) (lf 12282175639)) (node (lf 35737953509409) (lf 860277698713649172) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876069) (lf 765686706665242632) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 1098987168514834502) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537312397) (lf 131955757547606) (lf 10537312397) (lf 10537312397)) (node (lf 7315628101) (lf 1044940127917113380) (lf 7315628101) (lf 7315628101)) (node (lf 8389533805) (lf 9002902897670079692812) (lf 8389533805) (lf 8389533805)) (lf 3440955))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (node (lf 2885984269) (lf 8265096221399022469198) (lf 2885984269) (lf 2885984269)) (node (lf 134705007206549) (lf 990896933730746424) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023543) (lf 891802891542118436) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849072140) (lf 9150666003643397701648) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651925158) (lf 945860934235734024) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057693) (lf 1044950569250971730) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180253) (lf 990900775847247920) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10330428900450345582600) (lf 9150593952646429409308) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1468229559387799623) (lf 891817739512496148) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 15906676901) (lf 990866690986868744) (lf 15906676901) (lf 15906676901)) (lf 3211529)) (node (node (lf 1826977) (lf 131953073193006) (lf 1826977) (lf 1826977)) (node (lf 131405532684431) (lf 122606687223846) (lf 131405532684431) (lf 131405532684431)) (node (lf 110620845065368920025317422) (lf 8117306064141126238228) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 1106053) (lf 1106053)) (node (lf 6509830161) (lf 116560715481146) (lf 6509830161) (lf 6509830161)) (node (lf 63228026200147) (lf 105015708942384) (lf 63228026200147) (lf 63228026200147)) (node (lf 111225898279995991998988336) (lf 7453313349478921994260) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10403029131) (lf 7084234350616960499728) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260750) (lf 8855419057754612645974) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2040023) (lf 1062957277017636932) (lf 2040023) (lf 2040023)) (node (lf 13872496543863466164280) (lf 1062940778772693030) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013756563) (lf 8265006119719660945432) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 122604942131212) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 1099008059235991647) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 7748515317645549535288) (lf 2105595) (lf 2105595))) (node (node (lf 6107127819) (lf 2031736) (lf 6107127819) (lf 6107127819)) (node (lf 1663051) (lf 1099000914557960212) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044900) (lf 765688905688498188) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 15302172804) (lf 131956428636256) (lf 15302172804) (lf 15302172804)) (node (lf 51132995625029) (lf 122610311200816) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 765702099828031524) (lf 16846332147) (lf 16846332147))) (node (node (lf 702640716170477700) (lf 119856431841296) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1378164161762451474) (lf 122608834625599) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 104576584825608357357895706) (lf 1062958370959122502) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712016057) (lf 828755795293700138) (lf 16712016057) (lf 16712016057))) (node (node (lf 702645114753925252) (lf 113260167282716) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 138551351525532) (lf 945832893937762316) (lf 138551351525532) (lf 138551351525532)) (node (lf 1153045214564941984) (lf 7453151213295266594824) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 909834882237677636) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127537679366701088780) (lf 116562057658446) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 6241738821) (lf 1004411579561197604) (lf 6241738821) (lf 6241738821)) (node (lf 7315742763) (lf 7305739392490930634764) (lf 7315742763) (lf 7315742763)) (lf 3359023))) (node (node (node (lf 2617319431) (lf 3457393) (lf 2617319431) (lf 2617319431)) (node (lf 3959808043) (lf 8043744292016778559552) (lf 3959808043) (lf 3959808043)) (node (lf 134705007206611) (lf 1044940128856637490) (lf 134705007206611) (lf 134705007206611)) (node (lf 13724936101522781798484) (lf 1062939679261065252) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892722831) (lf 8043708236831480463376) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 74773166424072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 1062972121162809418) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 990893079265738800) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 9298023790048298139676) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268019740704) (lf 1004393986301149204) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047258149) (lf 828737101985349640) (lf 7047258149) (lf 7047258149)) (node (lf 17249018049) (lf 9002956974950468698186) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117288054694580748428) (lf 131956428636256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12249052440094292082700) (lf 1062972118612672548) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 139104396091627) (lf 990868890010124300) (lf 139104396091627) (lf 139104396091627)) (lf 3375425))) (node (node (node (lf 1188959098322862084) (lf 3187075) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7315267621) (lf 9150548944137946316878) (lf 7315267621) (lf 7315267621)) (node (lf 65426781003847) (lf 1099000916973879352) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130803) (lf 9002920925262728740900) (lf 16712130803) (lf 16712130803))) (node (node (lf 720655664502898824) (lf 1245208) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 1044940126038065160) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 1098993765584724050) (lf 8389369885) (lf 8389369885)) (node (lf 141304224719069) (lf 1062960569982206000) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 101715094462601) (lf 113261375242286) (lf 101715094462601) (lf 101715094462601)) (node (lf 14430101703) (lf 909808494965243924) (lf 14430101703) (lf 14430101703)) (node (lf 9003074085041038983332) (lf 9003001974662858768392) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375377)) (node (node (lf 1826971) (lf 8043645202929371578414) (lf 1826971) (lf 1826971)) (node (lf 1071978770998018190) (lf 1062972118746890278) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194287) (lf 7748380189865518874644) (lf 16175194287) (lf 16175194287)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 12953329821) (lf 131954281152576) (lf 12953329821) (lf 12953329821)) (node (lf 12470512453668838203410) (lf 122608700391472) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 1153054011731837160) (lf 8117450179329202356244) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13624270987) (lf 85771570872336) (lf 13624270987) (lf 13624270987)) (node (lf 3288719377) (lf 9150593984532266614870) (lf 3288719377) (lf 3288719377)) (node (lf 2040021) (lf 1098986069003329604) (lf 2040021) (lf 2040021)) (node (lf 136905775554745) (lf 1044926379995037734) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 8265069170114444247064) (lf 1220629) (lf 1220629)) (node (lf 12550824091) (lf 1004403881369075724) (lf 12550824091) (lf 12550824091)) (node (lf 778319) (lf 6272523563778688778248) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 9002893914660080746552) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 123157516910646) (lf 12550643867) (lf 12550643867)) (node (lf 12175328519692063694858) (lf 1004396186398179364) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1621361844068098148) (lf 8707628891700623392780) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 8265096208204882935862) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734814781461) (lf 129749620613168) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 8117333094534983532580) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771571798148) (lf 138548129792016) (lf 85771571798148) (lf 85771571798148)) (node (lf 133602945163411) (lf 129755190755423) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439131) (lf 1099000917913403462) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615707) (lf 8707773023381373927466) (lf 8389615707) (lf 8389615707))) (node (node (lf 954848892909928580) (lf 138548935098396) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532543) (lf 1004423672578670604) (lf 532543) (lf 532543)) (node (lf 1594336947366314084) (lf 8707529810309797806088) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 8658034801) (lf 1098986069003206724) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478164982626875768844) (lf 138552290541646) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 6241738765) (lf 105014366961700) (lf 6241738765) (lf 6241738765)) (node (lf 15906726091) (lf 8560117989505461846028) (lf 15906726091) (lf 15906726091)) (lf 3277107))) (node (node (node (lf 4765048839) (lf 3178869) (lf 4765048839) (lf 4765048839)) (node (lf 102266259726474) (lf 8855419045659984740416) (lf 102266259726474) (lf 102266259726474)) (node (lf 14832804037) (lf 1099000916571226162) (lf 14832804037) (lf 14832804037)) (node (lf 139104933028069) (lf 7453313358275015016484) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706439) (lf 7896161305839299887120) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 882780300131205128) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369947) (lf 122609640030288) (lf 8389369947) (lf 8389369947)) (node (lf 70926889558125) (lf 909834881834975280) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1253401) (lf 8043735265026314502172) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 122605479002132) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1062924286098276360) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 1062970465587003472) (lf 3162371) (lf 3162371))) (node (node (lf 221207) (lf 138554572243056) (lf 221207) (lf 221207)) (node (lf 1695823) (lf 1004396186532397094) (lf 1695823) (lf 1695823)) (node (lf 131957302051044) (lf 8707908114877520871436) (lf 131957302051044) (lf 131957302051044)) (lf 3506497))) (node (node (node (lf 9731907719) (lf 3416479) (lf 9731907719) (lf 9731907719)) (node (lf 1351139265060618252) (lf 9150593980134220103758) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 14430134471) (lf 909834889686761540) (lf 14430134471) (lf 14430134471)) (node (lf 16577880279) (lf 1062939679261327396) (lf 16577880279) (lf 16577880279))) (node (node (lf 87970662154376) (lf 123155503644696) (lf 87970662154376) (lf 87970662154376)) (node (lf 66524816023577) (lf 1062972116733624328) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766869) (lf 1044957723861254236) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050845) (lf 129749620490288) (lf 17249050845) (lf 17249050845))) (node (node (lf 10805780629) (lf 131953073193006) (lf 10805780629) (lf 10805780629)) (node (lf 1035945575865442438) (lf 945837291984273428) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7047274567) (lf 8707529812508821061644) (lf 7047274567) (lf 7047274567)) (lf 3277077)) (node (node (lf 1564815) (lf 9298023799943902789678) (lf 1564815) (lf 1564815)) (node (lf 5436465169) (lf 860285396771553322) (lf 5436465169) (lf 5436465169)) (node (lf 16040911023) (lf 9002776801278559600660) (lf 16040911023) (lf 16040911023)) (lf 3391821)))) (node (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 12953329809) (lf 119860995244116) (lf 12953329809) (lf 12953329809)) (node (lf 133605361361107) (lf 5369225264) (lf 133605361361107) (lf 133605361361107)) (node (lf 140753663525096) (lf 1044916484390387732) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1155085) (lf 8264843985735028801552) (lf 1155085) (lf 1155085)) (node (lf 62125695688721) (lf 8855446081551400173658) (lf 62125695688721) (lf 62125695688721)) (node (lf 2039961) (lf 122608834707526) (lf 2039961) (lf 2039961)) (node (lf 17249018101) (lf 882798990016774186) (lf 17249018101) (lf 17249018101))) (node (node (lf 83418980732527781374738436) (lf 8855392002071987912728) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138001260109995) (lf 891817738975625228) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 630578719991365640) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 9002902921859335503928) (lf 2023663) (lf 2023663))) (node (node (lf 12550627467) (lf 113262583201856) (lf 12550627467) (lf 12550627467)) (node (lf 119860593516682) (lf 860285396368900132) (lf 119860593516682) (lf 119860593516682)) (node (lf 136905372803301) (lf 882782497342357516) (lf 136905372803301) (lf 136905372803301)) (lf 3326245))) (node (node (node (lf 13221601413) (lf 3342691) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360903) (lf 8043735281518988918842) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327672045589) (lf 882810542271004722) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 828752495148138532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154255887) (lf 105562780467216) (lf 3154255887) (lf 3154255887)) (node (lf 133053122240658) (lf 666607518017028104) (lf 133053122240658) (lf 133053122240658)) (node (lf 9224371956933029675210) (lf 990902981514461258) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599027) (lf 97861903990832) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 8264925057125391384604) (lf 5838675991) (lf 5838675991)) (node (lf 1581247) (lf 1062972117002059788) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 7453223270889304653832) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 9003002007648207601732) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805813397) (lf 131955623329876) (lf 10805813397) (lf 10805813397)) (node (lf 5436383245) (lf 1004418176631062564) (lf 5436383245) (lf 5436383245)) (node (lf 16846250187) (lf 8117450174931155845132) (lf 16846250187) (lf 16846250187)) (lf 3522871))) (node (node (node (lf 13355786375) (lf 3342709) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064422538) (lf 9150666030031676768320) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14295802005) (lf 1004411580903374904) (lf 14295802005) (lf 14295802005)) (node (lf 1135043461982863572) (lf 7748515306650433257508) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 26939175837705) (lf 8855401004873196158992) (lf 26939175837705) (lf 26939175837705)) (node (lf 100617327796375) (lf 1004411577682149384) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057749) (lf 134155384815696) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025499227553884) (lf 1044942872669356080) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 31338296188949) (lf 8265105201110486532124) (lf 31338296188949) (lf 31338296188949)) (node (lf 15369543813) (lf 1004403881905946644) (lf 15369543813) (lf 15369543813)) (node (lf 15638241477) (lf 909801896888844296) (lf 15638241477) (lf 15638241477)) (lf 3318163)) (node (node (lf 1319067) (lf 113261375242286) (lf 1319067) (lf 1319067)) (node (lf 100949364644900102929432590) (lf 1004403883113906214) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 7231862348601457147924) (lf 1957999) (lf 1957999)) (lf 3195205))) (node (node (node (lf 684626317392527492) (lf 3359103) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 61026049777679) (lf 8265105231896812109908) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430036119) (lf 945863680263340100) (lf 14430036119) (lf 14430036119)) (node (lf 16577650871) (lf 9003001990056021557284) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 100065759117336) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184537) (lf 860268902083624972) (lf 136902151184537) (lf 136902151184537)) (node (lf 139103322218653) (lf 1098999268176199772) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980484317) (lf 1044956066809086000) (lf 16980484317) (lf 16980484317))) (node (node (lf 10805780617) (lf 1523770) (lf 10805780617) (lf 10805780617)) (node (lf 1908935) (lf 1004423673115541524) (lf 1908935) (lf 1908935)) (node (lf 16577798375) (lf 7231862344203410636812) (lf 16577798375) (lf 16577798375)) (lf 3424537)) (node (node (lf 2214830105) (lf 8043735274921919152174) (lf 2214830105) (lf 2214830105)) (node (lf 7584096337) (lf 1004411579963850794) (lf 7584096337) (lf 7584096337)) (node (lf 62129856946281) (lf 81369229557780) (lf 62129856946281) (lf 62129856946281)) (lf 3490127))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 155653) (lf 155653)) (node (lf 4362346521) (lf 116560447045686) (lf 4362346521) (lf 4362346521)) (node (lf 1728595) (lf 1062972119015325738) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 1098959680723877908) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5033385995) (lf 5756068777307456864272) (lf 5033385995) (lf 5033385995)) (node (lf 131403384938639) (lf 9150593983432754987092) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761493) (lf 1044942878508122180) (lf 1761493) (lf 1761493)) (node (lf 66528306077753) (lf 909818389160394790) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161191059) (lf 123155503644696) (lf 14161191059) (lf 14161191059)) (node (lf 1116998273120780440) (lf 1004393985764278284) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1135030266232520860) (lf 1062977070374420584) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007711) (lf 1099008059235991600) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 1785946) (lf 3959660571) (lf 3959660571)) (node (lf 15637979273) (lf 1062972117538930708) (lf 15637979273) (lf 15637979273)) (node (lf 16577781927) (lf 8707601870102859120652) (lf 16577781927) (lf 16577781927)) (lf 3490077))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 160535408844804) (lf 123159932829786) (lf 160535408844804) (lf 160535408844804)) (node (lf 1089990970819895442) (lf 122609640030256) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 8255332403) (lf 8707908119275567382548) (lf 8255332403) (lf 8255332403))) (node (node (lf 86321394720907) (lf 113259361976336) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 105014367084580) (lf 1466419) (lf 1466419)) (node (lf 51133398278171) (lf 1004423676470984774) (lf 51133398278171) (lf 51133398278171)) (node (lf 17249018089) (lf 1044928579018031146) (lf 17249018089) (lf 17249018089))) (node (node (lf 86321931657349) (lf 95667980976156) (lf 86321931657349) (lf 86321931657349)) (node (lf 16980123805) (lf 1004413776973873164) (lf 16980123805) (lf 16980123805)) (node (lf 12987084341976450596896) (lf 6051198663690790535176) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1827007) (lf 1062950674377605176) (lf 1827007) (lf 1827007))) (node (node (lf 51129237069845) (lf 131954281152576) (lf 51129237069845) (lf 51129237069845)) (node (lf 6241787979) (lf 882795693293994020) (lf 6241787979) (lf 6241787979)) (node (lf 1925227) (lf 1062926485121531916) (lf 1925227) (lf 1925227)) (lf 3440941))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (node (lf 126456052375686) (lf 7896161332227578953792) (lf 126456052375686) (lf 126456052375686)) (node (lf 16443416787) (lf 1004418177570586674) (lf 16443416787) (lf 16443416787)) (node (lf 112434676557187077582389332) (lf 945846087204601892) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956875) (lf 8855301925681393827856) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796951) (lf 1004393985495842824) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810525) (lf 1044957722653294666) (lf 1810525) (lf 1810525)) (node (lf 16846315707) (lf 909828284765110320) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429659287) (lf 138548935098396) (lf 14429659287) (lf 14429659287)) (node (lf 11806208975238511067168) (lf 738671709124853780) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7315726437) (lf 7453250292487068925960) (lf 7315726437) (lf 7315726437)) (node (lf 17249050817) (lf 945866977925791818) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572181645) (lf 136353804124246) (lf 121506572181645) (lf 121506572181645)) (node (lf 6241689613) (lf 1044925280483532836) (lf 6241689613) (lf 6241689613)) (node (lf 8389533805) (lf 909804095912099852) (lf 8389533805) (lf 8389533805)) (lf 3506491))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 7315218469) (lf 8855392031758801862734) (lf 7315218469) (lf 7315218469)) (node (lf 134704470204565) (lf 1004423675531460664) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147479) (lf 8117459195324550135844) (lf 8121147479) (lf 8121147479))) (node (node (lf 79724190736521) (lf 7084252369413516525592) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925142) (lf 1004418174752014344) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369941) (lf 1062964968028889170) (lf 8389369941) (lf 8389369941)) (node (lf 16980599021) (lf 1062958370958917680) (lf 16980599021) (lf 16980599021))) (node (node (lf 84122774184073) (lf 1425454) (lf 84122774184073) (lf 84122774184073)) (node (lf 1468220762757849094) (lf 891794096455729172) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16443547845) (lf 1098953083654373384) (lf 16443547845) (lf 16443547845)) (lf 3260681)) (node (node (lf 1269911) (lf 7822239238048180518958) (lf 1269911) (lf 1269911)) (node (lf 1071978770998051014) (lf 1004418176765280294) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194347) (lf 8707601874500905631764) (lf 16175194347) (lf 16175194347)) (lf 3211591)))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 1138821) (lf 1138821)) (node (lf 6510092321) (lf 116561118134336) (lf 6510092321) (lf 6510092321)) (node (lf 12470512453668972429395) (lf 122607894986800) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 132507192107241) (lf 7748461254658811691028) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476770955) (lf 7600743184681767469072) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 9150566962934502342742) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761433) (lf 1062957271447494724) (lf 1761433) (lf 1761433)) (node (lf 13872528070710259417144) (lf 7453367402570055188518) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161240211) (lf 9298023787849274884120) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 860285394758287372) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 794719) (lf 1099008066416705644) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 8117450199120411656248) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 2064508) (lf 6107389979) (lf 6107389979)) (node (lf 6107553867) (lf 860278799299035172) (lf 6107553867) (lf 6107553867)) (node (lf 1621357445551800420) (lf 6789167508031340363788) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3473695))) (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (node (lf 15302172804) (lf 138553498501216) (lf 15302172804) (lf 15302172804)) (node (lf 64327672045651) (lf 127556167467056) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 6789167521225479897124) (lf 16443662547) (lf 16443662547))) (node (node (lf 79174300680324) (lf 123154966773776) (lf 79174300680324) (lf 79174300680324)) (node (lf 1378164162030886930) (lf 111063492976714) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 104576584825607806998102042) (lf 1062972120894373958) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445854497302812360888) (lf 8707691958588081111082) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7822122132367603810436) (lf 116558702215196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 138551351525532) (lf 1004418175020449804) (lf 138551351525532) (lf 138551351525532)) (node (lf 843877) (lf 666607517010395144) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 8117477227315245695044) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478164982626875818004) (lf 119860592590926) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7315480645) (lf 909832139095752740) (lf 7315480645) (lf 7315480645)) (node (lf 7181262891) (lf 7453313345080875483148) (lf 7181262891) (lf 7181262891)) (lf 3408175))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 32438747488267) (lf 8265105220901695832128) (lf 32438747488267) (lf 32438747488267)) (node (lf 121510330785941) (lf 1062954527366152242) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936103172250566740) (lf 1098968476816900132) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11745222795) (lf 8265069165716397735952) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 860288693024784392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 1098989372571549770) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 1044936275599491120) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642887) (lf 7896134290838605381660) (lf 14429642887) (lf 14429642887)) (node (lf 12953526433) (lf 860280997248581652) (lf 12953526433) (lf 12953526433)) (node (lf 7852630117) (lf 909801896485978120) (lf 7852630117) (lf 7852630117)) (node (lf 17248952545) (lf 8707854105766852788298) (lf 17248952545) (lf 17248952545))) (node (node (lf 270363) (lf 136354475212896) (lf 270363) (lf 270363)) (node (lf 12249124504285802479628) (lf 1098983323445657636) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 139104396091621) (lf 1062926485121794060) (lf 139104396091621) (lf 139104396091621)) (lf 3408193))) (node (node (node (lf 1188963496369373188) (lf 3219847) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7315267597) (lf 9298122896727891165262) (lf 7315267597) (lf 7315267597)) (node (lf 47834326425623) (lf 891820491177246788) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 945846087204864036) (lf 16712130791) (lf 16712130791))) (node (node (lf 79724123619464) (lf 105563317338136) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558553) (lf 1044909887320743944) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709890978005) (lf 1099000918718709842) (lf 123709890978005) (lf 123709890978005)) (node (lf 17249050869) (lf 115454224498736) (lf 17249050869) (lf 17249050869))) (node (node (lf 10268893321) (lf 116559910174766) (lf 10268893321) (lf 10268893321)) (node (lf 15503843527) (lf 1004413777510744084) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455)) (lf 3457297)) (node (node (lf 1237135) (lf 8265006131814288850990) (lf 1237135) (lf 1237135)) (node (lf 8781650092016033906830) (lf 1098983323579875366) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 9002758786880050085908) (lf 16040943823) (lf 16040943823)) (lf 3342663)))) (node (node (node (node (lf 1204363) (lf 3473751) (lf 1204363) (lf 1204363)) (node (lf 15100813469) (lf 136352327729216) (lf 15100813469) (lf 15100813469)) (node (lf 12470512453668972421138) (lf 122608834625584) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 132507124990184) (lf 9002893894868871446548) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11476885643) (lf 85771570872336) (lf 11476885643) (lf 11476885643)) (node (lf 7583703087) (lf 9298167937122211463254) (lf 7583703087) (lf 7583703087)) (node (lf 1745049) (lf 1099000917779185732) (lf 1745049) (lf 1745049)) (node (lf 16712130793) (lf 9002956955159259398182) (lf 16712130793) (lf 16712130793))) (node (node (lf 46730922074131) (lf 8855364980474223640600) (lf 46730922074131) (lf 46730922074131)) (node (lf 16845856947) (lf 882810539720867852) (lf 16845856947) (lf 16845856947)) (node (lf 1843423) (lf 630578717843881992) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 891813886658396216) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 131953610063926) (lf 14698127515) (lf 14698127515)) (node (lf 129207314800843) (lf 105014366699556) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803303) (lf 9002776796880513089548) (lf 136905372803303) (lf 136905372803303)) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3162467) (lf 13221568645) (lf 13221568645)) (node (lf 1324114369164197927) (lf 8043744286519220420662) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 64327135158293) (lf 129757338239024) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 8707628904894762926116) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 7084333429808762830864) (lf 1171471) (lf 1171471)) (node (lf 133603213598867) (lf 860264503768612872) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139083) (lf 122609103142986) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 1044928579018293290) (lf 8389615675) (lf 8389615675))) (node (node (lf 954848893111279748) (lf 95667980976156) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 516155) (lf 1044912086343999500) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 9002677715489687502856) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 8117513256112264724548) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361557) (lf 117661971955796) (lf 10537361557) (lf 10537361557)) (node (lf 7315480589) (lf 122606553006116) (lf 7315480589) (lf 7315480589)) (node (lf 15906726059) (lf 8707691942095406694412) (lf 15906726059) (lf 15906726059)) (lf 3359031))) (node (node (node (lf 9597689991) (lf 3195253) (lf 9597689991) (lf 9597689991)) (node (lf 128655344124075) (lf 8855446067257749012544) (lf 128655344124075) (lf 128655344124075)) (node (lf 16443482325) (lf 882810542673657912) (lf 16443482325) (lf 16443482325)) (node (lf 136905641205973) (lf 828752496758816804) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13892968591) (lf 8265096187314162008080) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 1004410478170505224) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869853) (lf 122610311200848) (lf 6241869853) (lf 6241869853)) (node (lf 68727329366109) (lf 107757508788272) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13745439023113) (lf 8265096193911231774748) (lf 13745439023113) (lf 13745439023113)) (node (lf 1459221260487139332) (lf 860285395295158292) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 6778560549) (lf 7453367386077380771848) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 1098999263142838352) (lf 3187075) (lf 3187075))) (node (node (lf 778267) (lf 100067235512366) (lf 778267) (lf 778267)) (node (lf 44535523139655) (lf 122606686961702) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554573168874) (lf 9003074034455920082956) (lf 138554573168874) (lf 138554573168874)) (lf 3522881))) (node (node (node (lf 9731907717) (lf 3441021) (lf 9731907717) (lf 9731907717)) (node (lf 1351139265060569100) (lf 9298167932724164952142) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 16577650899) (lf 909834883244310596) (lf 16577650899) (lf 16577650899)) (node (lf 16577880247) (lf 1098968476817162276) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 131951596797976) (lf 1204243) (lf 1204243)) (node (lf 1405189058732695576) (lf 1098983321566609416) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 121510733455517) (lf 1062970471157170268) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664527069) (lf 134148203872304) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 101715094446217) (lf 136351119769646) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630405) (lf 1004418175557320724) (lf 1630405) (lf 1630405)) (node (lf 7047274535) (lf 6272631652368769122316) (lf 7047274535) (lf 7047274535)) (lf 3293461)) (node (node (lf 1826959) (lf 7822347324439237607470) (lf 1826959) (lf 1826959)) (node (lf 62128917192783) (lf 882810541734133802) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040714415) (lf 801722100888240148) (lf 16040714415) (lf 16040714415)) (lf 3359055)))) (node (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 15100813457) (lf 123159530176596) (lf 15100813457) (lf 15100813457)) (node (lf 133605361377491) (lf 12818448432) (lf 133605361377491) (lf 133605361377491)) (node (lf 1990771) (lf 1062930883168305172) (lf 1990771) (lf 1990771))) (node (node (lf 1946296333) (lf 8855139796094808195088) (lf 1946296333) (lf 1946296333)) (node (lf 4362477585) (lf 9150593986731289870426) (lf 4362477585) (lf 4362477585)) (node (lf 1117015867253227672) (lf 945864786217418822) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 141303956283577) (lf 891806189405732906) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182981044251920580612) (lf 8043744270026546003992) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227823600260169882) (lf 891789698409218060) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 8117197971152999383048) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 909828285167910968) (lf 2023647) (lf 2023647))) (node (node (lf 14698111115) (lf 116561118134336) (lf 14698111115) (lf 14698111115)) (node (lf 128656686538890) (lf 1004400584444756004) (lf 128656686538890) (lf 128656686538890)) (node (lf 16175145189) (lf 909804095509233676) (lf 16175145189) (lf 16175145189)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3178857) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 8265105217603160948794) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135043605) (lf 1004410480989077554) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 882795691481890852) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 116557896908816) (lf 5301739535) (lf 5301739535)) (node (lf 133053390676114) (lf 1004384089891045384) (lf 133053390676114) (lf 133053390676114)) (node (lf 8191345281055680184474) (lf 990902975072010314) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599019) (lf 990889780730806320) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 105563585773596) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 1098983321835044876) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 738665111048454152) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 9003074065242245660740) (lf 8657838145) (lf 8657838145))) (node (node (lf 10805813389) (lf 136353669906516) (lf 10805813389) (lf 10805813389)) (node (lf 7315628113) (lf 990896932388569124) (lf 7315628113) (lf 7315628113)) (node (lf 16846250155) (lf 8707745985290935238668) (lf 16846250155) (lf 16846250155)) (lf 3277113))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 3288686629) (lf 9298239982621621616704) (lf 3288686629) (lf 3288686629)) (node (lf 16443416725) (lf 105015709139000) (lf 16443416725) (lf 16443416725)) (node (lf 1117027414004498644) (lf 8117450188125295378468) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 44531361882121) (lf 8855419019271705673744) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968418983) (lf 909832137216704520) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767837) (lf 990907379560972370) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020102025498824900700) (lf 1062957271447273520) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 31337759285257) (lf 9150548916650155622428) (lf 31337759285257) (lf 31337759285257)) (node (lf 125358554259588) (lf 882810540257738772) (lf 125358554259588) (lf 125358554259588)) (node (lf 15638241445) (lf 7748542312855034740744) (lf 15638241445) (lf 15638241445)) (lf 3326211)) (node (node (lf 1319063) (lf 116559910174766) (lf 1319063) (lf 1319063)) (node (lf 131405532717255) (lf 1004410480183771174) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211023) (lf 7453223277486374420500) (lf 7584211023) (lf 7584211023)) (lf 3260741))) (node (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 8855401042256591503444) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16577650839) (lf 1004418178778546244) (lf 16577650839) (lf 16577650839)) (node (lf 9150697582724241866934) (lf 8707908128071660404772) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 105563317338136) (lf 5570453523) (lf 5570453523)) (node (lf 105565532897432) (lf 1004384090159480844) (lf 105565532897432) (lf 105565532897432)) (node (lf 139103053717661) (lf 1098999263142862940) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131228) (lf 1062970465587003440) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12416458905) (lf 1572928) (lf 12416458905) (lf 12416458905)) (node (lf 1630345) (lf 1044940126843371540) (lf 1630345) (lf 1630345)) (node (lf 15638257831) (lf 7305649320498383061004) (lf 15638257831) (lf 15638257831)) (lf 3490073)) (node (node (lf 2214830097) (lf 8265096203806836424750) (lf 2214830097) (lf 2214830097)) (node (lf 6510223377) (lf 945849386612178986) (lf 6510223377) (lf 6510223377)) (node (lf 62129856913489) (lf 945837291111579668) (lf 62129856913489) (lf 62129856913489)) (lf 3178833))))) (node (node (node (node (node (lf 155655) (lf 3162451) (lf 155655) (lf 155655)) (node (lf 6509830169) (lf 131953610063926) (lf 6509830169) (lf 6509830169)) (node (lf 50033618231379) (lf 1098983323848310826) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129454063665) (lf 7231952420594004721684) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5033517067) (lf 83572547584016) (lf 5033517067) (lf 5033517067)) (node (lf 855780147877691534) (lf 9298167936022699835476) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1843415) (lf 1044942872669577284) (lf 1843415) (lf 1843415)) (node (lf 13872528070710259515496) (lf 91264834207782) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013723795) (lf 131951596797976) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261784) (lf 860280996711710732) (lf 136352328261784) (lf 136352328261784)) (node (lf 1135028616763703452) (lf 1099005865245966440) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 974943) (lf 7453367412465659838520) (lf 974943) (lf 974943))) (node (node (lf 6107144219) (lf 1835104) (lf 6107144219) (lf 6107144219)) (node (lf 1908873) (lf 1098983322371915796) (lf 1908873) (lf 1908873)) (node (lf 15503777959) (lf 9002749775282748817420) (lf 15503777959) (lf 15503777959)) (lf 3522845))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 1351812) (lf 131956025983066) (lf 1351812) (lf 1351812)) (node (lf 1089990970954113170) (lf 120959097602096) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 7718199347) (lf 747687701318516772) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321394720901) (lf 116557896908816) (lf 86321394720901) (lf 86321394720901)) (node (lf 63225878470707) (lf 122606687084582) (lf 63225878470707) (lf 63225878470707)) (node (lf 67626072694811) (lf 1044943978019749958) (lf 67626072694811) (lf 67626072694811)) (node (lf 141303956185273) (lf 1062942977795948586) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 117108525703317) (lf 1277980) (lf 117108525703317) (lf 117108525703317)) (node (lf 12886425756) (lf 122604942393356) (lf 12886425756) (lf 12886425756)) (node (lf 17248821469) (lf 6272559592575707807752) (lf 17248821469) (lf 17248821469)) (node (lf 9445859000902036996286) (lf 9002956965054864048184) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51129505521685) (lf 136352327729216) (lf 51129505521685) (lf 51129505521685)) (node (lf 7315529803) (lf 1004410480049553444) (lf 7315529803) (lf 7315529803)) (node (lf 7449976939) (lf 1098955282677366796) (lf 7449976939) (lf 7449976939)) (lf 3457325))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981531652230) (lf 8855392024062220468288) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14295916693) (lf 990896933328093234) (lf 14295916693) (lf 14295916693)) (node (lf 13724936103172250681444) (lf 990882084149395492) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956871) (lf 7822347307946563190800) (lf 9731956871) (lf 9731956871)) (node (lf 65424633258023) (lf 860280996443275272) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555817045) (lf 1062960575552520266) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250203) (lf 101160438923312) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 8265006121918684200988) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705568800) (lf 1004392886789505044) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852597349) (lf 8117333079141820743688) (lf 7852597349) (lf 7852597349)) (node (lf 17249018097) (lf 990902974870585418) (lf 17249018097) (lf 17249018097))) (node (node (lf 14832345237) (lf 138552827412566) (lf 14832345237) (lf 14832345237)) (node (lf 7315431437) (lf 1062954526426628132) (lf 7315431437) (lf 7315431437)) (node (lf 925805) (lf 8117477196528920117260) (lf 925805) (lf 925805)) (lf 3522875))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315218445) (lf 8043744299713359953998) (lf 7315218445) (lf 7315218445)) (node (lf 9003002017000365523092) (lf 1044940129259290680) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 7748542328248197529636) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520417976457) (lf 8264843990133075312664) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653869361651826838) (lf 990896930509520904) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 1062972121699680338) (lf 6241820701) (lf 6241820701)) (node (lf 16980599005) (lf 111056043720752) (lf 16980599005) (lf 16980599005))) (node (node (lf 101715094462613) (lf 102266258800686) (lf 101715094462613) (lf 101715094462613)) (node (lf 1468229558850871302) (lf 1004411578487455764) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16443547813) (lf 8117513223126915891208) (lf 16443547813) (lf 16443547813)) (lf 3293449)) (node (node (lf 1269903) (lf 7600923345159537033262) (lf 1269903) (lf 1269903)) (node (lf 999912930287337614) (lf 1004423674323501094) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194343) (lf 9002749779680795328532) (lf 16175194343) (lf 16175194343)) (lf 3227975)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 10805813401) (lf 117660629778496) (lf 10805813401) (lf 10805813401)) (node (lf 12470404365078758055954) (lf 107764957872176) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 141303419347177) (lf 9002839851673342902292) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624254603) (lf 8264825971336519286800) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 9298140915524447191126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711868569) (lf 1062972120760156228) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710125199416) (lf 7748515307749944885286) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14161436819) (lf 7822347312344609701912) (lf 14161436819) (lf 14161436819)) (node (lf 11585104751532957843482) (lf 1004400582834143244) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 778331) (lf 5460866824533992112136) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 8560172056890246201400) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 105565330604086) (lf 10537361555) (lf 10537361555)) (node (lf 50033081278475) (lf 1004393987374891044) (lf 50033081278475) (lf 50033081278475)) (node (lf 1621361843598311524) (lf 7231889365801174908940) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 7822257256844736544822) (lf 1368103) (lf 1368103)) (node (lf 51132995624981) (lf 127550328922160) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 7231889378995314442276) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771571798154) (lf 131951059927056) (lf 85771571798154) (lf 85771571798154)) (node (lf 102816619585683) (lf 14965932095) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 1098987173548294214) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615731) (lf 8707746001783609655338) (lf 8389615731) (lf 8389615731))) (node (node (lf 954848893111279762) (lf 123155772080156) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16912957596) (lf 990896930777956364) (lf 16912957596) (lf 16912957596)) (node (lf 942181) (lf 7748299118475156291592) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 8707773037675025088580) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164982626875817996) (lf 123159127523406) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 5033730061) (lf 909817291058266148) (lf 5033730061) (lf 5033730061)) (node (lf 16040960235) (lf 828739302619283468) (lf 16040960235) (lf 16040960235)) (lf 3162419))) (node (node (node (lf 2617368583) (lf 3506545) (lf 2617368583) (lf 2617368583)) (node (lf 102816082649227) (lf 8855401031261475225664) (lf 102816082649227) (lf 102816082649227)) (node (lf 117112149942421) (lf 1062972119552196658) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104933028083) (lf 7231952429390097743908) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706443) (lf 8855364976076177129488) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 1004403881100640264) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869909) (lf 1098989367538212938) (lf 6241869909) (lf 6241869909)) (node (lf 2072701) (lf 1062950674377408560) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 8265069172313467502620) (lf 14429905047) (lf 14429905047)) (node (lf 17248559289) (lf 1004396185324437524) (lf 17248559289) (lf 17248559289)) (node (lf 7315693605) (lf 74772159791112) (lf 7315693605) (lf 7315693605)) (node (lf 17248952513) (lf 990907372917112912) (lf 17248952513) (lf 17248952513))) (node (node (lf 270359) (lf 138553498501216) (lf 270359) (lf 270359)) (node (lf 12249124504285399777292) (lf 1098968476817285156) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1135039063399416036) (lf 9002956940865608237068) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3440961))) (node (node (node (lf 1188963496839159814) (lf 3375485) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 7315169293) (lf 8265123242996786741326) (lf 7315169293) (lf 7315169293)) (node (lf 12618104422856248672278) (lf 891820484734795844) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 990882084149657636) (lf 16712130775) (lf 16712130775))) (node (node (lf 87970662170764) (lf 116558433779736) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524816023607) (lf 1062954524547579912) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218715) (lf 1044956072647655516) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224653533) (lf 120952453726256) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12416393367) (lf 117659421818926) (lf 12416393367) (lf 12416393367)) (node (lf 13893165191) (lf 122605479264276) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 6272559594774731063308) (lf 7449944167) (lf 7449944167)) (lf 3490065)) (node (node (lf 1564823) (lf 8855301942174068244526) (lf 1564823) (lf 1564823)) (node (lf 6510223439) (lf 1099000915765919782) (lf 6510223439) (lf 6510223439)) (node (lf 16040943791) (lf 765693303735009300) (lf 16040943791) (lf 16040943791)) (lf 3162443)))) (node (node (node (node (lf 80273610948740) (lf 3490135) (lf 80273610948740) (lf 80273610948740)) (node (lf 10805780625) (lf 116562057658446) (lf 10805780625) (lf 10805780625)) (node (lf 120410953392339) (lf 111063492804656) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663541484) (lf 891794095449096212) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624369291) (lf 7084252365015470014480) (lf 13624369291) (lf 13624369291)) (node (lf 35737416622097) (lf 9150666042126304673878) (lf 35737416622097) (lf 35737416622097)) (node (lf 2040033) (lf 909835982755938374) (lf 2040033) (lf 2040033)) (node (lf 136905775456441) (lf 801734195516145706) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46731190542357) (lf 7896161310237346398232) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550758555) (lf 882782499154460684) (lf 12550758555) (lf 12550758555)) (node (lf 1827035) (lf 6789032397843495747592) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 7748524324844804292664) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 105565599039546) (lf 12550627475) (lf 12550627475)) (node (lf 120410416439435) (lf 90166329212964) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175145191) (lf 801717702841729036) (lf 16175145191) (lf 16175145191)) (lf 3260709))) (node (node (node (lf 10000375941) (lf 3195235) (lf 10000375941) (lf 10000375941)) (node (lf 1324114368627269638) (lf 8855446061760190873654) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 64327672045637) (lf 134153237332016) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 9002776810074652622884) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973579) (lf 8855220860888101011472) (lf 1140973579) (lf 1140973579)) (node (lf 102266796662930) (lf 630578720997998600) (lf 102266796662930) (lf 102266796662930)) (node (lf 121510733373595) (lf 945866978798223434) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255332411) (lf 1062942977796210730) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237015) (lf 7084333436405832597532) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 1044957718492545036) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 6272631650169745866760) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 9002956971651933814852) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361549) (lf 119860995244116) (lf 10537361549) (lf 10537361549)) (node (lf 6241787973) (lf 945860936114782244) (lf 6241787973) (lf 6241787973)) (node (lf 16040943819) (lf 7453367388276404027404) (lf 16040943819) (lf 16040943819)) (lf 3424567))) (node (node (node (lf 10134560903) (lf 3277173) (lf 10134560903) (lf 10134560903)) (node (lf 128654538793098) (lf 9150593972437638709312) (lf 128654538793098) (lf 128654538793098)) (node (lf 14832803989) (lf 1004410481391730744) (lf 14832803989) (lf 14832803989)) (node (lf 9298276040563618513108) (lf 8117396144929766834212) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7600842263877932630150) (lf 8855391997673941401616) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 891817738707189768) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605853) (lf 127558314950736) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419804) (lf 945863679390810160) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 31337759301653) (lf 8855392004271011168284) (lf 31337759301653) (lf 31337759301653)) (node (lf 15369674949) (lf 1004400583371014164) (lf 15369674949) (lf 15369674949)) (node (lf 15906709733) (lf 7748515291257270468616) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 9003002015344788996178) (lf 3219847) (lf 3219847))) (node (node (lf 778263) (lf 102266258800686) (lf 778263) (lf 778263)) (node (lf 43435743043599) (lf 1004400584578973734) (lf 43435743043599) (lf 43435743043599)) (node (lf 138554371817700) (lf 6272631656766815633428) (lf 138554371817700) (lf 138554371817700)) (lf 3547567))) (node (node (node (lf 10268778629) (lf 3506557) (lf 10268778629) (lf 10268778629)) (node (lf 1433647) (lf 9150666037728258162766) (lf 1433647) (lf 1433647)) (node (lf 14430134423) (lf 1004413780731969604) (lf 14430134423) (lf 14430134423)) (node (lf 16577781975) (lf 8117513238520078680100) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 136349643374616) (lf 1812111379) (lf 1812111379)) (node (lf 106115288719513) (lf 1098953083654496264) (lf 106115288719513) (lf 106115288719513)) (node (lf 139103053766813) (lf 1062970465587028060) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549869) (lf 990907372917112880) (lf 16980549869) (lf 16980549869))) (node (node (lf 10268876937) (lf 138550143057966) (lf 10268876937) (lf 10268876937)) (node (lf 15637995717) (lf 990896931314827284) (lf 15637995717) (lf 15637995717)) (node (lf 6912794663) (lf 738667307924226060) (lf 6912794663) (lf 6912794663)) (lf 3326229)) (node (node (lf 8191210140627507527822) (lf 8043708253324154880046) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 53331750412305) (lf 882798991828877354) (lf 53331750412305) (lf 53331750412305)) (node (lf 8855513644349823500462) (lf 828743699055116308) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408207)))) (node (node (node (node (lf 2483101701) (lf 3440987) (lf 2483101701) (lf 2483101701)) (node (lf 15101075617) (lf 131955623329876) (lf 15101075617) (lf 15101075617)) (node (lf 1089990970954121427) (lf 6375997488) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 7852679251) (lf 8117513229723985657876) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946296333) (lf 95667175669776) (lf 1946296333) (lf 1946296333)) (node (lf 7583834161) (lf 9150666047623862812768) (lf 7583834161) (lf 7583834161)) (node (lf 1794139) (lf 945864779774967878) (lf 1794139) (lf 1794139)) (node (lf 16712114409) (lf 909820588183650346) (lf 16712114409) (lf 16712114409))) (node (node (lf 10182981046450943836164) (lf 9150548914451132366872) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953542813) (lf 1004411577950584844) (lf 12953542813) (lf 12953542813)) (node (lf 12986944728738600452128) (lf 8559919828922833928200) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2023615) (lf 8707773031077955321912) (lf 2023615) (lf 2023615))) (node (node (lf 14698373275) (lf 117660629778496) (lf 14698373275) (lf 14698373275)) (node (lf 128657491845258) (lf 860288694903832612) (lf 128657491845258) (lf 128657491845258)) (node (lf 16712016101) (lf 76971183046668) (lf 16712016101) (lf 16712016101)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 100067236438150) (lf 7896134310629814681664) (lf 100067236438150) (lf 100067236438150)) (node (lf 12544308438262509879316) (lf 891817741525762098) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528306159701) (lf 891802890870849572) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5301723147) (lf 131951059927056) (lf 5301723147) (lf 5301723147)) (node (lf 1089973376620322962) (lf 738665112055087112) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956933029675162) (lf 1004423676739420234) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 1098976173398310960) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893331) (lf 116558702215196) (lf 10268893331) (lf 10268893331)) (node (lf 1564855) (lf 1098955282677751820) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 8117306057544056471560) (lf 1990891) (lf 1990891)) (node (lf 17249050873) (lf 945864778902536262) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506840682637) (lf 138552693194836) (lf 121506840682637) (lf 121506840682637)) (node (lf 6241787917) (lf 990882084351082532) (lf 6241787917) (lf 6241787917)) (node (lf 15772246187) (lf 9002893890470824935436) (lf 15772246187) (lf 15772246187)) (lf 3359035))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 3288686605) (lf 9298276011418640646208) (lf 3288686605) (lf 3288686605)) (node (lf 134705007206597) (lf 122607895183416) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513980628) (lf 8707745998485074772004) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 44533509398541) (lf 8855446040869469945872) (lf 44533509398541) (lf 44533509398541)) (node (lf 135801968320663) (lf 1004413776705437704) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 990907373118521426) (lf 8389402717) (lf 8389402717)) (node (lf 139105067245805) (lf 1098986069003108400) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330428900450345598996) (lf 8265123215508996046876) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630279) (lf 882786897200971796) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 9002920909869565952008) (lf 16443613413) (lf 16443613413)) (lf 3350935)) (node (node (lf 1319055) (lf 119858445107246) (lf 1319055) (lf 1319055)) (node (lf 113813078204559) (lf 1004411579695415334) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584210991) (lf 738671708118220820) (lf 7584210991) (lf 7584210991)) (lf 3293509))) (node (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (node (lf 96218744414351) (lf 9150548947436481200212) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116164807) (lf 990899682979577924) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 9003074047650059616292) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 116558433779736) (lf 10134659219) (lf 10134659219)) (node (lf 136352328261814) (lf 860277698176778252) (lf 136352328261814) (lf 136352328261814)) (node (lf 1135030266232520916) (lf 1099000919389798492) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056887) (lf 1098999263142838320) (lf 1056887) (lf 1056887))) (node (node (lf 12416393353) (lf 1687630) (lf 12416393353) (lf 12416393353)) (node (lf 15637995657) (lf 1044916484390510612) (lf 15637995657) (lf 15637995657)) (node (lf 16040911047) (lf 738667310071709708) (lf 16040911047) (lf 16040911047)) (lf 3375389)) (node (node (lf 4362346525) (lf 8265105211006091182126) (lf 4362346525) (lf 4362346525)) (node (lf 7583965201) (lf 990896932791222314) (lf 7583965201) (lf 7583965201)) (node (lf 62129856913457) (lf 990873288056373268) (lf 62129856913457) (lf 62129856913457)) (lf 3211601))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3195219) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 4362346513) (lf 136351656640566) (lf 4362346513) (lf 4362346513)) (node (lf 63227757764691) (lf 105015306240048) (lf 63227757764691) (lf 63227757764691)) (node (lf 111225898279995991999184976) (lf 7305739396888977145876) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9597722763) (lf 83572547584016) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 8265123247394833252438) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711950551) (lf 1044957722250641476) (lf 16711950551) (lf 16711950551)) (node (lf 13872528070710259515448) (lf 1044926379994775590) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161207443) (lf 136349643374616) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 105012756086796) (lf 1531963) (lf 1531963)) (node (lf 1135030266232471708) (lf 1099005860212703327) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 115457138689183988937637950) (lf 882806687403638840) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959644179) (lf 1966192) (lf 3959644179) (lf 3959644179)) (node (lf 127556637982856) (lf 1098959680724262932) (lf 127556637982856) (lf 127556637982856)) (node (lf 1908841) (lf 747674507178983436) (lf 1908841) (lf 1908841)) (lf 3359007))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 1867941) (lf 138553095848026) (lf 1867941) (lf 1867941)) (node (lf 1744981) (lf 120952655151152) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 747687703466000420) (lf 16577896691) (lf 16577896691))) (node (node (lf 702640716170477700) (lf 117657408552976) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 63225878437907) (lf 107764958093380) (lf 63225878437907) (lf 63225878437907)) (node (lf 104576584825608357357961242) (lf 1044943972181205062) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018041) (lf 1098971775351783466) (lf 17249018041) (lf 17249018041))) (node (node (lf 117108257235077) (lf 105563585773596) (lf 117108257235077) (lf 117108257235077)) (node (lf 16913006778) (lf 945860934504169484) (lf 16913006778) (lf 16913006778)) (node (lf 15101304993) (lf 7231790284410349322248) (lf 15101304993) (lf 15101304993)) (node (lf 2105473) (lf 8707854095871248138296) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 138551351017536) (lf 51129237020685) (lf 51129237020685)) (node (lf 5436432397) (lf 891802892548751396) (lf 5436432397) (lf 5436432397)) (node (lf 7315742795) (lf 7231952416195958210572) (lf 7315742795) (lf 7315742795)) (lf 3506477))) (node (node (node (lf 1543577607) (lf 3375473) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 9298113881832055013440) (lf 1400875) (lf 1400875)) (node (lf 121510330785989) (lf 1004423675128807474) (lf 121510330785989) (lf 121510330785989)) (node (lf 13724918087124272316500) (lf 1044925280483147812) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745239183) (lf 7896134284241535614992) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855654) (lf 105012487651336) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321755) (lf 1062960569982378058) (lf 6510321755) (lf 6510321755)) (node (lf 16846250171) (lf 945857082320945200) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 8855301932278463594524) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705503264) (lf 860278798225293332) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7047258181) (lf 8707628889501600137224) (lf 7047258181) (lf 7047258181)) (node (lf 17249018081) (lf 1062960569982255178) (lf 17249018081) (lf 17249018081))) (node (node (lf 14832345229) (lf 131956025983066) (lf 14832345229) (lf 14832345229)) (node (lf 7315628045) (lf 1062939679261450276) (lf 7315628045) (lf 7315628045)) (node (lf 1024109) (lf 8707773006888699510796) (lf 1024109) (lf 1024109)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 3288637453) (lf 8265105228598277226574) (lf 3288637453) (lf 3288637453)) (node (lf 1761367) (lf 1098983324787834936) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 8560199067492894195748) (lf 7986667575) (lf 7986667575))) (node (node (lf 720655664502898824) (lf 95667712540696) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653868811560468630) (lf 1004423672310235144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718556701) (lf 1098993770618060882) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719085) (lf 990902974870536240) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268893333) (lf 105564793733166) (lf 10268893333) (lf 10268893333)) (node (lf 1468229559387742214) (lf 909832138022010900) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15369543845) (lf 9002956938666584981512) (lf 15369543845) (lf 15369543845)) (lf 3326217)) (node (node (lf 1564827) (lf 7822284274044454305838) (lf 1564827) (lf 1564827)) (node (lf 1071978770998050958) (lf 1044940128051331110) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194319) (lf 7231871355800711905300) (lf 16175194319) (lf 16175194319)) (lf 3260743)))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 1138823) (lf 1138823)) (node (lf 10805813393) (lf 123158187999296) (lf 10805813393) (lf 10805813393)) (node (lf 12470512451469814947858) (lf 107758515421232) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1153054011731837160) (lf 7748515297854340235284) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11476787339) (lf 8855121781696298680336) (lf 11476787339) (lf 11476787339)) (node (lf 4362477615) (lf 8855446079352376918102) (lf 4362477615) (lf 4362477615)) (node (lf 1843413) (lf 1098986074036666436) (lf 1843413) (lf 1843413)) (node (lf 16712130805) (lf 9002893904764476096550) (lf 16712130805) (lf 16712130805))) (node (node (lf 7748434236364146507923) (lf 7896134288639582126104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824107) (lf 860288693293219852) (lf 12550824107) (lf 12550824107)) (node (lf 778327) (lf 6051162634893771505672) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 8707746009480191049784) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 116560447045686) (lf 10537361547) (lf 10537361547)) (node (lf 58829174300683) (lf 860280998322323492) (lf 58829174300683) (lf 58829174300683)) (node (lf 1621361844068098150) (lf 765688907835981836) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 30239724199943) (lf 8265069186607118663734) (lf 30239724199943) (lf 30239724199943)) (node (lf 64327135158341) (lf 129755190755376) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 765702101975515172) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771370446980) (lf 136349106503696) (lf 85771370446980) (lf 85771370446980)) (node (lf 133603213631667) (lf 120959097626716) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003542139091) (lf 1098987168514957382) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615723) (lf 8707755008982864412714) (lf 8389615723) (lf 8389615723))) (node (node (lf 954846693886673028) (lf 131951865233436) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16913006748) (lf 990868890211549196) (lf 16913006748) (lf 16913006748)) (node (lf 942183) (lf 8117233999950018412552) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 990899676335702084) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478164980977407000588) (lf 131955220676686) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7315628107) (lf 1004413778584485924) (lf 7315628107) (lf 7315628107)) (node (lf 16846266603) (lf 8117396131735627300876) (lf 16846266603) (lf 16846266603)) (lf 3195187))) (node (node (node (lf 4764852231) (lf 3539313) (lf 4764852231) (lf 4764852231)) (node (lf 129205167055019) (lf 9298122889031309770816) (lf 129205167055019) (lf 129205167055019)) (node (lf 134704470319253) (lf 1098983324385181746) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 7305739405685070168100) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11745222791) (lf 9150512881256066826256) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957911) (lf 882810539452432392) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605909) (lf 1099000918181838922) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732084845) (lf 1098979471933243440) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7896026202252887867526) (lf 8855364982673246896156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1153027620231119008) (lf 105013292957716) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564549) (lf 990866690986606600) (lf 7852564549) (lf 7852564549)) (node (lf 17248821441) (lf 1044956066809086032) (lf 17248821441) (lf 17248821441))) (node (node (lf 778273) (lf 136355548954736) (lf 778273) (lf 778273)) (node (lf 12249124504285802430476) (lf 1099000915631702052) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1135039063399416036) (lf 8707854071681992327180) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3473729))) (node (node (node (lf 1188963496839159812) (lf 3391869) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1351106279309082636) (lf 8855446074954330406990) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 12618104422856248573974) (lf 1004411581708681284) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 1044925280483409956) (lf 16712130743) (lf 16712130743))) (node (node (lf 87970662170760) (lf 117657945423896) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524279136281) (lf 1062924286098661384) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890977949) (lf 1044956066809110620) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050861) (lf 127550328799280) (lf 17249050861) (lf 17249050861))) (node (node (lf 88520954912905) (lf 123156980039726) (lf 88520954912905) (lf 88520954912905)) (node (lf 127008023109831) (lf 945860935041040404) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986815079) (lf 666609713886167052) (lf 7986815079) (lf 7986815079)) (lf 3178773)) (node (node (lf 1826967) (lf 9150449847353957941294) (lf 1826967) (lf 1826967)) (node (lf 7583965263) (lf 105014769352746) (lf 7583965263) (lf 7583965263)) (node (lf 16040911055) (lf 8707628896098669903892) (lf 16040911055) (lf 16040911055)) (lf 3195211)))) (node (node (node (node (lf 1089541) (lf 3539287) (lf 1089541) (lf 1089541)) (node (lf 12953329817) (lf 123159127523406) (lf 12953329817) (lf 12953329817)) (node (lf 133605092925651) (lf 122609103093808) (lf 133605092925651) (lf 133605092925651)) (node (lf 140753663541480) (lf 990873288056635412) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13624500363) (lf 7822122127965194256400) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446959) (lf 9298276023513268551766) (lf 62126769446959) (lf 62126769446959)) (node (lf 1843353) (lf 1004413780866187334) (lf 1843353) (lf 1843353)) (node (lf 16712130745) (lf 828755793683021866) (lf 16712130745) (lf 16712130745))) (node (node (lf 10182728842672787832836) (lf 8265096191712208519192) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16845856939) (lf 1004410478438940684) (lf 16845856939) (lf 16845856939)) (node (lf 1827031) (lf 7305541231908302716936) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 8707755016679445807160) (lf 2056383) (lf 2056383))) (node (node (lf 14698111123) (lf 131953878499386) (lf 14698111123) (lf 14698111123)) (node (lf 128657491869899) (lf 122606552743972) (lf 128657491869899) (lf 128657491869899)) (node (lf 16712016103) (lf 828739301008605196) (lf 16712016103) (lf 16712016103)) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3260771) (lf 11074117765) (lf 11074117765)) (node (lf 1324114369164140550) (lf 8855301948771138011194) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 51132995510293) (lf 134155384815664) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 801730896981262372) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973575) (lf 100065222246416) (lf 1140973575) (lf 1140973575)) (node (lf 133053390700723) (lf 1004379691844468744) (lf 133053390700723) (lf 133053390700723)) (node (lf 138003407855819) (lf 1004418179181199434) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 828760191729549360) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 7600842270470639566876) (lf 3691192343) (lf 3691192343)) (node (lf 516143) (lf 1062926485121916940) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 738665108900970504) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 8707854102468317904964) (lf 8657969249) (lf 8657969249))) (node (node (lf 14832345243) (lf 123159530176596) (lf 14832345243) (lf 14832345243)) (node (lf 7315529797) (lf 945846088077295652) (lf 7315529797) (lf 7315529797)) (node (lf 16040943787) (lf 882782498147827724) (lf 16040943787) (lf 16040943787)) (lf 3506487))) (node (node (node (lf 11208302727) (lf 3309941) (lf 11208302727) (lf 11208302727)) (node (lf 128655344099466) (lf 9298167925027583557696) (lf 128655344099466) (lf 128655344099466)) (node (lf 16443416773) (lf 891817741928415288) (lf 16443416773) (lf 16443416773)) (node (lf 1135043461982863588) (lf 8707691955289546227748) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187857) (lf 8265105194513416765456) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 891787499385962504) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 129757338239056) (lf 6510321749) (lf 6510321749)) (node (lf 14020102025499227619420) (lf 990899676335603760) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 18143619751945) (lf 9298113862040845713436) (lf 18143619751945) (lf 18143619751945)) (node (lf 14295801989) (lf 860288693830090772) (lf 14295801989) (lf 14295801989)) (node (lf 16443580645) (lf 9002893888271801679880) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 9003074078436385194076) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614215221262) (lf 105564793733166) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 100949364644900102929465358) (lf 860288695038050342) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554573168868) (lf 738671705970737172) (lf 138554573168868) (lf 138554573168868)) (lf 3178821))) (node (node (node (lf 10268844169) (lf 3539325) (lf 10268844169) (lf 10268844169)) (node (lf 26941189349415) (lf 8043744303011894837332) (lf 26941189349415) (lf 26941189349415)) (node (lf 16577650887) (lf 122608700489796) (lf 16577650887) (lf 16577650887)) (node (lf 16577781943) (lf 8560280132286187012132) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 138548666662936) (lf 3422724115) (lf 3422724115)) (node (lf 136902151184567) (lf 1099000913752653832) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103322218709) (lf 1062972122370768988) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549853) (lf 1098993765584617520) (lf 16980549853) (lf 16980549853))) (node (node (lf 12416393365) (lf 1490998) (lf 12416393365) (lf 12416393365)) (node (lf 13356277897) (lf 990873288258060308) (lf 13356277897) (lf 13356277897)) (node (lf 16040927463) (lf 6789140486433576091660) (lf 16040927463) (lf 16040927463)) (lf 3375385)) (node (node (lf 1318945) (lf 9298086850338686091310) (lf 1318945) (lf 1318945)) (node (lf 62127843434513) (lf 1004410480452206634) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974385) (lf 882786895388868628) (lf 1974385) (lf 1974385)) (lf 3457359)))) (node (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (node (lf 8265006124671490523280) (lf 119861129461846) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 981902380739747986) (lf 14965932080) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7852679219) (lf 9002956945263654748180) (lf 7852679219) (lf 7852679219))) (node (node (lf 139277) (lf 1179664) (lf 139277) (lf 139277)) (node (lf 7583703057) (lf 105012756471820) (lf 7583703057) (lf 7583703057)) (node (lf 51133398278219) (lf 1004418178912763974) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905641238713) (lf 93463857463338) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86321931657363) (lf 9298122867041077215256) (lf 86321931657363) (lf 86321931657363)) (node (lf 16980123835) (lf 909832137485139980) (lf 16980123835) (lf 16980123835)) (node (lf 12987084341976450695200) (lf 8707493781512778776584) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 990893079265935416) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 119859653066816) (lf 1286173) (lf 1286173)) (node (lf 1053962173398212746) (lf 1004403882979688484) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16712081641) (lf 990868890009862156) (lf 16712081641) (lf 16712081641)) (lf 3326247))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 126456052433063) (lf 8265069192104676802624) (lf 126456052433063) (lf 126456052433063)) (node (lf 14832804051) (lf 1004411580500721714) (lf 14832804051) (lf 14832804051)) (node (lf 68727597867093) (lf 909817289648767012) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301723143) (lf 8264961079325340647440) (lf 5301723143) (lf 5301723143)) (node (lf 1499191) (lf 1004392885984198664) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1044946177043005514) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980598971) (lf 882806686598234160) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893319) (lf 123155772080156) (lf 10268893319) (lf 10268893319)) (node (lf 1564847) (lf 1099000914021089292) (lf 1564847) (lf 1564847)) (node (lf 133056612319460) (lf 8707601867903835865096) (lf 133056612319460) (lf 133056612319460)) (node (lf 17249050865) (lf 990900775847329862) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832378013) (lf 123159664394326) (lf 14832378013) (lf 14832378013)) (node (lf 7315529741) (lf 1004423674189283364) (lf 7315529741) (lf 7315529741)) (node (lf 1941613) (lf 8560181039900245147660) (lf 1941613) (lf 1941613)) (lf 3391803))) (node (node (node (lf 11208417415) (lf 3408249) (lf 11208417415) (lf 11208417415)) (node (lf 7315267627) (lf 7896161339924160348238) (lf 7315267627) (lf 7315267627)) (node (lf 121510330671253) (lf 1004418177973239864) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135043461982748884) (lf 9002893903664964468772) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 44533509398537) (lf 9150593946049359642640) (lf 44533509398537) (lf 44533509398537)) (node (lf 7010591510958326464662) (lf 122604673957896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321693) (lf 1004423677276291154) (lf 6510321693) (lf 6510321693)) (node (lf 16980599029) (lf 108857020432432) (lf 16980599029) (lf 16980599029))) (node (node (lf 10330428900450345598984) (lf 8855446047466539712540) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 47834057990151) (lf 1004410478975811604) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676933) (lf 945830694042075144) (lf 15906676933) (lf 15906676933)) (lf 3178761)) (node (node (lf 1564833) (lf 123156980039726) (lf 1564833) (lf 1564833)) (node (lf 131405532717199) (lf 1004413778718703654) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449731119) (lf 7748371182666264117268) (lf 7449731119) (lf 7449731119)) (lf 3342661))) (node (node (node (lf 5033271307) (lf 3441023) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971431) (lf 8265123246295321624660) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164759) (lf 990899676537126980) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440393833) (lf 765703199339659302) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10403094675) (lf 117657945423896) (lf 10403094675) (lf 10403094675)) (node (lf 1116998273120780440) (lf 738667311078342668) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1008927827197329564) (lf 1062977068226936936) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056863) (lf 1062977062656868400) (lf 1056863) (lf 1056863))) (node (node (lf 6789122479188201341064) (lf 1736788) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1908933) (lf 1062954525352886292) (lf 1908933) (lf 1908933)) (node (lf 16040911015) (lf 8117306059743079727116) (lf 16040911015) (lf 16040911015)) (lf 3391773)) (node (node (lf 6509830173) (lf 8265123225404600696878) (lf 6509830173) (lf 6509830173)) (node (lf 62128917192721) (lf 990885382885965866) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 1044916484390125588) (lf 62129722695761) (lf 62129722695761)) (lf 3244369))))))
set_option maxRecDepth 524288 in
private def p30400 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12ea25fc515097d14a62898528a11b15847fc508b8aca08a20b7c33d02dd118e01e8462a11317a430b500b81ee0aa4805811c9f3b03bc3bfc05b048102ce285851f104e21c43bf833303063e740d680b30132039a843c15d210b20a43bcc8630ef10a2611e82430afe0a22841c285019e031c03c5081836607d283fc02906a541f6749811ca0f703e482350798f6e205641788148f6b218c3da507780b607d283ac5e90c2141ce03b80c720e30854077506f8c8e41b61a9906b8fba215a6f5c0f7208d379e6f38deaa0d3115409650678ee6215a832c55f06b5418e2e485cb0a7d41860cd8f8885071c9414181f4a0bf018c2c283709d1b033c06580149bd3142c39d851e9bcf379c6f4843b1d19379e219842f1bcd410e19f80c71f193cce2198f329cb71ccc26d905703fe20c40d587858faa1e1272cc20b2085377e10a817e9bb3377c72c8dd9085a396a291c50b0a4541762f285e30a7d0b7e19e814105bd416e0ff84db0d0b142c399851f0d0a4166414886190c6218282bc50b03fe136c28f48f991f20bc4177898ca0ab266c4ce8405133d414e5228a4d080a2942828c57b0b41413e2b3900e9e73388479c84311ea9413638587130df5411e014811b1d2740441a94e8f8c6e411a6f5cdeb1d2610c4747504b971233ac2188c92a0933b7470184311ded411e086842092c3139426b8960a08b1cfc7e4902d0a7d410e285873b0a3e3f4c1a3504183b2078c0bf503f8062015c03c503d83c207bc0bf503b807e0d6a81cc103084540de8169030a06b004403c50338a2e144c24d503180ae090a817c5150a2e1072816c5830afe1c9273ac20d02fd378608184209bbf39d46ef84291bc139d621b84311ce93f2639f8fc8a05715c4025858d00d640a641f876590461d923f6c57b047d1ea63f687a8a04f16f404b825685170cfc14550258aca08aa811c5470b19373e1438a138be217b429f434f8e9e0d3a503ca07142636e41d58dce9427281c50983a91b7540862a3835294270ebc503cdc71b8a0f046da4a01877a0ee41d38f2a920f241c5098a0105e2281a509c2eb05de284a483c90711f323e417688faa03f0cec314862d063540761d883ad1e6d1f7641187dc8ee7208c3b9501b806e089280cc6a108b605dc096865906460c1280bc55d0dea195a80ac6f72027114c32c50118fbe1dd63e38774a01f00fc115486d8b0a21b21f3c51301920f9a14cc5dd066e0a6405c827aa01b031c076472f8e5e0d12805c0f10edd40267f5873d0e491eb628c851706e11a9610d80b08d2b1a54352872481e321a43d640eb81e207740754229807608a2803c0c901d1401629f864d0b99400e086842485930cd416450018ec21f627ffc55b04553f461988fd09fb30174069837097c314647ec8be09ffb0b344364ffb8ab63fe601b822a9fef02341cc41478a2e051c7fac015031a07d27f9c87b0f513fc60ef81f101d13fbe4138fed90e21dfa7f5c6bb1fd31ae429f4fe7843202c606380ee815b02b400580b09fcb02341cd4fe39de20eac7724fe186721d2417b834e9fbf0ce41a74fdd843203bc02e80c906e13dfe28c80d31efd3f6e046839c9fb3018c1b84fd78d82106425e4fd58aaa16c42e84fd38fa220b6417882c9fa3082c1a44fcf806a03fc00a4fcd8d6e062c1854fcb86761b1c7e4c5e30e493f1e31b810d05713f16063821901cd3f0e21d80f702393f062a482229f7f15d402883669f7b1e4c3b0c86b0ec13eee2f486149f73012c0a8806a9f6f067c24e86cd0a093ed63c882229f671afc3924fb18e7e1bea7d7c6f90ba53eb636984390c913ea602a805300123ea47d5c31503e93ea60dd8fa781ca029a3abc75710aa19220b7c679029a0b8a0b1c16f02c607d27d2c53706b53e8e306860b0e493e8631a86c905753e7e21980f902393e760ff81d70a3e1e1c43d88249f3704747ccc7950ee321143b84f9782be1a2c7cac77b105e21927c9c45b02593e462f386149f1f07740ed828b0e320b927c6c5e905153e2e19a81370cca0b2c34587b310f621727c4c6bd097904ce2ad8226825b04cc006812c9a3f3e2413482671a3d3e26687826b1a7d3e1e04580a68d471a4c35187249f0b15ec7c1c2d30c33017c12146138c261c3430c47598b7a025c1cd47558a8a1d843b287550eb2214c41f86470a5e16327c0c003108d03fe07f80fd03e93de63d6886910a11e6e7bc879a9eff17cc1f34f7d867e0a22423c61f05511e7e28c83e68ebb1d743cf47e990461fa23f6c87b108d1f8643487ec8ea71d4c3f04f7b8fc23de6434883a8287050c0fa48098eae20227bbc57106c93dd62c6883d8eaa20f27b9c58d0a5e190a3d8c7570f611f8e3aa87e28f3b1e7443587ae9ee321ac3ce44638ac6118c1ad4285867e0a127b7c8690f353db6081844502611dae425876a8baf083c05281c8828f051c0a580148ba7175c29a85d29ed705240a280149ed304fc09e80149ecf1af40c984bc9ecb18542aa861690db018c121465f8f7a21ec436434786620d1a32cc65f0a6e1962752cd911b1209b47524d9184d2099c12d8d909ec735d472482651c5139f673e8e4b04d636127b0c26d04d236927afc1010c5a0ae27aec7110e1e016c02f81f49eb700e41ad4d0d806a04c2011cf5b0046006400e8d6a80473d6c69180231a193d6e00d8021004e343a7acc20b0689) (ReplayFast.packedGroup 6 0x43fe10290fea2f7002400780ae91bf45ec46f83ed119d45ee1fd83f114e145e619d819103e945de2778528a24b03442f39124a2d31cdc2e186b109921b6254ed169153945d62f980d307d141ae8358642a2e709845c950bb84921adc0c590bb061a1efc3e55171811645be2d98254a2db0954047808b01d945ae10590baa2d30fb453a5167a2ce237c1fc88e0a2cf0fec1fe8a9ca2cb18b432d47ab8d6e1eaa164c13b0cce075c3db82c8824f033c11c828a8243048409380148f171e2c0705163805a029a8b0c049046d45362f9914ca2bf16ec12b515d83fe0fe4886515b8d621b62873d0e70361027604e8876a2b30a141268f6aa2af0ab4746515587ae454e3fb882aa2a3040415a50998e5a42628a7ce8d05154536069828a8f57092414c87ab0619452e7bf9027213d45260088128a28f1d3c29451458e121c3425f914383ca1e7a3d5c7bf0f5521de0c186b310ee06b28a0c17702591b5e3c286d68617079425f4187830e0c2a84fc0d3213d44fe2c6883d0fb144f61099108a2770e1430b51398072419289bc02f200a005289ad00500f144ce84b9092a2630794077512f8ef21f341a4416183fe04540b09056a163082c8584fe39fc63b4a896c5350a7a196a895c565044d44a601891278ac208aa3b4c76907ad44961b683e8a2473da47b58300835304540d451218176038287dd0fb06a5447e30a808b0bc60952842c80f104a148a0a3c0a3014a051a40dc18d031e00523c5c76b0f151fd640d87f482c342140b051158bba02e4412882b1fe61dac4248299222a038288ecd9f1b320ea46cd511b875a3b6a88cc6710e49445e1c585df07ad18c6318872484f7177c13d511584ca1822889c58d222320f43c9510fa21e0f0c1d88ed0a21f3b5c1d68ee68ed31da4070510d89c21cb4290510b83061acc18651098e9614a2883c5b304a5363e1338d8e8287145c0a151058e9a185a881c123023e0052880c837102211ba85ec741217943fe291908502bd43f6142828b0bda095a87dc7990fbd43e60f5817e89531adc1c584a8a14b0d14852815ea1ef3dac17250f581820f62879c6c9098143c610a80e6a1df050417150ed9afa363c12d8d9ca1d700d405450c1868e430407042b38d860aca874c0c501dd0ace0ca82b30635439e3c0877902b921de36c87858f0a21da872c21b21c7032407750e182820b9286fc07720e143761b5853ea1b7015c1204e7f84c639fa86cc0c907d2185c1bec37d01dd435e39684dd0b8e426684c8520a1ab15ec12050d38ac2089a868c193097d433e0f280e8a19b061426a86b10951432e1bd80ee909b213430450c9833a1b2425f50c7822a06aa862d0bb21871f444168522a1831db43e850bf818e3df285ec4f9042614a2139c34704e61e943e750bb8e760d1a85cc031045542de7f781aca16b06140d650b3818e4282858c73b068e3f4c29050af9dae0ee46cf50ad811a02ba855c3b71b3142a635e84bea14f00c47ff484d909a148a852c77b0fa1428e0b381f4909b20b442647698fe61da2850c5e91ef9427e2f98f7ca13b20243ed509b8d62129a84cc6d9212f2114413434f86720d3a810c7d1105a37a280ec03b1ffd4016029805503e93f262aa85a09f87085c7ef483983ae20e27d6c5e707d13ea600780789f1f153c8374f8b8bce185a7b9c03104493d662178df69b9f368477f82651d452f862f482869103043431b82ba90ff211436d40b383fe02ca43ec54f1f690a0e19f828290f715748024879801e3ea2438c5451ee521be19f8dce8a3f1ccc28f486b8a963eb2434c2ef1f15218e1d9901c90b7007c81048558d763f22397c3310e5d212e28b8be0905f1d3430a482383be3e3a40fc0291f850d26198834884f70cdc13d45218a161482165c33505950b1e19a82c68fab0cc47ac434586620d121a1c331068512a628684a887af14441eb47898faa1e223e9c7d50fa51f163ea87c48f731f543dc41d7905e075a3c1c82f0f051fe641787f88f8f20bc40f476d905e1db23bdc82f0ef5001e3e380068f331f1c3cc47678f8e1d9a400c8231001212642588488fef212c3fb47a590961e92406c863101920464318810908b21c4437481b90e2206a3f8c8710fe11efe43887be906b21ec41a475b90f61d6a40cc87b1031203e43d880e8fe721ec3f947bd90f61ef23d9c87b0f65210e42288548f7721143dd47ff90b61ffa2f0c86b0bc11ff643587fc8f1f21a43c7475190d21d42402c86910091c1e43e870690732204383483790fe1c1a41ac8790e0d178642185e08a6320dc2984833906a14c23c7c8330a611e3641c853083af1e340eb478b8f16075a3c4c78f03ad1e1e3c481d68eb71e1c0eb40078eb6001a3a8c751000d425601e845f06b50c2e199830a861b0ccc18644ab8a1a12aa253c50d094d11b6287846c88df143c23743d98a220f62849c50b0a3d1476285851ca0c314548304de9841637a27c4c5151f110d3e10e834e9ffb16147fe4fd18e763f42848c2192019400e31b90029f9b0ccc7e64fa580723e927ebc5151fad3e3619f8f8c9ecf13d47b3508f80760892143c33f050d0a3619f828c87d714641f544b98a2a12e21f2c51907c90f8e28c83e287d314641f442e1867a0b82172c33d05c90b9e19e82e686370cec18d44818a2e1202171c33d05c5130628a84c0897b145425e44bb8a2a)) (q (ReplayFast.packedGroup 6 0x2e640a88ad516822fae22d8ae98dea196256ac0f7208e109c218865b0c562ed2567cbc115da2e6419e833917962b3c4c48683173a0bfc0a881771bd62d02567caed17322f2c388833d0e3a0ce435591bf05f6471c5a04acb99e61c4419e871d067e48dc5658ca518d632b40158acf0cfa1aac8dd8ad504461e5c3c987dd107a216c8118427085e10ec2b58c9b16c209140818177001204ba567ccf315da30f419e833913121a0c62b82ff02ee05446f58b6095970cf419f8acf159634145f58c4902a208f48dd8043235e2ba2624c33d0672241c17f8c6497d72b2c5768c490e221c743558d05067a0ce45f582fb16f6471e0a88deb887637aa565c33d06722b2c8e39234a3b300ac8ec8222a46b0cf419c82fc98b7012c0354acb8ae200ac388833d0e3a0ce4355898923762b2c02582230f221e5c3c987530eca20f41b2806b0b160fbc0a8890718b52b2e579868315952b3e6419235159d48f6355923b8d06262291cc02702b646b291bd22d158948d62b8833d0672007402582230f2e1e4c3b2883d00d616340a8867d120e0bfc62952338b9a14f432b52318c56040c2278420a45f109c1a9522d86760ce45a34beb867a0ce45f551d98f2620f48ec4bf1a1f6088a562cac517e133fe025815b00d52fc619e833f15da2e64625823d19fe14e419d833f001e09641318bf099ff0cf419f823e95db0cec19e833f056e0ad429d801104892b8619d833d191e47d461c4ac5958a2b82572c08b04b12b865e08cff04d230aa56dc1c701512b169168ac5159f46ec5674ac5958a46ec5764ac587562b6c9158ae10b5246ec5624ae187562b6c917862515c12b6e8dd8ada95c30cf419f823d047e46ec007853915c20e7425683c115c948be1d5922f10661f8c679833d067e08f411f91bb0086003c29c8ad515b60e6c1e88f76a45f33cc19e833f0ad615c4122805715a948b60338cf3070d1da600f83b7078a0eac2b8804b0f221e5c3c987530eca20f47bb806b00d2162c10080bb0c0217e43b4522b86760cfc914c5bd012e0962913c6010b152376560833d067e2374912c533047d488e00e8fc0a44300341ad52198ea23ed265cc6f70ca9237656088dd243232e290fc8090fcd444e2a491131f81486e2a88222a433124c19e83390922241c1818c5a9f333ef40354cbf81ee3e6265cc33d067e32e246ec33d067e237465cc35b001208f246ed21911ba486c38b81e70882114425e48dd88b2486438881df08a214a465c83a306fe0e0456d8cbf0e4207c438881df0c2e03bc60a80df0c0a23741f688cc99e70cf419f858500c6091265cccb916ea0e941d38cf3165a42345dd837f243e03e407b8cdb057a311290fc427067a0ce467691bb15ca1244249921d0606318290ec02702b63e6290dc33d067e0e5c1cc8539001e091290cc72103e20cf419f83e906d60db412252178b623f6a90ac00f0151484e01a81c3215948462b88360a41f12b47ed520d8df2071c195520b8ac62f5a904c43b06a5480e2b19202a40f1144832520582ee0c0a901c45d1eb50af619d833d021a18dc15e52018b6217328ffc5591eb547f619d833f23cd47ee19d833f220d47e608d90670c8d47de0e08324a3eb18b415b51f386760ce419251f1867a0ce40bb91ef8d420bfa8f6c62b0aae196a8f5c1c31a1947a63798658a3cf022c12851e5834e04727ccc11b1f323f028f1c67d05fd47862b891df80960d9a8eec02723b7046c7cc8222a3b315c481151d788e237828eac103025d474e2b1845717ad47464218794a39f1b340cf8328a39b0cec19e82b7056a472e29b91c3801a08aa5f5d1bf05f92b065608be7867a25da5ebc03306b52e2e30f8646968f1bd41934ac1867a0ce45eb82fb02a20ba45f58b8b238619f40bb86a902fa12345a38be71582009c2a4902b1302199c09d91a120f341e423751c98c5640e25ebc33917ae471424c91c2a38b23a4175897a97d7470c0f681df17d6422c2b28b47045600c456086a1238a2f5a5f5d1c3067a0ce45f591c789320bea5f5cbeb168e470c0f6871103be1c745eb86ab0ab608ac0188ac1238b05fc0ad88e8a3870cf419c898905fa2f5c8e0c2ed12f52fae5f5833d067200ec115855b17ce46fc4c482fd0d062f5a8dfc711067a1c7419c86ab02ee0bea8dec031204946ee19e833f2373015c11e50c186661acc41a47b38f661f2231ac739040e0a8486046318c6a18c236cc6b30db146de3a591b5843614a286ec39321b946ce38587190c2146c6331813908dd455610480bb22aa148a8d7c01d0aa246b603591ab9f7a088a8d4c19d0d9212f28d3c0c3018a00528a3c21d228d469633b82e6a347131c1c583ed1e893d763868f5d0515448610483f522414686333813b0595467e18e90fca33b0924885519b89c206b28ccc1390cc611b28cbc55306a5465684b86da8f73148c8c887b910613f3e0458fcea32707fc0c284cb216f42dc8494f2b85de3caa8c8c2ef026e1994165518fa31e09b41358e46a31f36841348d80a31b46346cb82691aed4636136826b1c71462e6d982671cad374673d8eff04ce3742342c63f0d0907360e6846ca313170c36d5187829a120284cc6b121314616102815ea307198c3434f2b826e45f2085ca0710c63cac1e28f4a820f042c08381f4a3031acc86b517f827245f24abc4dd09be135c4ab517d8e66) (ReplayFast.packedGroup 6 0xd4098824b802602ba119cb0b08b608cc596855300560bfc3ce8b1f04962c9c31591f123ae2c3c58c82c10aea014411182371ee21e4a125c42901f6092a3cecb2d0e2e079c1c484bf23922c9c2148bb084670cec19c81c522a101ee119807b15c21e744e9c55324b91e762a9802b084e43ea162c34517321a1a152c33b06724832119c07b084e2b843918c3916262d6c8fe8bf30466098c644423381ee48b4647861f054901ee570872305fe01ec61c8b1316b647f401380f717e60b1492282328a5b154430f822306130aa4078879084670c243c882230a5a14ac154879d04650c267b780f115c90b161628b130e4630e417f833d06720b046298309191e1a8417e4309887231f40e391f2858b2c4c162833f13b50b168fe8bf3248a0bfa152c0270aa2278c111407b95c21c8c17f802b0aa60b145858af901ee01ec1848b0e80f701ec21b843b165a2cec37b8b9c80f71c8c58589d3160a03dc2a9802b06760cf419f8a031412276c15282230f221e6403d49d381ee274c1254ab38eb61f22125c2ff06760cf419f8a031412092c4ed49d381ee154c015843708762cb459d89d3161e28b6350901493a70bfc184c2c104461e447b780f1055214bc11b804900a22acc1bd8b18858b0b141848b53086e10ec62291cd189d0c261628309145a274c21b843508522dec5c28af316dd274e1628309145a2d1c218843b13a633e46768cdb15e7155c315869d0cb5274e21d843101ee0c242a9802b05fe1c840f882230f2247346828ce713a6495457980490ea2021466584ad241e3fdc29e841d08e20fa24e9c2ff067a0cfc63382c113a609dc61a4b4796f62dd48e68b8505fe2d2c2ba837916c128b617f8573145a2d1c5ba8b4b239a2e125a5c5530056187c217822316de1e443c785a30b56483c5b34b4785fe15cc2a9802b086a10a45c28b6f0c562d1c5ab82c104461e447b78bbb04652d1e350901707822dfa516c55300560cf419c80f7086e10ec11187910f2e3dbc3b991f3033e071c08b8cf902a247bc17f857318c20b047b68232861347f45a5843708762ff48e68c04858b0b148fe830893c70cec19c87970f2a1dcc421811d239e1922184c33f0672282c4ed828f17dd0b161628c0705fe0cfc13b89da858b154c0159249249a0b144f1825b18690b162a9802b05fe088c30f80f70f221e5c3ca80f10ee6210c15482ab103e046c324864705820b1418481f909d21ca40d6868b10c21e02125c24b1459278e66289e3239a0ea45ba49e3810a0bfc19f83ab168e03dc4f189db145b154c015822f2431278e19d833d067e28b412489e2968f0cec19c8b4718953316932922d04c63312932c2631796096c6175263805a02ba5e5c6f5179508c607d8230a39b0cec19c81c722a31bdc1944f6d84ee3092118c625082101ee17f833b067e08c4117878d0ea2168c03d8258979715745e2c5b10ba92eee13b8b4e976b1a8432d4b9d8d4219625ccc7d310cd2d063e9834895c31c8c5cc8ba115c22d045ce4bb1893e28625c7c45522812d0657e833b06722e3c8fb8b40971f2bf45c780f7176a215c5dd8bcb0c3e2ec25ddc33b06722eea5dac33b06721dcc5da8bcb17770c9c37b86f517760f045e24bb586760ce440f819f06492ec62a7802906760ce432486cd0656067c83e404da0da1922003c081009a001a5c7cb8f086210bc5a091f117952e3e5da833b06722e3c5dd81c706492e3e21b8b41006a2e3a5d5c6f70cb12e3e0e08f6c95c32b8457e475d8eba1f7a572c2330a5e0aa2570cb9317622b841db8bc495c32e6417f82c1067a0cfc5728b8f04ee274a391cae1239a1c8c57e4a398a0a123c2814723857a0cec19e833f06720ad48a882b7002614f43168259171e0c9c5da8ba1168210c438b833b0e461c4419f8339064a071c7b38bbb08ca1bec90b8bab093e28e412489f8a413056c8234ae1854648242a9855115c14986006925f802602aa92ec02b0445496e00780aaa4a70034923c013015146b602491aca41349449048af9169e47f412d8b4aa413494c01582bd06760cf411187970fba48246568431248d496637c85d4a4af10ec5f85255867a0ce40be86a9060547d619d833d23e9494e5898c0d23fa096c5f9525186760cf48a8524f8d06191a926c25b169d492e0159249a1f63f02923d1f519cd491613b8c0c95cb0cec19f85b315c9490e2b8804b0b1601a41fb8364a44b012c91252418ae248fe2ff858aa46f15c4915523580d240a42c5522b8c0a162a912c3d306c942ee14790ba93db0a4414d89ec963f2c149158b1ea38f15c42c551c58c561082560c0f91f3e192426a841085ff2b0419e833f0fda0bfa8dfc1c1015d32e62ab869d0c5632e2800c01f06a640040344cf38a9e32b60158bf09783071409842ff95822f0417f4ca58886108264dc01f0fbe1f643b3883d00d60bbc8114c8381b222f2635c1c71ed92f0619e833f244a2f02632c5390ba92f0619e833f047a002411548dd8eca316a17fc8dd05fe2f042a4854717412f06641855317810bfe46e82ff1581315e29c85cc8fef1fdc4094c498a7a173261ecf9502b92bb62fb858a959f16c47f24acb8aba1bcc32a4ac5895a107217fcac515962e8456782ff09322b145658ba1159e0bfc3508acb173a0cf419c8ad5a38a25da17fc33d06722b5448382ff17392b562ae8ba115da))) (q (q (ReplayFast.packedGroup 6 0x2d565d88b16969b118c576cb09191e129c57d8b45248a2e0c5aa854924d62d7c0158b6b0fb220f42ae8aed169a096c5a84b6b8a2a485c5b583530752109c6298b78a4d7115c89c4b5597122d546478afb248a2e0c2538b09168a15245a48b6d24d62d7c2af926d106620f45a8922b8a9248aa576c549169216cc57685d0a4db49145c1871f0e1e168c30b85d0a4d7145490b83a116d549166478afb0a2a146492283a516d949a628a8519011a0e7a933c03908ae0d6a922cff716d52c2692e8b09248a42345c15245a4ba49149338b5ea48b2c244649244a4cf497428c8b090a2a3fdc1d58b6a96ab145c28a861d0c3e2dcc8018b54a4cb070c289851508aa13fa92ed2451612070c289851509fe11549224b09a48a323c57d8455161207148a0525582ea3a4a584cb1124aa2ce4253871f0e1e1c6c58486110c02422c3558b3f0d06273a92acbb11a5e2c5a926c2b9063549168479245191e145428c8afb17062de47fb83af16d549166478c39211a2bea916c4431895323e6478c05191e48b4922925524ba1144926525d99da493292ad22d248a495246cc5ff01b6236292ac3c716f149361e28b5e889311246255245a45a323c92283c5077e31da916cc8f170648b45e485150a320e5c29a8228a48b1164676522d991e48b492252498a2e14642b9857124194916695826d04c2300a916cc05191d48962b3903a91b3145c28a88d89a070f4c0284c17982e02640f9851703c2145465980ed01ba236266ac19f09fd323e9128d03191e3352912ccd508aa340a90cc02f206a04ba11ac573009208d246cc8d511b6101446c520d9956417c5f451f3838a144c28a84610a0147c62d98256a3df112c62251cf8ae615c48e6cb8d20be2ea28e4c42f10b54086105873b20420d228c3c1771d2545462288bba88bb144c28a845d06c9340e66a8b6b1a0611445dd83b31705340e1d68b5e99ab340c66a4b498a2e14642b985711692417c5b2482187a6036c4104d039a060ec41de8cb2a23b145c28c85730ae22f7c82f8c96a21f145c28c85730ae243ee5ed905f18dd419e1ae83869963145c28c8bed20be32c2681d067197a11646815067997a419c68190cf807a4192833c3b319ed41661338c289f6f145c28c85730ae23ece5f2905f1945340e1d68c8099e3099c6084cd596d60ec45bc4231893e08c2661c1010575321e2ae8c678dea2dba2bac5150a323fda1b2c6f709f90146028857506c92cd630e8ca51f3d129e2538c8718ce330c1d08cd4894f33546788b35074e0efc2534cf18a2a14647fb8cc3074633c4464c4511ab9231e20f902f002214ec3d648218a2e145428c88c7080a232240ecf9f0c921f160cf8d22894f340c66140078c3e1dd42a7881f01ee192432381f9030a188c15582a909aa129c09b881d10421ed43e287892322001c885413b8a26145c28485150a322a1c536813b233202fc3c3c8110f0d3db630f86489d2711548194d69888a31126b1c0590f59357628985151a8b071c27f4d438882145428b841f205e14dc9104d3d8eae1f6a632c53318c9314e289851518a534e604c81e103d2145408881a70392127c21689509a631bcc289851508c213f2697c55f212911362268c449a57145428c80970b7a0e7a280c6f70a0134a631682ba9a0730146814d258dee140a691c6cd0a05341606d83d3111533e607c8e93023133b628a851907320e5c005853506b524661fc8912921b144c28c8917121a0fcc48c40bf817a02fc3a84ce790c21a2a66dc5651ff1332e28b85152005331601e8459025d3296833864884f7030413d4c8f8a2a144c0e284fe98fb1c7c387861698cf145428c8ff7180a2cd41e28d0298c314f42ea4bb197622cd2586c5170a2a03cc07c80f716562c3431b842498a71bcc27e4c458a2e14546224c4f884e10ec2188b3f1656312e315902e988b040c20f4bb1988a151c5d887df0f32434c1118b0096072c7482f8b02988b00ac0148b0115f630e62b08228976330145d88b311776109c22a835300522bea602c5150a322ff62d883969777144c28a86f909f92ec61d483c316452e7639686da8d67443c88e46238c461acc1554b99842e0be47ef4b858a16136431f851f20b21a1a5bfc73f1f652d6e0838ca496a70764867435986ae0d62579c30704ad1dbe2bd8af286b31dbc019803d06b234c4019803d077e34aa1acc03f006600f4691835904c234921acc033007a0d6400584030b662d4c694839d0b662d2c8d4825696a700cc01e835916960ec46974b4b8df22dba3b7cb4b16b600fc019876f06b22d4c5bd8d39074e34ea5bdc5b124b12d4e019803f0ede2d4a5bac6bd09712d4e69e83bd1a751dbe219861d01f20d6401980170aa22d4c0508f9f0ede1dcc40288570822192413086cd0baa16cc2d88d45093e350a5b7c5b30ba92d4e00b8b5296cf16cc2e84b53a4361544219861d01f22d4a5adc03316960d645ad4b618cea14fa5adcd6316b6358c2d883a71ab92d6e1de92591ad12d5e2d8839a969700cc01f8b4b1a7e0efc69d4b4b84da2d2a5a9c7910f2e1e544028773108610447cf8fb70c912d2e1338d50968f16f41ce4b2d82a2126a593c17b02da07d258fc4fd0326141a58cc19309812c3e2b8804b06c92c162b8922495f3104490f8f7695e70b341214ae58ae64582501c5710b19278e33c91868f3b) (ReplayFast.packedGroup 6 0xb2c69882230f221e5c3ca80f1100a1dcc421884b05e61ebc8018441083e40bc61f80f30026004429e82ab048a0c1c12b8f7c85e703e4219840f02361044323864902721a043589100859702f4827910e858702f488785710ae602dc29584570d42312c90590330f5e2e340a880f900360b0c08d87710f2a088c8278d30858715c405e910f0ae6115c05b86a106e6326481981512416312c16187ae817b15c42b982f3017a109c163c43b086232c462587ae817b0bcc01485710ae602dc17488d90ade14ac297856b0a2e142428c82c719621a841a987d70fbe20143ba87b720be1eb41bd8043171a0b2c5ea8ccb0f5e03e4208840f208e04743a88185027211bc0ab8857017a1e1a3dbc2f3005214ac05b85710ae60b1c65886a106a61f5c07882e90ade14bc2b58bdd109640c45c682cb187e18b415c801104850b2e01483530fae201407885130a2e03dc82382a902a2054c165849b0f6e110c40a87af08de103a425c2bf059a30fc07b82a8858f0bcc01485710ae602dc2b7856d0a5614bc2b5906f0d020b1c5ee87ad06f6212c0218b8d2002037c5e942c780520d4c3ed88430c9241bc17488d90a2e142428c905f154a20dc3da8aa9187e0b1c1668976955300a41a987d701e203dc1549191208d2a9628a86b11305236628b85191552417c55247bb8a562fc2179c5710ae602dc295858716122bb46988d6917d600ac3d78cb1085e2fc2150d1d1044505660e184fe82ab30fc82f8bd4816f15cc2b8878d0a5602dc6658155171a056415081110036056c81e87af01f20bcc3dd910f06e6326447e82c386e615cc2b88b8d003614ac21682c31f6e34c49018223163a1e5c06d876500dd1eee07c843124111ebe28b851917c6417c64f42a182b215cc2b880b70b0e323c5768c67160505662b985710f1a1c3c38d8587247a32c20aac0b7199615cc2b8878d0a5614bc1bd8c9f0f5e2d2415087bb02aa32c4341838120de443a0aac0b70ae21ebc5a485730f1a0e048878ccb0ae20dec64f87bb054203e4554856f0a5614bc2848353208e1f5c3ef815902aa20143ba8411081e04742378185102e1e2405f88578a26146450a8a1708a6132c7db47bb8ae215cc21384310866443c9058cb08f5f05d43d742a180520e0488740b78ae615c43c6856b03de1c6c1718bdf16920a845ee80b7003640c456c40b78ae615c43c68bdf16920a845ee81ef0e360b8c2b5903117be2d242b885730f1a0a8461f80f7171a02dc179c15b0ae215cc295852f084e482408d910f0ee6115c42b924f196102de2b985710f1a2f7c5a48b8d02b602dc698922f05421c3c38d858720661aac47e82c38ae2312c64f8573171a1c7c0f9870f03c2161c218842d221e3edc01f920320ca326458e80e92492183c46c42a18ae614ac2b585170a2a146482f87ad06f62f545618373002203dc0ad910f208e10c4213841f17c502de5ef8b490ae615c43c6852b0ad6145c28c82230f2e1d9405b905f06f62b0c0ad8bd8816f15cc2b8878d0a56088c3c9883d0f2a1eec3cb87650ee61e440788bdf245e2d240f7871b05c614bc2848aa9187e03dc15582a9058644745c6921d02b6109c08b9033030619f42c882f300de48e439c81fd016e0a845598346a23b15cc2b88bdd0ad61c7c0f98057048a3df4695911d0702443c922c3a1193148be0f7871b05c615c42b9856b207a0dec8188bdc97bf07bc38d82e30ae615c4295856b0b0e044492e8d310f5e05440ba8b8d003a088c3cb876517b22f74035804304852f663d6804300d52e3628b851915b2417c56147af8ae615c42c3811124ba34c46478b03171a116c819867d0f5e49245d8802b003a443c1b9838115b12ec62b8852b04461e4c41e85910bfe2ec4887837319312ec628a851907563fdc88e4b8d8b0e044492e8d310ae615c43c6852b0a5e1c3c28985170e3632c435586830936109c22c910f005641ba3c6c5170a32316482f8bd8889b145490b8aed006a11345d88b5524da129c65885451612145c28c878d20be2ea464b8c3f17f2187c2d58833107a304c9158c988f1b129c5848cb10a8a2e345ef8bdd17aa2f4430f85ab0f1a1e64911837b158511365d88aed1612323c25385150ad614ac2b985711a622c0c90b911d248a2f745ea87ad00860164561801d24461e443cb87650fba01a406b926f17a202143a880fb17c61134622922f221d49be01a81c11f0d491601a84a70a2e146482f924524db022c8df52458ae22fe42b8825b18252c0e28b851916052ec657681771761473e7b7875e97632bb40808bb11ee300d40e0812897632bb46478bb1198a2c5a7afc53d0a6e1752698c5170a32473a686c08b04a9319e08081c108b634325fbc1c11a192fae350926c96ab2d345768c8f16aa2fac24c81c11f252fae5f58aec97071d9c3f547af95da1ebc2ae84631822096c6338bf68f5f1ebc33e8aed191e129c28a8bb1242e00ac2a482230f2620f42c6911d1a620ea47db47af894e15245768b6b191e14543d7802b1762088c90b87970fba0d4c6988b83085232f41d08cd28f5f491457684a708c615245b581ef0e36443c63d8bdb24da0b9462a8f5f1876189407d82c105521ebc3d88f710f2a08dc0008222a4db05dc93652458a32145c82f924515d949b622d9032a48b118c22d903302ea0e1a5c1ccdf075232da5b5c44f1889)) (q (ReplayFast.packedGroup 6 0x7cc0f081a516022ebc5dc80e910422eca0d2c549034a46ac62d41a58a92109c05b815104461e4c41e85fd0b1902f621381a504620adc2168bb915c6334400e804b058601ac0a8815b017a317a161c75f0ea62c3c1e98ced196d0ade11880b7177e2b9c6698549003a0adc3af87670ea6210458783ef0b150ade573804b02aa212c0354231846233f42198cde846310e42168cea834b109c28b85150a32312c20f902f002614f41cf823108722f3c57b8ccf034a3362118cbbf15ce334c65e81a587a6488c58781a38fd21e5a0aacc6315ce04ee00d8cfe8233109c81d40478e1e144c28b871b207a1aac24d4007856e0b0c0038547158600fc2a0835b000e151465885470f6d001e00382b7209e0b0a003c04702761ebc221813b0f5e146428b811920be2b0c023842705962e3442d87db10861f7c3eb8587056e0b0c584801b000e10fc5f2413b82760b2c5c682b70586161c58480471586109c42d87df0eea146428b811920be159421387870036047422982c717c904ee2018ac3008e109c1658b8d10b61f6c42187df0eea161c15b82c31612006c08885130a2a32c4232852f103904665618047084e0b2c5c6885b0fb6210c3ef87d70b0e0adc1618b090f0e006c08c8007194610fc3d7813b02aa411c5ee8047084e0b2c5c6885b0fb220f42c382b705862c2405b815102b61e34166867f060104ee42d87d7100a03c4904904702a6199a003ccb10eea03c456184270f0e044446c85170a12145426184650806400c2978155103e41bc82386490552068c0d2800709c204ea08ccbdd1586011c21382cb171a216c3ec883d0fbe1dd43eb8587056e0b0c584801b016e159422187af08a620dc651811902b61e34115800b0462054418082cd02a908c640285150a321894118878f192e168c1cf41198f0e0464163c1a71ff22c0a023c587056e0b0c5848047209e0b1c5614047856e0b0c9128ac305962e3442d87d9107a011c15b82c3016e434c31192271825011e2c382b705862c241658b8d008e32c42b282f310ae002401f87ad158614ec42d87d9107a20dc32d4857856e0b0c0239025196120de05b867f8cfa408a179c44d0f5e10c41794047889a1ebc2c382b705862c24219844d008e1eba226c5170a2a231a023c52f0b0e0adc1618b090f0e0b2c5c6801b11b21424226867d0cfe40cc0a883731586216c3eb87df100a1dd43b3840f082204640c28046889b0b2c5c680b70b1a20fc3ee885b05e70dcc56142c38a2e14648e642b785962e34387871b0b0e152416187af106e0adc65882f304d2188c5128c8f10ae2c0c226878d0d561a0c4dd4a258c3a00743c384330446476c3ca81511086191c2fec67d20650bce1658b8d003a1524111842705861ebc15b8cb10c3a20dc1658b8d003a152446c80b70a12161c3c887970f2a1e4c40287730fba210c41e885b0b16163456185fd0cfe11641798aec8c47145c28c920c856f161c15b8aed10ae188a41bc5170a32304c82f8bd28c47116c4bf42b785861ebc15b8431085a2b0c1b98aa4856f1e1c16187af05962e3400e8549243a0adc0aa8cbf0446054c3c880f1100a199a15bc2cb171a1e1c90e878d0c5a1a8428b85190c46417c15b47b788ae2b0a311c62d202e1edc5f442b797ba304c16682b7061e096c5fc42c3858648b465842c38a2e1454801815505962e3400e80b715b2188c213841f205e004429d87ad0585188e1658b8d24461e54421801d0f0e14b43c9883d0f2203c430f854911b202dc28b85090a32191c3248cbf144a1a0433f91910c46417c3da8c13106e17f42c54ad98b0e35a45764ac38a2e146487d48578b0e323c5818aed0a26145c28a8519084e31143d7885720be2b0c637842902b2328a561c587191e2c0c5768427188a1ebc28c851710ae417c2318cb1085610bc65188c918dd215e2c38aed084e31143d78bdd158632c421788569587161c5768427188a1ebc6478b030a2614545618bdb085205645f24ac3884e2ace2b18f5a954b31bc22e8ca28ccf1894154840f2342199c83c478781f203dc3c387af0c6e0552512cbdd05962e3400e854904461e5c3ee835310af0dcc5ed484b82a202f23dbcbdd04da098c5818bd101160c3c12b82bb0a7200443d6456b8a924874002923885970dec64c837b1826181438785870e3e185c165856b0a7214543db8c8f15da2c0c5b591f324d21ebc6518c97093e28923dbc37b059646f45d48c13004e02dc12247878a2e145407980f9084a1eba2b7c1c121d50b2e658852f06f60b2a297c5170a2a187430f87af20060552165c78717522f7402b8cb10a8a15ac29c80b70b0e15bc1658c8f15da2c0c0179269192e1e3c2d58bf90116005407981010a5e0552165c78705962ea22b7c7910a8a088c015856e8f0f15ac29990b88ad7358c2b5856f870231ba2b5cd630ad62c0c1d683c5192e3014655456b9ac6145428c8ff7248a325a297c08b01e21e3c15585a315e50b2e01380b70587326460982458a9248ac888822282ab145c28c8154808f01bc03581fb008e01143c3846e817b144c28b84570d42126a05bc5710ae6144c28b8587016e02f48878381171a09146478b0915da2c0c698817708b244e400e849b249219f45d842458ae215cc1618cb10ad602f4887837317ba02dc46c856f0ada14ac297871f03e6145c28485150036) (ReplayFast.packedGroup 6 0x10543fc480f8e6e17048ca915c8ff3064c25e47e98e321c5431c905c8f6f078c0ed81c88f6316b42aa853e8f5b01740fa478d841e03140fa423384662c4a3c3d02d048604fc83b47698c620aea33fc519019207d2297c1e30a5d199e101815c8c4716147f545fd83fa081c10188828baf142c2878a908b4f24ec505811511f515ae2de809709ea0e72298c5eb0a7d14be10781c90bae028c7b444a58c5a1952234c095096a0e72204c08b04ad101e38687150df50e3e3a48b9886cf086c07642cd830a0b2e0ff81ac83d31ccc8c141a5804e2cd208cc733040a42148cc40bd8b0e046405e81a5191a07a45aa42c3804e3e6c11141e9823244ac05e8ba5004e02dc63b82451821069608c912b017a2e941348c10817b44ac003871f0e1e144c28c858708ae069402582c3017a006c16585bf0a86183c0f492410bfe20fc5318a810eca0fd403442cb88ae0b0c0d280bd0ac6474c895922d05962ecc66b856b18ba1a8457442cb817a001c0f981e11eb603a416583d319da1c7c38785130b0e2c8c65b80db11a60fcc30b8c16859702dc2898519161e2984462875301b60ffc41d8b010a92162a161c587169907a65d98269183d06962c38b4d245a474c57184570ac60d6c01c8ab708ba33b45738d3915b905564d489b707e626e208cc1190b0e07a40aa81a50232151c05e802901f20d4c3ef87750f32088c16141e9991e2bb45aa8b3923e60f04598415583d20ba40d28119000e151c05b8587161246f405e802901f20d4c3ef87d90eea1d9c41e8cff0b1a2adc33e901523ca0552161c11d0a2614540cf8d251602069c5df41e9823207a41618b1104ce302a161c1e90056151c2c38beb15da02f45f841e98232001c2a3858703d22c0458491bd017a00a455b83530fae1f7c3ec87530ece20f416141e9800e323c05e81e9173e0b2c8de8acc859702dc2a38c8f00420d4c3ec883d0b1a162c398867d0fbe1d9c3eb8753022218ec033804b161e490c81e83672002176c81991830176114c43281550ff20ec41eb41e9800e02dc2a38c8f004202f41a987d9107a16342c587310fbe1d9c3eb88050ea6069407c81190c7614248958aa103d22afc0258b0f18b60d9c80085db02a6055c2349183017621744338789106a1294310841083d3044428981e103d21464165845317662efc0e481a712520fcc49642c3816e16342c587310c76144c0258c5b24860d9c0ab918310ca20b42918984834b04640038547245a18ec05b8b2b191e008405e83530fae1f7c3ec87530ece20f40d2858d0b161cc41618bb9237a2b8c0258c5b06ce46648c1880f10b90b0e1338c22834b323c01080070a8e02f41a987df0f321d9c0108cff15c6088c8de8bb88233001c08c81a50052151c05e83530fb220f491680b705860b3457191bd177248ac66842cd8a8e0d4c3ec883d0fbe1d9c3eb875324863342161d22d184506962a385130a2e161c5848aed16aa35a422d8ce5177200ac11191d90ed219f4571817509350466003811919b6069466d81190052151c05e83530fb220f405b858d0b1619f42fb82b70a8e00a405e83530fbe1e641118bc8856f157480b86f5189106962a385130a2e161c5768b5508b62f24015822323b21e5c33e8765093605440ba8c5b15e1056639991928233001c2a380b70b0e046458480bd00520d4c3ec883d0b1649043008c1e8233001c2a380b70b0e04640ac8aed00520d4c3ef87d90f3220f42c5860104462e5a0acc547195a06941e08158834b151c1a987d9107a49045d94119800e161c05e842915da04640acc01f00562afc5df817503863e4a08cc429084e151c05b811902b21e3c28b8515080e102450f41598a2614543c8822302b22efa08cc5470b46169c9348baf197a4764111867d0ed2495456e40bd884e0b0c62582b7004e152405e80070a26145c166811918f62b4c216822319021e5c0d287650d422cb462d4119884e312c01385490a26145c2188ae30232088c350879709361d947dc42cd884e0b0c62582b7004e152405b85130a320b3421882230f2620f42c58cd105e70fe41f789ac859b109c1618c4b056e009c2a480bd016e07bc38d8bdb18f610b464082cb04461e4c41e838f0cfa0bcc171858b18ee18b42ff82cc871f1e4c41e8549016e1632179c057016e162c63b82430bfe14ec166cacb19190b2e28985170d4205f424d42c3856e009c05e8427000e02dc28b85150a320b0c5ed8c93086631ec801841f205e30ec07980130a76186c29e839f18ea0b2c5699031057e14b2161c2b70a9202f42138111016e145c28a8519087610dc8258cfd17da400c20f902f18a203cc00980110a76186c29e839f199e0b0c15482bf04850b2e2a4804b04461e443a987510f1e0e3c58742c38f6214c42d38bbb1a150ade05e82b705860b2c5d2843b179d0b2e21381110a2e1454166843b0596412a166c4270a2e145463d82cb883e472c81742c78a6e08aa161c2b7084e312c8958bb88233317c0888ae3207a046215bc0bd084e001c218842d08662e946498c81237a28b40d2c1a50a86314c64642318aca2ed20d2cad30036044481e8c55023340cc0ad867d205502f600380bd0ace109c29b902f0ac608c46ae8381034902f62138bd7084e001c28b8515023202f47ad81a52442107a0d2c1a515c610cc22e8af6834b0444011842719da)))) (q (q (q (ReplayFast.packedGroup 6 0x46242fa5077a2ee41da8c4d1770a66420c6295177838e451a841c70d0432319c01680af1f7201dc0458a812105457646184bea2b308643868c67018e2a048cf515784361c340e38528a12f031c29987210e3e083c05180a5031a06d419081f50c3243f283bc0c918a600b40e5d077015d06be0d781cb03613ace06385330e421c7c10780a3036a029454081f5031a3acc17d418d8e421c7c7b5917903ea43f40c68239002906ae0e881aa9cf7123c32c4a818e2a1c7c38687191f060a0a395c4e11502425c3954bd1a0be3f641424a0587ea28a245bc8b7053e281245ec25f1c551e6e0e3832e80a71e6c029870d22ae2f441a78c671ee60e140b485f3117a26bc45689c907ea44725e8c38513da44047b98c4522b22f440638e7b01da08544118992a2af1e6c1c2901b1cf6261a801c73520051e6e029879b22ad22de4c4888705de22da8abd1570e1a319c84c5159a31a395a8abc0eb22011e6e029870d0f363f7c6338d38940b262450282ef1209443614f88a49c9b22b445188b587e622aa459c8b5053a0a7c14988b28f37014c8808c530f3615642ad859d17f244044f680c70be614d407782151c9a241c6b98823053a44348aac99907e62682726ce571c9a0edc7295123806a3ee2852c29d12f51e6e80d910118a627b42f982751cf61e6c837c9af1c670fb44e44d7391e60bc44d1499391e6268c1758992988b35cc7194053988a0e140294cab8a6a14cc8488cab01d9400e10190a4814f02240534e5d811a02aa6c1cd831cb906660c781990659360e1358d7897e323cc4e88bdd1392271c5f4c20516d522f65a4860117e105a645e829f05262272029cc450a6a14cc0298d8306962fa42fa90db019203b4016807700e205a48374be986961c8438f80c7212200b403b81690602400c0fa82d317d2448a801d0911d2300b47dc4d8380a6311403b816906092fa60458c1282d33dcc80140538a6a31147b98e7b182e360c45e805307022fa2029c34b0e421c7c0168e911f6e014c0b481f5019602aa748c7150e3e1c343d8805705ea01e26c1d0fb1d224474045831d22c52fa65f48e5d0772360a88ece7104d635f2622d099223a31128a9c4e1194544762ce85350a6644742fa80c901de08644f6c9ed053a0a4c4b3511d818e3f9c07782150609445e52983ed148144560ce831a988b311484c85350a6644542fa89ed01920d2c07751159fce17cc62982e9134626bc4e483ed1ac544460318240a21f1a841824c45988a39ea719ce3304ba360a84cd099130d3a4673890fb04d610246be4e2781963a423cdc5350a8234ec737910d1c4e15cc11a879b0b1534d612f8d349ae709ac12f8d72a21b39c487d826b04fe34346be5101a132305a3d9c73504061eca87dce7104be38ba873c20319cd426614f889ea10b28446b18a28988b31144c34b858cca2e127dbc1e51f6e0a12461c19d03260cb245ec8c3117941e618882ba9c47388c0f591589c471c8438f871903ea455c17349ed94220a3c4f048c38522278245ac9ed11860a3c45a4c9f9392327c4d14c17982e22b25f1c01b17c5386e14f829d1171386670c86050c06388a70cce1b0c023862622c29f053a406c4bd834b188a227a837c30120de41de046837b07c941be39087192246005417381090cfd014e390871f005a01e402990829073199409b8838a0070e04801504b9f0a07d281dc009242940de1f68f66a02b070405640a7836a029a628c03518a132fe29a8533197d400e35085689f7302240da80ae9cf73ee45f8cbf11cf53ee630186011cdd0b2e0c182ca8f6746443d9834498a7086c29a85330d4a314a7dbc315012643f27cdc31504ad339e1a28ce70f993d9e1018c9e9ebb07140964eb383d63da4748c08b050937a684385229ba30c7c15d4d69864602b26b1c20b193d34e610880ac9a6307040964d2581fe04a2622cc4519ff07ac0734cbf9fce314a655c0c90be9328e6f48fd30fa9327e39d90c30fa93206814806898cf08647ef4c639fbe06ec0564c53a1c617d2628c1c1248e04a2625c1f921cd31260e380ac988b14d4299872116a6039c33f80c70be930fe332868a983f06742604c178536268a609c0c70509302e41588490c0d2fe64e7829d13492fc63028e7097db031c10780ee97d30edc1df8d7897cb022c0554be3809208d48e7806897bf00b40554bdd8b8e27425edc13921fd2f6630f80f705552f4629a853317a12f5610780e697a703dc4234bd184fe09040078254978309fc1294b3588662cd25dac54724112d6e9168b5a8593143c1644bb1853e44525ccc545249d08ce39182328f7700ac3dd4b8d8a8648fa5c2c72917092dfe2a1922696d7132484c4b5587ea45525a6c54723b12d268c78dd08e571cac8c44b2d83fe466a3d8d1bb206d132e2bb87b0859b132c1664b1d804e088a581c54720fd2bce19d8b7e95d3033c7ae4ad98182445a254c18b0951147e285851e954b1d347ef4aa1888a475a548c21322ed2a060ff910c8fab1cec3ea4a258222497249dc0c91f5924a628a8f6684ef3acc13b8e9091b307640f280ec91a70cbc0c8831a918f00e485648838ace3fe20d2c433034921e6256839c80a7022c029805710f243f4128485780762f02425c02f02ea04ba41bc5770af21c9220ac4f308292086277913c903b022c0438f7c87b314848a983d8882b) (ReplayFast.packedGroup 6 0x125441580c10db60a3c02986130aba179c2f485370a6a25cc3948999090a123c4cd863f1b22249c4108397083a267c82a838b1e9120ae060849500a635e406086db105527be4f7863f13cd20ae30985bf236e130c2f48973091e25ac31f89670e52080c41586ae8a4314844c446db81821254029859b0db539c675a825b1ce13cae3948f2b0d191b6e0298d790182184c2df870d18ce46dc242848f13120ba439484c30fe61b6c4398861230626023f9c63f12fd148631f89da818323a4029852101821fca1ecc009001e083c05740c18b321c6438686130aba1aac174855f0bce17a42ec90b70e5a081487a828f133203041f684dd07b20d742448387133a019c7ce50f58e5a137484988310fa60d142f489668fe7148402985e90fe642de85b896e8fe7148402985e912e61fcc833c28f12f51fce102872d0bd2137484988310fa6259c357c2f10e5d14866bc8521130a014c2cc870d0c26157c63382f705d2179c2ec872d040a43f44be897701820fb409b84dd17d20f6403390668a4326146bc805321fe1c3463385e70bb225f41f685f70a821482356d1330db1148626e82050e5a0ba486b85210e021ab43578829104a21843f9897d13121a2c87a8571238e1e3c41d50ff80a643f62f489629c6b39f412f8d0d1c69239e473828f11d542de14789a0a12f10fc260497392e60a3c4d24fef9a1a095404780e69f3b04e45f4c72d21fd0c2607c82c281f7189407d830890bf18fc5f4885f23053d9e2cd86129e871ca45ce4df1a1b63e725cec4dd040a2e726a3c25b1a8d2fa6394863f17d1364605081151be131166c88c44835f04540d74f3189ea4342795c85f0db538ae61e86869c130c3c1294df18b8e13a43c2c1af0f0a1b6a44ec7330a450a46148889d051e2282148c29b0522259a6f2c1150c7e37926c5c14d05cd35e602985e9197f227c148896299570fb48c04b9da2662e724e3c077138d327e14988e698a7389c87e4c0b8df2451a4a0c941022a28725f1cbe31bd1014e029909897b70bdc355451d9c6a09746c241cb8142060c26f90b6828f3fbc8494053828e086402985350a66174c191851d0bea032465f8cab00e6072a529c29312c514760a3851d1fcd29464c2917f1301251e02591e1101b2e0c034451d818e014c0a382190ba60c8c299908301d910f621e8d7704b6362a21ec26704ba38aa0b0c25d1af1051e629843d2202051c03b88f2828f4404029870d028e086c7d78528828f14744f685f3087a314c03380530aaa15743868719028e1aac24482e9135e27244e0873b02720fb487f41478a3a4404629815113da17cc063843d00ce014c2aa855d0e422fe44d7915713921cd44068139138201c40338483028e26e40b0892e901b0fb48be451d98a64404039815113da17cc063843d00a614d4299870d1482147464f821b128e03b429485d3091e12547f280af1c4e02242768a4517f2004c5408a51022a35cc095838b1c11147603385550aba1c3438c8a53040a2034355848909220ba45268a45027246143bc8829222e135c28e480d94a605440338bf91ae61ccc4068a4d0272445c87f480d8e661c8403880670906051c5228161128d1cc61788f66887b0a7488089ed018e17cc629806700a615542ae870d0e3201dc475873113422fc421e87370d5612241748bdb13391cc64cc85370a6a086c29480ed0ba6121424784ed1fca0fbc4cf9055083a0e2c7a1443d934a1cc403b88eb0b7e1c842ec89a117e208146058df11052203403389a500ee23ac4d08f2b131a01c42af85610aba15041bd843d133a126c09c842722fa1a0c739924b1e6110f64f184830806266c0a3892702c2045426d86830879051e107814701d9302e1028c0a993f42f42e94c53a202314c84b90a513da440406385f300a626bc4e4820b0aaa1574838915707da327a8abc70d0e320ba46b986ab17f1425e85289a2a0ef12fc25c81970841217e422885e8f7308143dc4df18e6e148a6f2cdf104b637927cacfb703e93ace2b891129d5f012c756cc81238d38ce33282ef0d15302e39b8c0b0a452fa627186da938f0324838487f821207d2415c87f0f95203e7ca815e8c0f0fcc795452f82be3e543434377829a0b920d6c19f065d014e84c81ad00a608646554053835a426402982691b22099c4f682810be60ddc4d780ed1b96086c719437784ce09a44f685f3053a26641f78dca835b06b484c85350a6641dc1bb8986879f028c0da915886ef06b4029825b04d2426429a829306ee34344b783f91d690dde2998377005a420c7dc80a322b10dde10c8cbe859b46ac03441ada13206b410d89ed0be6014c12d82690a6a0b344d78fe5079e314c01680af01163ad475883a107a63ab41bb8eae879f031c39087150e3e028c052818d1d66425c0da81c7038227440fa84bf0a5e271c4c984d11e4d0b3684c805304d2096c0d689ed0be60a744cc83ef22ae314c01680af01163ad20d6c05313da2fa44c385f304d2026411085350e2a176414e8bf11342249c39b81ff1fca137c290882710563fb43f88849059a06b41e78607133e06041a88587097e15a431d86f7101e269a5f8c29d22a92fa684c89ed018e17cc02982690a6a1c8438a871f041e3f9484b81b5038e07040fa84bf0a5e2fa44d789c907da2fc25f4c29d1342266447589a7133e0fcc5f45077a0ee)) (q (ReplayFast.packedGroup 6 0x51c44e41818e6a0bc431c41479312208c0a3870d18ce08642f180b300a6072c8db916d098628b40c08323063e07a427686f921f6311404c893313b607e42f38053022a06c43be89d913ba27543de8819095506064118147039646dc05985e30bca179c0298715091e175410c916d21f631140e385050baa0cb446190fb063631143468198828f26240a38823016606041a289330356277a1a2c9d70302014c1a282f10bce1c546519037098e24dc4fa835f20b90d164eb85e705e2328c81b84d713e506ae27c91b68303275c0c081ab13be07a627b91b683571cd417881f9068a1f443c181e9236e130c27681ab022a27e405090b483d30bc439a863913f5060617884df1945051e059814712e505660ed9056828f02cc3fa85e300a617540a385e7104602cc386872902b2060410182f10d5e1f343e58861108a07a424787151272171c82e835f13fe13448ad41e98166184c2c385210d1106064f289eb126a086c8db85c7152245b41cb89e907163ac412e81c71b8d05660a380b302b2060410285e700a61c544f2893520ba0fb42e3835f16d627a20acc15903030bc426e8ca282b327bc2e38f42828f02cc0a389df0fea123c06087290c7e36420a3c0b30bce051c4fb89f105e240da0a3c73303f2179c029871509c2424c41388310fe221143e981590d5e27a44f2905d07da171c05083cb03d2051c1c4841903010b2e270919d0f0a1f0c135878305951e168ce865f8cbe1b620f4c9f113de279c08a84e70f09072e4c2814d063e0c8c399820512f2072c492418d831a261a0a6c985031a05344c381e91316179c1028979195625f23dcc3ed21ad07a618e8924829b067c0c680b300a61c344118c6705d20cb41e78987029a0c020acc4e10e660564135915a829b17941748733040a1c5438c898b12fe138482e9093055e20a40a6881110c226040f487b923312276059818d13c121766ea825f1bc5208e0598cbe828f13840a38b2c8e5708245c243cf8e660f3a37ec5b704a5063652980b38bd202cc47980b3031a0a744754639822a13940d540b380a61cac05986fd0436031c2f887210e2a1c7c3868719091e121435290bd01da14a403980af09da284c00980891c4e107c0fa903105b21bdc31c4333822a139462540b3831a17a45fc818d016617a437e872b10460bc424286a51382019c19948238bd217b42f987150bb2296452d87291482144410d80c7091e291424280ed1ae618fc5268fe50cc6460c432885d102a43048cc8a370806307c829472b8bd202cc0c68c168dfb1bf4059c0b3091e014c2f4889d104602cc7a4829d031a086c06386a5217a249c4cd80731e56045439540b3853a063405989a091f330f43454823831a0a744d3870d1046227402980b3031a0a744d085e91f3a17b42f985c3041e031c0768a9113323f944cf83ef07163d1a44ec18d1c35208e0c6832e8e5717a42bb8e188dfb02cc2f48a288c0f09a41338d7088df04544bf43338272400a059c0b3131106667f284c08167063405985e90be635cc0cc83ed135d0ace13f882284eb46348c541998a3642120c6d17f22ee17c40c683230332420c84841999fce45fa0c6c70d18ce086406385ed0be23f9c0388073060206345408c131c461024848418d9f6e066413f818d002a0acc19640b38166262208cc26904b637ba059c29d0166046447d40b38a3617cc08c8bf122fe09d42f980d7053a02cc08c8332879f11bc0e88be286bf13cc71a4333840a227441488610e6e26644c688f90c0e04dc37e4119816643d48bf40b391d242948bf85f101660f3c84840b38e1a45fc10c8c6705d2081439b80d722ee186c28d850b0be61c542ec871912fa24941f9889d104a209c422872b063e25e4199818317c625fc2418a511302019c331813902320d7c05988351bd203e42508411100a1d7a5f1c1151cb51cae492832d13160abc39591690c761fcc5f18982a2ff17a484c517780a6284a8acc3011fbd455e4e8829f1161443688689b8a2671bcc2ea50ff84120fd4291472f870a03aa2fac53b0a7a17d20d5c1f903560d1235bc1150406139c39781ab8f9a1f443bc8783035512ae1c5818b0d6e3f34255840305461fa287ec4f11fad43ee7fc822b006203aa0a4c2e305c20524120441783d603ba0a6c14d082e0b9c88889e2a1eb1c34843c30118cd415e0f580eca0ab1c5438c82af20aa0b9a3dcc4030f7141560f1831a9c5704547154ff5806a04a27cec5ad0b9d3d9e2db8d0c835706ac0ae4181830213022bbc5770b413d262d685d08a6317bc2984f2b8e421c7c07f812a9c6b10643fc4c3f9ed23fd25f1c4190c711ee631d86388dfb1ee45f18c3e8d1b18dc29f446f840a0454843905686bf081444e882910221de4331813908de45f40ae835f003601a2344c68d0dfa1a226bcc0530ba127be4f789f0818325ac147899a80a7014c6bc85e71c6a030236dc6db21f53ad6080845510ad39c606a81f49c6b14cc2cd8f6700ee122c2af9071070e03141b84ad980ee03aa477c08f04a91fd64ba828f134d030602980c11ece172c4c544a989521fd456c485f8982078c24046db84d239c2060c0530b361b6c02985e911ce030424780531af2030436d870d18ce0ba430985bf092a121447a88ef10be23b2415c82b1e55217e394885e8db7014c2cd86da905709a471a46db8182) (ReplayFast.packedGroup 6 0x3fbc0e18cfb077634247f9c459219d3fbe7d58c91007a02ba7e8c1c121593eae1dc83b507422cf467d921319993e5600c80689ec71d4c41d85c5238d326e2b980490fae326c7b791609eb315749194f558dfa48a43cf4f4789da451a7a1c64d0ca214c2798c33d0cde1c925a3c097168d3cb62cc85930a7d3cae33686aa9e4b1d2c2f3852903ba0fa26c9c0531ec9147628e826704b6364a788c31722bd19ae2f48f8d0cd60a1a784d04b1f193ac600780cb04863e3257cc63f13111f36319862f0e491cd633887250c66120234fcb570eb2032c7be466b8196095a333c5af0ba918862bd82428bf718a431387248a471a7c5d544a18aca19721a4c6bf06350d1e35884cf0da9081e103829b068d0cc639d820b06921f3443086630d161f4441685230e6a04e433582f10cc61cec105850b06620fcc30285fb20420d243e687c90ef2204441a86672362466431084a101f2012c57c466b85e21cec105917d230a181489746698cd619a429f4ead8e8a418c334864d0d553a963a586168e6b04e4331873506921f343bc881110c2199c8cc84330d0d16763a48c668b2f165c2ce4e5b8e6e396a2cec59d1fd53a8e39e86fa9d370da48ba4e5b84120ffc2914e3d841e38d637c81c89c4f1cfc42a87250d7a3f6a711c5e70e7e083c86c406f8e9a179c0648f650c2a2f143cf406d80de00040364e1d8b021c9270dc123023e0cfc74681f5031e440a70cc0151d1a015c1454e11899e10147aa4e0d828205fa705ced31dda10dc6fc4e0599ce3b5c77e843b1bf937be21b8ed498af14cc62b463587ee18d26f4ced71dea10c46fe4de58b5e173a6eac7150e1218424e0c20b1381371e38a87090c29370e0a08304817b02f42534db38e8a185a6c8c553086203e48ee4d73809618042a18eac94b71cdc3968a5a9ae336841308ea2834b15440d24d69841642ea5fccc4517f123ee0e188fa912b080444a4bc18b6e2f026b3c6bd1e610dde33c83769aaf16148884d559aaa355c1db83bf1b4d355e6d683c51e0d35567918f0f077236ca6a3c3a51e0935061e183b51b5934fe1c286129a6f0ed41d18ed097f33d8c5fc8ea504c2368a699c5550ba134b602b857e941f0ea46e144d389a6137c53f464b8a9e00a421d906d0c95275650789d52091349e1de83c31da533fe179906e99cf339c70184351bed339e21c84371db9328e176898e989741dc5ab80130842418261ec21b200d307e220835a982f152402582cc97f33d8c1318ea497e341845ab4be38e421c7c0838420970b157c7a44b6b8a9e41ea596c0f90a9e10bc8234a819c0a38342178e0a94b303e4218904694a71544781457f8afe0902528c02b222529362b99112948b007c7c74a41948210ec2188f2494833c442198f08946f28dc6938d2d085e34ca51bca37087610c46b34a379aae10cc6aa48fb806a112c47d4a0fa09210cc21d8ed4849700341254a078c3a19224b4c28f12d127fe6a88d3704c635024fccef104c63a7a4fbc089015d17ae2f58fdb108927d602482cc93e701244f9433384fe0cca4f9c54d059b00741664935805210ec7c746378c6e24d24f8c54d044527be88e82691b96099c88e49eb9c8209b46ce49e79c8e3a8c1318efe93cb0e941db8ed091cb3a641318e3a909f38f41318e9a8f0723943c1427b9fe609ea3e5c7390b8a213a3c1c7cb0f052786390871f13bf041c20f49dd9c3a10bc70849d989be367a4ebcda10d0636924eacf591bf527068618fd0909b1cdc426498d84161cec862484f8c12213c3e9834691cb1f2c10181fd11c925161fc8a9c90c70eb478d410b940e042c43183c707863cb24a1c4c109f9203e09c880f230524e627390c68cbf197c885493789de434244ac20303f2225249ac10d084522e64c488b905e2221a493cfdf03b60b9242fc7150e32217a356c7210e3e1c6417381f5124e41e2270c4e10d5924ce2ae85cc924f1c8438f810510fd23ee081812a9147157c1c3489d8afa0dc2422c0c907c920c61f7894c90571cd467348238e6a439a3e5c20b03fe0814471478583b633fa20bc1db082d1e0e48481f912891df608091a68d5f455488b46898b6a0e6a14bca0f14520a5c4ef46398112021c0fa452182fa3f7a27cc3fb07da228a255d19f015902ce059917f095513de390871f04fe0a047ca44ab816632fa20ccd690ba90f2e390871f0dfa23bc7d5435f91460fb445541e98012002c06a40b38166125c05981e920e6294a1a2cd471a7d07a60f48986866716dc12a41e980a602cc56c8ff9042a17a403b85e31fde1c54390871f0e32271c2f280ef018a124c0f48fa30db626141f6897c83d3184c89c81cb870e122c1b841b1812607d2059c0b311d106b60ec9130831b16d47f240b3816606320ccc1030251051e2f185d481672624059814706460662059c0b3033106ae01a80af029b004c09540b3828e208c05980530e1a319c0e582e9063e46dc0f486fd21f61be46228099090a24944bf898102720cca0a3c14720ce053424781ca829b05342f188230166014c0cc8219039645b40d681ab128506b68db81c721f6175462241ab8e1a319c8db8a2d0986178c174805321f606ac2ea86130b0e20aa0d5c63f127906668338146829b05342478823029a46dc10d80b30bc645b40d68f5d131646dc3868c67145a014c87d8de512fd05360a681ac828f))) (q (q (ReplayFast.packedGroup 6 0xf45c043e7808610342058ce308820d6c01c8391877a2cda122c085008611449128f5b17ae2f1c6168b3701b62bba042c08507720214122840d0a8a0e442178bcd0816007c4038aef0fc641241bd8ca887230e441d08cc687230ed41c48ce319ea2e1c256853d089633345c04245881a010c1dc83b507420f9c1c88cbb24b20914288850b0df231242e980d70bee1002122c5450ff61ff43a988050fb241242c0840b06a600a41224581887610bc12243918a8a14242d892171fca17442ea85e70e7e0e4400b8037006a2f3403d8e27100216ac90787cd177a14fc2c08aa28b57143c2858cdd16e213b4278843b14f10f9e5908b7b165d0e46856808d1fca388c05542458a7a16c465a8c9515422da2042c0431916021458a83a7077a31cc5bd8c7e810b161c02183e7048a17442ea873f010a3e2c288850d0a163f946b38a6c810b17dc2c385110a1602b406b84010ff6200c3f08799211245c45fa808518e642b4016803715a2488c5d140858a22143404285ab07210916288850d0a16168c2d885b318e62fd404283910fde1f8c3fe904918da24dc05680d7048924de4f88c731ace24da4f8c5110a1a143c2858a8706d229b249bc5110a16174c2fb84010746035c6248c7e87cf010c20685110a1a143c4f885a30a7216bc2d685b10b6631cc5fa808507221fbc3f1904918da0f9c85e8937091e32442428495151a18fc54543e7815a45ec1f38abd890a0dc24f8c5110a1a143c2e885d5217a02b48db848509da299490b85e707cd20062e885d50bce1cfc35e8725088f19c45b0413f8a721742021c0430ace04fc5a189f1157a2e542b38b4313e2309c9118b430bfe0e9422380390a22142c3c887970ea62004824840101ae2b6c1b98c9495b7023456d4c278776309a55ec043157a04fa2ebc5110a1e142c53385d70bce1d143074abd8ace2d0c4f88381159127c62ff85110a160e041348abd01be27c42004c3186e62b5a5a1c55f0ace14442858bc7186218141c08b4315dd30b6287838106e62bbc654801d128d303e1b98ca8888f157c2b38447178e0efc57f49f18ff61d4c8248373174d111e2af8447166e0e0455a801d13e215063c8875320920dcc58d44478abe099c1df8c30827f010c2b385591786157c68082691859010e29a840d0a22142c0218541181e322c1df83a5162a31cc046920f1fca3f6c63c84b5027e201c3fe8d09088e1002607c5611746341c58a8267181d341e288850b0df2071c62485d301ae17dc20087fb100a341c6078d930e121d2c3a685070a060cac0ce90969a5f037c6074245848a1002683c535011a485c9078d071fc92ffe0e3840b015210cc5ff4d0981ae3122683cc79096a04fa67dc5250c1d15060218541190a15546458ce9877631fa5ffc03516b915060218c7f0776322c2b08ba30a82303a57ac0351fa115062a085110a16181457a923718da0dec5688b4381be10044018b3d8f32488a57ac6050a22142c41d883f0ea62004824840118da037c1bd8ad0848b181460741a383464122021c40d167a010c12247bb876e33d2122c245076e0ed467a42458a6e14d42a0856107720ed41d08bbd19762cbc0158fe5179a33745518aa116ee10ec3dd8245184d2a8e8ba917117fe096c6134569a4c2108207ec48f150d0166288850f0a16123c5334043877215a459e840d0a6a15042848ce919f610bc5e6840b002e007c01488070fc641241db83a100b215845c08ca915622bbc66381c3008603f202cc5350a122a8c55e8b43174e2eb402c81c301fb02347f2801501fa2bd267dc56919d214d467d8561176e483c1d08bac99f7130c29a83b707422e1a674caff0ac20edc59b4569967a161c20682210ad20ee46744aab806a14240549253011a021c044812b1556428a674c3a10a8200ac5e685350df2174c67d8d07015a070c674802b24ad341e2a0802b179a14dc29a8b29164221e42568013087e108a67dc5f70056144428580d70802200c3cc8541044533a65b4920f16e1333621d843f192132be25683a119812cf659e840c99231434287850b14ee121453f444b889640e2021c5110a1e010c02c836319512f362178c90967b2cf421a842f076e0ee41d08bcc967b15041dc83b5076e0e8459e8bcd19230d4c84e840a979b14d45c38555166633bc660920f19c12e1e67a8b37198e483c671440b8a1a143c30e840a967b00ac59e85550ab62f1a59ec02b178615841db8d0095eb00b47ed83dd011a12d47d381f4827f1874553850d0a1e104c20580f301f2109c5ae803503860054054812b027e05c433f4603811a0052223c603181d10366978b870a1a143c2238c9100520ee41da83b707422cf467d8d09199a16c49078ce901f210c420688090fb60d4c2a9908d1799111e1bf838115ea341c6978b87088e33a41b98fef195e1fac3f38f6300961d9c4049037084e0d6c01c8b3d01b63e527b1c5410abe3d8c6844447888e14d42af8d09077e0eec1d28b3d19f6483c6664447888e2cf401c8c1e888f0efc1d383bd1a12333467d85b1088e21e4005835aa0a716c443c504b810e02343cf50498a22143c90850378a1a143c07c840c9fdf143c1c0837315ea47846574fab82060052697cd2f1fde3332697cfab19220e941d18d2e9fdf40dc7f78b3ca06f3eac64883bf077a34be6848d2f19f53fbe7d58c91011a) (ReplayFast.packedGroup 6 0x143c53e8a4309e224520d4c497092a123c0019147010a1c140e786ff0a1e46d41528a7d1486245446882f10d1606a443380df16810a960018497092a0214206840b06c6451c28788ff0a1e0a941788a0c881710e4205837f19dd15de00180850e0a14440e7850f0a16299c8a38a3d08ee29a424b890f09e30bc441544778a1e142c288849514cd112e17882a4881710ec21c8c7e854b1c140e781d50dfe23e20aec0c907d1000e0ae808500861034287850b054a000c205841309d626fa209c50f1365102e256844b0b3e143c2858a210a1e13b41b1863f13890d8e28789c280b31444287850b14ce016424a84ed14be29a431f8a6a800710340218085054a12b4225837f000631e41db8fd519c5000e2068085054a12b425a804308960e141bf850d0a1e187423b83630fd61f9c3b388090816104c2178003000a2b44697806888ef31b423b8ad686c71444287836106c614ac000804b179a2b42225c4b50a22143c6538ce108960e04642854f085e2f34205800109e1112e67084b5194e1444287838715d6112c025840b09e3487c1b144b586e60dec1bc8aeb190a338423bc01f0a9e2f32152c15d0a1a143c50f415d82ba08be286850b090a288a0dec095073906a638281cf03aa1bfc7cb41a38e320f6c240415d890a120c20681a3095a057421d842f16e206a41dc8b288353070c245906882bb06f4021808502ba068c28483b7077208bc0d488011a0108be54f82a5156106a6021815d03460edc0de84ad0a1206a44008ce2835305740d1840d07720edc25981a9166e08bc223c1c70a0d08be25689290a9e2f342458385003e00a48348ab883531034205880510a2187402181a90a9e14247d185cd0d9a1bb432188370cfa3f220dec40d008602140ae81a3096612b428885090a163f941db83b9166e2ccc54f8b29035210bc7d185cd09e213b453041a3890a068a0a6c00b0299068e0d18427095a06f411781bd081a010c04284ad0346112c0ae8446889742541bf8ce108662df2223c369091202140218c85035212040f5857707d108be0ae808500861444285839b1fca29bc00583fd06b6232c642838506f206a43c28480837b068c21384b302ba010c0de84ad06d23eb40f58447090106f604280430736002c1ad8c85154e14247f28b15035206f20d1c4ad090a120c0d141bd877e3e8c64541a98af219c429f41a3891214442858a61010a010c20681cf03aa1bfc541848b06d2245c4f19175146227ec4348e3305de08bc432877b02be068c7ad922506fe2f0c599855101b60b320d1c50f18f231b4205921f1f7d05762dc85b10b6a068c256839302ba1214288850b090629820aec1bd077e130c2428489010a1034288850903a6073c0ea86ff0a1629c431f8a73125225342458911022a06a43c0877910c2057471982f1145e28fc19e86790e861c92200c73f0c2906f6042840d1a02338c1bf8c8b0a9e2f3400f838515dd068e2d881a309060214680837f19161034242850d0a1629fc27f83b908762cdc0e18b80834717140d18485076e0efc1bf8b15090635120d1c085090a16d42d8850d0a162a64307873f09fa11441db8c84810b10342848587010a17fc1db81a30896160455383a5077e31cc58a808d0b1231e420085ab08ee06f42dc85b50e4a14941b485110a12142c53784830912215453088df0c7e29ca0dec479154e14247f28fdb07ba12d40fa81bd015916ae639808d0b1231e42df850f0a1616ac7f28fdb07b6175c2758613151d175e287850b0c7a29e454785d70c1e18fc39f8a928c7b143c293852509de2aac3078b5d086629ea2d5c5110a1e142c29c85b50b560e4c1b88a6709de40ea2d5c50d0a1e142c5438cfb15111626238843f095a21e429e841c88030edc2ff80d70a22142c2c488070ffa10022c4c61d0a1a143c2058413084e10cc07991eb16b916061b981a28897068c1b98085076e31fc1dd8084834702141db81a319d202140d1804308960f9e1dd83bf07ce0d6a225c1a3010a010c206842707760efc22583e780722cba0d1c085076e010c1f38c6d08a20efc0d143e7810a17fc1d2840d076e151402185110a1615c482487e70fca1d4c3f188090ffe20ec2008589077e035c1f3858108a2068a2c0cc7918e62c540468bfe87cf151421f81a318e62c54256920f1922168c31e883283472f5c7ad92250345091601c808d015103f6286850f0a1603f453b4085810a0f9c12245418b6214fa1f3c043081a0f9c213835b244a44e48678bd7002e0dcc0d18581086610e42a041a3956a2c6c57f81a3244515061f3842706e6010c1ad800b17ae44e491285408b03143c55c8b6301b6251a2a0c5810b56412413387eb0f321f821f3c043081a0f9c225800b007200cc01f83730a82102c2c0857120921fac3a98799107616ac91587e1a4462b222d5caff176e2ef41d39053175916066508b1b193a0e9c8298c948a83202c40387990fc641246189223174d112e1ad837308a211046508cdd2092487c20543e7881a010c288850d0a1e142c26183e706b60dcc1c0848f0882120c5338a8722ea0ef48d48a3b0896102c40588070f321f8c8248c311636488c8468ba68897143c28589fd165245c41248bfa87cf00e4019803f077a2bfc55a8541244509160428043081a091467a844b07ce201c3f19049181d112e213843906b6)) (q (ReplayFast.packedGroup 6 0x143c27584ef09da03f6242849714d6252c52f841b121d016602185110a16143c53384890a1e142c288804314ce01644a680fd00061c140e781d50dfe29c41628a61032e18ec316848b122208bc71542c580861444285850f0906299a042c19b01090a960168602832f143c285851114ce120c04ec4890cb501660cb85110a16010c2868a6d00b213d453984f3098603f42878a67000618ec38287030dfe1224245865514e21294488853d0c5218ac58c8fe5013a1b5443988610d0e08be17482ef02de28ba04ec3bf0139065e02185110a1a142c536805909ea13cc07e850f14ce000c1ad800b0912195429e86290c560e6c58c4059845e03f40019267000608bc23185110a16010c2868a6d08fa064c07e850f14ce072410788cb07fa29bc82e819700b2102c20a839080b3165424180590c1d065e23e8193032d08be00180430a2214342858a6d08fa064c07e840d032f065c29c86f51266195c82e836283471bd42ea419788160f7425f40fd832e000c2ae85630a6a010c7f280fd000615742b184b481fb2cdc04ec3b7162901663a2873f0ca9010e00180590d32010c04e845708a610342ae86e70cad027600180590d32010c04e873f0caa15742ab8612813b000c02c8699013a1ba4809409d813a0164001914501fa10342ae86e7240103f602c80430006158c7ad83e70caa1b9c117409d8a1a142c511809d00b21d0433e8e7b0005027602c809d0a1a143c2858a870e8e2a2a04ec48500b2000c286850b0d322a6a021c0590e1a1c2c001863b0c5a18ac04e80fd0e8e1d3c021870b0e0a14340e786ff0a1e292454582c50a1e143452482e909e20bb48778a3281fb142c04e850d00b21c2c38680030c56143c0218a86813b0a9402c87090e1a000c31580fd23521fe425e81d9034607941f481cf0dfe143c2858373081a16fc3738369219629e454989591476235c272809c854b016438480030c5603f48d487f903461d1c3a086588347000c327853d08ae1034499874d065103f602c80030dd21a64809404386d2010c1f440598006068c22980fd00b2142c50d41a38a1a03f428581a3054a01642418a7e83470a940d1857708e20c2a0d1c2a5034607941ef84b70e2611cc25e41a3854a068c38a836907d1068e2848003054a068c1b783930a8214bc29f45418a12000c15281a306de0f720d1c62b097a078c0f381a30bf5104e205853f072612fa152c2a501fb000c07e8453090a016420943e198c2195207ec48500b203f48da805907c2143c24788d087c314a402c81df03ba000c284850f07fa123c53d85e71e4a0f842fd90dd0f3d13c6286850f14920bc448d44b5877e0ee4645447d8c5218ac3fc444b87c2195202cc44b00b219f421386590005112e21380030dee1bd420685631eb60e461f3822f872233d202cc059054a016400184970a1a143c24a8a8b123a2a444ad84e5022a08bc276852916ee07649188f88845f143c4ad891d0c761c0c0e981cf0dfe106c54b405980b208ba1f0c55d0aae183a02cc48508960f8425b847307c2112c25b805907c60e4c33a866d0cf21c4c0f88509000617ec06481e5084e12f4565848b0a7e000c31d8705039e075437f850b0ac6155c307838722ce019c23e83fd117e12d4446447d946a12d449040598e2611f402c44b783e207ac284872506d2120425b83e287c31c6422581eb07c21204001862b07be065c298444b889608bc1b7836907ca0fa400184f1034618ac256853107ba14be2b1840c89e31af400181e308ea1bdc25e444b884e000c2448658881b103422544e791560ff44e444b585de14ba225c7bb18fd106e27386d7127110361da83bb19150dbe2f7836f07d10f762ae8540832f000c2ae8563032e331c1d08c8a832f0e941db8c72810b065c00a405983ca0f7426040038a1a142c02c80031445010e0f584808007000c042840d09e2010c25a83e307ca1c540f284c0808713c4001844b07c6000c278844b00b2010c2f3841b0a1e142c2c08a8e8897112c042840d06f20dcc6428435195e33ba2c0c50f0a1621141fe88d686170f8c1f28715061515de25c84bb0e2a450a0cec19d21e513c602c850b0a22285a225c0590006010c27885110a1a142c2418a6114fe0da4225885f0837106c29844f1854a0166242850d0a1e287c247800300b213c42bb8c73076a32ea2bbc3a1074631fa278c003010a010c2d54059892e123c2428003010a010c206805909da15dc27885810b573d6c1bf8b33074e33022c0c003010a010c6428c7306f20e941f18c8b0bce3e722bbc40d00b2000c287858106e615da2c0c3e3108a179c46883fd14f515de042840d06f212d46578c8489e30ed421783b9074210ec65d8b2116d223ec65a444b87c61e7c238836f03ca1304205c6c10d8a14fa0d4c5e70f3d000e0018085081633bc0d483b5190906a620581a9010a010c2258b3309063d6a225c003010a102c1de8cee881706a4021844b076a0eec1de84f106fe322c0468b57242e16c4553840a89e30dfc58a444b86fe000c0d4804318fe0edc1dc8cf5165e16c490b8fe5155e102e284880086c71d147968616835306a4152c50f0a1626fa0d4c497092a123c00191470aee0214021840d0a1a143c0d4874b0e820a94205836315162a5454b839309c617042e68cf486c7143c31f891f0896293a152c705039e) (q (ReplayFast.packedGroup 6 0xf1c76d465d87f6137485845578aae19723d6c0610f59095640d81c8812f025c2de82548bb7176c14e87ca916b034400a477f863607d413e877e87ef0fdc45a444f889e47b241ac08d007202ac463855f0b62175471185d080030004002811a904b00ac7cc89d2882303e420846b19fca06722c8c6b1099220d4412846c8b1f1c6438686aa8a5716ec29f451f8b2214ac2c744c58afa38720e6c663098a10140e6851e84bb097412d8d8e84bb38bc12e8d7c936726cc73e49bf867e207461f9162936b099c1348dba9367099c1348dd292730c0c483843c89c31c5430b41ff83fe138227bc4f7079518ce0ca8938882b18cc20a49a58e9a3eea2e6c2f50b99256e2a48b1c92b31cec52d483981163c42001c00318391cb619a883889c31cb427049518e5a2e7243ec02b10f917ae2f5815c879716dc1e5482385e2208a165c72d059525363158b5a85930cd416444d389ca134a3d9c2eb0f65252e84f8bd0928f071c48d47ab93f239020c5c18b0f551ea6064879e8533177439b82990f5218224a0c349064924e6156831a926f15ec81846998d1e1a64392492b83860234875444b8e9642f422549218aa6151c723491f94360ffc45d491d805233e248dc91b1a6e3b9c1d08ed692373b9477683a91da5246636186c71e59245e26084bb0d7a141a48ac9b71256266c8a989bc9223366c76883c51dd1222e1fe83ef1115243e2a7835285f31d1417c8c66920b1cec4e048f99c822d3476948df813609246c448dd8cde0b92236c72d21250746202846d03a2426a46dcf371e960e847a844a987da12a246bc29b22412346059882e919b3dec501460987fe0a7c30444fb89f61192465c2f1200522ae3a18c66887b10f445548bf9d2e38e41318ecc8837082420d48ab9d2e38e41308d96840f1cb41038fd321fd2236121828a90ff19bc17044a9898e12a243cc30f0f0921a616a82428f0b085c17a81410f0a0b8a431c19f0a052136104884c90bf176c42648459d2a36541308e3690571cfc7dd48098bce0f8a403c2f70cde0b8c0ed8fe08fcf1f9c4554803841a45e2400c2170e9a0bd47ef47ff84323f823fec7cd08451fee39f8c6482c7058c0e447f7898e137c26b895084b316ec18b82588fdf137426b89bc8fd716b42d787248c6b18d44f647e7853626823f2c9a9234626d23f0c6391ce11eee40891b08c6b440405986348cab17a432a47858e163f7a3c0c29b13491dee4a089048ef3206c10781f501da028c7b547478b5a16cc85f47059e220d343924703940a26ba37fc3ab1e351bb632686510a7d1ba672982691e451b5e40e91628dab45343ac41738dee1282097c02f02e604ba362c74500851a1e38582e68c8716cc32146758192030c1cd46719e420ee46d8466d8c2602cc2ea86558e7e185a327c70b0e32185a321d1f104a6023c145463f8aa632b231ec5e7113918d6063828a835303240d446298af6183a1ebc5b3081104e6331813907ee176c05d83d70fee11b2307c1410c31075630f81d48c0719e46c545d79e0636941328ea68b9b085c70642c580320b12259c5b909660e722d5c2430fda016c7be458191ba1e5a2bbc753161d094612880cd1ea9150629a853d0cb914be19d833923ed148610b85208a23145c88c450f884e04b4702450d8aba1742278c61d01f247e2275c56306b504c607f812f0262059c84044b7805e3eaa25ac335026e1e22257c4af12420fbc48844af87da2462252c0bb0c69121e62b8fc888fb1d3463343e784a2094c00983e688ef151c800441d818e304c7be81f50be218620d8c251011e06c220dc7371cb60ffc5d84415895e1072206ca4115010f9e29c853d057605221efc7f313150f7676e8da507723bca1c8c30505c90e3638c8d2d05c90dbe3418dc086c716c41ce423384662bf2194c3291b4e36b41d08daa86530ca478383a71e090ca61dc8862860f14e429a85a0828b0cf40a2887f05db19bc17142a9a0ba1842117c22f19120aa48fe8b130676409c1d98c70855308bc6448c0d04be2fca117cc0d23f62fcc12d8ba103b30cec0ef81e7067230e41938325211a38d20eac5730582163441d8f6f01e208dc00282a883a7074c0ec8cf719a607545df8ff90a6a49a41d28cbc83a707545df81d322522b9a0ecccf719a60efc59841d383aa2efc1768b090036076403381d3094e02dc669871f03e61c3c0f085150a3230a430b80ef0c0a037c466806911b61d7c3b3875110820e345bf822f19790bb60ea8133177d01f603e8750858b03646b9422f980a33da0ecc5170a3201240258fb283ab07641178c8703aa08be600825b185107560ea90591661075667e822f03a6075404582ed188e0ca407882ab060e0b12194c0270aa23ed2176c08b061e0b168f881d8845f2de46148267045d0a862a882a1140d08be598808b006a46fa0ecccf704d230a20e9c0f901ee074a0eac61f0c3a074e6238ccb19bd073e07c8433032f187420840fd8e9a184202cc33f0be21c92021d05d0c2d000e28880030086143402c850f090a2992001c059091e075402c800301fa42f432c40fd832e0164021800301fa1d0435e852903b212f431581cf081a121462541cf8c56158c1ad800d090a108207ec0590086000c31d87030a22074c0e786ff0a1e03f20eac0590086121c23b419780b2010c001863b0e0614440e981cf0dfe) (ReplayFast.packedGroup 6 0x1d8e1d481d303e607840778c488ec314dc2d0455b9962324c202c553022d0aae00e911281cf039c5668007173e101462a82ab080a3154088880b18d210ec31f42ab8222129c155863f084e011a202c3a903a60dfc1b988c9094e316462e8b110457036c60b4117803a46b205ec4a7017a292491140e796b20ea40e984551aba323c5884007800e08ac1d4843f03a5001e073800718be0ea40e985150a26045c073800718d208ac213861d08a231542a784551446243c3ed88430c921b343b08b58800f1d8c47f83a903a608ac22888fd080a109c08b855b094e2c2400388f50ece1a0c3ef885b1925156e20280e70e3e07bc38781e10e36156c429908d1fbe1854483905105c9214e08b822b084e0ea40e98451087e115447f8405120223f40f981e101d2214c06d888690a72bec58b8b3f161a214a480cb6d19b233445b58c7691ff08ac1d481d308aa114447e8427022e039c0ad8a2f16122d7c1bc854f16ca012c8008a5b16d923f608b8af70456109c07383a903a607cc387851303c21464228843f08aa288c5698ae31576153c07c861d1fbe411c52f80ef15be0bc445089a110c70fd44cc48538a9e48223b1c491045518067ba88528a03187c1608bd31ef22e62202c22b01ce0ea40e98455207908ae115901d144908ae4bf811701ce101451785170a2a18042ad81e103de05fc819822b001a107c2cf837f081a28dc280815b085e2d7a202c5170a2a18042ad81e103de039c0bf90330456003420f859f06fe045c47e84050a021032300c11701ce011a280cceb16e631ec5718cd102b610ec48641179482045c25380e71461101628b851511fa240420288fe822f0ea40e9845301ce161c5848a2505560ea40e9811708ba315208bc0e70b0e289458482ab0c020ea40e98449022e489463d41178b0e2c2407c815b141a006c1d481d30a26145403587630ee2045c0cf85008c03039c2c38b09144a0aac1d48a3d03a50aae0f081ef02fe02dc1d481d30892144c28b80290a8e29041558ae30862290c24d42ab805207840f7817f016e144c28b8a0d093619f4811883f0eca1f74035885b02b610c462f40e78266406c15590d3209e2b4c58b84a70e3e07cc38781e101ce3044308860119050aae80d82aa8ec303e43ef877510c60472155d0d305562bc41e28ab68557434c3b08b3905560eb466442aba1a61d8459c82ab02662c240f981e114d2342c21d80e71866036445d4a698a2a14648128231001614f41cf476182662c243b083c5189d1d8609984a716120aac53480b70a2e145442d87d9107a2dfc3b080f3083e308a3b0c85b0fbe1dd401483a903a6144c28a876094d300a41d481d30a26145407c843110b61f7c3ba876199aa0472155c133094e2c2401483a903a6109c229843f05562adc5868b3f1656216c3ef8775023a067c53542ab884e04cc86984a70ec21f7c3ba82aa8ec3216c3b042ab82662c2425390d314d20aac3b0c3c515e10aae213802901f204740cf83a903a6114c2a38a0d10b61f5c3ed80f100fa210c5368d0b1806187450389350d9a1ca432f832d05561d82536c42710b61f6441e802901f204740cf83a903a6114c05b8b7f186e29ae42d87db1086151c1d481d30a2614546918a0694d30ea40e9843f084e434c09984a7016e2b8c672885b0fb220f45bf8c2294cf0ea45dd81d2807f00fc9034a658a9e37aa530c53b0cb5297e5698f8f15ed06260c482c894b7037c5a84a499f7a28fa510c55d1441290e33e913f06a529061d4845303a528fe00e804900d528f622e8ad290170ea440581d2947700248a44a35838a2e3a519c0090481202e229880a909711544254a3190160ea48f981d2800f006c035813b000d28be6348b8902b62bda511ca230052007c55d4a2396be006c5694601991a18046084a218b661bd42e74a178d524812502c5511ed921ce30e861f1772332c5cd4833804e444a405c1ef03c21a74819838502fd1f8e30d861d0c3e40bc6214761861e31322d1c6a90609001e0248006893f319412143c78a7a14dc2e843af8dea174a1d4c3c707520ebc50b43a987520ebc1d18c76875f0dfc1e383af07460ea463b83c7075e127c1d1838115bd127e43983c7075e0ec41d1849f24d62c9224fc873093e3fcc576449f894e21cc1e383af07620e8c3b085a3084e2c9466c8cd1093e03e40cb880b0f32488c8468bb28ec311042d1d13916490f1e60283c6875f285c1c083af19660ef45919139140a168c25380b715ba0dcc22b84590882325c6678aed196e151430e801b10661f8c41e87612485281650283af143f157c2e84a05940a31f2506c0490096001a502ca050a321454506839706fe285e63a83b51965210659e8840940b0ea41d1871f0e1e2812506c71f0e1e28341d183a9140b281463b4a0d90e616c465983b518ea1c7c3878a0586fe185a4fec00924b527ee30e861f18f6332c61d4873878e0ebe43983bb075e32ca439ccc90746335a1e3c5150a323fdc43983bb078e2c92439cb39077a335a1bec0c906fa0fa23e3c4ed2369074643a87c710e620440e84945805a44d228dc51b12890f666f883d9048127e619c874d0f9927c6174847d120d27160dd8f868453159c11449c382023dc2466c8cd23c113c60ad84f0938303e4218840e809b154c015842f0099134626e84d11445231e6e182e68f97)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41fa22dc43b103e4044487409d88b648c4315809c805f00bc31c47698ed21ddc70f84351c1d1dde214842b1c251da64ee8e208ec7034c7d6475b8dc6175239ac33905aa0b4c2ba8725812602f238fc66f17b51c6e1cd83990b7212f2295c339100e11341b2852a8e1f26ac26489b08e0b25dc8e08988800f001c3bf46a3800e27e234cc0070f591a560038944898b001c2624647800e1a62322c007137d18e60038d248c63001c3f04163800e058a300c0070fd517ee00387fc8b17001c4014575800e1c122adc0070ef104c600381308a47001c3514519800e2c9a0d8c00703611076003841c80b3001c02c4145800e051228bc00713bd145600387348a27001c3b44509800e386a253c0071e1111ae003863888bf001c3e6445d800e17ea226c0071e6111260038786881f001c3c643d5800e20da1d4c00715e50d9600386308663001c8bc42f3800e3f3a083c007020d0b1600391368507001c80241f5800e0a0a0f9c00710a907be003904483a7001c81641a1800e1ec20cbc0070d290616003900882bf001c7d140ff800e3f2a07ac00701fd039e0038724817b001c0fa40b7811a20d45ab404d8a8a1804323404781ea068408e4007808e323c02380e7000e0ea40e9815f009a2bec92a80bd0cfa129c58480b714a22c020afc1ef008e057c584818482bf001c8538184808f039c01480470752074c289851502be0edc05e84a70a8e0ee41a983a1189e109c21d84fd0aea33243798cce830b011c07383a1076e145428c8bc917fa2eba0afc0bd0fb220f407384a7016e151c2c585190a260bcc023404f85e20cc2023c0e70752074c027867d0922057c668844923de332c66c804716d9057e027867d000e0e1425380b706f632640738b4d20462ecc41f8b090fba10c4581404f81ce001c1c284a70a8e0dec64c8aad00ce0ea40e985130a2e142492a8b6d0052214c0a8849b084e114c21f835319b233443eb87df0fb6187407c8753100a1dd4421840f032e04745cc8a0708d606140fc815f0eee20643ad90cd009e0f547bb41ef8c7e039e0738381000d07861ff89ac81cf0784003837b18de31dc0738c7507a6144c28c8c1103e607bc53741f398ee001c1bd8c6f01ce31d41e981e10a320fe44d741ef8c0a0e1425341e1800e1c7c387913a81cf31dc6028575191a0efc58b40bd870a001e0038a22809b109c48640478fc624d2003c0bd01ce0ba41d481d30a2614540f084ff000e0dfc0e28046800f078405e80e7000e007417481ef13a61e5c3b2804d03e6054462d855a83e71c3c289871b0a3240cc355859f19fe3362026c0e7000e274c3ca88430c7e154c28a85130752074c0f084fd0d9a02f4174870f0e361464026843b03e60544819867d0d56167c3228cff0c3640bc66841f393a61e5c3b28553003a0ea40e9811718b61ebc8f7844d16c907be28a85130752074c0f084fd0d9a02f40738007003a145c64989fb0aa2088c3cb87950eca210c322867d0d06126c253815106f2316c63741e1817a039c00383a903a6109c22a84510c7e2d7c649815b000e109c31f83a903a615448d78117000a283402591dd094e2b0c1ba845f16c9013630e804c817b0ea40e991f30752074c22e83a903a6001c2898515017a18fc2138364817b001c07382e916be202c0ad80bc800f001c55f80e705d20ea40e981f303de078428c82c50a4604440ad817f0ec60dcc22888c919da2ea458080e9175e34145d947638cfa2e9447e84a70d3a2f3c43989348a47001c2918b44858b001c3b184a70f8a2d141bf8ba517660ee416247c58ec6129c0038abf01ce0ba41d481d303de144c28b81e10222056c0bf880b09362f3c228843f174a2cb45dc4763800e2afc07382e90752074c0f785130a2e0784291817f168a126c0ad845111f9148e0038111191e0b1647f8b0081cf001c48080e7174a0dfc253837317521d8c5808abf145e2f241628b9681cf1d8c003890116022afc07385230cfa1a846478bcf10e610ec52245238ec6001c4808b01157e039c1d481d311ea1f142538a251462153c2918bce944b001c4808abf01ce1d8c58087c5094e0de45d4804b11ea2d1400c83a903a6109c229843f179e2ee448780f90fae01f45c88d2b175e01fc3a847c591ea2d141a8801911fa05443e249018752074c4808a25078a18fc1dc84271776335a518d03302a20ee44298b6c944b1d8c0738a231202289457d8c4f0c7d28961d481d323de2fac0bb8e9316562cfc33e842f0c3a2912480ca23003a039c1d481d3144a28c42538aed016e05dc4808e9294631aa41bf88f516bd2896511876301ce28945178cf1162d28be1d4915103a528961d481d3144a11445174a258752074c289851509fa13fc366819f145a2894517cb1704da3232512c01d06fe350c253854924461e5c3b98a2504da2cfc59a8b2a944b33947cf8d0a94470ea40e98a2315a611446768add14ce2bc41d28ade94471d8c55b83ad078a2b746028af0921b0ea46ae81d2920319f488947c58752074c2898515174a151c480842708a610fc42d8bcf17721f7c3ed887301f21dd442186490f8a0472480c3a903a6144c28b8515093613f433e86a10d9a192c5e748ff875249940e948fd8752074c5d2854714b22ee42248ccb179e29945cd48f58752461c0e948538752074c52c8cd10892332c66c8a651881) (ReplayFast.packedGroup 6 0x3dcc29083230eee2962290c4ab056601dc512838f01661b5c09480fd0d2a0cb43a185208d2b01dc1c7831f14b10ace2558a2502521a541598abf047702cc446833f018e0864039828b0e6a319c38487430476156c196423b84760cfc187824d062a3dac0034695895621745128211063a1a547b9812910f22b0c45b488d801e283243cca2509562174108831d201a1a5619f808b036a102434a82830a7216dc0638abb051521762558f7310f22894094888d10ba223443c8129116e2892446c8792122289243cc4ab0116498a255ca2509560e3c10b80b3111a21e417a85cd0282049c7ef850915252236512812909560e3c05980fd111a3f1484c4a5989262962446c08b14e615bc41c8a2509560e3c0598217067e2b2418e81b5081214e429e848b0cf6039c2ba8ae90f5e2232564ca7301590ace3a488070e3e3f84159830f04221b7c19644ab825228942558fc5157e2b0e3a49075213121763a4907510b922de05980fd116e0c0413a44ab944a20e42558ac305671d247f082f705661132561ca73144a04a455fc0b3157d1cd61a587349577029451144ab944a04a455d84ab05022afe07e9098952f1d0c8ac44ab952e2aec04584ab1449227644e838695772a5c7db808b144a0cfc06382190516467c05e80b3049645ec244814e952f2894094827f01fa4264539cfe71449067619585070a0610fc0ce4a25937e04a4309410b866202f481381b702152276244889c92931cf422647bb844a089c0048a24884b17c454b4129867e16cc52889490dde1b8c37c86f515760c7c191902723e212fc005800f00261eec1e38b671ba2014c2af80e70c862ae443488070f0a19e41a78129084a29ca55dc9490dde1b8c5288abb157e172c2d9833f0bd2039c53e8863067e410c10a8448957f0cfc5b391010a66014c06382150f0e0a2c3d686189577252437786e3137e172c2d9890b067e17a40738a7d0f67218c4bd88e912ee2624821822d0f6529761258ff494af0cfc073828b14fa160c12149499292174c527c5e922092526528832f064e09342e98c651292218a523cd6312f52656245867a92930cfc063820f208602f43bf82431ed602940ac490b8bd20cfc3a2866901cd218e4bd829b113d20a643188a08f770cfc2f485cb156a19aa104cab70fce13e4104829b110a1cc44574209914226541048998879f0e1c1ae87831292242c52e8a57079e137c5239093090620a43dd8a4e9573074c1214ab7934e0a6c4584ab581ce074c53e824294ef394c72783d31ca105860b08e2c84bf097c21c84371e7609a472f425f84be29dc7ab480b901635aa558c4370ed12abe3b4843b1e712ab606e80df1a1e096c6884aab8b5e2a9e361853e941b00245064aa3a062410a54fc51116c108261048caa951b452c82f4a679bb21da41338a8d14ce36f254dc45f08c92a6685f870d18cd2a5e05985ed152b1bb42c748cd8d062332363c6c70a7d2a4e3a1832c951f0cfc2628fd88b4f110c118429d8b4e0a743bd4a8d886210ec6e64a8b88be2a260838420950f06fc293821e95030c540da832a94ff124428342b9864a0cbc37782b9069129f633b86730a7d29ee19f824d062a3da405e485d8922217214fc29f0231296632c8a591365021604284be90bb0a7c096826a8233046442e4a79a4c202ac0a7846a936b16e4073469b9e2e09a47274607936a360a135c6071ad609ac6f146918d221a6c0734a77887610e479b4a7388ca126a0b1c20d02c5290e3718a4294df190c1434a6d8d3e0ca2535c013029d29a637c832e94cf10e46dc4a5f9ca6096c754410f821e3a3252dc0e706360d9433d4a59a21a2be48ab4519867e3df428c8a51862a024c8f84a49862a02f214fc887053e1dea522c6e30dde039a521c6970d4e039a520c1df03e203ba51ecca5023927467f485d4939319a4355499782ce05c405e42cb932e25c449789c9059627420eac6830a8a075223cc479070d28c61c38471093528be04a8b5693ef27dc5a94a258a66090a434c58310d10b6e11682ff06ca0b6c300853e922f120c238891709fd288e121881b1ed602f2506c0111c3127ee38987090d5527e601c85e9103a02ac5f680ae93d726b43a38a1e923f247c50e45bd88e2417a1cfc08b0b7a409c358839e8c8b00b402b916300f2083432249e5829e02f24efc55d226527762af85d4937f25ec14e8986936319a40c248418a9221048e349ad807202aa4d5c7471af242fa4b4c5330a7214ec362866c928b086407645f5809215cc91a41798bea132a0b5c16b02f202f248cc9691331243623580aa920315742ea48ff9b021a0c6c248fd903602f2449c1010029221e45d8887022a224a47ace4b1ec23c0a464c5df16a921ce4f789eb1de1215604284bc90a7102c25c484f8e161c6430a483f8e2e12fa12fc26904be38c241bc84f1dc520d67228ea104c63bea40cc2751031207e2a88b1c90334634766480b84b635b23d5c6db0f550976876809904ba39041308e9e85730d9415c4803881612fa3fec33b1232039a3f5c3390e9a0f523f1c55524011f86207917a8f9b366476983a71da11f167f187b193ca3ba41d08eda8e5726144bf872b12ed1ebe0ee90f88f5b0cf40a080bc8337004c0cd8fa109811e3610783308f0f085406380bc8eff017c02d80bc8ef318744e04777805a01dc5f246398a9e)) (q (ReplayFast.packedGroup 6 0x29420e9043137d0e0e02983830aaa09a425090bf21663d22250c26907061d1c02985550ba20e0c41c82690e8e014c2aa80c70bd218348bd8a56870726fc1c18268883b15ec3bf8a22870710747dd426984d201dc19bd0df0243031406187af220604843ce42938b261ff40c2832a851f25b4147899c84d3147447389ed00a63fec04c85bb041e028c0e381b5236e42dc134860d0c1615548b8859f0b2a0df44b9891916ae200c14987f50dc6172419b838301cd0cde4f691b7216e29f44f884a08527081414987010f710a4e39982050a16014c2c3882305260cdc2ef8591133d0a4e8d189e884d327b42dd80a50146083c47380531ff6167c2ca80b307b218541be870b123243dc2e189f1012e1ba41bc8a770d3609a414945bb93da014c12585bb0c1615548b882b98c660ae4192438394820e0c03d42b986760ae2319ce91035916ee47385bb0b87014c7fd838500b516ee4f68f67083a185228ec1c114b90fae18d86c30d8d0f4e04683ea879718042e843a982b6364218bc83901160ccc29143139072148a097cd0d0f55016e02d812f02b60462165c4b700f6041a149c3d31e3903fe19d80e701fe2a9a12dc5c904b509de555863314b5096e53e815e83ff0e846e241618b760c5a0a7c6c9222904be0978eab04b6395a097c2691179014e0978053197d051e0dd8a78825f04bc3098312826b0b2c0ff82930b8625d2097c3a900e601c403b8053225204d433e81470d9a1bbc37c86f50dc60c4c2e585c90912124430b835b0b1e053c0ac812f04320c8c1e5812d0a3a09740b083b90c96202a097c3a900a6185c69685e50e32030417d804305ce1a34158812f14cd053e390837b127603940718fe51f7202f425f89e104ee0c8c3ff824b029d09de17d82cf0fd1051e09a85d30e8a051a09ac0b3026a1bbc13b9105016604d41d486ef04ee0c7c0388c670dc60ce407388690c8601dc10c8a9705ae0c8c37c912906f601cc2f8815d236a33fc12e45f188d602ba13bc0530c2e27b209ac5f1026a11f42e941ff85960a4c0ff413581660ea4894807300ee014c4f6897311ce3a941a28617216e1c4409a8159065e0c9c10783310186469c8b78633127104d602991710752038c072837b13da24ec48c87f50b7e019c63283d91f7202f409a88cb12ce0fb44a88be90d0609da2f8c0b30be244142e945f1875201dc18245ed801e29aa1d4c053075232fa2e6c5d50a7a265430044ab836a11ac31880090155099e34c837082c3058412d82671b190c5e18b8252884b117c21043a98626184c07583a9062612ac191842489570c4c1d4820f21c6071c0da8a41082e1f8407791b7014a014c8b8908d123242dc8d384ab0e7e172c2e486170cda13862489139113912ae1a28147064e1d1431982fd0e0a12861f68a5e893f18cc1934147828e185a1d4c3130c2603ac18983a9093e172c2e4917b04960c4c10c90e3220a03bc33691a70072227224fc313075210963a69105028f364c0a343a980a645c4189832f064a1cfc2e585c9035a25a430b80430cda0f6438c9055093212aa15cc32f064a0ae42e48a7d0751107639f832e868b1c24270431380a6017a14fc2ad234d07fe4b28975124607fc4b7429d99fe1eaa11ec24b234e03ba06ac01301a9029e00480a70efd04a664f88f280eb1dfc11e405f92c60a4c4c3405b868a09a469a405380a604a402d85e917c201d414e910500bd0a7639f81ef0dc6068203ac61300b5017e02d85e9025242cc85080cb03d6014c894829d053e0c9c6d9831300ea3864319817d00bd0c4e182843d11720a6c4bd429f80a604a402d8be118ca40c214ec12900b64284065805321662f7a02dc053025226fc84c90bf1826086405985f11fc240c2029c053149e014c02d829f053a02cc17b8424853b04a414e429f80a6016c09485d3053e1e141c785cd016604047be8e8d007600d4622429f8ba6014c02d812906261d243ff88070e3e3f84316821109223e4c250829e862704a4059829da17e42620f7c5e9067e172439f85cb0dc603f653e80e680bf1c4c18982e280a704a402990b310c5014e02d8129220242fc386871500a602cc2f885ed1426017c07e86ed0df6124424c8129220242fc0298227188a071c834829d023103f619382af11a5017e09489ab2201016e094805f03de0e3c05982871efa016c20e874d01fa127c36b441d80be04a420e9098893f1b8c3bb41ef80be126402f8129083a44048508be100b6090c29982270b0614ec19f8695188a07bc094805f083a44045f090a100b6127a34ac05f0252107488090a1019607ac0ee856f05fa05fa20ec33f018e304c10a841d21e1017e094805f0a421cd43a486950eb6311484c85e917c242843bb805b0dc6127a3bbc33f050e3df402d8ab88eb7089c112853300a6002412182868d2b04a402f85210d2a17a407e8be12142016c0568323093d1cd6094805f01660a1c7be81dd00b62a5c34a86d7893e03f234ac12900be4264290c33f018e304c10c8fc5083b0a2420e8009036a27da02fc12900be44045f090a100b6090c29985390a421d14485875b20e907be37181ee8a43017c3d9910080bf04a419f80c7217e304c14487190e1a014c059800900be284c2908325081e06d45ea4521895606444fb44aba03e0ace17d86aa825312ac51282b3071e02cc09480fd00ee) (ReplayFast.packedGroup 6 0x33c31081cd14dd04d61bc8c49228e1834085833f0c1615541498d3921422f8455281e503d6033c401862110d207bc1c1815f0c0209a4365410b8af215ec0cb40cb80be001c02985550c1a182c13a8209026a20742b780cb21422f840f280b3019e18840f78383064d032e02f800700a61554306860b04ea082409a810b070a20742b785b323e214fc07f867305fa20e405980cb14ae00244e2420998920a3a09ac05300be09d419f83790b2a167c003860b103a15bc4d68c490c1a155414990a103d60824300853f026a09aa104c05f04ea001c02985550c1a182c624833f103a26b42b7859f0b2a0a4c5f090a1019e188416d81ef06f21d8c0f2871306360822149c5b3107214fc28881350935065e0cb8058851f44f4056427580be32fa134c26904d7145424d426986721a8c22e846483bf04cc03d419790722f82053c33905722a947f08197014e188208cc5b10831001e003805f2131032e059817f0c520a2a02dc1eb1f0a0a2a003c05b02320c4c02d805f00a60a4419f85e9000e164c3a2859902163114349852301960a4c788860f04fa0834392410b8bd20cfc40e856f0d5209a405983172141001e02f82910bd20cfc189805b00a609ac0be816d02ee05ec0038c4506fe166c30a80410e7e077c13e8a7b02160caa0efc05f062631140ef8290800f09ac02d817b02da017c14885e9067e014c2ca8275014e1dbc003427580be0a442f480530c2a1cfc02d859b04d605b45f081df85fa077c19340079b8e185439f832f064e06d4003426b851e017c14885e90626016c029858704d609d41c2849706f2122c2498d1f0fce18544f791750e7e037c4148ab7114e22941a0866309b21a12049c0931f350a3e02f8781115d09ae2f4881d0ade02cc7c6857b0c8a183c73a80ac81670e143d7405b851e016c02f805306260d341bf8607071e02cc2479147221a3d74516826b087626ca059c05b0626017c02983851a3e0d344f780df01660de48ba8e4c871f016c189805f00a60e1468f834d13de037c059837922ea0a3c1a78e4c869b0a3c4d280b28537095c335857b1d610a3e02f80532202167c02d831300be014c1c28d1f016644042f4829b06f218544f787630e96037c14743138266014a147c05f0fce22bc45084f90e6102ce02f805302d2167c02f816911a20a4202dc05300b61aa4059805b00a6017c14787491fbe426415cc1dd0e9216642c985e921423e3429589c500121882147c05b00a6017c2cf91008167016c02986a9051d016e02d80b300be269484c40b380be02cc0b4882f00b70c1402f80b3052220742b7829b2202014c1c28ffb00b60de41bf86150ec61d2c39f87e7156e02b40e3875909ba171c46d429b85720a6c47542b980be2212147c05f02d20a443a68c62832f0cfc0cb8839050d032e19f828b050e148c0658f1084d30cfc189828683bf093c1878a7d05cd073618e80ac826b117454d412984222a92060c1df03da05fa02fc053070a03ac0298129026a08540608339071e0bd4059805f018e0a2c40e857b1f0a188413480090be1017e02f813520e604a409a80c105ea0e3c1a6833900a607342aa8595051e0c8c2e6428f839a04d44e38acf00a601dc20b81ad0b2a125c2aa812901820bd43f6838f01660d3419c821502a23fec2c3828f0dea1be437185f10496200c07380350072124c33085fb130a1f946f38dd9146e045c4c489250c82416a147c1cd026a014c03b81ad22e2155409480c105ea0cb412fc5d5049614f42d7924c839b04d40608119871e2342060c135042a04a402980c113da1aa419f80b3060e18d485f84090af63e1441c8315061e001a060c13500a6167c83980530232155409a812905d2161c4b9825f038e06d489e90b70b2a271c249873309162b3c060828f1006198c345886510ce20b440a87d3039a1f544cf425f823245c4029823b8c16155412582b8823304d410a812900a6046419f80c72166129c4158a808233014c2cf80b3080202cc09a82150252014c7fd832f0146071c0e080a51ed208ec08c849306fe030432c825e847734348f3830f0a720bf430a8df10d0d04d6029812904761074063847d026a0c7c2078c530ffe121c13f89370a41121e19f90bf1072065a20ec0c7067e083c05181b5014a107405e919f1ed60bea23ec23b0252014c19786a9081f02cc40e80c7067e02cc180828b217e0b542ba4269841e06d4052840f144508ee11d805e84b701c4874423b80a6167c029823b0aaa04a412d81c7036a44f4182832300de31945678803130a25f48d1898284b7014c11d860b0c1a45c42aa812904d20ce418086330b2a0e0c19686e304b50e0e55580ff05a20c6a134c305025108ee0948053026a20bc35480b2826b04a418281290d52014a094c05304d20ce410c847d18ce16743868307025204d40638a990516207412b857b0c1e292209ac05304d204a403b847d0b3a0c1c4558c670e12343483881ad0f5e00d40e0832d0efa0c6a094c05304d211f42ce830718ce1c3410c83390252031c54c828b103a095c2bd8315017a186411d8fe68253014c134847d0b3a0c1c686821918ce1c341be88ab090e0d3c7fd86db025207042e184ae8253014c1c2805304d2167423e88ab090e0c1c6868c670e120d3c0d681290b86270c18d813484d309a4063833f00a60e0c10780a3036a))) (q (q (ReplayFast.packedGroup 6 0x6a212fc0eb0476029c12f81f301d23d7c0be87450c9e1b142ae86aa853f23c44d082eb1321097e12f80ea851f266c175898e85070ef41d183b51b6909c614189e484bf07cc0748c650476029c3a2908921b63d7c32781590d8a15743558073065e0c9c17d820f06620a7c173425ba27201ea074c25b01d207cc0538745047629040d684170c2e1f842f384e084b703a40f986f9014e1d1411d80070c2e0e042f381a9959e246a074cad901d607cc2e580a70dc6172448587450352083c074833d0cde113469688d902b203b41738e3d0186040416241a983e6172c05386e30b92242c3a280e90cde1134696832502b20b9c157905c81d307cc05386f504761d1432782b2814f08ec12f80a703e603a463280eb138e08540f981a9070e072c06290ca81d3029c10a825f047607cc39f86e301d20ce419190e301d6105c2f8803904b503a60f986e30e7e029c12f823b01d20cf407581a9138e096a0d4c493227103a60f980a704be03a417e84171fe6377a074c0e905fa097c11d838701321cfc0f986e30df2172c2e480a704e206a42f3836b15ea485c03d90411f1214fc31780e684e3096c29780c084b70e1c10a825b0012103c34c40e984761cfc0f986e3014e085412f8ff101d2401c062825b870e13140e540a7883a097c11d825b04be107419e80a703e646dc37c8c65047612141c3845d038e45ec1b8806f065d029e20e825f0476029c12dc1f30abe0cf4075864f035a105c4fc80390fc2096c17383910e9a086402180bd0562469a12dc1f30afe0f643fd8616814f107419e825f047607cc00380a70e9a08648718387068a03ac0d6825b098a2b3c18b828e814f107412f823b014d042e0078370814f0e1c1ae81f30b7e001c32780eb082e02641c88d570b0a0d04844865521661e0c1958727048e0c3c13882e30f461e9c3d282e9102220b43e78343079e029c5678e9b02161374236441d883a1d34843445d84362d4c61e8266883b0c0c4f8825f0476001c2fb80d71a923b2c71c8549003a0d342fa8ec110da3a02207cfb916a50e3e4bc897d130a258c2548982863712fc260843f084109de6a08f1f077236ba135cda51c960984753425f84be038c319826b04ee097c071863304d608ec30b871102d509de390816a84d70e0412f80710c6608ec1a280e301ca00b40f982770e1a1c842f485e71ece02f4567826b071e156c1978c67059e0c6c196438f83e6001c18bc6f9123509ae0f9827704be179c567870d210e09aa13bc25f00e208ec071802d000e441430b87110e7e09dc4f883031d8a3afc1d083b51d860c5c764426b800e27c4181841884bf2b641c0825f02b217a469685e30e32001c135839105ce25147048675032e0972135c25f0e1a421c1bd826a86fb365c75f83b91d89097e1bd81f30476193c0ac91050c2e1cfc56c825f0abe01cc0388c65033a09ac1c890db018e09de2ad832e84eb367476983c31dd909ae49d89f112720c0c3ac832884bf31942ea8b6f0e8e436c1c7423b8b3e07cc397823b04d601bc567825f038e107212fc1f30e5e09ac11d83851fce45c40d6860d18ce182c2aa8c65065a0e0c12f426b84761cbc0f9860b0c1a15541358077035a105c52090710f0e45c413a80a518ca122c8d38277064d09ae11d872f03e6155413a80a3014a083c0e3826b0baa2dbc2d8825b002a127c2074275865e08ee39781f30c16183400385c90df21b8c11d833904320c8c3f5837d04963f9413a8a9721be469c01c891a847707cc2e4872f0476388c7f286f9083b001c1bf891a88333b1476183a11d7d103e003830313e23b2476283a31d8508ee397840f047607ca207c1f307ae45c419081ef208645ec310438f872224e21b2c0071b3238ec1308e9883e707cc309435f800e39fc712434d8a9200747574333844e08942998a328627006c27841f386f224ec1bf800706261cbc4278c2f1de23b6c3e283b5011a3f943448efb03e620bc3cd431386261654397833321660f62199c313070a1cbc0458333105e165430a873f065e0d065f683d886270dfc1894317838e42b2189c72f1ff60c4c18b83b704d10c5e18b83130e5e3fec00383b71c750c5e1899043012e0e1406b83b7074a354c4f98e8a86271cbc7fd87ab2086025c00387c484d3001c1344149867a14fc53e836502910b6e4e6898d134d0ae60038b07185e09b45c9426984d23b6a14dc00713fd0a4e2bc867a851f0e1c48d837108e2120c4a1419da3f6067213ac5c90b963fac07e426b8dc6199a134c00711c909960e38a68839b001c45f419d800e2fbc8b98b06832f1f341dc83a11b3504d600385d682333a5c76682651b2d042e4848a552362292a053c007033a246a02fc5510585014e2a68a52800f017c84c8053070a04640858339000e014c3068555014e09d48508be1019e21a4310860103de1752053c1190216029c02980070c1a017c1a78fdf03ba0de47d6831304ba2ab41af4119800e014c08585550672065c09a8a510696129c047811923e1065e09a80070b66042c19c80530c1618342aa8aa503b607747c6857b0a7e0d940cb8a7d05c5065e085813500a6001c2aa85b302320a6a09ac0070216014c2aa910702330c7c5b7410b80be218a065c5550ba9029e00380530c1618342aa805f04ea20744d6856f0216032c08c80a7026a085c4008aa50a32) (ReplayFast.packedGroup 6 0x944a2868b01862d5c22e402588ba019c0288ec51da6367401291291c82154c1c2837b1dde3b7c7e085710f2e1e4c3ee883d06a6163469384270cfa1a0c77691e907b9014622e8067098a00c41c28eef06f63b7c2b88ed3225239042a986450b6212841cd839d07a245d434a8e8500a21d4c41d887d0b1a0f7433e82b680ab1cf43554031800e019c018864508ba16c433a836712f626344c2403180ce3b4c039863500620e14720867d1dde0dec5a68ede806318d4174852b006242e481f80790a6e1594248848900aa108477988dd1dd610bc14740738a5612840338d9d0c8a3b14182845d1a4e0d8c7768ec509221a844258685092a1a1a033c381070a019c2538073094e0cac1bd83f702b2019c26286930d1645d40ae8297071a16d61fc8992894f0cac03384c5094e18144c3432b87ee019c32284c5065611742d8867506ce251467f863506f605742f7887b0b1d0fde262868d07ee0dec33043f780ce131419584e700e70d3c24a863480cf0e0403983390b6a019c46c8159043219fa033c073098a16d41bd917502d201cc26284a105d21914033845d06c6139c24a874f091e12147a38a9107ed1a5619c805710d2436c6968c5704771d0c11d45b58c8a1a344a280c30b691a3632284a10b6b2d5c003845c80e7191417d833d060a1a5c35385b50d4213141bd8491092a122434a91750d1a056403880730cea05742ad8d2d22820b9c74789ed13aa26dc1fc89b88d1b1a5418284950922191417d833d0d2e1a9c2da86a1098a128490c868d073a1a1448f4695860a1254349c4c519fd1a361bd9175116516d62da89b487ff255444b83ff12a51a2e06489448d0b1a147024687943640845054685895a2752338c4ad083d0fde4c588e91312260449287290fe60fda333c98707de25f2330d17502d1192e6db83b11e51139e27383fb07f222b2322c0070702065a2a0c5411265016602c8f8303e919065028eb68c6b23a44bd82f1131118ce3a4866f05ed18a61838d328c330cf433786008c0f181c04b43b3876618a430c8da28c530efc1d28d9a8767367477283b31de118661d38ee88c131cf44e440fd867a03f21d5c3ab2236368a1d5c3ab0c11183e25980e68c130ecc6cc441b914a26e44db841b12d5164601585908aeb23cc2ba89a28c0f45d43ac45df9bf210e477945db9dfe380472484bf1d11175e29d87608b9b07947be45c79d9e37d421d8ebe8b873afc6fa84311d8d16ee0ce8a448b3314dc2e741e19c9a078438143f783f2203a0f0ce4d07ee07822c9c53107d116460128d748aeb0bc44e743cb8aba1b9c1e5456f9da63ae477980471bf104fe299813e851346ec02b91b9018e0a22295c00d206914866ab858512950bde17b89268a3b26cc47a4519800e20d228ac007106d0c4e2198312899f0fbc2ed41d1899e0742288c4311239142610685088a17001c4f3445b800e373a0bcc60b02f1011e014845a80430084023426f800e09ba27cc7410f8d13c6015919683a708b40e944e98e6e1822270cf7f1aad13666eb8ded04c235ba262c06f09422f7c1c0838500de1284270806f09420e14262874509b2185a262c30507020e1403784a1098a138688285e70d121302262c06f0942131426cc5e70bd21a241488196898b34fc1c286170e7e31943a2806f09420dec2628b5709811316327806f224a3eb43b181eb04820a44172890706f913060038196897f15cc41944a989f22612175c95705d6254a0cbc1970f9a3b941d68d9c894f19c478644a180163ea2136c0071bae38041368d6e893f00b492d807887b30f641db86fe87b33c741d08f2286d70f641b544878e9a3f0a14ac99b114a0a544b5447d87823bb2171cf6b05c50a0e0d48f451b920eb479741a9850606a2236c42d15623cd222ec45d1b4642ac6ce445d88ba3b4c1e28ef088bb0efc1dc8eda879f0f3c76243d987b20ed41dd8f0e883b26ec4cd82f111d9103e4d089cb05e223c21eccf231e0e0f0478f43cf9d9a0edc75f42f984ee0be41de8da6874726ec651899a86d73c9c78583b71e3d042608480bc851f0a3c476435d985e0d0e1e28b0686831d143554331948e2612195cebf0772365a17cc2771e150bae27284e915090b164e688f1136e268435b892c8567117c42941ff9e722abc7998768835306a450081fe8563184c37a858e80873d7c02142af953e039a138c4ff123509963bf824084bf166c29f4253865e1e34193423f8df23d7a11dc6bd01cd08ce125831a83e7250419741e7845a08fc0e9c2ff03a501be0f9806f0ac243ea0d4cf2f140236e2076c1e7107d03a6119807a814f0cf47b58015017a0424173406f814e03a410c874518ce0ce411d81f300de290c2f3825f014e03a410c8fe103e601bc2e486e30b96242c19c831f04a60c8c17c848901da038c319824b04e103b61c0800701d901be0d480e900de029c0748219047607cc882825f81de03ac06284e08353097c0f980a701d208647af806f047644141a286c50abe12442f181f31ebe001c24a84890a0e099446181a884bf029c24881f301d208ec0538f5f0d8a157c88285e3068a08647f0831d18ca2a8c883806f000e01c403984891036097c0d4826597fa246a12fc007038e03b612e80ed0cea065a0d4c4bd22ba19d45f140e984be07cc0748f5f014e1d1411d80070c2e1b1413285e70abe)) (q (ReplayFast.packedGroup 6 0x21e0998086829329f4870408780a2121c04381490f5e132438290e10ce61c2c38c8579109e3d948318a7d065e16c4103c1c500e105260438051090e01bc195845d0aaa0df4382819707ea4382043c051090e01bc0569261041a05240b39123006a02ac24f808708d60a443d6870518110526028806f015a083424381510f5e383419587051c723afc6a484051d01042e72c88a0820f023c39240898202144a028c051092a022207fc6830a8a0c4a044c08901fe01443a581070652185c2f285e70d121214085838681ff167c1048051040e0d3c2aa860b0e9605242ca80fe82930144103834f0412182c2aa89070e96093c5f0834f0aaa182c3a5806f0b2a05242d880ad0522251a104c59f00a2081c1a7860b00de08241be8291229a29b2104c051040e123c2428209069e155403780ad24c2208485e913d083e485c2ea81c30b6610345f0829508310826305806f015a42f47af844a840f167c1038089811218d2103cd55011218d4028874b0c2a3e442f18fe507b1041e028806f041102261a78051800e0f4c08384c110fe1d1433786ab0c5a23740f58f8d03b60ddc17b80510c32157482e853f01123192028c7450cde1aac316833d129a01bc30882a90bc6179c15881052256194c0288d0d0d6213f44c282070a3113061e981070cfa1304869852b15aa3b2c6a48e8109c238e2295c3d30982434c08387451fbe084433e806f015a0d7c6d08d131b0e35d4270c573055513061e9861288db1b7c3234147815a02ac007814687a7167c083436b810e0f4a083c36b020e18d21d9ce41074318fc769410787421d341b5864f124e041a1d0c3a10aaa089c1d940ff920e03fc5f081490b6213021d9c3b306f20e841b5846d0c6903fe2d980ff0c8511b62ca860d0aaa182c0378fdf03ba3e347d6846d09520972236c5b30292041a1d9c3a106d6165430685550c1601bc00383b3120e31241278be108d9093e8b8824f07ad11b60a485b112350ece306806f18c50e862cd83790742089c00383b317f10e861b58ff900de0e843d5826918920ed428c43a18c6a1d344d2911e86d71324236836b070e01bc05680071d7e3b142548369076a0e8424d8ec91d8613cc90b446d88da1326003837c88db13245f0836b0c1a01bc62480ad03763f7c1488ebf08da3b12264c36b0aaa13245a58270899316cc2aa806f07ae02b419085d486d735540378c4906d50fd62d88a7c85b7024405e42078e1e081c1fa82da840f13244548207133d0fd61fa88b0863326f44cd89b7114a081c4d442e18d3218f2127c24f01fa29f418c82e089a726244be8963130a227c39988c880cb079403244cf88d602a2262c87f15a9129e1ad800d0bf5127e2f4914e88ff0fd450d43d987b23c3c6a38f0687e7028404f88968767181c1d943dd83a609921e5c47f15110f060e180ac873f262c395889e871b0fa406890d486bf028404f8890851b17cc14640ff94fa03fa1a9c06f01590a36069828c862f15ec2d542f986ce3afa16cca8d1aad0b2e270905e854b133c53842898a621ea2141c77f21a909de06388ee820b041415d427185f209dc78341f3a04e3dfa0d4c53d0b3101c60d4828300e2192a0cdc3ef07fa23120acc525071a1412072c4d312a502be1f9885e814722944de899b0cba26da044c6e70dba03f2038c3c3141d015e0df81b7017900961c28024805f0d7c7444025800e0e041a9802f00e2167401280e520360ce405180570c6619f4016849109121a84037833905120c8c0e385d31c0a28742e285da80e3001c1c08353004a022403880a318120cf456a40a381c603941ee4071811200bc1a98495004a039402b802d00e212442448099203601ec0578289011a21fc747819b04e101c602b802f06a601c4248837b004a028c80d809900f6038c072806f0cfa00b400a82cb014e1a3c0ac864d0ca224a42c98ff707961f120acc5d302b1029e4ea897e811300bc17d866f067a0d4c01280e301ca01c402b802d0ab6029c044808b08d60b3c0f94289815e17b42f84195845e2d3c61a8047180d05160dd81b5017901e64cd891f120a26da02bc02f004a00b402b807901ca05143a48fe105490516003802f004a00b402b807901c6039403791bb07021244244837b028a46e4144903122ea14cc29d8a89073e2d9c3e24145832a0094016805700f2038c07291bb0ab6051400a8089011611ac16c81f2832b0094016805700f2038c07291bb0d4e0654152c289107206820cac55b05a611ac05e8015032a0c92017c38106a60a940388317000e00bc083c98912ee0bbc474402f8602009480d88ab0672038c0728ebf093e00bc1e081070b860d9a24fc8ab00de071c2e9836a862f001c012802d093e0cbc057808d062e1f1224fc0250c6a0a941808ec51d7e071c236c3b51d910fde2478505228d0c5e012802d215a0c5a152c00705490f760e0802e854b0d4c0388025005a038c19e855b04960d4c038802500de0a943e283170ba50f06012806f054a174c3e24109805241f2082c10502110eae03785d2871b102c07343678c7e38e21a9c49f00490cae8808f8d052107fe0ff8769087211b214bc55d0c021b742e7428f9bee10a46fd41598bb601ce2e2898680cf019c6cc87cb1dad019e03383c10786368a033cefb078a367a028c30f17f100c61d58910804b0e0400380310c8a) (q (ReplayFast.packedGroup 6 0x1c6739020814f22944db899b07f6358a03cc05d00ca0c8c37c800700c3143c4bf405d804a019402e805905d20e1c24484950d4e029c0a4889f000e04b40dc81c518a206cc34c83d900c206a403c8de106fa053e21a84291ded052602c84950912019405383870d4e001c17d805d05d20c9c1978191033e0524702831900f20db4030414989862a1c343869913aa1054747844d0ade18f427340a780b212241c38065014e04b4108805d03661a6426485d2814f016424a8489070e019405380070afd029e02e834b0ba644142f380a681ab285423f88ba814f319413340658922016202ec3390745016602c86f500c90166235805d00ca016438687150e42001c14683870afa029c24b849302ee122c0bd816d0df213dc702894b0835029e02e806521a60c1437c8323000e143c1829147014d016602e862900ba03540bd848b02ee124c24b8065070e1bbc37c86e300b205240b48e0508350526547828a80b3355c031852110d2294402c40d580ca017418283010dde1be43718339228e039c146867705aa19e41c383d30291029e27383b280cb174c02ec05d0dea15747af865680bb11ac869805d0df201942f38007014e12a47798ed31c823bb421a863e814f125c8a3835280cb017439f86e30b96172407e82fd0c2e0ce41578a45052618bc180834b064602b437c90d302da05dc020859d028601c2030c63d0c2d017623580610c1618342ca855500ba0cbc19382fd03222dbc1c1405d80ba124c24b82e905ea0e7c4c4406180ba0e1c0bb8493091605ec0b685bf0c9e018403282f71d1e001c05340658672441431e869911860742030c58510da355c16c82f5065e3f642c5405d80ba0184182834b06720c0430680cb0c020b4416b80cb0aaa2dbc2d880d517c20ce4305837907c612ac10390d300ca312465f819681ab0cb4056814f147201c2030c60b0c1a032c11682ff0b66180416a831680bb0e1c182830103c6084418e91050bce17a46ab805d0c7a11e43018f5f05760354356405d80c201747af86ac83a326244c58981130625fc3948af90cc607420f1c305070e078c8a08a3b090613220f1c3050e9a0ce41808387043a451c0f1849b0cf211c430081ff015a0bac2ea8d93098d078e182833906020e1c241834b065a193c88285e70c7a417c0f18698843b0c1419c838705c2141c282821d11861662170c30506720e1c241848f0a060d2c46182e12209166634c8598829305a42df814880cb01043db81c900ca0952263c3f31b3d0a162fe88e28473131c11c4179850a05e22e7c499004916e6273898c8b57126432c422b84563bb2268c38500a1131e26884c7144d167625e885509720254892839a899318f488243d987b2037606e84c88b333a94242863c8b273bd42178efc8aff38144bf457b870e355c02845798a920b0a26cc00709b111863f089fc84770ce411d42b988c22eaa0cec19d05710a062db828086770cec52d455b890a245a139c00704e50d8e00388de868f11141a340dd81be037468d42db8daa025a140c28111dd050e0a182db06c509c613882ea8a6341442eb886e8a572614858897a880b34641ac8d5e85670f8c1f2870d080903b629d80ed05650b4619e82d10c0114960d28eea89c3177c77640d19efe355c068422b9b3e3be47228d4f04563b82266c4cd07fa0fc453a44cd91c20fbc46744c99a9e036c6cf44c19dea37f42198efc893f3bcc776842b1dd511ae0be8024889701dc01244198e8246d2206c49706a510160ee852887eb066c46a83f114c50f7e21d8ed2850b3a3414243d99dda372406c8d6087a73f6414543a3867a0bea1beced51dba10ac76b43778a4a183a1a9c4950609093e6f4842d1bdd03963fb824f01c903461f283e301a215fa1a3c4711d1d0cae19590af1dd90cae6938d99076a3672188c75d15c9043e14281e503d6043a0f1c1e306220b9a048c09116ad033606688b486530fa4066836285ef231c17e42b197e22ff2154c16501790a56487854f20d5099e58f8266851b0f547e4427189ca138c49840e58fee0392127c4cd09ca257211cc4d1145508260c984ba837b26dc482899a8293139c4c38985113e258c2ee884c828716c40de413da2ea21b41464131847205042848e74810f16e47f2405180a2126404340c187be2622043c0510552030419182950b9617240a4870501820a542e482a906460144106806f010e047c09181251872059c09e890d02623a34477843c827b0cfc1488c08810f01441548e75027a030414a85cb0b9205240438321056a1bd40cf866d0411030614a82a900a203040928659023e093c03784970916050c7af8421090e1c144c282df000e1fbc15d80a31cb246a44d3899d133e2be4708414380a203041548125023e093c5fb827081830a5402882a91cea083412790411ebe04f406087af0286124c210901703fe25fa127c2a9038a0a5412782b100a20aa4060820d20821ebc0a18e0d00de124c7af8acb15120cac4ea83a28563014406082a9041a41043d78143052a093c0cf808702a201bc1958f5f1d963afc6fa84930a8e14445448ec68553093c17b82b100a20aa42e585c902921c12189c00f23e10aa6043824f05ee0aa402842f786a61322158c051090e0cba0e8c1d1068d0aa68d990e10e090a560438612849f121c02842099bea3afc76780471d6d) (ReplayFast.packedGroup 6 0x151c2b980b081d30dc407441378aba417432340df88e2471206cc683140502fe6d180db1de1020606c80df1b95011e2388046808b152c30f801b040e0f4c49a86d10d9e1f5c02287d8805300a421d8206808f10fc33880130b1101160238a6503f203c45ec818317a6187c07b843b005202fc18685a90f1e011411b856d0e59011602280810ea102fe3328335026e03dc01487c10f861efc3da886103ae1c1c5548e33017e15b42fc85a504f2178203ec1830db221dc32f887500fa01140eb424b8c3e402a11bc4b510ce38ca103c207121d08560258214843b0b4c03a40058a5a001411b421788de37c20f8c1f1053107f638e82528243076c09041fb8a5e0bca0b8cbe5011701bc045415986a21f120a1c1590a0d04be2dd8bf8824307ac1e540938126184c037849701261d347c88133024218542f184a9025d04864d280938126121c3a683530c2d024e24380930bc601bc19b4093863e1b8c2e48093220e0c8c03780ad113e25e4492836312c5024e3a68801042e0ce42f487770cd6024c22440ed8aaa16c41ea81211faa01bc30580ed00b203f4157838506f2410402883eb0c0e0cea076c5550b6201bc305802500b203f402880ed168e0c5a090c5550b6204847ea806f0c1603f402c80250c1611fc1bc8607062d04862aa85b102ea05dc0b3817102861744076c3d50aaa14fc305805108be03f407687ed235204820dec21d07f20fb44a741ab83f207ec0fe88888117022c10d846f09fd022e0038b6714420b5c2e9804f09fe140c1eb808b13d6112c7f381ad00ee14dc2aa838722f6092c0d581bd05b60c6c48d41bd8a661afc13f8243129228c424d863513aa3a6c0de44ff889613fa17ac55f05e913fe8b880ea86371b8427f855b0635140e2e985030642441a281c5d30a060c841eb4503841e4032269c35309931aa431444c78abe2f12209cfd7082513160038e02895700b472e447f86fe0142076c6c101da117c51784bc88f311540a6422d85fe08b419e8339070a0dfc50b8050854f44e402c41878d6a0a9c0c34475852201bc4f6446f818e0b52230c0391cb90a660478298889b0f8c14083e4881f38542198f40871f01dc18240af80ee01bc05788ea80cb112c02780ea80bb103c1fc8574809f1134027806f078e157c0f983571f721be420d90a9091e112c241849100de2d9c7a486ef148242fc02e8065071d1136027806f078e157c0f9848f00ee1244455863519fe001c76243718a5e01ea027c483000e12441b8831f091e01dc037804e86e311342258483070e01bc09f8fdd148206b420b846106e203240a28324889b01bc22241f380de07ca222c4910c510a963578a9d0a360a92027c98111d226144c3897b009e262220dc5b1143d08162378924815f268c4d08999040a02ba20ac5ed020d0fee379845313be3d7c63285ad159615741fd864686530ca45fe43fb8b5e27421f5c62106260c5a1ecc07702e2059c26743d3887618e21d1c62b02e501b64ad815b00d90e7e2a8801d044501b67de806c8273280c8e38b0f23c204e462d438b8aba37947ce86911eb10e0e337805486fb312437c83aa86db001c75e435380de0dfc02c433793ba0162196c4d313060e2c4be431d86e60f8a12ac00d0022498412a43198812024c0e4418ba13e22ec4ed8a19143a062c504414f86fa053c2c942999e220a04073424984920a62180cf111d450bd67648d9707863afa175c61f01ee28f2170c5b10a190b5e03b802501d50b5603b802501dd0aa622291d4853b131431a429392362b3c195412f825e21ca146c44b21c50a261f183e903d6050a12dcd6506b2346a129c77f10d108560349029140507ce2e885b1051107b67778e411a9a305c76f4115927e045448140c588ea2a22032c13f00c902c6640858c80ef01dc0ba80b100ee03140e08ff080ef01dc06280b1092607cc04c80a504b603140f681f1067202c4249821504a5096e81284eb00f5085604c908d04b507ce7f880c595b201dc19b80b115b201bc24c80c5060e05b40a28675038e124c8ff80071235072e0d982a8818b01dc075907101620294249806f018e032424b81f3018a44e41ad85350429031606480c7018a01bc0e58539027e0856477829c83e703240628493244a0a4c87d419199fe0b5209ece071e3210cc78a40b180ee02c2090c1f3027902c624c80b1042a03bc09080ea816303ac10a816d148202c401b85f0816308540d680b1148205b407585f100720b5c14682f500ea125c0038191042a03bc064806f01ae33fc7208d4d05b327d474242d7800e085407780c9018601bc183862907361f12146c0eb042a29040b685f10072125c17e8007042a03bc06480c502da05dc174849300de122c1c381cb20be46941468e8f13aa06f216acf4f1ac23cfc60b8e6c85a3124c4bf41bd82aa06f214bc97b1cb22612149c5330395025604a839a851b14cc5304267942239645144253838e051412987110e2e1bea10ec83112bd081e2a78d3c83c71c4c384829680a7014c72485431c8d07460ce81b083530ed476d4191924238ec2a48ed882f735c472341699c8e18fc76c40a79dba18fc72540799dde23e476f406596ce174416883ea80bb04fc1e38f490cf6291202cc0590d52016435080590932016402e8065092a01e405386f918a20526003832a814f0ba4053898512f6))))) (q (q (q (ReplayFast.packedGroup 6 0xe541f481dd039212dc8d49105064d02462d8806f012a0e6c00a84ab06f60ca40518193008202440b184a0814716c40658095014501062d880cb012a0104051d105065d010600a837b0b6211a403784c70196068c04a81c5037e094c41084ad09e64414012816b0122034c14889d50145005626385b10baa032c6328f5f012a0e1c037805900a2018c2b0864f068a185c6d991051d4a0904121869f22963a6c84f824d062a2d1c18782e321de126c0a484bd1542010431a8007002905266248455008102562d8806f0bce17a430583970d121d6404a8fe50122052425684c70346175402c85610af6182c03780590b1e001c0b58289038a11e2144c9d502d2029c4c48683087905262d885e71fca131c0a440058b62172c37c8005000e179c82e83970d1202547f290fd00160d6c19540058b9616c413d86690dc61be430b837f0009094e1448bfc834715740d141378dba04da11bc4432389087610e8253046d037e22180de867b115c27541998382066219dc03518d50ce60818856866f34cc06585950e7e418c3058210866b013c89c4003800e000a18fcad505da18d218dc5c517b90bfe03b8025041e0bfa18bc20d00ee047c12a430d86f20dfc07184d085ff03ac03785d301df00bc0774259952a0962179c25304c50b6e587804b10190b0626082c11bf610ac262422f888208ba111cd491c723b3c00e85510542088c76387951f8e210c32042d9a44600742c042cd820e3c42160c4c1085a10e477b40ed935226e44cd84a51149019e033856b0061001600280ec843b001410e4137800a04da15ec00508290abe00283d8820f001408342ad800a0fea154c005094d0a260028288839700140e540c5800a0312132c00504c9051e0028146853700142674299800a0dda044c00501110a16002846c824300140904283800a0f7213fc005084904160028104828700140a14057800a015a0f1c00503c50516002814484f700145224279800a0aba13bc0050be109be002899682d700140b54263800a2ae203ac00500e9096600289b084a700143bf4247800a191a11bc0050c61058e0028162845f00142fd41b1800a06c2116c0050a2d085e00285128423001422f4207800a19fa0d5c00507a90616002818481eb001407a40e7800a039a05ec0050179057e0028a8a8157001455a401582be0dcc3a5870d00de3b14254904b00de0054055802d00a1057e037874b0e1a057c055836b09523b120afc0051d821c2438585f7005a00dc01c8d491c722104765815f079d005603789fd0e9a1cfc386870b1aae21b440e8015006e00d401c8c491d7e37d4764843706cd005600a81ab064d077e24a8a7e83b31c543fc8fda83af001410688fc8357003415682e2833b00142db846c832b00141c54183800a24320bec62b0b4d045e0bb82a8812f45d404b844c81c7179c8ba838c818f132c2c740c39dde3b1491d8ef281633bbc2b88ede805f406c03780b1005e09dc06382810186096403dc00500f502c60178007013202c47208e491c8e17fc0638247000e0324037826f0f4225c413d89ae8163001c07480c701c600bc04b80b11aa235341d28d4a81d315342a48efe816300bc00380e902fa02c402481171d1105f600380d702fa045c16c417d803a035c2ff85f5018e025c0038117074a3a0a08bc2770a72077410b40e9805e09dc29c800703ba02c402482171d0d02c606b82cc80d30dcc771402f800e038c06480c703ba035c3d5829b0162142c01782171aae14e428a804b01d200741a680690bfe1d7c3a98b051fca3ba2074c02f03ba085c29c87ab000e03240618e49074a0e6c71f402f81c60a6c3d580b10a16001c03b80d7005e15cc0748e491c520edc2ff8543171a16a413485f5107600e43c791a70036375c4e181031c6e189472140e981ae15244fa40b1800a038c14d87ab000e032406380c303ba079403780d7050600bc02480e906ea14540588117003a01a43af87531a063a741318ee8822f39241d28e3e805f001c01740e9800e0324061806f0f8a02c6002808707361a2403dc523060d0136106821105f500160038004805706ac44a8284800b00ac8278004805702c461a800523a62e4c03d804d1856152433e802b18120bfc19e8339158e0c0c0a8811680f700141bf82ff18562e4c03d84bf169d02c65c9807b169e009c17f804d1856293417f8b930aa200ac60480b102a205f408b8ac6816319f40158c09067a0ce4181407b8a5e0672015c02b185601361bf8004805700ac60391f50056301c9288b4f057a308417f8573186a1a0c30e8433009900ae17f82c117cd001617f822f0056001c03d8c0901621c8c5838005180e14bc5a7818319b630d2058c22f000e075a03dc07b0896001c117807b1ee6076404c837080f7001c563807b016203a40ce809f06e103a6003822f032a03a2058c007158e00ac17f822f067a0ce4058867d05f9076602c835c832b001c04c852f015a336c391819f032901ee01582ff045e0cf419c80d700ee478c058402b800e01ec01581df045e075e1dc8c1a81d307641ae407b805614bc03d8b0701d230bc116822f07860eb46128c150df21f8a074c22f00f614bc1a1407b867e0ce423a402b800e30aa002c2ff0ae608bc39180e915c201ec0158fc10a5e1e4459d8b0b1ede0b04002418388761402058c049003e) (ReplayFast.packedGroup 6 0xc600781b30372070438a870d0e32004c008908f064607ac140805b087a0b9456a8705023e048c02a80cd02f1004e007832300261c643868715064207040dc81c5036600c40f5805b02ee0a040f58719211e0bec18282e70202330c440861b0cfa010400386cd198a0d940a785910529016e0fa82828063003c0dc81cb01ea0044007802f198a0162009c32300260c1417d80110cde09ea009c177001d0046007908f064607040088321037207142038bf90026072c08f812302ca3a340e8401385f60c144a4873d059a0b4c0a44011801e071482681b303720c840e0908f0646001c5fc8819204e004402a837f0d65004631a870502821eb41f380cf0a11003e1918321001e04cc008803100b64134009873f0e7a0c1c2eb805f0376102403a405f97f2206402f8318802700c402d84070022003c099832106461bec05287b717f2206403382cd060208340098217063d029600780110062016c37d86bb0d7241340998321064606ec204859700eb073402b863501660412033c7b717f22064166805f841a18d202dc031001e04cc0088323037e071c0db881900b6167c31a870501661eb202dc02f217a139c4394031801e001c37c86ef0dc615540d580310b4212441bf857e8063003c37786e303561be40998007002200bc85e86cd033e418c3058211061a0dfc27d82c101aa032a008c00f0646168c249800f0266001c00880310df20dfc0338bf880630044106800f02660c8401781c906fe063c02c8bf91e220c0418c8fb1060d00460078133064200448f3802f054e071c28c837f04d20ed43d54011838e00bc1538407001e0c84191805b028a034c00382a7080e1aa42008099060e102429885591c0a03b2007c007064200bc19190bd001e1c2c386873f0e7a1bbc3788011006202640dd81b500be01d402b82fd060a1eb424980a501a603b40f084e0814b00bc018800f0e7a0c8c190870b0e1a1bbc378801100be01d402b83050376124c17b81b5043a0994245853b014a095421040a58646003c39e870b0dde0c8438686f10022017c03a8057060a1cfc003802f12520b04249818a80af015c0e64075864600bc007870d0e7e1cf437783210e161bc40088881217a1b340cf800709ce032a02fc03103760c8c190800f0e161c3439e86ef0de2004439f8007005e42f4366819f23ce102429e805f1102041406981e10195017e02682e900af18d48778704809b139c1984031801e1bbc19183210e161c3439e86f100221edc097851d04da2d2491d881905fa0c1415f820d039207440f28127014a005c0264011800e406c11282270016003429a853704ae0aec22d81352476046418282f7041a0ccc2e681c8801f001c02f800f209e434c1128227001614d400884f5073a00c2008c00f044a003419082270a6e0aec005853504ae14cc00490d3209e017c0088007005e42f43db8407209a18441738241213e078413a400f80be00440038321005e0c8c85e86cd033e01d402b80f30f6e041c88381ef001e1c645e085f305ce078444080ca801f47c400785b30dc609ec4a4864301fa21a431a82f4820f03cc02f8057004a008c00882bf0a3a013413640f3800e0c8c85e84c3052d015e03a805f00220c8401790bd041a050416681b1020e13dc02b91f1229a18440f0887280eb017c0088007008205ec03a8025093248ec235843c80eb2fe437c84d900820afc011804d800e0c8419190bd0d9a067c4bd898512f245ac3e487bd009a01d41258439052d015e190810704fa47c402b86fa80bf001c008901b217a0c8c0178321038e026415f86cd033e25ec4c2897904161cec8b587c90f7a013403a805f084e381489c84070c2216e202fc007021203dc0798e4500be3bf2084c4c51bae37fc502885110b203c43cc8f811f8103ce00380f701e63c042bc8e4a81e703dc30f8847049603c4013885110d609ca03ac36d1be638dc75d85510872207c1618795030e1d5a026c32112f20a8c4408fcd1252260a008c02f064642f403a80f30b7e004404c85d9000e25ec4c2889f22d61f443e7876d1092235c274897d0bce261a008c0f321a61be403a8715000e0c8419186cd033e042402681a104c62f040118011008205ec26c82b50a8a10e41758844809b001c1908323217a1b3402681c903263edc0b0404d841a01340128ad504463b3c21c8df482131edc003819f1bfa391477e8d9f034a098477a8ea1110213dc5e0820d009a0a7476440f380ea00bc19190bd080e130c07984e71f2212a2079c0070a5501d6190802f064642f430b80f302121b9435e86bb00ea0524143816192f626144bc89831ad2258a0a4c71302c207c4145407586420c8c3dd807517f20c64106804d15aa206203ac3210f7600bc85e81bb036a102403a909f03c21eaa084d0bd005e0c8419180070c2e03cc37d84c309ce14aa079c5bf0dc609ec0798a6f130a227c4c389790492258a079c1e70b06090c1898776819739046fc85251de502960a081d6812b093c1478de8805f0b5c04a80a3066a00ba04ac095014602948d38007019607040798109204a3902084cdf91da6067c2a98109038e382a065ced301e6067c06581c11bf1032e779854f08760422051c20f05a9025685e820f012301bc1468cfe8083001c1354015808201bc00a84ab0b62032c04a837b0652028c0c98091224a)) (q (ReplayFast.packedGroup 6 0x234233839907a20d8203cc37b00f10316769843b076502de62d8ede81670dcc76f40a99d7203dc7698bb5084e0444705815b14ca3bcc21883a31dd5026636991271de1025e0ad80b2810b112c0f98369114501ce09680c680ab38e475f85c30c7d00be0178d9c807300e4228844106e60dfc1ab835500aa3eb440485e703ca01cc194861280e7449442a8f89082631946ea40558072123c03784a880730dcc01c848f03c2014c0168097209e2fe2029c41b170a0f8a01cc02d070203aa016c3810059009e7758ef31c82009c6fc402d80e607040398039067a0134016834f00aa06d4042821300a60dcc24784850a523d6c38485350a6e15a404c84bd1fb60acc0764085805a01cc02a913c80e7014c056405580a63122016c053189200e41bf80550c26157c60f80b7068a00b202ac05308c2014c01c8073005a110460f853700aa0214868903a80ab00e492f8422805b0dcc029804d06fe039c01c833d097200b402a81c101520abc0a6402d86e6014c073804d00720cf41bf845901ea00b411c40bd9bf23b147778d4d1de603fc775407386e600e419e804d06fe01cc22c8ff3045202f40e082ae817b27ec3848713093606644f1848103b607ac0a58fdf03f6241c0e6407380a60dcc38a83e303c200e419e804d06fe01cc07a80ad001e082411c40738e121c54029837307c607840398039067a01341bf89fb0882126c2338007008101ce029804d00720cf41bf83730926122c3d78f5b0a6e01540af8421041a494a02ad13900aa037407a40558072003c8268407048a02a402a881d16ea0dac1964053910601341bf8039067a034c03780d706e6001c03980531d9a02f47248eff1dc6354400e821480fb00e4007821b04790136026807d21ca03140378666818b013482780d706fe0dcc00381ec80fb032c22884470196114402681ad082e00e47d280c500ee003c35e807d060a12248568232819703140268039067a032c35e8335209a101c751823b071d032e07980c5009a413c174837f01320dcc1a88417035a03f4220806f01ae09c40c8827100ee01bc1858207071207dc10c82c5122a256484988271fda1fc41e483cd07f2032c0d7892e81fb12f425d8715011a057438d40f385fe0132062c04d00ee031424a83050072451c20b81c700fa0fda062c0f30abe0312079c373009a17ac0378cff000e01cc77840c5809a105c01c904f00ee0dfc1b98f5b08a21244182807d047203ca03ec219001e09da026c0c5007203f40268493091e01f40dd818281fb0d2c0c1404d86fe44e430982e9081a0132062c039067a0dfc1b981db03d605b462880fd1eb644e429b8613018a31247ad8535227202b4080810507ca07641f44105813203b6076800705810406007914701ba001c0398efa81fb05b41b9844108a2123c2418491015a31440f5803908c22f940a3820907ca0b3c169810f065903d670b8f1f1e9a35847a780ff1ea503ce06b806f0bd60642073c4a91012139a06ec7ef139a138c4db40d5801e174a069c06f066a174a067c88b12260fc444740cb91ee170447940c7800e37d205fc61f126902f678186831dfd02ce2a2902a80871d2c0218612814b029430982e901661d1409480a5001e2b54337861912020d02059c2e9025218d2052c2e90252167c31a409586a60c32047cead0b92172c29d81370c1102268a3830481033b146a68df91da60ea4775407d843e0a6a02dc20511d10116117827f08e6011202bc081017d009e013881f0f2e1dcc3c888050542073c26a8f9e808b102c0734031855e1172017c1a71bf100b600780ac8027074c120400f802601f4022800f005e0c8c85e8321005a443c0038613006218d476281e1039a452c12840318ca219341428f431426078437e87aa805b003c03e86f706fe00c2009c493000e004c007802f005a0c849308d28805b004c0078321005a015c20485390a6a16dc0c2912c80af00b4009820d00fa011400783230dd61b7c0da805b05d2126402b405b839a12640b6805a805b004c007808f1566004c0e3800f0c4e25fc044820d005e0254090802d02fd023e00981b5038e003c313897f01120834191849903fa0bf432d86030ac6025418b91c480b7016c17b4013801e1bdc0448013041a023c2c5807d008a2fe418c819d2259023e0f286f70391022609181c10642059c08f820d00fa01140d980bd1d1a06c45fc407d8dea003a016c02d03050116895800e8007000c0224075800601f2033c0030f15017e001878880833b146fc80b11a9a3b7c8ef8b83027500c6003801080271bdc3db401180223bc40d48efa8023004476983bb1dad00461db847c801f0044007908f0646004c0188321038206e40d986ef0dc609ec0448041017a11ec137805f23e2190c16e82bc80bf10f47be8283053901061908031001e004437780890382004c847832303d6017c21e831f023e010202fc08f23e101060f583210062003c00886ef01121b8c0d981c50372004c0038323063e048c0928e8d05060b7c4bf8705091a09fc867814e806300440098007001e423c0178323217a1b3419081c1037207140d9803101ea02f402f8141004a3314033843d00820d9431a89850b2219f4063861b052a097421a80dd0215019e00390270d65017e2d687150e1a423c179805f087a441c335914d03c20cc202fc26f15a9) (ReplayFast.packedGroup 6 0x39042a480291a9a3b7c025801b004e100c60c922303da0b643c887970f26080408981530ea61d9441e8751027202d4041807f00cd007e7778027005235340188e41003a00d4762801f1da60dcc76f805f006f1a0c75940358052011c01a803d1b3a03ac76983c501bd00c6013803b022e422c0108ec500623bcc01d8eef084e009c1b98ed3086a03347764031a1163bcc77780290a8a00ec0138021084e353476f88cd08ce0b1c6f04021806200dc82780211bf200c401b8eef004e39040248ec5009a017e7798563013901362a48027005235341cf86830f2a1e4c421883d1716036475c83471dbd01260108df9006200dc01e8047822e009a01bceef0052011a018c0211bf20dfc80e8ed31c8201246798ef28043008409980211c820dfc1d0402180523534018815702a6009c2018c191dde01ac7208037009a1dc476f80b1244607b415587910ea6478458791990176204c40b876b00be0084070406ba09e0002026c3730765011e00083b28063009c0148d4d003601343b88031023603dc75c806b008e3a3a035ce41004e11041d04047891623b2018c027006200a46a6801b1de6413c03587df0ece00047778379008d013602680378fb61e540148d4d1c8201d4911803680eb13c4769404d8fb600a46a6801b009a3bcc827806b921e3b4a026c0270063110c315817301f9009e03580271de6115c2298030804f01ac013804d1c8201d422c881f1bf101d6026806b084e0eca026c02900ea0dfc014806b08b2114431d804c804f18ec0358029004e01e422c845106fe013605e804d01ad01e6013802900eb000477780cb203a37e2013c7970fba18ec0358e41004e01d40658df908aa0cac57a891a80eb15440148d4d003a1e5442187970ee61e444028eeb0c3a01ac213845908a237e45608eec804f01ac21380291a9a3bbc42d8ed308b21144013406b9dd600a46a6806b1de6187403a8e41003a154403c8df901f210cc04087910f2e1e5440287731086104408e8a07093a067c26a86cd0a0a3bb2040c0791bf201d4720806b103e3bca03cc0291a9a01d4720801d00d63bcc90d80791dde01ac7798eeb005235343cb87dd01024724769408181023bac035807500523534720801d1de628d4776849f05421b4c8678ef0810301ac03a80791dde3bcc720855100523534762801f073e3b4c3c9883d01b202ca03cceeb00d63bcc03a837f1da610bc6798e4080eb00a403a8df9007601e40008fff1ddd01e603a82291bf101d603a837f019501d60148eef244a0002035ceeb12fe01ac03a8df908624894769407588c600a403a80011ddd01ae03c897f1dd602046fc806b00eb0dfc34e8ed308520ae4776406b80523534720801d1d8a3bbc00f8ed30ac60dcc76f806b22ca3ae47e08eb300ea0b62040c0291a9a390400e80791d8a04440ad808106fe3bbc4ad87970eca316c059407992fe3bac80c8df9085a034a03ac2ef01f501ae0148d4d003a19f475940499da618fc8458e40808f02dc6a6403786fe3bba014c46b005100c60088bcb1235009e0138eec80530e041c28ed3003e00a48de8ef280530e140768eee803f00a41a8801f005f05d4012402986a2007c0148d9d01d60cac0e2835e80530d4400f8eef005e00a41c3402f9a9a0d447628e8500a2326c42d84270f3a003c0e18eed002210d42a08ef2805321b46ab806306a2007c0148031005e01dc09883c106be3672018c32b123600d45678171213d00be1a8801f00c6355c43680291d8a41a400780a50ba500a61a881590022117422a808d038600d449588931ed600c4352816f05da126a00fc0791bf1000e0ac8047002100067698d4d003e161c60c83870152216c00087d701e220140798df9005e18ec01b84c300923ae42b780f70c3e02fc5328bd90052000c340815303f201d2024c85b0fbe1d9c3eb88051ede0ba400f82a31ffa04047428eeb01ba012411a80f9039e1de423b875100d602e41008188806f161c1c380a900023b4c6a6885b0fae20140798df9005e1f7c3b38f6f05d2007c776803705463ff40808e851dd603740248235039e1de423b806b0172128c10082c8806f3bb46fc8ed31d7209d430f8037013200a2080cfc71ffa0afc5728e84805f3b4c779802f08a603f666d80d6805f3bcc0be8eeb0a8e08c430d89c108ce28b40be8eeb01fa05442888cdb005d03f6350849b228e443a079c0a9000203cc80c8ef281e73b4c6a680a90002151c42d87db108600ec08b8eeb0c3a28d477680990c91037e02c8ef08153161c1c38ed3084e02a46fc803b21163bcc21a842f1dda3bac08b80cd88e2040c20f84b10ce20d1c75c8ef30b0e3b140ea8e850b7a0334137879f0256163c277849a8153161c1c38d4d1da610ec2188ef31dd605f406f8ec5021a02a2000ced31a9a007c762885b0fbe1dd43b380f31bf2056c000806a81e73b146a68ed310b61f6441e87db108603cc8458ef281e700ec2a3868310e22e2c04c8eb91d6a3bb2076cec50b9e48ea06ec31110b5035e8278274805f044401780d3945a3bb2065ceeb1da604cc72084310c7d01e67208ed313a61e5c03c80c59d8a1d9472081111a9a02041d9815b027628fc7058edf1d0a11c402382ca80f3390476989d3018a3bcc3c88753022201e433e83a1084e382c2188eeb06f618ac76f80b115961f1422e8ac5095a))) (q (q (ReplayFast.packedGroup 6 0x1c1b98c6500a2018c55e804e80470dec00c800906e6014400a80d0803300242e5873f0b920dcc00c85e706f601440318623015500661b9800900320dec028401986e601bc2de800f015a1be40184017806a0e1a006d225001700041bf91d306e6115c0039139055a01341154005822a286a000c009005a0dcc1c0800b001a130c2289065007e0dfc00b8001080a00cc00283a70045003600c800c80470d646ad401980160e047f98373005a002401c922506fe008c00c83bd006734846878d151a3a00dc68b4019805a00e4912837f0abe0d6c0058001006500360058381005a358468c83b1000a3562005c55f201e0dfc00583811fe60dcc01680410092003402183bd1cee006473c40439cde39cc6ee8e6d0d06010c21c8754801b002401683731fe60e04005837f00820124261804500020032024c0231b0235ec6b58d8511fe025a022c4c3005a002c020837f1fe60e9c0028e670002016a002c55f000901060048d771ca60ef41d38e551ca21be4263400d9cde39cc7358e5301fe3772005c221001a01141bf855f06b6002c01680410abe2dbc5b3865522dd01160268451007200341bf8f4e801b08841c08ff30012161c0268001001a00e422880f4801b08842c3804d000200747f98373005a0024014800d0bee014c022804907fa0fbc16d40498442161c00083811fe600247d780f4808b17dc2e986cd008a3d0479e80590541011601485f70ba600240cd81e1027a125424b8c0b00a900362a4801d008a003402480c71e2a04f46d48309033e0fca024c587003a3f043c9883d0a3e012434180db00da1312022c5491f821e4c41e91c70a3e3c4c3418f40801b471c757883b07e215da000c3730abe110460f800d005201142638f5f0842121400380e70001011602284410052157c60f800d07020dcc01680090e7e1724047866d00ca000c2f485e7095207a411584850a4e13b41164065855209fc35e8278808b11042af8c1f001a174c09f8b850dde011202dce691cca03fc6ed4019805a35fc00c83731cc61514341821501b639b202cc40f1e79004e0968012808f001c0234055899a033c1f783fd05e22302021cd3b1cc204ec6ee4031856201c2009c0c100b61312004c05900ca0024018914706fe157c009400980ca0164018837f0abe0024009c6f9008500260328059006244240ed8497092a0c0c3a5848f06fe193c1a290890722004c004805480cb016424a84971f5e022202cc01f09a6019402c8031005212a42f3800f098e0c72032c0d500b300a4273802900b2179c25440598c9e441413d832e80ab4194018404f8952000a023c02700b20dfc027838500ca439420b800300aa06b41038219008e130c133806787f22612032c37f004e013c02a8c4908b9009e1bf802705260042013c02700de0e14075800306fe00a43d88fe5031a021c03d402786fe01947d7823f004e16c41be819680cb000c1bf87b108ba3f944958ff70a7a01940f0848f09da155c34283f480cb000c1bf87b108ba0634046884f053212a202cc0030926125c1bf804f00aa1ec422e80610b2a166c7c880590a7e1cfc1c984fc80c3000c24b807709cd016602a85370a76124c2f38f91109e1cfc0e3814280ab02547d7404f8022246c04a8fd4808f213c2cf8379061a1d8c7d680471f2207ac3a683910605011e6ab80e280630164014c06f075e01bc2e98065006200a4037804713f60f1c2e986f90e7a3cac02785b120ee14d40f98383083216fc00788ab01ca01dc0378007015e33fc764898d053d013e03785d3001e112c03785d3027e011c01880290df209642af80eb000e01542bf4047805201bc2e988ab078e1be420c8077093600c4042804f02aa12bc0078046809f00a401880070185011e3578203037a0604152402985ae0eac37c8029008e001c03b804f066a018202fc63f04e5011e37a806f032900c6018806f099100c616b83ab00621be437a806500be112c045806f1faa0cd486481ad069218dc0234031875600c445583aa80bf0b5c03b804f1a61015603b8a5c809b013400780551316138c4bf4055931613742478984809b01344c2892509ca123c4bf404d89be2492025c02d070d01261b78dbe806700cc12d4041800e05ea01ac049008200d40039129070a0e0423580250c9e05d424c84930916262402590ef1d1e275402a81690d06029a025c7050b8e25fa024c381000e00d4012800302ea125c249844b123e3ebc702404783fe11944bf4041800e11ac0128077069e024c2738002806b00942ae8499092600d201ec9d71b2d00ee07780ea806b1bd41f04031801e0c92014c06f01a9009e2ca825e800b16c42ea85d10dde0012010c1e3056e1bd47ce8246803f001c001c027004200041bf8ed3000600a47768435003e3bca014c003004e0cec0008029004e0dfc0cb85b1066d00a60138021084e000c19c800300020dfc76980291a9a009c1bc8edf0096390422e88fb02a2209200fc69d089d000e000837f1da6008421380271bf2382c21d8cb91de50006010801f1bf200c400080031de610ec1b98ed2800700a46a68eef1c8237e4213802724461e5c31583731da6031470586a11596000a000c0311dde00a41b980008063007c0108031006a37e40108ef3209e0f7a01ac021003e00c4014802702fa15940208467238608da018cdf91dde) (ReplayFast.packedGroup 4 0x4002801309b602846cf4013803e001c00989d8800b000437c800f003e005400380050072000a002c01509ae367c04f803107f2000a000c00f000e0054000802912be0ff400140018df2003c00f8015078e001c00480a11b3e039435e80010932122c83b82e11faa00f402040018df2003c00f80070dea0004287812d000a004c6b74045802a3eba021c015008e184a020c9611505004e00983f28057004c015403f80260f0201dc013202900e600983fe806f004c44340358026139a019c013189100c6009889a8053004c44c401f815a004e0148013000e002416b81c70069004e03789870026019c00f4013889603ac009844b00fa13e40148009003e43947fb80070f61004e01480770062451c2478495145a004a018c495071e00a6023844b01d600e410c844b0062007c025802900de33fc0168037000e01dc3d883cf0022017401983db011a12cc4a481de807300c4048801e806f028c018801f00de032467f4035805a0042019c01f00ee01bc2da829e806300a410d844b0075008e0118986804f17fc0014023802a184a00bc5d3002b005c00a401982d2029c34182f8802b005400f806f00323a942544019802a001c0134017803e00643058017001b00e400640158032179c40480950c2e1cfc00a4019804600640378009006a)) (q (ReplayFast.packedGroup 3 0xa00dc01b00210076021877a8037010c18d400d801a000a00cc043091e00d200ac011002a010c00880471b42009c4c34015877e000a008c015002200bc6a840118022006401680191c9200740238eff06e6000c02b8ee305b60fbc1a6401988ba005401f804d1df5004600a80110ace00ec84a8da300060ef477d40158022413c00a8e4906fe03a477f8e011aa2006c7e087910f2e1e4c00187530eca20f49218068802b00940218060802311740198010802717fc011400b892a0002002c55d002a0082000c0170dea000400280150889001686980010012124400384271312002c00c4001802e003c003801f0df2) (q (ReplayFast.packedGroup 2 0x6a000c497000100260068001092e0022006d01b0017001c00a4009802e0016002800f000e007c00a4005800a0064003800d000200241a7800f008a143c00080090016123c20e807280330004004834f12f6001c006800f005616fc00c8037003a1ce40058a690a1e24f420e809b00be3afa00cc0070032) (ReplayFast.packedGroup 1 0xa0004004800b008e2d2400380110026000a005c2d1005a002c0038427003e00cc00785ab1c09002e01d8001001500160028007002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30400 : (runProg 6 (evenMask 217) (s30400,get4 s30400 0) p30400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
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
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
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
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h84 h86 h88 h90 h94 h100 h102 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4197 u20 20) u26 26) u84 84) u90 90)
  have u81 := (R (R (R (R Z4198 u20 20) u26 26) u84 84) u90 90)
  have u33 := (R (R (R (R Z4199 u20 20) u26 26) u84 84) u90 90)
  have u97 := (R (R (R (R Z4200 u20 20) u26 26) u84 84) u90 90)
  have u22 := (R (R (R (R (R Z5194 u20 20) u26 26) u84 84) u86 86) u90 90)
  have good : Claims4 f s30400 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3694,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R (R Z5510 u26 26) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2055 u36 36),Z6336,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2872,(R Z7093 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z206 1),Z3885,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1171,Z5847,Z1171,Z1171⟩,⟨Z2241,Z6556,Z2241,Z2241⟩,⟨Z3082,(R Z7308 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4974 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z6036,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2397,Z6703,Z2397,Z2397⟩,⟨(R u63 Z3237 63),(R Z7565 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z618,(R (R (R (R Z5229 u20 20) u26 26) u84 84) u90 90),Z618,Z618⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6163,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2634 113),Z6914,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,(R (R Z5573 u26 26) u90 90),Z864,Z864⟩,⟨(R Z2133 u97 97),(R Z6378 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u49 Z2929 49),Z7169,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u38 (R u22 Z267 22) 38),(R (R Z4773 u20 20) u84 84),(R u38 (R u22 Z267 22) 38),(R u38 (R u22 Z267 22) 38)⟩,⟨Z1202,Z5886,Z1202,Z1202⟩,⟨Z2301,Z6587,Z2301,Z2301⟩,⟨(R u108 Z3113 108),(R Z7407 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z489,Z5051,Z489,Z489⟩,⟨(R u94 Z1536 94),Z6071,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2478,Z6730,Z2478,Z2478⟩,⟨(R u127 Z3261 127),(R Z7670 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z676,(R (R Z5264 u20 20) u84 84),Z676,Z676⟩,⟨(R u38 Z1925 38),Z6194,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2695 u84 84),(R Z6956 u88 88),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3527⟩⟩,⟨⟨⟨Z87,Z3800,Z87,Z87⟩,⟨(R (R Z966 u81 81) u84 84),Z5729,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u108 Z2164 108),(R Z6424 u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2979,(R (R Z7208 u88 88) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z320 15),Z4851,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,Z5966,Z1343,Z1343⟩,⟨Z2347,Z6619,Z2347,Z2347⟩,⟨(R u127 Z3162 127),(R Z7503 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z5112 u26 26) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1623,Z6102,Z1623,Z1623⟩,⟨Z2541,(R Z6779 u88 88),Z2541,Z2541⟩,⟨(R u127 Z3293 127),(R Z7781 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z5300 u20 20) u84 84),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u38 Z1941 38),Z6222,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2767 38),Z7008,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1082 22),Z5819,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2181,Z6478,Z2181,Z2181⟩,⟨Z3018,(R Z7258 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z377,Z4901,Z377,Z377⟩,⟨Z1389,Z6006,Z1389,Z1389⟩,⟨Z2364,Z6663,Z2364,Z2364⟩,⟨Z3211,(R Z7535 u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z591 u44 44),Z5188,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6134,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2574 113),(R Z6865 u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3352⟩,⟨⟨(R u79 Z746 79),(R (R Z5428 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2022,(R Z6268 u104 104),Z2022,Z2022⟩,⟨Z2829,Z7049,Z2829,Z2829⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R (R Z5525 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2089,(R Z6354 u88 88),Z2089,Z2089⟩,⟨Z2883,Z7110,Z2883,Z2883⟩⟩,⟨⟨(R u65 Z225 65),Z4740,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1179 u88 88),Z5854,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6562,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z3095 u44 44),(R Z7318 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z449 65),Z5008,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1464,(R Z6048 u88 88),Z1464,Z1464⟩,⟨Z2401,Z6711,Z2401,Z2401⟩,⟨(R u127 Z3248 127),Z7646,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R (R Z5233 u20 20) u26 26) u84 84) u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1871,Z6168,Z1871,Z1871⟩,⟨(R Z2668 u36 36),(R Z6932 u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z914 u81 81) u84 84) u90 90),(R (R Z5581 u26 26) u90 90),(R (R (R Z914 u81 81) u84 84) u90 90),(R (R (R Z914 u81 81) u84 84) u90 90)⟩,⟨Z2141,(R Z6388 u88 88),Z2141,Z2141⟩,⟨(R u113 Z2943 113),(R Z7188 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4779 u20 20) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5918,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2319,Z6595,Z2319,Z2319⟩,⟨(R u108 Z3117 108),(R Z7427 u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z5065 u20 20) u84 84),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z6079,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R Z2504 u104 104),Z6740,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3265 63),(R Z7741 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z693,(R (R Z5285 u20 20) u84 84),Z693,Z693⟩,⟨(R u38 Z1929 38),Z6200,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u49 Z2707 49),Z6973,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1025 22),Z5738,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2168,Z6438,Z2168,Z2168⟩,⟨(R Z2990 u26 26),(R Z7213 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),Z4878,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1364,(R Z5975 u88 88),Z1364,Z1364⟩,⟨Z2351,Z6624,Z2351,Z2351⟩,⟨(R u127 Z3166 127),(R Z7508 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),Z5147,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1631,Z6108,Z1631,Z1631⟩,⟨(R u49 Z2545 49),(R Z6794 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3297 127),Z7807,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z719,(R (R Z5307 u20 20) u84 84),Z719,Z719⟩,⟨(R u38 Z1946 38),Z6228,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2781,(R Z7018 u104 104),Z2781,Z2781⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3866,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u22 Z1089 22),Z5826,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2203,Z6492,Z2203,Z2203⟩,⟨(R u127 Z3045 127),Z7271,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z401 u104 104),(R (R (R (R Z4923 u20 20) u26 26) u84 84) u90 90),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1394,Z6018,Z1394,Z1394⟩,⟨(R u38 Z2368 38),Z6671,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3215,(R Z7544 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z599,(R (R Z5214 u20 20) u84 84),Z599,Z599⟩,⟨(R u100 Z1796 100),Z6139,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2593,Z6880,Z2593,Z2593⟩,Z3392⟩,⟨⟨(R u79 Z750 79),Z5459,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2028 u104 104),Z6288,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2841 127),Z7062,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z787 79),(R (R Z5539 u26 26) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2108 u33 33),(R Z6364 u88 88),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R Z2907 u88 88),Z7133,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4751 u20 20) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1185 22),Z5858,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6567,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3101,(R Z7380 u104 104),Z3101,Z3101⟩⟩,⟨⟨Z459,Z5032,Z459,Z459⟩,⟨(R u94 Z1479 94),Z6056,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6716,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z7651,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5243 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1897 u33 33),Z6176,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6944,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,Z5634,Z935,Z935⟩,⟨Z2145,(R Z6395 u88 88),Z2145,Z2145⟩,⟨(R u113 Z2953 113),Z7198,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4783 u20 20) u84 84),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1277,Z5947,Z1277,Z1277⟩,⟨Z2328,Z6600,Z2328,Z2328⟩,⟨(R u63 Z3127 63),Z7466,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z5072 u20 20) u84 84),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6088,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6746,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u63 Z3269 63),(R Z7753 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z5291 u20 20) u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u38 Z1933 38),(R Z6206 u104 104),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2732 113),Z6979,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3842,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5744,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u108 Z2173 108),Z6448,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3002,Z7230,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z344 79),Z4883,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1371,Z5991,Z1371,Z1371⟩,⟨(R u38 Z2356 38),(R Z6632 u104 104),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3188,(R Z7523 u88 88),Z3188,Z3188⟩⟩,⟨⟨Z565,Z5173,Z565,Z565⟩,⟨Z1712,(R Z6116 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2550 49),(R Z6804 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3317,(R Z7828 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5311 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1977,Z6236,Z1977,Z1977⟩,⟨(R (R Z2802 u86 86) u102 102),Z7034,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3618⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3875,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R u22 Z1100 22) u30 30),Z5833,(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u108 Z2217 108),Z6538,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3056 127),(R Z7276 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4933 u20 20) u84 84),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1413,Z6024,Z1413,Z1413⟩,⟨Z2380,Z6692,Z2380,Z2380⟩,⟨(R u94 Z3219 94),(R (R Z7550 u88 88) u104 104),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z5219 u20 20) u84 84),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1817 u97 97),Z6147,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2597 49),Z6899,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3417⟩,⟨⟨(R u79 Z754 79),Z5463,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z2034 38),Z6298,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2850 127),Z7081,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z792 79),(R (R Z5567 u26 26) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2115,(R (R Z6373 u88 88) u104 104),Z2115,Z2115⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z7155 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z247,Z4764,Z247,Z247⟩,⟨Z1192,Z5863,Z1192,Z1192⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6576 u104 104),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u108 Z3109 108),(R Z7401 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z481,Z5039,Z481,Z481⟩,⟨Z1491,Z6066,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6724 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),Z7659,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5260 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6182,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2684,(R Z6949 u88 88),Z2684,Z2684⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z960,Z5688,Z960,Z960⟩,⟨Z2155,Z6410,Z2155,Z2155⟩,⟨Z2961,(R Z7203 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4815 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5959,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2342,Z6614,Z2342,Z2342⟩,⟨(R u127 Z3151 127),(R (R Z7494 u88 88) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),Z5098,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6096,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),Z6756,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),Z7765,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z5295 u20 20) u84 84),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u38 Z1937 38),Z6212,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2743 113),Z6997,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3849,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1075 u81 81),Z5750,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2177 108),Z6460,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3014 u90 90),Z7251,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z365,Z4891,Z365,Z365⟩,⟨Z1381,Z5996,Z1381,Z1381⟩,⟨Z2360,(R Z6652 u104 104),Z2360,Z2360⟩,⟨(R Z3201 u30 30),(R Z7528 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z577,Z5179,Z577,Z577⟩,⟨(R u100 Z1754 100),Z6124,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2570 113),(R Z6856 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3326⟩,⟨⟨(R u79 Z742 79),(R (R Z5423 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2002,Z6248,Z2002,Z2002⟩,⟨Z2806,Z7043,Z2806,Z2806⟩,Z3633⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3880,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1148,Z5839,Z1148,Z1148⟩,⟨(R u108 Z2224 108),Z6547,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3063 127),Z7289,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4966 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1439,Z6030,Z1439,Z1439⟩,⟨Z2390,Z6698,Z2390,Z2390⟩,⟨(R u94 Z3223 94),(R Z7561 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u108 Z609 108),(R (R (R (R Z5223 u20 20) u26 26) u84 84) u90 90),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6156,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2622 113),Z6907,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3434⟩,⟨⟨(R u15 Z759 15),Z5489,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z2044 38),Z6316,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2860,(R (R Z7088 u88 88) u104 104),Z2860,Z2860⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),(R (R Z5514 u26 26) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2083,Z6344,Z2083,Z2083⟩,⟨Z2875,(R Z7094 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z212 1),Z4733,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1174,Z5848,Z1174,Z1174⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6558,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3086,(R Z7312 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4975 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1445 u84 84),Z6040,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R Z2398 u102 102),Z6704,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3239 63),(R Z7566 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R (R Z5230 u20 20) u26 26) u84 84) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1860 100),Z6164,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2635 113),Z6915,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R (R Z5577 u26 26) u90 90),(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨(R Z2134 u97 97),(R Z6380 u88 88),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u49 Z2930 49),Z7170,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z275,(R (R Z4776 u20 20) u84 84),Z275,Z275⟩,⟨Z1235,Z5887,Z1235,Z1235⟩,⟨Z2302,Z6588,Z2302,Z2302⟩,⟨(R u108 Z3114 108),(R Z7408 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z496,(R (R Z5058 u20 20) u84 84),Z496,Z496⟩,⟨(R u94 Z1542 94),Z6072,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2479 u44 44),Z6731,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3262 127),(R Z7671 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z678,(R (R Z5265 u20 20) u84 84),Z678,Z678⟩,⟨(R u38 Z1926 38),Z6195,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2700,(R Z6957 u88 88),Z2700,Z2700⟩,Z3530⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,⟨(R (R Z967 u81 81) u84 84),Z5732,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u108 Z2165 108),Z6428,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2986,(R Z7209 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z328 79),Z4856,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1344,Z5968,Z1344,Z1344⟩,⟨Z2348,Z6620,Z2348,Z2348⟩,⟨(R u127 Z3163 127),(R Z7504 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z5114 u26 26) u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1627 u30 30),Z6103,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2542 49),Z6785,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3294 127),(R Z7797 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z715,(R (R Z5301 u20 20) u84 84),Z715,Z715⟩,⟨(R u38 Z1942 38),Z6223,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u22 Z2768 22),(R Z7009 u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1083 22),Z5820,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2182,Z6480,Z2182,Z2182⟩,⟨(R u63 Z3024 63),Z7261,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z380,Z4910,Z380,Z380⟩,⟨Z1390,Z6008,Z1390,Z1390⟩,⟨(R u38 Z2365 38),Z6667,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u94 Z3212 94),(R Z7537 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z593,(R (R (R (R Z5208 u20 20) u26 26) u84 84) u90 90),Z593,Z593⟩,⟨(R (R Z1787 u33 33) u36 36),Z6135,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u113 Z2575 113),(R Z6868 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3355⟩,⟨⟨(R u79 Z747 79),Z5436,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2024 u104 104),Z6272,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2834 127),Z7051,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z768 15),(R (R Z5535 u26 26) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2104 u33 33),(R Z6356 u88 88),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2886,Z7112,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z226 65),Z4743,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1180 u88 88),Z5855,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6563,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R Z3096 u44 44),Z7354,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),Z5011,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1470 u30 30),Z6050,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6712,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),Z7648,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5234 u20 20) u26 26) u84 84) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u38 Z1873 38),Z6170,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6934,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z915 u81 81) u86 86) u90 90),(R (R Z5583 u26 26) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,⟨Z2142,(R Z6390 u88 88),Z2142,Z2142⟩,⟨(R u113 Z2946 113),Z7190,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4780 u20 20) u84 84),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5923,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2321,Z6596,Z2321,Z2321⟩,⟨Z3119,Z7432,Z3119,Z3119⟩⟩,⟨⟨Z507,(R (R Z5066 u20 20) u84 84),Z507,Z507⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6080,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2509 49),(R Z6741 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z7744,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5287 u20 20) u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u38 Z1930 38),Z6202,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2719 49),Z6974,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1037,Z5739,Z1037,Z1037⟩,⟨Z2169,Z6442,Z2169,Z2169⟩,⟨(R Z2991 u26 26),(R Z7214 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z340 79),Z4879,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,Z5982,Z1366,Z1366⟩,⟨Z2352,Z6626,Z2352,Z2352⟩,⟨Z3175,(R Z7509 u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z556 79),Z5166,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1644 94),Z6110,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2546 49),(R Z6798 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3298 127),Z7813,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5308 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1948 38),Z6230,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2790,(R Z7020 u104 104),Z2790,Z2790⟩,Z3615⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3868,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u22 Z1092 22),Z5827,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨Z2204,Z6534,Z2204,Z2204⟩,⟨(R u127 Z3049 127),(R Z7272 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4926 u20 20) u84 84),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1400,Z6019,Z1400,Z1400⟩,⟨Z2375,Z6672,Z2375,Z2375⟩,⟨(R u94 Z3216 94),(R (R Z7546 u88 88) u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z5215 u20 20) u84 84),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u100 Z1797 100),Z6140,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2594,Z6884,Z2594,Z2594⟩,Z3395⟩,⟨⟨(R u79 Z751 79),Z5460,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2029,Z6290,Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z7067,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3721,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),(R (R Z5540 u26 26) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2109 u33 33),(R Z6368 u88 88),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R (R Z2908 u88 88) u104 104),Z7136,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4754 u26 26) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1186 22),Z5859,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6568,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u108 Z3105 108),Z7387,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z463,Z5033,Z463,Z463⟩,⟨(R u94 Z1480 94),Z6062,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6717 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7653 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5244 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1911,(R Z6178 u88 88),Z1911,Z1911⟩,⟨Z2678,Z6945,Z2678,Z2678⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z939 u17 17) u20 20),Z5638,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z2146,(R Z6396 u88 88),Z2146,Z2146⟩,⟨(R u113 Z2955 113),Z7200,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,Z4802,Z300,Z300⟩,⟨Z1280,Z5954,Z1280,Z1280⟩,⟨Z2329,(R Z6604 u104 104),Z2329,Z2329⟩,⟨(R u63 Z3128 63),(R Z7471 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z511 u90 90),(R (R Z5088 u26 26) u90 90),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6091,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),Z6747,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),Z7755,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z5292 u20 20) u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u38 Z1934 38),(R Z6208 u104 104),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2733 113),Z6980,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3843,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5747,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u108 Z2174 108),Z6454,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3005,(R Z7231 u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z346 79),Z4885,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,Z5992,Z1375,Z1375⟩,⟨(R u38 Z2357 38),(R Z6640 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3194,(R (R Z7524 u88 88) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z567,Z5174,Z567,Z567⟩,⟨(R (R Z1736 u33 33) u36 36),Z6118,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u49 Z2551 49),Z6840,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3318,(R Z7829 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5418 u26 26) u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1978,(R Z6240 u88 88),Z1978,Z1978⟩,⟨(R (R Z2803 u86 86) u102 102),Z7036,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3619⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3876,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R (R u22 Z1102 22) u30 30),Z5834,(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R u108 Z2218 108),Z6539,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3057 127),(R Z7277 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,(R (R Z4934 u20 20) u84 84),Z406,Z406⟩,⟨(R (R Z1420 u20 20) u26 26),Z6026,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2381,Z6694,Z2381,Z2381⟩,⟨Z3220,(R (R Z7551 u88 88) u104 104),Z3220,Z3220⟩⟩,⟨⟨Z605,(R (R Z5220 u20 20) u84 84),Z605,Z605⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6148,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2598 49),Z6902,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3418⟩,⟨⟨(R u79 Z755 79),Z5481,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2038,Z6310,Z2038,Z2038⟩,⟨(R u127 Z2852 127),(R Z7082 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z793 79),(R (R Z5568 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2121,(R (R Z6374 u88 88) u104 104),Z2121,Z2121⟩,⟨Z2912,(R Z7156 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u22 Z261 22),Z4765,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1196 22),Z5864,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u108 Z2291 108),Z6578,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3110,(R Z7402 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R Z483 u26 26),Z5042,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1499,Z6067,Z1499,Z1499⟩,⟨Z2454,Z6727,Z2454,Z2454⟩,⟨(R u127 Z3258 127),(R Z7660 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5261 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6184,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u100 Z2685 100),(R Z6951 u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z961,Z5694,Z961,Z961⟩,⟨Z2156,Z6412,Z2156,Z2156⟩,⟨Z2965,(R Z7205 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4819 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5960,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2343,Z6615,Z2343,Z2343⟩,⟨(R u127 Z3152 127),(R Z7497 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5104 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6098,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6757 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),Z7768,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z5296 u20 20) u84 84),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u38 Z1938 38),Z6218,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2744 113),Z6999,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1077 22),Z5751,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u108 Z2178 108),(R Z6466 u104 104),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3015 u90 90),Z7253,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z366,Z4895,Z366,Z366⟩,⟨Z1382,Z5998,Z1382,Z1382⟩,⟨Z2361,Z6658,Z2361,Z2361⟩,⟨(R Z3203 u30 30),(R Z7529 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z579,Z5181,Z579,Z579⟩,⟨(R (R Z1763 u97 97) u102 102),Z6130,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2571 113),Z6857,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3327⟩,⟨⟨(R u79 Z743 79),(R (R Z5424 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2015,Z6256,Z2015,Z2015⟩,⟨(R u63 Z2814 63),Z7045,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3637⟩⟩,⟨⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1153,Z5840,Z1153,Z1153⟩,⟨(R u108 Z2225 108),Z6548,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3068,Z7290,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4968 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1441 u84 84) u90 90),Z6032,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2393,Z6699,Z2393,Z2393⟩,⟨Z3224,(R Z7562 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u108 Z610 108),(R (R (R (R Z5224 u20 20) u26 26) u84 84) u90 90),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6158,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2624 113),Z6908,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3437⟩,⟨⟨(R u15 Z760 15),Z5490,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z2045 38),Z6327,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2865,(R Z7089 u88 88),Z2865,Z2865⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3697,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R (R Z5518 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2084,Z6346,Z2084,Z2084⟩,⟨Z2878,Z7108,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4734 u20 20) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),Z5849,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6559,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3092 u44 44),(R (R Z7313 u88 88) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4976 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6042,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2399 u102 102),Z6706,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3242 63),Z7644,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R (R Z5231 u20 20) u26 26) u84 84) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6166,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2636 113),Z6916,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R (R Z911 u81 81) u84 84) u86 86) u90 90),(R (R Z5578 u26 26) u90 90),(R (R (R (R Z911 u81 81) u84 84) u86 86) u90 90),(R (R (R (R Z911 u81 81) u84 84) u86 86) u90 90)⟩,⟨(R Z2135 u97 97),(R Z6386 u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u49 Z2932 49),(R Z7174 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z284,(R (R Z4777 u20 20) u84 84),Z284,Z284⟩,⟨Z1248,Z5890,Z1248,Z1248⟩,⟨Z2314,Z6590,Z2314,Z2314⟩,⟨Z3115,(R Z7409 u88 88),Z3115,Z3115⟩⟩,⟨⟨Z498,(R (R (R (R Z5059 u20 20) u26 26) u84 84) u90 90),Z498,Z498⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z6076 u104 104),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u108 Z2492 108),Z6733,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3263 127),Z7677,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z684,(R (R Z5266 u20 20) u84 84),Z684,Z684⟩,⟨(R u38 Z1927 38),Z6196,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2701 49),(R Z6958 u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z969 u81 81),Z5735,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u108 Z2166 108),Z6434,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2987 u26 26),(R Z7211 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),Z4876,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1356,Z5970,Z1356,Z1356⟩,⟨Z2349,Z6622,Z2349,Z2349⟩,⟨(R u127 Z3164 127),(R (R Z7505 u88 88) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5144,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1629 u30 30),Z6104,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2543 49),Z6789,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3295 127),(R Z7799 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z5302 u20 20) u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u38 Z1943 38),Z6226,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 (R u22 Z2769 22) 38),Z7012,(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩,Z3596⟩⟩,⟨⟨⟨Z139,Z3863,Z139,Z139⟩,⟨(R u22 Z1086 22),Z5823,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2187,Z6482,Z2187,Z2187⟩,⟨(R u63 Z3025 63),Z7266,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z390,Z4917,Z390,Z390⟩,⟨Z1392,Z6014,Z1392,Z1392⟩,⟨(R u38 Z2366 38),Z6668,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u94 Z3213 94),(R (R Z7539 u88 88) u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z594,(R (R Z5210 u20 20) u84 84),Z594,Z594⟩,⟨(R (R Z1788 u33 33) u36 36),Z6136,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2576 113),Z6870,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3357⟩,⟨⟨(R u79 Z748 79),Z5456,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2025 u104 104),Z6280,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2837 127),Z7052,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z785 79),(R (R Z5536 u26 26) u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2105 u33 33),(R Z6362 u88 88),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2896,Z7117,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z227 65),Z4747,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,Z5856,Z1181,Z1181⟩,⟨(R u108 Z2278 108),Z6564,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3097 u44 44),Z7356,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z452 65),Z5029,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1471 u30 30),Z6052,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6713,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),Z7649,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5236 u20 20) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1886,Z6172,Z1886,Z1886⟩,⟨(R (R Z2671 u20 20) u36 36),Z6936,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,Z5591,Z917,Z917⟩,⟨Z2143,(R Z6391 u88 88),Z2143,Z2143⟩,⟨(R u113 Z2947 113),Z7192,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4781 u20 20) u84 84),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1273,(R Z5926 u104 104),Z1273,Z1273⟩,⟨Z2326,Z6598,Z2326,Z2326⟩,⟨(R u63 Z3125 63),Z7451,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z508 u90 90),(R (R Z5069 u20 20) u84 84),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z6086,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u49 Z2511 49),Z6742,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),Z7746,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z5288 u20 20) u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u38 Z1931 38),Z6203,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2727 113),(R Z6975 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3831,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1063,Z5740,Z1063,Z1063⟩,⟨Z2171,Z6444,Z2171,Z2171⟩,⟨Z2992,Z7228,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z341 79),Z4880,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,Z5984,Z1369,Z1369⟩,⟨(R u38 Z2353 38),Z6627,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3177,(R Z7510 u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z557 79),Z5168,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1645 94),Z6112,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2548 49),(R (R Z6799 u88 88) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3299 127),(R Z7819 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5309 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1949 38),Z6231,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z2800 u102 102),Z7026,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3873,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u22 Z1095 22),Z5828,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2212 u44 44),Z6535,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),(R Z7274 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4930 u20 20) u84 84),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1401,Z6022,Z1401,Z1401⟩,⟨Z2377,Z6690,Z2377,Z2377⟩,⟨Z3217,(R (R Z7548 u88 88) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z5216 u20 20) u84 84),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u100 Z1798 100),(R Z6144 u104 104),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2595 49),Z6886,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3397⟩,⟨⟨(R u79 Z752 79),Z5461,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z2032 38),Z6292,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z2847 127),(R Z7068 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3722,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u79 Z789 79),(R (R Z5559 u26 26) u90 90),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2110,(R Z6370 u88 88),Z2110,Z2110⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7138 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z238 65),Z4757,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1190,Z5860,Z1190,Z1190⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6571,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3106,(R Z7398 u88 88),Z3106,Z3106⟩⟩,⟨⟨Z472,Z5036,Z472,Z472⟩,⟨(R u94 Z1481 94),Z6063,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6719,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z7654,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5247 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1912,(R Z6179 u88 88),Z1912,Z1912⟩,⟨(R u100 Z2679 100),(R Z6946 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z940 u17 17) u20 20),Z5647,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2153,(R Z6398 u88 88),Z2153,Z2153⟩,⟨(R u113 Z2956 113),Z7201,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4810,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5955,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2330,Z6607,Z2330,Z2330⟩,⟨(R u63 Z3137 63),(R Z7472 u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z512,Z5091,Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6092,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),Z6749,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),Z7758,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z5293 u20 20) u84 84),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u38 Z1935 38),Z6210,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2738 113),Z6993,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5748,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u108 Z2175 108),Z6456,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3012,Z7234,Z3012,Z3012⟩⟩,⟨⟨Z349,Z4886,Z349,Z349⟩,⟨Z1376,Z5994,Z1376,Z1376⟩,⟨Z2358,(R Z6644 u104 104),Z2358,Z2358⟩,⟨Z3198,(R Z7525 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z568,Z5175,Z568,Z568⟩,⟨(R u100 Z1752 100),Z6120,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2568 113),Z6842,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3320,Z7839,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5419 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1990,Z6244,Z1990,Z1990⟩,⟨(R (R Z2804 u86 86) u102 102),Z7038,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3620⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3878,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1129,Z5835,Z1129,Z1129⟩,⟨(R u108 Z2219 108),Z6540,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3061 127),Z7279,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4935 u20 20) u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1426,Z6027,Z1426,Z1426⟩,⟨Z2384,Z6695,Z2384,Z2384⟩,⟨(R u94 Z3221 94),(R Z7553 u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z5221 u20 20) u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u100 Z1847 100),Z6154,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2610 49),(R Z6903 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3420⟩,⟨⟨(R u79 Z757 79),Z5483,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2039,Z6311,Z2039,Z2039⟩,⟨Z2855,(R Z7083 u88 88),Z2855,Z2855⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3737,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z794 79),(R (R Z5569 u26 26) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2130 u97 97),(R (R Z6375 u88 88) u104 104),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u49 Z2920 49),Z7159,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4769 u20 20) u84 84),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u22 Z1197 22),Z5869,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2295,Z6579,Z2295,Z2295⟩,⟨(R u108 Z3111 108),(R Z7403 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z484 u26 26),Z5045,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u94 Z1529 94),Z6068,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2476 u44 44),Z6728,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3259 127),Z7665,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5262 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6186,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u100 Z2687 100),(R (R Z6952 u88 88) u104 104),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z5726,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2159 u44 44),Z6414,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2968,(R Z7206 u88 88),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4823 u26 26) u90 90),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1287 u81 81),Z5963,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2344,Z6616,Z2344,Z2344⟩,⟨(R u127 Z3153 127),(R Z7500 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z5108 u26 26) u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6099,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),Z6760,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3291 127),(R Z7776 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z712,(R (R Z5297 u20 20) u84 84),Z712,Z712⟩,⟨(R u38 Z1939 38),Z6219,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2745 113),Z7000,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1079 22),Z5752,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2179,(R Z6468 u104 104),Z2179,Z2179⟩,⟨(R Z3016 u90 90),Z7255,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z369,Z4898,Z369,Z369⟩,⟨Z1387,Z6000,Z1387,Z1387⟩,⟨(R u38 Z2362 38),Z6659,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3208,(R Z7530 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z588 u44 44),Z5183,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1765,Z6131,Z1765,Z1765⟩,⟨(R u113 Z2572 113),Z6862,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3328⟩,⟨⟨(R u79 Z744 79),(R (R Z5426 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2016,Z6260,Z2016,Z2016⟩,⟨(R u63 Z2815 63),(R Z7046 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3882,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,Z5841,Z1167,Z1167⟩,⟨Z2229,Z6554,Z2229,Z2229⟩,⟨Z3071,Z7292,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4972 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6034,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2395 u102 102),Z6700,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3233 63),(R Z7563 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 Z611 108),(R (R (R (R Z5227 u20 20) u26 26) u84 84) u90 90),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u100 Z1854 100),Z6159,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2632 113),(R Z6910 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3451⟩,⟨⟨(R u15 Z761 15),Z5495,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z2046 38),Z6334,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2866,(R Z7091 u88 88),Z2866,Z2866⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3699,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u15 Z766 15),(R (R Z5519 u26 26) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2086,(R Z6350 u88 88),Z2086,Z2086⟩,⟨Z2880,Z7109,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4737 u26 26) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1177 u88 88),Z5853,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2274 108),Z6560,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3094 u44 44),(R Z7317 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4977 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R Z6046 u88 88),Z1447,Z1447⟩,⟨(R Z2400 u102 102),Z6707,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3247 63),(R Z7645 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R (R Z5232 u20 20) u26 26) u84 84) u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6167,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2647,(R Z6918 u88 88),Z2647,Z2647⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R (R Z912 u81 81) u84 84) u86 86) u90 90),(R (R Z5580 u26 26) u90 90),(R (R (R (R Z912 u81 81) u84 84) u86 86) u90 90),(R (R (R (R Z912 u81 81) u84 84) u86 86) u90 90)⟩,⟨Z2136,(R Z6387 u88 88),Z2136,Z2136⟩,⟨(R u113 Z2940 113),(R Z7181 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4778 u20 20) u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1254,Z5915,Z1254,Z1254⟩,⟨Z2318,Z6591,Z2318,Z2318⟩,⟨(R u108 Z3116 108),(R Z7410 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z500,(R (R Z5062 u20 20) u84 84),Z500,Z500⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z6078,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u108 Z2493 108),Z6738,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3264,Z7683,Z3264,Z3264⟩⟩,⟨⟨Z689,(R (R Z5267 u20 20) u84 84),Z689,Z689⟩,⟨(R u38 Z1928 38),Z6199,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2706 49),Z6972,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3533⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3826,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1023,Z5737,Z1023,Z1023⟩,⟨Z2167,Z6436,Z2167,Z2167⟩,⟨(R Z2989 u26 26),(R Z7212 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z334 79),Z4877,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1363,(R Z5974 u88 88),Z1363,Z1363⟩,⟨(R u38 Z2350 38),Z6623,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3165 127),(R Z7506 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),Z5145,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1630 u30 30),Z6106,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2544 49),Z6791,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3296 127),(R Z7801 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z5304 u20 20) u84 84),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u38 Z1944 38),Z6227,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u38 (R u22 Z2773 22) 38),Z7014,(R u38 (R u22 Z2773 22) 38),(R u38 (R u22 Z2773 22) 38)⟩,Z3613⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨(R u22 Z1088 22),Z5824,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2189,Z6490,Z2189,Z2189⟩,⟨(R u63 Z3037 63),Z7269,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4922 u20 20) u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1393,Z6016,Z1393,Z1393⟩,⟨Z2367,Z6670,Z2367,Z2367⟩,⟨Z3214,(R Z7542 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z5211 u20 20) u84 84),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6138,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2577 113),Z6873,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3359⟩,⟨⟨(R u79 Z749 79),Z5457,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2027 u104 104),Z6282,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2840 127),Z7058,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R (R Z5538 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2107 u33 33),(R Z6363 u88 88),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z2906 u104 104),Z7131,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z232 65),Z4748,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1184 22),Z5857,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6566,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u108 Z3100 108),Z7361,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z455,Z5030,Z455,Z455⟩,⟨(R u94 Z1478 94),Z6054,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6714,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),Z7650,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5240 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1887,Z6174,Z1887,Z1887⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6939 u104 104),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,Z5628,Z934,Z934⟩,⟨Z2144,(R Z6394 u88 88),Z2144,Z2144⟩,⟨(R u113 Z2952 113),(R Z7195 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4782 u20 20) u84 84),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1274,Z5939,Z1274,Z1274⟩,⟨Z2327,Z6599,Z2327,Z2327⟩,⟨(R u63 Z3126 63),Z7459,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z5070 u20 20) u84 84),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z6087,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u49 Z2515 49),Z6744,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),(R Z7750 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z5289 u20 20) u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u38 Z1932 38),Z6204,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2731 113),Z6978,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3832,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1064,Z5742,Z1064,Z1064⟩,⟨Z2172,Z6446,Z2172,Z2172⟩,⟨Z2997,Z7229,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z343 79),Z4881,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1370,Z5990,Z1370,Z1370⟩,⟨Z2354,Z6628,Z2354,Z2354⟩,⟨Z3182,(R Z7511 u88 88),Z3182,Z3182⟩⟩,⟨⟨Z562,Z5169,Z562,Z562⟩,⟨(R Z1657 u88 88),(R Z6114 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2549 49),(R Z6802 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3300 127),(R Z7827 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5310 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1950 38),Z6232,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z2801 u86 86),Z7032,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3617⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3874,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R u22 Z1097 22) u30 30),Z5832,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨(R Z2214 u44 44),Z6536,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),(R Z7275 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4931 u20 20) u84 84),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1404,Z6023,Z1404,Z1404⟩,⟨Z2378,Z6691,Z2378,Z2378⟩,⟨(R u94 Z3218 94),(R (R Z7549 u88 88) u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z602,(R (R Z5218 u20 20) u84 84),Z602,Z602⟩,⟨Z1808,Z6146,Z1808,Z1808⟩,⟨(R u49 Z2596 49),(R Z6887 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3412⟩,⟨⟨(R u79 Z753 79),Z5462,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z2033 38),(R Z6294 u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2849 127),Z7080,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨Z35,Z3724,Z35,Z35⟩,⟨(R u79 Z790 79),(R (R Z5562 u26 26) u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2112,(R Z6372 u88 88),Z2112,Z2112⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7154 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z239 65),Z4761,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1191,Z5862,Z1191,Z1191⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6572,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u108 Z3107 108),(R Z7399 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z480 u26 26),Z5038,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u94 Z1482 94),Z6064,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6722,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),Z7658,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5255 u20 20) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6180 u88 88),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u100 Z2681 100),(R Z6947 u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3771,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z941 u17 17) u20 20),Z5660,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2154,(R Z6400 u88 88),Z2154,Z2154⟩,⟨(R u113 Z2958 113),(R Z7202 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4813 u26 26) u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5956,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2338,Z6608,Z2338,Z2338⟩,⟨(R u63 Z3140 63),(R Z7489 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z5094,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6095,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6750 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),Z7764,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z5294 u20 20) u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u38 Z1936 38),Z6211,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2739 113),(R Z6994 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1074 u81 81) u86 86),Z5749,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u108 Z2176 108),Z6458,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3013 u90 90),Z7236,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z353,Z4890,Z353,Z353⟩,⟨Z1377,Z5995,Z1377,Z1377⟩,⟨(R u38 Z2359 38),(R Z6648 u104 104),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R Z3200 u30 30),(R Z7527 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z576,Z5177,Z576,Z576⟩,⟨(R u100 Z1753 100),Z6122,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2569 113),Z6847,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,Z7851,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5420 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2001,Z6246,Z2001,Z2001⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7039 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3632⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3879,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1130,Z5838,Z1130,Z1130⟩,⟨(R u108 Z2223 108),(R Z6544 u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3062 127),Z7287,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4936 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1427,Z6028,Z1427,Z1427⟩,⟨Z2386,Z6696,Z2386,Z2386⟩,⟨(R u94 Z3222 94),(R Z7556 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u108 Z607 108),(R (R (R (R Z5222 u20 20) u26 26) u84 84) u90 90),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u100 Z1848 100),Z6155,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2621 113),Z6905,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3432⟩,⟨⟨Z758,Z5487,Z758,Z758⟩,⟨Z2040,Z6312,Z2040,Z2040⟩,⟨Z2859,(R Z7085 u88 88),Z2859,Z2859⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z810,(R (R Z5572 u26 26) u90 90),Z810,Z810⟩,⟨(R Z2131 u97 97),(R (R Z6376 u88 88) u104 104),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u49 Z2921 49),Z7162,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u38 (R u22 Z263 22) 38),(R (R (R (R Z4770 u20 20) u26 26) u84 84) u90 90),(R u38 (R u22 Z263 22) 38),(R u38 (R u22 Z263 22) 38)⟩,⟨(R u22 Z1198 22),Z5879,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2300,Z6580,Z2300,Z2300⟩,⟨Z3112,(R (R Z7404 u88 88) u104 104),Z3112,Z3112⟩⟩,⟨⟨Z486,Z5046,Z486,Z486⟩,⟨(R u94 Z1530 94),Z6070,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2477 u44 44),Z6729,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3260 127),(R Z7669 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,(R (R Z5263 u20 20) u84 84),Z671,Z671⟩,⟨(R Z1923 u97 97),Z6188,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u100 Z2690 100),(R Z6955 u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z965 u81 81) u84 84),Z5728,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u108 Z2163 108),Z6416,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2977,(R Z7207 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z318 15),Z4834,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1341,Z5964,Z1341,Z1341⟩,⟨Z2345,Z6618,Z2345,Z2345⟩,⟨(R u127 Z3154 127),(R Z7502 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z5111 u26 26) u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6100,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6762,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u127 Z3292 127),(R Z7778 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z5299 u20 20) u84 84),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u38 Z1940 38),Z6220,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2753,Z7006,Z2753,Z2753⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1080 22),Z5817,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2180,Z6472,Z2180,Z2180⟩,⟨(R Z3017 u90 90),Z7256,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z372,Z4899,Z372,Z372⟩,⟨Z1388,(R Z6004 u104 104),Z1388,Z1388⟩,⟨(R u38 Z2363 38),Z6660,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u94 Z3210 94),(R (R Z7532 u88 88) u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R Z590 u44 44),Z5187,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1783,Z6132,Z1783,Z1783⟩,⟨(R u113 Z2573 113),(R Z6863 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3351⟩,⟨⟨(R u79 Z745 79),(R (R Z5427 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2019,Z6264,Z2019,Z2019⟩,⟨(R u63 Z2826 63),Z7047,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3883,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1168,Z5843,Z1168,Z1168⟩,⟨Z2231,Z6555,Z2231,Z2231⟩,⟨Z3073,(R Z7293 u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4973 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1443 u90 90),Z6035,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2396 u102 102),Z6702,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3235 63),(R Z7564 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z612,(R (R (R (R Z5228 u20 20) u26 26) u84 84) u90 90),Z612,Z612⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6162,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2633 113),Z6913,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3452⟩,⟨⟨(R u15 Z762 15),Z5499,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2050,Z6335,Z2050,Z2050⟩,⟨Z2871,(R Z7092 u88 88),Z2871,Z2871⟩,Z3691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30400 ok30400)
