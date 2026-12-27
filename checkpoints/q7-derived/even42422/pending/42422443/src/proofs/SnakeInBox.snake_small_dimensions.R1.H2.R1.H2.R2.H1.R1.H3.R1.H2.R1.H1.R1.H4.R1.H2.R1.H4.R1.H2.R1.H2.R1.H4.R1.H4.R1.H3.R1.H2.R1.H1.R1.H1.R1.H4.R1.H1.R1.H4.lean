import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s27163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963864889196724268) (lf 57349) (lf 57349)) (node (lf 33538124898341) (lf 900812290088566824) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605092909203) (lf 1044940127917113380) (lf 133605092909203) (lf 133605092909203)) (node (lf 2056437) (lf 8707709969688055742500) (lf 2056437) (lf 2056437))) (node (node (lf 13624270987) (lf 113260637044812) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286613) (lf 900815587817979950) (lf 33538930286613) (lf 33538930286613)) (node (lf 1990851) (lf 1044946171204460618) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 103366038880306) (lf 3326245) (lf 3326245))) (node (node (lf 1237127) (lf 1116992771199516688) (lf 1237127) (lf 1237127)) (node (lf 9224227824150620029082) (lf 7379562420672666271798) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136905372803241) (lf 7231970430594467725324) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539285) (lf 7231970454783723536440) (lf 3539285) (lf 3539285))) (node (node (lf 125905692598437) (lf 102259682131996) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023060679) (lf 117653516222540) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852679251) (lf 9002812830075578630164) (lf 7852679251) (lf 7852679251)) (node (lf 107215269134352) (lf 1098987168514900038) (lf 107215269134352) (lf 107215269134352)))) (node (node (node (lf 1335435) (lf 1080959579020197934) (lf 1335435) (lf 1335435)) (node (lf 130303739125901) (lf 783720896652492844) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761367) (lf 12348809272) (lf 1761367) (lf 1761367)) (node (lf 909407) (lf 1044925280483475492) (lf 909407) (lf 909407))) (node (node (lf 94567463469188) (lf 963883583041880142) (lf 94567463469188) (lf 94567463469188)) (node (lf 101717107957927) (lf 900815589026103342) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443580645) (lf 6272559594774731063308) (lf 16443580645) (lf 16443580645)) (node (lf 3195187) (lf 108864268189756) (lf 3195187) (lf 3195187))) (node (node (lf 6107389979) (lf 113255738097680) (lf 6107389979) (lf 6107389979)) (node (lf 12685107373) (lf 9150666024534118629430) (lf 12685107373) (lf 12685107373)) (node (lf 15906726091) (lf 9002902897670079692812) (lf 15906726091) (lf 15906726091)) (node (lf 3162467) (lf 909828285704781880) (lf 3162467) (lf 3162467))) (node (node (lf 96218610196615) (lf 113254932774940) (lf 96218610196615) (lf 96218610196615)) (node (lf 1477237858288345156) (lf 747674510333100044) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 66528305913909) (lf 909808494495481876) (lf 66528305913909) (lf 66528305913909)) (node (lf 94568939094044) (lf 1099008059235991640) (lf 94568939094044) (lf 94568939094044)))) (node (node (node (lf 10000375941) (lf 927841589735833654) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 8855256905078282829868) (lf 131403384971407) (lf 131403384971407)) (node (lf 66526426865737) (lf 15838576735) (lf 66526426865737) (lf 66526426865737)) (node (lf 3219847) (lf 6789203551122010554406) (lf 3219847) (lf 3219847))) (node (node (lf 1224996691971784716) (lf 94560953008144) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953558569) (lf 900822184887795764) (lf 35737953558569) (lf 35737953558569)) (node (lf 15638257863) (lf 7748371178268217606156) (lf 15638257863) (lf 15638257863)) (node (lf 3178821) (lf 127556637229126) (lf 3178821) (lf 3178821))) (node (node (lf 270351) (lf 819749693805658140) (lf 270351) (lf 270351)) (node (lf 11806492703664705568800) (lf 105558754033728) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726061) (lf 6789140490831622602772) (lf 15906726061) (lf 15906726061)) (node (lf 3506545) (lf 7453376421863937851452) (lf 3506545) (lf 3506545))) (node (node (lf 11342766245) (lf 6862963506918730334248) (lf 11342766245) (lf 11342766245)) (node (lf 128656686538946) (lf 945832893937762316) (lf 128656686538946) (lf 128656686538946)) (node (lf 16712130743) (lf 6936741473815424745508) (lf 16712130743) (lf 16712130743)) (lf 117658683621404))) (node (node (node (lf 13356032135) (lf 107215269232704) (lf 13356032135) (lf 13356032135)) (node (lf 837769598262853778) (lf 963864884029259820) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 942181) (lf 1062952873400983612) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 11409227818) (lf 3326229) (lf 3326229))) (node (node (lf 7748434236364146507923) (lf 900814488306286608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120780456) (lf 113254932774964) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 66527500509225) (lf 108861046964236) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195211) (lf 134155988795496) (lf 3195211) (lf 3195211))) (node (node (lf 319523) (lf 95663551791132) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 1080973869248512072) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911055) (lf 107762072190996) (lf 16040911055) (lf 16040911055)) (node (lf 3383707) (lf 909834882774548548) (lf 3383707) (lf 3383707))) (node (node (lf 90068884478223274941366282) (lf 1080956277062271016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893197967) (lf 945837291984273428) (lf 13893197967) (lf 13893197967)) (node (lf 136905775554745) (lf 6936777502612443775012) (lf 136905775554745) (lf 136905775554745)) (lf 963877533915988008)))) (node (node (node (node (lf 155659) (lf 1116987276527599660) (lf 155659) (lf 155659)) (node (lf 59927477723179) (lf 92364614500392) (lf 59927477723179) (lf 59927477723179)) (node (lf 133055068520594) (lf 882796792805621798) (lf 133055068520594) (lf 133055068520594)) (node (lf 2056381) (lf 7748515306650433257508) (lf 2056381) (lf 2056381))) (node (node (lf 7453250302387237781643) (lf 5637767235) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 1116988373152989230) (lf 64325255864341) (lf 64325255864341)) (node (lf 1876069) (lf 1044950569250971730) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 129754318340146) (lf 3326247) (lf 3326247))) (node (node (lf 14429642899) (lf 105558753935376) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026805) (lf 9150449851752004452406) (lf 35738222026805) (lf 35738222026805)) (node (lf 9150666052579048063144) (lf 846753701665669132) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473751) (lf 9002857885863061717048) (lf 3473751) (lf 3473751))) (node (node (lf 1026913085091496068) (lf 105558217064476) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7896134315035445444742) (lf 117653784674380) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846332147) (lf 7305757411287486660628) (lf 16846332147) (lf 16846332147)) (node (lf 13086851088) (lf 1044946171204403274) (lf 13086851088) (lf 13086851088)))) (node (node (node (lf 7158066364012550996100) (lf 107215269134388) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884109) (lf 819749693805723692) (lf 130304812884109) (lf 130304812884109)) (node (lf 103367511432038939215052822) (lf 13154115652) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056431) (lf 9003074047650059616292) (lf 2056431) (lf 2056431))) (node (node (lf 1140973579) (lf 117660831105108) (lf 1140973579) (lf 1140973579)) (node (lf 135802102669479) (lf 927837186387722286) (lf 135802102669479) (lf 135802102669479)) (node (lf 15906676933) (lf 7453151215494289850380) (lf 15906676933) (lf 15906676933)) (node (lf 3506487) (lf 127555966140476) (lf 3506487) (lf 3506487))) (node (node (lf 15944730714125) (lf 774711497837576220) (lf 15944730714125) (lf 15944730714125)) (node (lf 516155) (lf 8855301948771138011194) (lf 516155) (lf 516155)) (node (lf 16846250187) (lf 9002920912068589207564) (lf 16846250187) (lf 16846250187)) (node (lf 3178857) (lf 9002956965054864048184) (lf 3178857) (lf 3178857))) (node (node (lf 8486322024707362447522) (lf 131948912148508) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1646791) (lf 9396019212) (lf 1646791) (lf 1646791)) (node (lf 13724904574675183108148) (lf 9002956945263654748180) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 13086654492))) (node (node (node (lf 13221666949) (lf 1116992774085738550) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664227982) (lf 7379562415175108132908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12691900403601495457864) (lf 1062947375842844722) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3350935) (lf 7231970444888118886438) (lf 3350935) (lf 3350935))) (node (node (lf 3422724115) (lf 5637373968) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 1116994970222805044) (lf 66524816023605) (lf 66524816023605)) (node (lf 16577781959) (lf 6936723446222775697420) (lf 16577781959) (lf 16577781959)) (node (lf 3293509) (lf 13556711498) (lf 3293509) (lf 3293509))) (node (node (lf 778255) (lf 94563100622876) (lf 778255) (lf 778255)) (node (lf 1597507) (lf 1116998268757835840) (lf 1597507) (lf 1597507)) (node (lf 15906676909) (lf 7748371182666264117268) (lf 15906676909) (lf 15906676909)) (node (lf 3309941) (lf 909830484728037436) (lf 3309941) (lf 3309941))) (node (node (lf 15637749927) (lf 7600833269868454576168) (lf 15637749927) (lf 15637749927)) (node (lf 59928551710789) (lf 1062954524816015372) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781943) (lf 97867541135396) (lf 16577781943) (lf 16577781943)) (lf 131952334995484))) (node (node (node (lf 1646725) (lf 107215269298240) (lf 1646725) (lf 1646725)) (node (lf 8929061901273685835922) (lf 8855364991469339918380) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892581) (lf 107758515585092) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 6789203553321033809962) (lf 3490077) (lf 3490077))) (node (node (lf 46732801187861) (lf 1116987273641295888) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665754) (lf 131948912148532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 108807751488355205487591464) (lf 127552744914956) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3342667) (lf 7748461271151486107698) (lf 3342667) (lf 3342667))) (node (node (lf 1368227) (lf 109955995041820) (lf 1368227) (lf 1368227)) (node (lf 125357748953282) (lf 8855365006862502707272) (lf 125357748953282) (lf 125357748953282)) (node (lf 1974385) (lf 9932832788) (lf 1974385) (lf 1974385)) (node (lf 10938974224) (lf 9002956971651933814852) (lf 10938974224) (lf 10938974224))) (node (node (lf 129204361732267) (lf 819747496258879528) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405532684431) (lf 1062954525352886292) (lf 131405532684431) (lf 131405532684431)) (node (lf 1121531563521933496) (lf 801730899531415588) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 878297596391964716)))) (node (node (node (node (lf 1204357) (lf 837765199141748782) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 8855364989270316662824) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158341) (lf 11409285162) (lf 64327135158341) (lf 64327135158341)) (node (lf 1941693) (lf 9002893903664964468772) (lf 1941693) (lf 1941693))) (node (node (lf 24740957921293) (lf 10939482188) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987297813) (lf 837765193840148526) (lf 64324987297813) (lf 64324987297813)) (node (lf 7047258149) (lf 127550328922200) (lf 7047258149) (lf 7047258149)) (node (lf 3326251) (lf 108863999754296) (lf 3326251) (lf 3326251))) (node (node (lf 1237141) (lf 963880277192015888) (lf 1237141) (lf 1237141)) (node (lf 33539064504349) (lf 8855337975369133785142) (lf 33539064504349) (lf 33539064504349)) (node (lf 9150666052578913616040) (lf 7453367388276404027404) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3342681) (lf 882806687940509752) (lf 3342681) (lf 3342681))) (node (node (lf 30239321546759) (lf 1080969471201902620) (lf 30239321546759) (lf 30239321546759)) (node (lf 1646665) (lf 1117005965339295822) (lf 1646665) (lf 1646665)) (node (lf 16577880243) (lf 7453367392674450538516) (lf 16577880243) (lf 16577880243)) (node (lf 13086916624) (lf 9003074068540780544074) (lf 13086916624) (lf 13086916624)))) (node (node (node (lf 4630618117) (lf 13086916660) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674252) (lf 94563100688428) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 135254360342726) (lf 13556768842) (lf 135254360342726) (lf 135254360342726)) (node (lf 1958079) (lf 103365233573926) (lf 1958079) (lf 1958079))) (node (node (lf 5301985295) (lf 117660831137878) (lf 5301985295) (lf 5301985295)) (node (lf 9076653869361651925158) (lf 1116988373153251374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369543845) (lf 6272631652368769122316) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 111063828348996) (lf 3350935) (lf 3350935))) (node (node (lf 85835946946058649289785356) (lf 864783491727163420) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 900825483691229248) (lf 1564859) (lf 1564859)) (node (lf 1941613) (lf 1044912086343942156) (lf 1941613) (lf 1941613)) (node (lf 3309929) (lf 9003074058645175894072) (lf 3309929) (lf 3309929))) (node (node (lf 1384489) (lf 1117005965339246620) (lf 1384489) (lf 1384489)) (node (lf 1908937) (lf 860290892316508172) (lf 1908937) (lf 1908937)) (node (lf 136355885498596) (lf 9003074038853966594068) (lf 136355885498596) (lf 136355885498596)) (lf 107215269134364))) (node (node (node (lf 1171591) (lf 927843788759089210) (lf 1171591) (lf 1171591)) (node (lf 30240126951443) (lf 900814488574951468) (lf 30240126951443) (lf 30240126951443)) (node (lf 12765570287405265141786) (lf 909828286174543928) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3408145) (lf 1044926379995103270) (lf 3408145) (lf 3408145))) (node (node (lf 10403094675) (lf 864783491727163408) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 105558753935412) (lf 12953526455) (lf 12953526455)) (node (lf 1908841) (lf 7305676342096147333132) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 14093582418) (lf 3227975) (lf 3227975))) (node (node (lf 1564827) (lf 94564040146972) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 1080969471202066496) (lf 680003) (lf 680003)) (node (lf 7584210991) (lf 9002749779680795328532) (lf 7584210991) (lf 7584210991)) (node (lf 3449251) (lf 1044938474623008828) (lf 3449251) (lf 3449251))) (node (node (lf 15637881001) (lf 783718699776720936) (lf 15637881001) (lf 15637881001)) (node (lf 1495237412451287052) (lf 860280997248581652) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 66528306077785) (lf 108862657576996) (lf 66528306077785) (lf 66528306077785)) (lf 783718705078321192))) (node (node (node (lf 2885787659) (lf 1080971125838446656) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864371) (lf 1116987273641623596) (lf 64325255864371) (lf 64325255864371)) (node (lf 1876131) (lf 909835982755938374) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 8707746001783609655338) (lf 3473695) (lf 3473695))) (node (node (lf 10182981059645083369476) (lf 105557411659792) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 138001394393267) (lf 117653516222516) (lf 138001394393267) (lf 138001394393267)) (node (lf 136904835915977) (lf 6936777489418304241676) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408207) (lf 9002839868166017318962) (lf 3408207) (lf 3408207))) (node (node (lf 29140078370853) (lf 131948911951900) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 1117002666804412488) (lf 1630279) (lf 1630279)) (node (lf 1657395039200723048) (lf 6789203541226405904404) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 94568939094032) (lf 8707908145663846449220) (lf 94568939094032) (lf 94568939094032))) (node (node (lf 102816082649227) (lf 9150422822457658785832) (lf 102816082649227) (lf 102816082649227)) (node (lf 1974473) (lf 11006631972) (lf 1974473) (lf 1974473)) (node (lf 2056315) (lf 7231952429390097743908) (lf 2056315) (lf 2056315)) (lf 837764099630121004)))) (node (node (node (node (lf 1204359) (lf 927848737299611694) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 8855401018067335692328) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 1098983323848310826) (lf 48933972254741) (lf 48933972254741)) (node (lf 1056879) (lf 909817290588504100) (lf 1056879) (lf 1056879))) (node (node (lf 81000834017446539126980612) (lf 136352529055820) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 30239992635415) (lf 9150449847353957941294) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852564549) (lf 1062977062656868447) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 127555697705016) (lf 3408175) (lf 3408175))) (node (node (lf 1269787) (lf 5637767184) (lf 1269787) (lf 1269787)) (node (lf 35738221912093) (lf 100061598613558) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315742763) (lf 9002893890470824935436) (lf 7315742763) (lf 7315742763)) (node (lf 3490139) (lf 891813887195267128) (lf 3490139) (lf 3490139))) (node (node (lf 88859811084653856798556166) (lf 963880277192015900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 860268902083624972) (lf 57730333745221) (lf 57730333745221)) (node (lf 9224480056519836713138) (lf 9002893894868871446548) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 131952334995472) (lf 9003056058540317540434) (lf 131952334995472) (lf 131952334995472)))) (node (node (node (lf 1155205) (lf 864791194952532022) (lf 1155205) (lf 1155205)) (node (lf 11142328850567594852366) (lf 1116987273641361452) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108003719927611542) (lf 778328) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8657969217) (lf 11140792358) (lf 8657969217) (lf 8657969217))) (node (node (lf 13892706439) (lf 131952334995546) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 100061195714612) (lf 1515577) (lf 1515577)) (node (lf 7047274535) (lf 6936714439023520940044) (lf 7047274535) (lf 7047274535)) (node (lf 3473729) (lf 129755526299716) (lf 3473729) (lf 3473729))) (node (node (lf 10478020865789331144716) (lf 1080956277062172700) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11806208975238779568160) (lf 900825484630753344) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13429720636300764741676) (lf 9003074034455920082956) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3375473) (lf 882808886963765308) (lf 3375473) (lf 3375473))) (node (node (lf 57728185999397) (lf 117653784674332) (lf 57728185999397) (lf 57728185999397)) (node (lf 99739700883462732043010058) (lf 909804095509356556) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986667575) (lf 8707610890496253411364) (lf 7986667575) (lf 7986667575)) (lf 113260637044764))) (node (node (node (lf 11208351879) (lf 1080966176089964602) (lf 11208351879) (lf 11208351879)) (node (lf 92487031301390908245950482) (lf 8855337969871575646252) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778327) (lf 1098983324787834936) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 101166478721066) (lf 3522833) (lf 3522833))) (node (node (lf 14161207443) (lf 1080956277062172688) (lf 14161207443) (lf 14161207443)) (node (lf 12953526441) (lf 109956263641140) (lf 12953526441) (lf 12953526441)) (node (lf 66527500738601) (lf 97865930522636) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424585) (lf 15570108504) (lf 3424585) (lf 3424585))) (node (node (lf 2214830097) (lf 819750793317302300) (lf 2214830097) (lf 2214830097)) (node (lf 1728707) (lf 927851479636213832) (lf 1728707) (lf 1728707)) (node (lf 16175194319) (lf 8707628896098669903892) (lf 16175194319) (lf 16175194319)) (node (lf 3187075) (lf 891820484265033796) (lf 3187075) (lf 3187075))) (node (node (lf 32438613270539) (lf 864783491727261736) (lf 32438613270539) (lf 32438613270539)) (node (lf 12322920488879339945998) (lf 882786897200971796) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 113643749955258445950943320) (lf 127554355527716) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 900812295390167080))) (node (node (node (lf 10403029131) (lf 109964249694280) (lf 10403029131) (lf 10403029131)) (node (lf 29140480991253) (lf 9150666019036560490540) (lf 29140480991253) (lf 29140480991253)) (node (lf 1892515) (lf 1062958370959122502) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 1044928579018358826) (lf 3195173) (lf 3195173))) (node (node (lf 1237015) (lf 117653515960336) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 1117024657037197364) (lf 138001260109995) (lf 138001260109995)) (node (lf 132506789388457) (lf 828739303156154380) (lf 132506789388457) (lf 132506789388457)) (node (lf 3539279) (lf 9002902918560800620594) (lf 3539279) (lf 3539279))) (node (node (lf 88255274378863047984037892) (lf 100061195714588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217785703672605851654) (lf 9150666034429723279432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194345) (lf 7453286327881157722132) (lf 16175194345) (lf 16175194345)) (node (lf 13086654480) (lf 8707773038774536716358) (lf 13086654480) (lf 13086654480))) (node (node (lf 8633859947400709554314) (lf 8855301938875533361192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102158438020456222141603906) (lf 882810541331480612) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2056379) (lf 8707691955289546227748) (lf 2056379) (lf 2056379)) (lf 927836092177694764))))) (node (node (node (node (node (lf 90117) (lf 94568939470892) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 900812290491220008) (lf 24741897609229) (lf 24741897609229)) (node (lf 133055269986498) (lf 1044925280483532836) (lf 133055269986498) (lf 133055269986498)) (node (lf 16846332093) (lf 9002857874867945439268) (lf 16846332093) (lf 16846332093))) (node (node (lf 11476885643) (lf 113262784528460) (lf 11476885643) (lf 11476885643)) (node (lf 64325524332597) (lf 95662612316206) (lf 64325524332597) (lf 64325524332597)) (node (lf 1990819) (lf 1062960569982378058) (lf 1990819) (lf 1990819)) (node (lf 3162407) (lf 107764085456946) (lf 3162407) (lf 3162407))) (node (node (lf 1499287) (lf 102260219002896) (lf 1499287) (lf 1499287)) (node (lf 9224227824150619963546) (lf 864791189114060854) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 132506789159081) (lf 7305757406889440149516) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359063) (lf 7453331383668640809016) (lf 3359063) (lf 3359063))) (node (node (lf 774711505958748292) (lf 102260219002908) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 118210990497927) (lf 6040485964) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852679219) (lf 6936804515414115024916) (lf 7852679219) (lf 7852679219)) (node (lf 109962102112272) (lf 945866978328461386) (lf 109962102112272) (lf 109962102112272)))) (node (node (node (lf 1597579) (lf 1116988376039227438) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 7379481350381815316524) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106587207) (lf 12819333180) (lf 48934106587207) (lf 48934106587207)) (node (lf 909375) (lf 1098968476817227812) (lf 909375) (lf 909375))) (node (node (lf 11543879818) (lf 113262784626766) (lf 11543879818) (lf 11543879818)) (node (lf 101717107957911) (lf 8855337970971087274030) (lf 101717107957911) (lf 101717107957911)) (node (lf 15638241477) (lf 81373255860236) (lf 15638241477) (lf 15638241477)) (node (lf 3309875) (lf 111063291478076) (lf 3309875) (lf 3309875))) (node (node (lf 12550627475) (lf 131948912214032) (lf 12550627475) (lf 12550627475)) (node (lf 12953559213) (lf 7379562422871689527354) (lf 12953559213) (lf 12953559213)) (node (lf 15906726059) (lf 7748542315054057996300) (lf 15906726059) (lf 15906726059)) (node (lf 3228003) (lf 8707773031077955321912) (lf 3228003) (lf 3228003))) (node (node (lf 127005338443943) (lf 5637767196) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512069) (lf 860280996711710732) (lf 13490512069) (lf 13490512069)) (node (lf 13724918087124272316500) (lf 8707773011286746021908) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 95668450738204) (lf 9003074085033454960744) (lf 95668450738204) (lf 95668450738204)))) (node (node (node (lf 11074117765) (lf 100066497560630) (lf 11074117765) (lf 11074117765)) (node (lf 855780147877691534) (lf 7084387488397454164012) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12691900403601495457864) (lf 16376127604) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3285391) (lf 9002812839971183280166) (lf 3285391) (lf 3285391))) (node (node (lf 149535729000462) (lf 3489890320) (lf 149535729000462) (lf 149535729000462)) (node (lf 66524816023607) (lf 102259682132020) (lf 66524816023607) (lf 66524816023607)) (node (lf 15638257831) (lf 8707601870102859120652) (lf 15638257831) (lf 15638257831)) (node (lf 3195205) (lf 129755660517446) (lf 3195205) (lf 3195205))) (node (node (lf 778273) (lf 837764092583575580) (lf 778273) (lf 778273)) (node (lf 106115624304824) (lf 963875879145537600) (lf 106115624304824) (lf 106115624304824)) (node (lf 16175177957) (lf 6936714443421567451156) (lf 16175177957) (lf 16175177957)) (node (lf 3539313) (lf 891816086218522684) (lf 3539313) (lf 3539313))) (node (node (lf 128104447402149) (lf 7084324435803647606824) (lf 128104447402149) (lf 128104447402149)) (node (lf 113263322349706) (lf 105012756414476) (lf 113263322349706) (lf 113263322349706)) (node (lf 16577880279) (lf 7231889378995314442276) (lf 16577880279) (lf 16577880279)) (lf 117660831105052))) (node (node (node (lf 1384583) (lf 927847087293972544) (lf 1384583) (lf 1384583)) (node (lf 1089973376620322978) (lf 94564040409132) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 876647) (lf 891820484734795844) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 127554758180906) (lf 3375389) (lf 3375389))) (node (node (lf 1220629) (lf 94563100622864) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 5637767220) (lf 1531963) (lf 1531963)) (node (lf 108807751488355205487820840) (lf 111060070252556) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244363) (lf 134156257230956) (lf 3244363) (lf 3244363))) (node (node (lf 352291) (lf 100059182432284) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 1117002666804346952) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911023) (lf 108861583835156) (lf 16040911023) (lf 16040911023)) (node (lf 3408255) (lf 9002920942854914785348) (lf 3408255) (lf 3408255))) (node (node (lf 90068884532266470469812234) (lf 1116985074618105896) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714439) (lf 105013293285396) (lf 16040714439) (lf 16040714439)) (node (lf 136905775456441) (lf 7231925407792333471780) (lf 136905775456441) (lf 136905775456441)) (lf 1080956280485314600)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95668450787374) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 1080956277062467624) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972369477) (lf 91265841168422) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007277) (lf 882795692824231972) (lf 2007277) (lf 2007277))) (node (node (lf 1155085) (lf 13086916684) (lf 1155085) (lf 1155085)) (node (lf 33538661720085) (lf 7084369475098456277038) (lf 33538661720085) (lf 33538661720085)) (node (lf 7315726437) (lf 1062964968028889170) (lf 7315726437) (lf 7315726437)) (node (lf 3424553) (lf 134152364916786) (lf 3424553) (lf 3424553))) (node (node (lf 12282159239) (lf 1116998268757737488) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026797) (lf 900819986133090358) (lf 35738222026797) (lf 35738222026797)) (node (lf 8855486620552901755048) (lf 8707709956493916209164) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178841) (lf 7305793459875714990136) (lf 3178841) (lf 3178841))) (node (node (lf 1026915284114751620) (lf 105558753935388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 136347495645260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443662547) (lf 7748479269057321205780) (lf 16443662547) (lf 16443662547)) (node (lf 113260637044752) (lf 1062960569982320714) (lf 113260637044752) (lf 113260637044752)))) (node (node (node (lf 1089541) (lf 109964249595956) (lf 1089541) (lf 1089541)) (node (lf 846771849111306380) (lf 837764092583641132) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 135804116164807) (lf 13289119814) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056383) (lf 93469628776486) (lf 2056383) (lf 2056383))) (node (node (lf 1140973575) (lf 13086965844) (lf 1140973575) (lf 1140973575)) (node (lf 135801968418983) (lf 963865983540953134) (lf 135801968418983) (lf 135801968418983)) (node (lf 15906676901) (lf 666609716570521612) (lf 15906676901) (lf 15906676901)) (node (lf 3359035) (lf 129754989428796) (lf 3359035) (lf 3359035))) (node (node (lf 18143888187405) (lf 92362466721820) (lf 18143888187405) (lf 18143888187405)) (node (lf 516151) (lf 8855337977568157040698) (lf 516151) (lf 516151)) (node (lf 16846250155) (lf 945832893468000268) (lf 16846250155) (lf 16846250155)) (node (lf 3211625) (lf 1098979471933505592) (lf 3211625) (lf 3211625))) (node (node (lf 8486285992611741450374) (lf 136347495530524) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 860285394758287372) (lf 15638012103) (lf 15638012103)) (node (lf 13724918087123332661300) (lf 1062930883168370708) (lf 13724918087123332661300) (lf 13724918087123332661300)) (lf 107214597963804))) (node (node (node (lf 13221798021) (lf 864793393975787578) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959233624260750) (lf 864785691555921964) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549304248486510664) (lf 1098983324385181746) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3178765) (lf 7748479278952925855782) (lf 3178765) (lf 3178765))) (node (node (lf 5570207763) (lf 136347495137296) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119913) (lf 900825483422728244) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577781927) (lf 93467883945996) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 127556905664586) (lf 3342661) (lf 3342661))) (node (node (lf 86441664369572614215221262) (lf 927836086473162780) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 565315) (lf 927847081992372288) (lf 565315) (lf 565315)) (node (lf 1080994218402152620) (lf 738671708655091732) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3342709) (lf 8707773033276978577468) (lf 3342709) (lf 3342709))) (node (node (lf 12416524453) (lf 774711500521963560) (lf 12416524453) (lf 12416524453)) (node (lf 42336231399437) (lf 1062926485121916940) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577650871) (lf 101166076067876) (lf 16577650871) (lf 16577650871)) (lf 131954482479132))) (node (node (node (lf 1646761) (lf 105564055748672) (lf 1646761) (lf 1646761)) (node (lf 33538930286643) (lf 9150512896649229615148) (lf 33538930286643) (lf 33538930286643)) (node (lf 1925349) (lf 1044942878508122180) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 7453313361573549899818) (lf 3522845) (lf 3522845))) (node (node (lf 10182836931262867980292) (lf 95661001654288) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550600218) (lf 136347495530548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 108807751488355205353373736) (lf 129751768203276) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3375437) (lf 828760193877082162) (lf 3375437) (lf 3375437))) (node (node (lf 1400995) (lf 5100699676) (lf 1400995) (lf 1400995)) (node (lf 109964384813188) (lf 9150512912042392404040) (lf 109964384813188) (lf 109964384813188)) (node (lf 70926084186217) (lf 127553281785876) (lf 70926084186217) (lf 70926084186217)) (node (lf 13086457872) (lf 1044942872669519940) (lf 13086457872) (lf 13086457872))) (node (node (lf 102815948431499) (lf 819747496795750440) (lf 102815948431499) (lf 102815948431499)) (node (lf 1071970524325265550) (lf 1062930883168428052) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 136905708437688) (lf 8560090981101837107236) (lf 136905708437688) (lf 136905708437688)) (lf 94568939159596)))) (node (node (node (node (lf 1335429) (lf 864786796906020910) (lf 1335429) (lf 1335429)) (node (lf 59927477723149) (lf 9150512894450206359592) (lf 59927477723149) (lf 59927477723149)) (node (lf 46734814781461) (lf 882798991828877354) (lf 46734814781461) (lf 46734814781461)) (node (lf 137455329968316) (lf 891802892078989348) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 42333143965709) (lf 13086965836) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 7379562416274619760686) (lf 1499191) (lf 1499191)) (node (lf 7852630117) (lf 129755190755416) (lf 7852630117) (lf 7852630117)) (node (lf 3375405) (lf 111063023042616) (lf 3375405) (lf 3375405))) (node (node (lf 1515671) (lf 109957203165200) (lf 1515671) (lf 1515671)) (node (lf 33539064438813) (lf 9150485880549023481910) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925227) (lf 7748515293456293724172) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 8560172056890246201400) (lf 3359067) (lf 3359067))) (node (node (lf 56628540153895) (lf 1116998268757737500) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964805) (lf 963883575995449422) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846315731) (lf 7748515297854340235284) (lf 16846315731) (lf 16846315731)) (node (lf 117660831105040) (lf 1044950569250914386) (lf 117660831105040) (lf 117660831105040)))) (node (node (node (lf 2483200005) (lf 117660831105076) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 927836086473228332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 118211594469526) (lf 14094426194) (lf 118211594469526) (lf 118211594469526)) (node (lf 137455464202430) (lf 107763280150566) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 11745222795) (lf 1080981569252753494) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 837769590141796404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003074085041038983332) (lf 90169349013516) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375425) (lf 115461874925636) (lf 3375425) (lf 3375425))) (node (node (lf 10477894764999764770828) (lf 900812289282998300) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564855) (lf 7600959383852160712768) (lf 1564855) (lf 1564855)) (node (lf 62129722466349) (lf 1062926485121859596) (lf 62129722466349) (lf 62129722466349)) (node (lf 3178861) (lf 7305793462074738245692) (lf 3178861) (lf 3178861))) (node (node (lf 31338833174565) (lf 117653516222492) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 882810539720867852) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 91270471270436) (lf 2023543) (lf 2023543)) (lf 109964249595932))) (node (node (node (lf 1237127) (lf 107214866645050) (lf 1237127) (lf 1237127)) (node (lf 63225610018867) (lf 7600959372857044434988) (lf 63225610018867) (lf 63225610018867)) (node (lf 12765696389844703002650) (lf 105015709204536) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3440913) (lf 8707908129171172032550) (lf 3440913) (lf 3440913))) (node (node (lf 12013707411) (lf 900812289282998288) (lf 12013707411) (lf 12013707411)) (node (lf 12416639145) (lf 105559156588596) (lf 12416639145) (lf 12416639145)) (node (lf 66527500755017) (lf 7748398199865981878284) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260743) (lf 127557442535506) (lf 3260743) (lf 3260743))) (node (node (lf 1237135) (lf 1080958476085461020) (lf 1237135) (lf 1237135)) (node (lf 1614019) (lf 1116998268757901376) (lf 1614019) (lf 1614019)) (node (lf 7449731119) (lf 91269397528596) (lf 7449731119) (lf 7449731119)) (node (lf 3473785) (lf 1062952873400926268) (lf 3473785) (lf 3473785))) (node (node (lf 1044936279962468516) (lf 9150368779262130241576) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1495254455082844172) (lf 12819005460) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 66528306077753) (lf 111061680865316) (lf 66528306077753) (lf 66528306077753)) (lf 819747502097350696))) (node (node (node (lf 5033271307) (lf 1116998271643877440) (lf 5033271307) (lf 5033271307)) (node (lf 33538661834789) (lf 8855401020266358947884) (lf 33538661834789) (lf 33538661834789)) (node (lf 1925351) (lf 945864779774967878) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 891806190613872682) (lf 3490079) (lf 3490079))) (node (node (lf 83418980840616371454885892) (lf 109955995041808) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916399583387) (lf 6040485940) (lf 103916399583387) (lf 103916399583387)) (node (lf 136904835915945) (lf 6936804511016068513804) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440975) (lf 9002857882564526833714) (lf 3440975) (lf 3440975))) (node (node (lf 24741763391493) (lf 136347495333916) (lf 24741763391493) (lf 24741763391493)) (node (lf 47834058006599) (lf 8855401035659521736776) (lf 47834058006599) (lf 47834058006599)) (node (lf 1657395039200706664) (lf 6936777493816350752788) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 107213926793232) (lf 9003056050843736145988) (lf 107213926793232) (lf 107213926793232))) (node (node (lf 129205167022219) (lf 7379562412976084877352) (lf 129205167022219) (lf 129205167022219)) (node (lf 16107815112) (lf 860285396368900132) (lf 16107815112) (lf 16107815112)) (node (lf 8255135803) (lf 7453313358275015016484) (lf 8255135803) (lf 8255135803)) (lf 864785697394393132)))) (node (node (node (node (lf 1335431) (lf 95668451049518) (lf 1335431) (lf 1335431)) (node (lf 130303739125925) (lf 1080956277062582312) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327403610133) (lf 12819251250) (lf 64327403610133) (lf 64327403610133)) (node (lf 1056863) (lf 8707773020082839044132) (lf 1056863) (lf 1056863))) (node (node (lf 81000834017453136196747268) (lf 113260637093966) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 65424633258023) (lf 900815588086579246) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852564517) (lf 1099005865245966440) (lf 7852564517) (lf 7852564517)) (node (lf 3457327) (lf 129754720993336) (lf 3457327) (lf 3457327))) (node (node (lf 1946378259) (lf 6040420368) (lf 1946378259) (lf 1946378259)) (node (lf 33538661785629) (lf 1080963973643927606) (lf 33538661785629) (lf 33538661785629)) (node (lf 7181262891) (lf 7453376395475658784780) (lf 7181262891) (lf 7181262891)) (node (lf 3539291) (lf 8560181064089500958776) (lf 3539291) (lf 3539291))) (node (node (lf 88859811120682653817520134) (lf 109957203165212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12101532535098123534404) (lf 666609717040283660) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 2007157) (lf 891794095985967124) (lf 2007157) (lf 2007157)) (node (lf 136350381572112) (lf 9003074072938827055186) (lf 136350381572112) (lf 136350381572112)))) (node (node (node (lf 1220741) (lf 900827140072210486) (lf 1220741) (lf 1220741)) (node (lf 11142328850567594819598) (lf 7084369473998944649260) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106603593) (lf 15570821224) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 127554489745446) (lf 3162371) (lf 3162371))) (node (node (lf 13892968591) (lf 131954482479194) (lf 13892968591) (lf 13892968591)) (node (lf 35737953558581) (lf 963870381587218484) (lf 35737953558581) (lf 35737953558581)) (node (lf 6912794663) (lf 7231862344203410636812) (lf 6912794663) (lf 6912794663)) (node (lf 3506497) (lf 134153572876356) (lf 3506497) (lf 3506497))) (node (node (lf 10478020867438799912972) (lf 1116985074618007580) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11806492703664705601592) (lf 8855337980866691924032) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13429734148748914294828) (lf 6272631656766815633428) (lf 13429734148748914294828) (lf 13429734148748914294828)) (node (lf 3441009) (lf 8560172059089269456956) (lf 3441009) (lf 3441009))) (node (node (lf 1333122668064743462) (lf 6420241649148895789096) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 99740291179273090748661770) (lf 909832137485139980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712130803) (lf 9002758795676143108132) (lf 16712130803) (lf 16712130803)) (lf 113262784528412))) (node (node (node (lf 13355835527) (lf 1116994973108994106) (lf 13355835527) (lf 13355835527)) (node (lf 92487031319405306755432466) (lf 9150485875051465343020) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778319) (lf 882808887433527356) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 103365502009386) (lf 3178773) (lf 3178773))) (node (node (lf 12013756563) (lf 1116985074618007568) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184553) (lf 927851479636181044) (lf 136902151184553) (lf 136902151184553)) (node (lf 66528037642313) (lf 101164465455116) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457353) (lf 15838576728) (lf 3457353) (lf 3457353))) (node (node (lf 4362346525) (lf 837765192095219740) (lf 4362346525) (lf 4362346525)) (node (lf 1613893) (lf 109956800544840) (lf 1613893) (lf 1613893)) (node (lf 16175194287) (lf 97866467393556) (lf 16175194287) (lf 16175194287)) (node (lf 3219847) (lf 8707755023276515573828) (lf 3219847) (lf 3219847))) (node (node (lf 58827831877675) (lf 900812289283096616) (lf 58827831877675) (lf 58827831877675)) (node (lf 12322920488879339913230) (lf 891794096455729172) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 113643749955258445950812216) (lf 129753378816036) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 92369916100648))) (node (node (node (lf 11476770955) (lf 963880284506996808) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412517) (lf 819750793317351470) (lf 64324987412517) (lf 64324987412517)) (node (lf 1990891) (lf 945866978798223434) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 1098971775352111146) (lf 3227941) (lf 3227941))) (node (node (lf 3691175955) (lf 136347495333904) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109979) (lf 837769591349788726) (lf 138001260109979) (lf 138001260109979)) (node (lf 136904835899593) (lf 8560117989505461846028) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162451) (lf 9002956961756329164850) (lf 3162451) (lf 3162451))) (node (node (lf 88255274414891845003001860) (lf 1116992771199516700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 113255335444556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177961) (lf 7748434233061047418900) (lf 16175177961) (lf 16175177961)) (node (lf 100066497314832) (lf 9002920943954426413126) (lf 100066497314832) (lf 100066497314832))) (node (node (lf 8633913990596238000266) (lf 9150449844055423057960) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102157552558725185994768402) (lf 882795693293994020) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315707) (lf 9002839860469435924516) (lf 16846315707) (lf 16846315707)) (lf 927848737165393964))))) (node (node (node (node (node (lf 155653) (lf 107213927170092) (lf 155653) (lf 155653)) (node (lf 59926403964965) (lf 8855337967672552390696) (lf 59926403964965) (lf 59926403964965)) (node (lf 117661905731730) (lf 1098983323445657636) (lf 117661905731730) (lf 117661905731730)) (node (lf 2056429) (lf 7305793448880598712356) (lf 2056429) (lf 2056429))) (node (node (lf 13624369291) (lf 5637767203) (lf 13624369291) (lf 13624369291)) (node (lf 31339638464533) (lf 927837185984856110) (lf 31339638464533) (lf 31339638464533)) (node (lf 1597603) (lf 115461539430482) (lf 1597603) (lf 1597603)) (node (lf 3211559) (lf 11946098738) (lf 3211559) (lf 3211559))) (node (node (lf 1761431) (lf 900825483422728208) (lf 1761431) (lf 1761431)) (node (lf 9224227823600260169882) (lf 864791189650931766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904835670185) (lf 7453331359479384997900) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408215) (lf 846777890921480248) (lf 3408215) (lf 3408215))) (node (node (lf 1026915284316102818) (lf 1080966172666970140) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 127008023109831) (lf 131948912214092) (lf 127008023109831) (lf 127008023109831)) (node (lf 7718199347) (lf 9002839851673342902292) (lf 7718199347) (lf 7718199347)) (node (lf 109964249595920) (lf 8707809069770579001418) (lf 109964249595920) (lf 109964249595920)))) (node (node (node (lf 1335443) (lf 102265520603188) (lf 1335443) (lf 1335443)) (node (lf 130304812884133) (lf 783720898263105580) (lf 130304812884133) (lf 130304812884133)) (node (lf 48934106587159) (lf 12617244732) (lf 48934106587159) (lf 48934106587159)) (node (lf 115457138689183988937637950) (lf 8707908128071660404772) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 11543879812) (lf 1080977171206242382) (lf 11543879812) (lf 11543879812)) (node (lf 135802102669491) (lf 9150485876150976970798) (lf 135802102669491) (lf 135802102669491)) (node (lf 15638241445) (lf 6936642381429482881036) (lf 15638241445) (lf 15638241445)) (node (lf 3424567) (lf 115461338054716) (lf 3424567) (lf 3424567))) (node (node (lf 12550627467) (lf 136347495596048) (lf 12550627467) (lf 12550627467)) (node (lf 105565801365676) (lf 864793388137316410) (lf 105565801365676) (lf 105565801365676)) (node (lf 16040943819) (lf 909804096448970764) (lf 16040943819) (lf 16040943819)) (node (lf 3309923) (lf 945857082723811384) (lf 3309923) (lf 3309923))) (node (node (lf 127005875314855) (lf 117653516156956) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512069) (lf 765688908842614796) (lf 13490512069) (lf 13490512069)) (node (lf 13724918087124272185396) (lf 945837291514511380) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 107214061027356))) (node (node (node (lf 13221601413) (lf 107214598209590) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260774) (lf 7379535393577343860780) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1549287205854937160) (lf 16375513183) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3293443) (lf 8707691956389057855526) (lf 3293443) (lf 3293443))) (node (node (lf 149535729000460) (lf 109955994845200) (lf 149535729000460) (lf 149535729000460)) (node (lf 66524279136297) (lf 102260219002932) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040911047) (lf 9002749775282748817420) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 134153707094086) (lf 3227973) (lf 3227973))) (node (node (lf 221199) (lf 864785690750451740) (lf 221199) (lf 221199)) (node (lf 12953567420) (lf 105559156686912) (lf 12953567420) (lf 12953567420)) (node (lf 132507057823917) (lf 7231862348601457147924) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178869) (lf 8560181066288524214332) (lf 3178869) (lf 3178869))) (node (node (lf 12416524455) (lf 7379472340983537303592) (lf 12416524455) (lf 12416524455)) (node (lf 1053955576127045770) (lf 76972190007308) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880247) (lf 8707628904894762926116) (lf 16577880247) (lf 16577880247)) (lf 10939482140))) (node (node (node (lf 1646727) (lf 927848738507571264) (lf 1646727) (lf 1646727)) (node (lf 1089971177395601554) (lf 1080958476085723180) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 942183) (lf 909834883244310596) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 129753781469226) (lf 3391773) (lf 3391773))) (node (node (lf 29139004465171) (lf 94563637493776) (lf 29139004465171) (lf 29139004465171)) (node (lf 33539064487979) (lf 117653516156980) (lf 33539064487979) (lf 33539064487979)) (node (lf 108807456308923179341512744) (lf 115458116829196) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3260747) (lf 6936804531906789441586) (lf 3260747) (lf 3260747))) (node (node (lf 417827) (lf 102258474123292) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 927851480038883400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040714415) (lf 111060607123476) (lf 16040714415) (lf 16040714415)) (node (lf 3506559) (lf 945863679793578052) (lf 3506559) (lf 3506559))) (node (node (lf 102816082665643) (lf 7084369471799921393704) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893165199) (lf 81370236518420) (lf 13893165199) (lf 13893165199)) (node (lf 136905641238713) (lf 7305712384087305895972) (lf 136905641238713) (lf 136905641238713)) (lf 1116985077504344104)))) (node (node (node (node (lf 1106053) (lf 819750800632234030) (lf 1106053) (lf 1106053)) (node (lf 33538124849165) (lf 1116985074618302504) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327403610195) (lf 1062940778773078054) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443613373) (lf 8560172045895129923620) (lf 16443613373) (lf 16443613373))) (node (node (lf 15944059559947) (lf 117658683621452) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325524299813) (lf 819750795330633774) (lf 64325524299813) (lf 64325524299813)) (node (lf 7852597349) (lf 1098993770618060882) (lf 7852597349) (lf 7852597349)) (node (lf 3522857) (lf 103366441533496) (lf 3522857) (lf 3522857))) (node (node (lf 14429642887) (lf 109956263641104) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026781) (lf 7896107283534492270646) (lf 35738222026781) (lf 35738222026781)) (node (lf 9150634525732254580904) (lf 9002857861673805905932) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211609) (lf 7453367412465659838520) (lf 3211609) (lf 3211609))) (node (node (lf 1368103) (lf 963875879145439260) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1117024657037197388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443662515) (lf 846758099712180244) (lf 16443662515) (lf 16443662515)) (node (lf 113262784528400) (lf 1098989367538155594) (lf 113262784528400) (lf 113262784528400)))) (node (node (node (lf 1409392645) (lf 10939367476) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763674276) (lf 864785690750517292) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 118211661586583) (lf 13288333382) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023663) (lf 97867675353126) (lf 2023663) (lf 2023663))) (node (node (lf 3154255887) (lf 131954482479188) (lf 3154255887) (lf 3154255887)) (node (lf 135801968320663) (lf 95663552102446) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443547845) (lf 8559955859918876213260) (lf 16443547845) (lf 16443547845)) (node (lf 3391803) (lf 134153036005436) (lf 3391803) (lf 3391803))) (node (node (lf 33537319477269) (lf 819747494782369820) (lf 33537319477269) (lf 33537319477269)) (node (lf 516143) (lf 102260219150394) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 8707809035685718540300) (lf 15772246187) (lf 15772246187)) (node (lf 3228009) (lf 8707908139066776682552) (lf 3228009) (lf 3228009))) (node (node (lf 8486322021408760414342) (lf 113255335444508) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638012101) (lf 860288693293219852) (lf 15638012101) (lf 15638012101)) (node (lf 16712114419) (lf 1098959680724205588) (lf 16712114419) (lf 16712114419)) (lf 102265520603164))) (node (node (node (lf 1105927) (lf 900822190994817082) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 8855301941074556616748) (lf 1466419) (lf 1466419)) (node (lf 1549304248486494280) (lf 860290895269298232) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3326221) (lf 846767995316830246) (lf 3326221) (lf 3326221))) (node (node (lf 5570453523) (lf 774711497837576208) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023593) (lf 105558217064500) (lf 66524816023593) (lf 66524816023593)) (node (lf 15503777959) (lf 6936741460621285212172) (lf 15503777959) (lf 15503777959)) (node (lf 3162439) (lf 129755928952906) (lf 3162439) (lf 3162439))) (node (node (lf 1269911) (lf 94563637493788) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 963875879145603136) (lf 581699) (lf 581699)) (node (lf 1957999) (lf 8560027921910960783380) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 945859281747066940) (lf 3252619) (lf 3252619))) (node (node (lf 128105521160357) (lf 8855211866882985787432) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551710733) (lf 1098983321835044876) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150697582724241866934) (lf 103365099356196) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 136352529055772))) (node (node (node (lf 109962438164612) (lf 107215269347392) (lf 109962438164612) (lf 109962438164612)) (node (lf 31339638579237) (lf 963864884029325356) (lf 31339638579237) (lf 31339638579237)) (node (lf 1990885) (lf 1044942872669577284) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 828755795830571050) (lf 3359007) (lf 3359007))) (node (node (lf 10182981046450943836164) (lf 95663149137936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399648939) (lf 113255335444532) (lf 103916399648939) (lf 103916399648939)) (node (lf 136905372803303) (lf 134149814779916) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457357) (lf 8560118010396182773810) (lf 3457357) (lf 3457357))) (node (node (lf 1466531) (lf 5637570588) (lf 1466531) (lf 1466531)) (node (lf 1026930679425286276) (lf 109957203263560) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1657386792662171752) (lf 129752305074196) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 92369915805712) (lf 1062957271447437380) (lf 92369915805712) (lf 92369915805712))) (node (node (lf 129205167038635) (lf 8855256902879259574312) (lf 129205167038635) (lf 129205167038635)) (node (lf 1695945) (lf 1098983322371915796) (lf 1695945) (lf 1695945)) (node (lf 136905708339384) (lf 9002812838871671652388) (lf 136905708339384) (lf 136905708339384)) (lf 107213926858796)))) (node (node (node (node (lf 1597573) (lf 878307492130979886) (lf 1597573) (lf 1597573)) (node (lf 11068532865973856059404) (lf 1080956277062533160) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327135158293) (lf 105014769680426) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056891) (lf 8560181053094384680996) (lf 1056891) (lf 1056891))) (node (node (lf 42334217707533) (lf 131952334995532) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772796967) (lf 864786791067549742) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315693637) (lf 129749620613208) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 115461069619256) (lf 3457325) (lf 3457325))) (node (node (lf 1515669) (lf 1080973869248479248) (lf 1515669) (lf 1515669)) (node (lf 35738221977645) (lf 100061195894838) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449976939) (lf 882782498684698636) (lf 7449976939) (lf 7449976939)) (node (lf 3391835) (lf 8707746009480191049784) (lf 3391835) (lf 3391835))) (node (node (lf 30239724199943) (lf 109956263641116) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259987013) (lf 131948912263252) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846315699) (lf 882786896731209748) (lf 16846315699) (lf 16846315699)) (node (lf 10939482128) (lf 1062964968028831826) (lf 10939482128) (lf 10939482128)))) (node (node (node (lf 4630683653) (lf 13086965812) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763625100) (lf 94563637559340) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 135254360342678) (lf 14093639762) (lf 135254360342678) (lf 135254360342678)) (node (lf 8658034801) (lf 108862791794726) (lf 8658034801) (lf 8658034801))) (node (node (lf 13892706443) (lf 1080981571400237142) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 864791188308672564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892455) (lf 6567779557548658819084) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 13154058308) (lf 3408193) (lf 3408193))) (node (node (lf 10478020867438799962132) (lf 92364077334556) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564847) (lf 900825484228100160) (lf 1564847) (lf 1564847)) (node (lf 110016382146554406048989228) (lf 1098955282677694476) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3244397) (lf 7453367414664683094076) (lf 3244397) (lf 3244397))) (node (node (lf 57727112241189) (lf 131948912214044) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 882782499154460684) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121147479) (lf 6567788577942053109796) (lf 8121147479) (lf 8121147479)) (lf 10939367452))) (node (node (node (lf 1368199) (lf 963872585778118714) (lf 1368199) (lf 1368199)) (node (lf 63225878454323) (lf 900814489111822380) (lf 63225878454323) (lf 63225878454323)) (node (lf 12765696389844702937114) (lf 1044940129259290680) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3457297) (lf 9003056034351061729318) (lf 3457297) (lf 3457297))) (node (node (lf 14161191059) (lf 92364077334544) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297257) (lf 1080969471201902644) (lf 136901614297257) (lf 136901614297257)) (node (lf 66527500754985) (lf 8707628891700623392780) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293511) (lf 129756465823826) (lf 3293511) (lf 3293511))) (node (node (lf 1564823) (lf 1116987273641295900) (lf 1564823) (lf 1564823)) (node (lf 1630403) (lf 9150548936441364922432) (lf 1630403) (lf 1630403)) (node (lf 16175194347) (lf 7453232284685629177876) (lf 16175194347) (lf 16175194347)) (node (lf 3506553) (lf 1098981670956761148) (lf 3506553) (lf 3506553))) (node (node (lf 1400875) (lf 819747494782468136) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 9932890132) (lf 1695823) (lf 1695823)) (node (lf 66528305946681) (lf 115459727441956) (lf 66528305946681) (lf 66528305946681)) (lf 878301994170105896))) (node (node (node (lf 5033517067) (lf 109964249628744) (lf 5033517067) (lf 5033517067)) (node (lf 33538661834773) (lf 9150548925446248644652) (lf 33538661834773) (lf 33538661834773)) (node (lf 1990887) (lf 108858027212870) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 9002902914162754109482) (lf 3522847) (lf 3522847))) (node (node (lf 10182981059645553156100) (lf 5100699664) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 138001394393259) (lf 131948912214068) (lf 138001394393259) (lf 138001394393259)) (node (lf 136905372803301) (lf 7231952416195958210572) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457359) (lf 9002893911361545863218) (lf 3457359) (lf 3457359))) (node (node (lf 29139809902597) (lf 864791188308672540) (lf 29139809902597) (lf 29139809902597)) (node (lf 98531217821735768226848834) (lf 9150548940839411433544) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 132507192107241) (lf 7231925398996240449556) (lf 132507192107241) (lf 132507192107241)) (node (lf 107214061027344) (lf 9003074065242245660740) (lf 107214061027344) (lf 107214061027344))) (node (node (lf 6862972516324592599178) (lf 864783492532666408) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 860288694903832612) (lf 1728595) (lf 1728595)) (node (lf 2056435) (lf 828752497295687716) (lf 2056435) (lf 2056435)) (lf 94568939356204)))) (node (node (node (node (lf 1597575) (lf 95663149309998) (lf 1597575) (lf 1597575)) (node (lf 103915460059277) (lf 1116985074618417192) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327135043605) (lf 11946156082) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007727) (lf 945846087607533604) (lf 1007727) (lf 1007727))) (node (node (lf 94567463469188) (lf 113262784577614) (lf 94567463469188) (lf 94567463469188)) (node (lf 93696104730989123407855638) (lf 7600959373956556062766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6778560549) (lf 6051198665889813790732) (lf 6778560549) (lf 6778560549)) (node (lf 3506479) (lf 134152767569976) (lf 3506479) (lf 3506479))) (node (node (lf 3959660571) (lf 136347495530512) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187757) (lf 1116992771199762486) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040960235) (lf 891789697939456012) (lf 16040960235) (lf 16040960235)) (node (lf 3318163) (lf 8707755016679445807160) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120685952352403462) (lf 1080973869248479260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477229061188665412) (lf 860277698176778252) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 66528306159669) (lf 9002902902068126203924) (lf 66528306159669) (lf 66528306159669)) (node (lf 136352529055760) (lf 1062977062656868440) (lf 136352529055760) (lf 136352529055760)))) (node (node (node (lf 1351813) (lf 100066497495094) (lf 1351813) (lf 1351813)) (node (lf 96218744414351) (lf 7379517379178834346028) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526426882133) (lf 15570108511) (lf 66526426882133) (lf 66526426882133)) (node (lf 3187075) (lf 129753513033766) (lf 3187075) (lf 3187075))) (node (node (lf 927837190347636870) (lf 1117024659922944112) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 31339772813353) (lf 1080963973643681844) (lf 31339772813353) (lf 31339772813353)) (node (lf 16040927463) (lf 7305649320498383061004) (lf 16040927463) (lf 16040927463)) (node (lf 3522881) (lf 115462009143366) (lf 3522881) (lf 3522881))) (node (node (lf 270363) (lf 783720896249823260) (lf 270363) (lf 270363)) (node (lf 96718788228421268288241696) (lf 9150485886046581620800) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175177963) (lf 90169885884436) (lf 16175177963) (lf 16175177963)) (node (lf 3457393) (lf 8707746011679214305340) (lf 3457393) (lf 3457393))) (node (node (lf 1333122668064743460) (lf 774711498374479912) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 99740291233317385788735498) (lf 909804096918732812) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130791) (lf 93469494558756) (lf 16712130791) (lf 16712130791)) (lf 10939432988))) (node (node (node (lf 11208417415) (lf 900825489529700416) (lf 11208417415) (lf 11208417415)) (node (lf 102816619585683) (lf 927836086473424940) (lf 102816619585683) (lf 102816619585683)) (node (lf 843877) (lf 909830485197799484) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 107763548586026) (lf 3277077) (lf 3277077))) (node (node (lf 14161240211) (lf 94561490010128) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 109956800512052) (lf 16711688377) (lf 16711688377)) (node (lf 66528037642281) (lf 103363488743436) (lf 66528037642281) (lf 66528037642281)) (node (lf 3539273) (lf 16375513176) (lf 3539273) (lf 3539273))) (node (node (lf 4362346513) (lf 95662612267036) (lf 4362346513) (lf 4362346513)) (node (lf 46734412161093) (lf 963880277192048712) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943823) (lf 101165002326036) (lf 16040943823) (lf 16040943823)) (node (lf 3416479) (lf 9002902928456405270596) (lf 3416479) (lf 3416479))) (node (node (lf 32438747488267) (lf 92364077432872) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893198023) (lf 909832138022010900) (lf 13893198023) (lf 13893198023)) (node (lf 113643749955258445145505848) (lf 134151425392676) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 107213658619944))) (node (node (node (lf 13624254603) (lf 109964249743432) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412501) (lf 837765192095268910) (lf 64324987412501) (lf 64324987412501)) (node (lf 1925315) (lf 111063492919370) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 9003074050948594499626) (lf 3260709) (lf 3260709))) (node (node (lf 5838921751) (lf 864791188308672528) (lf 5838921751) (lf 5838921751)) (node (lf 138001260044443) (lf 837769591886659638) (lf 138001260044443) (lf 138001260044443)) (node (lf 136904835899561) (lf 8707691942095406694412) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195219) (lf 1098976173398622258) (lf 3195219) (lf 3195219))) (node (node (lf 88255274414894044026257412) (lf 864793387331960860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821735768159698950) (lf 113255738097740) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507124990184) (lf 801722103438393364) (lf 132507124990184) (lf 132507124990184)) (node (lf 102265520603152) (lf 945864779305205830) (lf 102265520603152) (lf 102265520603152))) (node (node (lf 8633913991695749628042) (lf 900812289551695912) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 105014367027236) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846250171) (lf 7231970443788607258660) (lf 16846250171) (lf 16846250171)) (lf 94568939421740))))) (node (node (node (node (node (lf 155655) (lf 1080958479508570156) (lf 155655) (lf 155655)) (node (lf 33538124898317) (lf 9150485872852442087464) (lf 33538124898317) (lf 33538124898317)) (node (lf 1089988771729391762) (lf 12819152934) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846266557) (lf 7453367401470543560740) (lf 16846266557) (lf 16846266557))) (node (node (lf 13624500363) (lf 10939433036) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864357) (lf 95663149187118) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929278100447367282850) (lf 115455096979538) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 127555295051826) (lf 3309863) (lf 3309863))) (node (node (lf 12282159251) (lf 105558217064464) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 8855301946572114755638) (lf 1548349) (lf 1548349)) (node (lf 9150666052579048063176) (lf 7748479264659274694668) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424599) (lf 8707709980683172020280) (lf 3424599) (lf 3424599))) (node (node (lf 8412490009117514285188) (lf 900825483422728220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093634) (lf 136347495596108) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577896691) (lf 7231970434992514236436) (lf 16577896691) (lf 16577896691)) (node (lf 10939367440) (lf 9002956974950468698186) (lf 10939367440) (lf 10939367440)))) (node (node (node (lf 1597587) (lf 105564055535668) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 783720898799976492) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215151126) (lf 13154902084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056439) (lf 9003056033251550101540) (lf 2056439) (lf 2056439))) (node (node (lf 1171471) (lf 1080977173353726030) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 95663149383726) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443613413) (lf 7231790286609372577804) (lf 16443613413) (lf 16443613413)) (node (lf 3473719) (lf 12617187388) (lf 3473719) (lf 3473719))) (node (node (lf 102264984453258) (lf 117653784674320) (lf 102264984453258) (lf 102264984453258)) (node (lf 532543) (lf 864793388674187322) (lf 532543) (lf 532543)) (node (lf 16040943787) (lf 8707773006888699510796) (lf 16040943787) (lf 16040943787)) (node (lf 3342691) (lf 8707809059874974351416) (lf 3342691) (lf 3342691))) (node (node (lf 6715398561535624495238) (lf 6040420380) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012103) (lf 12818939916) (lf 15638012103) (lf 15638012103)) (node (lf 112434528969722038816768052) (lf 8707809040083765051412) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 10939170844))) (node (node (node (lf 11074183301) (lf 1080963977066709046) (lf 11074183301) (lf 11074183301)) (node (lf 1071961176664260750) (lf 837764093791649836) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1549304248486510676) (lf 105015306551346) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3318163) (lf 9002839861568947552294) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 5100503056) (lf 1204243) (lf 1204243)) (node (lf 35737953542185) (lf 1080966172666970164) (lf 35737953542185) (lf 35737953542185)) (node (lf 16040911015) (lf 91268860657676) (lf 16040911015) (lf 16040911015)) (node (lf 3260741) (lf 115462277578826) (lf 3260741) (lf 3260741))) (node (node (lf 188431) (lf 900814488306286620) (lf 188431) (lf 188431)) (node (lf 12953567416) (lf 1080969471202000960) (lf 12953567416) (lf 12953567416)) (node (lf 16175177901) (lf 7305649324896429572116) (lf 16175177901) (lf 16175177901)) (node (lf 3277173) (lf 7748542341442337062972) (lf 3277173) (lf 3277173))) (node (node (lf 128105521160359) (lf 774711499985092648) (lf 128105521160359) (lf 128105521160359)) (node (lf 128656485138570) (lf 1044912086343999500) (lf 128656485138570) (lf 128656485138570)) (node (lf 16577781975) (lf 9002776810074652622884) (lf 16577781975) (lf 16577781975)) (lf 13086965788))) (node (node (node (lf 1384581) (lf 105564055699520) (lf 1384581) (lf 1384581)) (node (lf 1089973376418857106) (lf 1116987273641558060) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 106994141370981130044981282) (lf 945863680263340100) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 134151828045866) (lf 3473693) (lf 3473693))) (node (node (lf 29139004465157) (lf 1080958476085461008) (lf 29139004465157) (lf 29139004465157)) (node (lf 67623924949035) (lf 6040420404) (lf 67623924949035) (lf 67623924949035)) (node (lf 108807751456828358694338600) (lf 9395961868) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293515) (lf 7305739413381651562546) (lf 3293515) (lf 3293515))) (node (node (lf 1351843) (lf 105557411659804) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 7896134315027861192776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8855513644349823500462) (lf 115458653700116) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 95668450910254) (lf 8707809066472044118084) (lf 95668450910254) (lf 95668450910254))) (node (node (lf 96218878664843) (lf 7379517376979811090472) (lf 96218878664843) (lf 96218878664843)) (node (lf 16040714383) (lf 1044916484390510612) (lf 16040714383) (lf 16040714383)) (node (lf 136905708437736) (lf 7748434241857140441124) (lf 136905708437736) (lf 136905708437736)) (lf 783720904101576748)))) (node (node (node (node (lf 1138821) (lf 878301994572759086) (lf 1138821) (lf 1138821)) (node (lf 59927477723173) (lf 927833887852838952) (lf 59927477723173) (lf 59927477723173)) (node (lf 48933972369429) (lf 12819185706) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007229) (lf 8707745998485074772004) (lf 2007229) (lf 2007229))) (node (node (lf 15944059559941) (lf 117660831105100) (lf 15944059559941) (lf 15944059559941)) (node (lf 64325524299797) (lf 9150404811357684154414) (lf 64325524299797) (lf 64325524299797)) (node (lf 7047258181) (lf 127556167467096) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 107764488110136) (lf 3162411) (lf 3162411))) (node (node (lf 14429905047) (lf 109956800512016) (lf 14429905047) (lf 14429905047)) (node (lf 33539064504365) (lf 900819987072614454) (lf 33539064504365) (lf 33539064504365)) (node (lf 9150666052579047833768) (lf 7305793435686459179020) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3277145) (lf 7748515317645549535288) (lf 3277145) (lf 3277145))) (node (node (lf 30239724216359) (lf 105559156588572) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 1080977167783460942) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577880275) (lf 9002857866071852417044) (lf 16577880275) (lf 16577880275)) (node (lf 10939432976) (lf 8707908148962381332554) (lf 10939432976) (lf 10939432976)))) (node (node (node (lf 2483134469) (lf 13086851124) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 900814488306352172) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804116066455) (lf 13557555274) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023615) (lf 101166210285606) (lf 2023615) (lf 2023615))) (node (node (lf 5301739535) (lf 136352529055828) (lf 5301739535) (lf 5301739535)) (node (lf 7010591510958326464662) (lf 1080959575597416494) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16443547813) (lf 8707529812508821061644) (lf 16443547813) (lf 16443547813)) (node (lf 3506491) (lf 108864805060676) (lf 3506491) (lf 3506491))) (node (node (lf 33537050976269) (lf 837761893560287260) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581247) (lf 1116994970223018042) (lf 1581247) (lf 1581247)) (node (lf 9224444023324234301610) (lf 9002956940865608237068) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260777) (lf 9003056044246666379320) (lf 3260777) (lf 3260777))) (node (node (lf 8486322024707295297670) (lf 113255738097692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646789) (lf 828739303625916428) (lf 1646789) (lf 1646789)) (node (lf 16712114405) (lf 9003056024455457079316) (lf 16712114405) (lf 16712114405)) (lf 105564055535644))) (node (node (node (lf 4765048839) (lf 102265520750650) (lf 4765048839) (lf 4765048839)) (node (lf 32439284441139) (lf 9150449846254446313516) (lf 32439284441139) (lf 32439284441139)) (node (lf 12765696389844703002698) (lf 882806688410271800) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3375377) (lf 909818390100131878) (lf 3375377) (lf 3375377))) (node (node (lf 10134659219) (lf 819747494782369808) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719529) (lf 927847081589604404) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076870068535266164902) (lf 7231889365801174908940) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211591) (lf 134153975529546) (lf 3211591) (lf 3211591))) (node (node (lf 1269903) (lf 963864884028997660) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 105559156752448) (lf 614467) (lf 614467)) (node (lf 7584211023) (lf 8707601874500905631764) (lf 7584211023) (lf 7584211023)) (node (lf 3424633) (lf 9002956967253887303740) (lf 3424633) (lf 3424633))) (node (node (lf 15637749925) (lf 9150359772062875484200) (lf 15637749925) (lf 15637749925)) (node (lf 59928551661581) (lf 738671709124853780) (lf 59928551661581) (lf 59928551661581)) (node (lf 2039929) (lf 107763145932836) (lf 2039929) (lf 2039929)) (lf 774711505823563816))) (node (node (node (lf 1138699) (lf 1080969474624847936) (lf 1138699) (lf 1138699)) (node (lf 31339638579221) (lf 1080958476085788716) (lf 31339638579221) (lf 31339638579221)) (node (lf 1876163) (lf 1062957271447494724) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 8707709972986590625834) (lf 3408159) (lf 3408159))) (node (node (lf 10182981059645553156114) (lf 100059182432272) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 103916399648923) (lf 1117005965339246644) (lf 103916399648923) (lf 103916399648923)) (node (lf 132506789404841) (lf 6789203536828359393292) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359055) (lf 8707691962986127622194) (lf 3359055) (lf 3359055))) (node (node (lf 1351717) (lf 117653515960348) (lf 1351717) (lf 1351717)) (node (lf 125357547602052) (lf 1080973869248577608) (lf 125357547602052) (lf 125357547602052)) (node (lf 1657395039200723052) (lf 134150351650836) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 107213658325008) (lf 1098986069003272260) (lf 107213658325008) (lf 107213658325008))) (node (node (lf 129204227498123) (lf 9150404808059149271080) (lf 129204227498123) (lf 129204227498123)) (node (lf 1974479) (lf 12819136548) (lf 1974479) (lf 1974479)) (node (lf 136905574121656) (lf 6936804524210208047140) (lf 136905574121656) (lf 136905574121656)) (lf 819749701120606252)))) (node (node (node (node (lf 1138823) (lf 107214061273134) (lf 1138823) (lf 1138823)) (node (lf 103915460059301) (lf 1116985074618368040) (lf 103915460059301) (lf 103915460059301)) (node (lf 64327403610181) (lf 93464864423978) (lf 64327403610181) (lf 64327403610181)) (node (lf 1056887) (lf 9002902910864219226148) (lf 1056887) (lf 1056887))) (node (node (lf 42334217805837) (lf 131954482479180) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772698647) (lf 864786791604420654) (lf 31339772698647) (lf 31339772698647)) (node (lf 7315693605) (lf 134153237332056) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 12348751928) (lf 3359023) (lf 3359023))) (node (node (lf 12349259924) (lf 1117002666804314128) (lf 12349259924) (lf 12349259924)) (node (lf 35738221977629) (lf 1116992771199696950) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315742795) (lf 8707745985290935238668) (lf 7315742795) (lf 7315742795)) (node (lf 3473755) (lf 9002893914660080746552) (lf 3473755) (lf 3473755))) (node (node (lf 56628540203047) (lf 109956800512028) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745223) (lf 1117024657037197396) (lf 57730333745223) (lf 57730333745223)) (node (lf 16309182643) (lf 8707745989688981749780) (lf 16309182643) (lf 16309182643)) (node (lf 13086965776) (lf 1098993765584666706) (lf 13086965776) (lf 13086965776)))) (node (node (node (lf 4630814725) (lf 131952334995508) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 1080958476085526572) (lf 1433647) (lf 1433647)) (node (lf 135254360244374) (lf 1564760) (lf 135254360244374) (lf 135254360244374)) (node (lf 8658034753) (lf 115459861659686) (lf 8658034753) (lf 8658034753))) (node (node (lf 11745222791) (lf 1117010368419266646) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 900819985864507444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047274567) (lf 6789140486433576091660) (lf 7047274567) (lf 7047274567)) (node (lf 3440961) (lf 127556503011396) (lf 3440961) (lf 3440961))) (node (node (lf 10478020867438799962124) (lf 92364614205468) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1581121) (lf 7896107289032050409536) (lf 1581121) (lf 1581121)) (node (lf 13429734148749316948012) (lf 8707908114877520871436) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3285391) (lf 7748515319844572790844) (lf 3285391) (lf 3285391))) (node (node (lf 57728185999399) (lf 136347495596060) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291233317385855918146) (lf 891789698409218060) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8121147447) (lf 747687704002871332) (lf 8121147447) (lf 8121147447)) (lf 13086851100))) (node (node (node (lf 1630343) (lf 102265520865338) (lf 1630343) (lf 1630343)) (node (lf 63225878470707) (lf 7896107278036934131756) (lf 63225878470707) (lf 63225878470707)) (node (lf 778331) (lf 1062954527768805432) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 97867943788586) (lf 3490065) (lf 3490065))) (node (node (lf 12013723795) (lf 92364614205456) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 1116998268757737524) (lf 16711622839) (lf 16711622839)) (node (lf 57731273269289) (lf 9002776796880513089548) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375433) (lf 134154512400466) (lf 3375433) (lf 3375433))) (node (node (lf 104463940632718) (lf 95661001654300) (lf 104463940632718) (lf 104463940632718)) (node (lf 1663171) (lf 9150666030031676768320) (lf 1663171) (lf 1663171)) (node (lf 16175194343) (lf 93468420816916) (lf 16175194343) (lf 16175194343)) (node (lf 3539321) (lf 7453376426261984362564) (lf 3539321) (lf 3539321))) (node (node (lf 32438747504683) (lf 837761893560385576) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322848423038629232654) (lf 860285395295158292) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 66527500640313) (lf 11006574628) (lf 66527500640313) (lf 66527500640313)) (lf 864783498371137576))) (node (node (node (lf 9597722763) (lf 927851487487967304) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299827) (lf 1080958476085837868) (lf 64325524299827) (lf 64325524299827)) (node (lf 1892547) (lf 1062958376529264710) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 909820589123387434) (lf 3178789) (lf 3178789))) (node (node (lf 10000416900) (lf 5637570576) (lf 10000416900) (lf 10000416900)) (node (lf 102816351084699) (lf 136347495645236) (lf 102816351084699) (lf 102816351084699)) (node (lf 132506789388489) (lf 7453313345080875483148) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490127) (lf 891810588660383794) (lf 3490127) (lf 3490127))) (node (node (lf 88255274414894044227608610) (lf 100060658843676) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98530627489893313900199942) (lf 1080973869248626760) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194349) (lf 7305712375291212873748) (lf 16175194349) (lf 16175194349)) (node (lf 10939170832) (lf 909835982286176326) (lf 10939170832) (lf 10939170832))) (node (node (lf 8633913991695816810658) (lf 864783493069537320) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 50033618231379) (lf 860290893927120932) (lf 50033618231379) (lf 50033618231379)) (node (lf 2056427) (lf 8560118002699601379364) (lf 2056427) (lf 2056427)) (lf 107213927055404)))) (node (node (node (node (lf 1204363) (lf 107214061338670) (lf 1204363) (lf 1204363)) (node (lf 130304812884139) (lf 9150666016837537234984) (lf 130304812884139) (lf 130304812884139)) (node (lf 12544308436063486623764) (lf 12819300408) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 974959) (lf 9002956954059747770404) (lf 974959) (lf 974959))) (node (node (lf 9463480452) (lf 963883580894396494) (lf 9463480452) (lf 9463480452)) (node (lf 93696104730989123407757334) (lf 900815588623450158) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15906709733) (lf 6124985642184786214924) (lf 15906709733) (lf 15906709733)) (node (lf 3162419) (lf 107764756545596) (lf 3162419) (lf 3162419))) (node (node (lf 6107144219) (lf 113255335444496) (lf 6107144219) (lf 6107144219)) (node (lf 12953559227) (lf 9150548930943806783542) (lf 12953559227) (lf 12953559227)) (node (lf 16846266603) (lf 8707754992490189996044) (lf 16846266603) (lf 16846266603)) (node (lf 3514795) (lf 9002902921859335503928) (lf 3514795) (lf 3514795))) (node (node (lf 100617059377319) (lf 1117002666804314140) (lf 100617059377319) (lf 100617059377319)) (node (lf 1477237858288345158) (lf 738667311078342668) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 66528306044981) (lf 7748542319452104507412) (lf 66528306044981) (lf 66528306044981)) (node (lf 107213658325020) (lf 1099005860212703320) (lf 107213658325020) (lf 107213658325020)))) (node (node (node (lf 1613957) (lf 107214598144054) (lf 1613957) (lf 1613957)) (node (lf 131403384971431) (lf 819749695819005996) (lf 131403384971431) (lf 131403384971431)) (node (lf 66526426882121) (lf 15839256684) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195139) (lf 134151559610406) (lf 3195139) (lf 3195139))) (node (node (lf 149534722342924) (lf 92361661317136) (lf 149534722342924) (lf 149534722342924)) (node (lf 66524279136309) (lf 864793387331960884) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577798375) (lf 7453223273088327909388) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 13288276038) (lf 3547567) (lf 3547567))) (node (node (lf 270359) (lf 94561490010140) (lf 270359) (lf 270359)) (node (lf 11806492703664705601568) (lf 927847081589702720) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 132507057873069) (lf 6567779561946705330196) (lf 132507057873069) (lf 132507057873069)) (node (lf 3482023) (lf 9002893916859104002108) (lf 3482023) (lf 3482023))) (node (node (lf 101716168335525) (lf 6715389554328785485864) (lf 101716168335525) (lf 101716168335525)) (node (lf 129206509461643) (lf 945860934504169484) (lf 129206509461643) (lf 129206509461643)) (node (lf 16712130775) (lf 6567806592340562624548) (lf 16712130775) (lf 16712130775)) (lf 13086916636))) (node (node (node (lf 13355901063) (lf 900827140743299136) (lf 13355901063) (lf 13355901063)) (node (lf 133603213631667) (lf 94563637755948) (lf 133603213631667) (lf 133603213631667)) (node (lf 876645) (lf 103360469073980) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 111062083518506) (lf 3293461) (lf 3293461))) (node (node (lf 14161436819) (lf 864785690750451728) (lf 14161436819) (lf 14161436819)) (node (lf 16711622825) (lf 1080973869248479284) (lf 16711622825) (lf 16711622825)) (node (lf 62129453998121) (lf 107761535320076) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162443) (lf 129757942218856) (lf 3162443) (lf 3162443))) (node (node (lf 303139) (lf 95663149137948) (lf 303139) (lf 303139)) (node (lf 55531042054213) (lf 109957203198024) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040943791) (lf 103364025614356) (lf 16040943791) (lf 16040943791)) (node (lf 3359103) (lf 7748542345840383574084) (lf 3359103) (lf 3359103))) (node (node (lf 58827831894059) (lf 92364614303784) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 909808494965243924) (lf 16040714443) (lf 16040714443)) (node (lf 136905775554793) (lf 6789203550022498926628) (lf 136905775554793) (lf 136905775554793)) (lf 107213658685480))) (node (node (node (lf 11476787339) (lf 1117002671837872200) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286629) (lf 864786790262145070) (lf 33538930286629) (lf 33538930286629)) (node (lf 1925283) (lf 111057050468426) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 101167015591986) (lf 3309861) (lf 3309861))) (node (node (lf 1237139) (lf 100061195714576) (lf 1237139) (lf 1237139)) (node (lf 9224227824150620029098) (lf 837769592289312822) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136905372803273) (lf 9002839847275296391180) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277139) (lf 9003056040948131495986) (lf 3277139) (lf 3277139))) (node (node (lf 95119098552453) (lf 900822184887795740) (lf 95119098552453) (lf 95119098552453)) (node (lf 118211393167559) (lf 1117005965339246668) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990771) (lf 8560090972305744085012) (lf 1990771) (lf 1990771)) (node (lf 105564055535632) (lf 1044943972181147718) (lf 105564055535632) (lf 105564055535632))) (node (node (lf 1417261) (lf 7600959370658021179432) (lf 1417261) (lf 1417261)) (node (lf 102158438020456222074355730) (lf 90166329540644) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846332141) (lf 846766895805202468) (lf 16846332141) (lf 16846332141)) (lf 107213927120940))))))
set_option maxRecDepth 524288 in
private def p27163 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd5c8165011869a404280cc35320313f7e1a98fde9fbb0cd47ee4fd986623f62122c3350489092e19a824a8307059c0c1418582ce06120fac16b03e907e60b581f883ef05ac0fb436d86a60db21b5c35306d542161a9836e86d30d4c1b443c386ae0f0a1e0c357078127be0b689ee85630ccc15842b586660ad215bc333056d100e1ac8402860b0cc418242ff86620bfa0d6c169035906a60b481a8835f05a40d741fb82d607ea130c16d04c109960b68264880b0d6420241a782d2069a1c6c35507190abe19982ae85670ccc159426982da09a2131c16d04c5099e0b6826683fb05ac0fe438f86aa0e3a1c5c35507150e1e1aa838687130d541c443c586ae0f121e3c357078d10261ac84089b2b0b5c6ca506d82d641b2242c485210942e6257903a8313059c0c4501782da405a7fcc3331ff142de0228fc6854f05a415346e780921b9a85ac0d501ed42ce01a8364a097412c1b2465f8e3a197c078468b8ea21a2a858c10521151a963a886a4a15f3f5412c50ad8ab615f2855c5a721530d943648748a14f032484850a5a0a21d22851c53d0a86121a6d2c0b7016600a21b2c34b06c9365619985c102060aca6c9cd95081a106c20b8d929b2b369420a84111b2936966d2841d1ec9101e1ac8406a11b041484650a182b60c3408e8134a13f127c286466b8d7e19aa84ec135042604ca84dc1210be60fdc22950998bf20bfa84bc4c30a1942562ab8555090d424e1998103055d1d3e3a8874e9a530f241e78d289ed336647b7840f1ed142461a5803501e2412c1b244078b2e101a847c5470c2542362e38381086d422e584907d2113171c21b4ed79d7635bc2098ed6880f037c2034451823e0fdc228508786ae14b4243508588ee00740d6430186620c02348c6b10d21420e025836ea1030354204507f965e41f602a81ac965f132c263863284b3059412c49b7936e2cbc1868b52a0f7084c659507986b2035420350778bf20c0283ac359080d41ce08182b49fa305a426181a88d2f3f4434b5071815a08ea181c331060541be19885f9060541b6296808703f5092619a82488317059c257818aa0d7123c2735069848a419e2b1855f090d11262118448a0cb24344ca809114a141561059054a0c7189c2f65061820a10d282fc03120ad417619885890b1a0bfa82dc16300ea078a82cc1670446413282bc49506cd41561e784950a320d2c0b180710062078c34783668d931c7436441898962012c0c45053819600cc14884151fc63faa828c71d0cbd413e0218182a09b010c0c5504b8d961986358866096131334584470981d204d21a1c32f06851bd622c86ef0dea1d8439f864f0e12030409f84288cab1cfc32a80c2a093154419680ad0471411e2c1841b019203c412c90458d3e196a821c1870c6541062f18632a07f01d40f0503d83ce07a41e3469f8eb21a7a81dc167008e062281cd0390936125c7ba50399c1e124c708429d86560a7281bc4a5014940d61aa805b01760e3a819c043014940c63b086968ccb1d74332502f9fa21bba0c3c5f70bea121a052c167030d028e051800f014906ae0b481aaa05b01f41e24b0982d22c221a3c32f068d40ae25085e50a1140a60a280c0a04f047c22a50258aa215c2811c07d078d408624f85210a95407e2f9812105d1407619885fd20371554319501980920db280bc59701be099280ac587090e16f42d85013892205ea808c4bb009e0dea807c3b100d9403601c809ea01717e431950098e6a19ea803c63d0d814016237846907520e2a801c15f005e08440be50018a2e14d232ec15f051a08040be46438d8e190c32e80ec9fff0bcc0ab4ffd86c614e47fac6c50e6b1d3439a468f9fea1a3a7fdc041013d3fe62e5810f05653fde0bc84df0a691b7e36f8ff58eb21b027f9c1b100d93fc636f87590ced3fbe08881569fdb126401a841d06cd03ce20a80cb01e53fae24d829102f93fa62e5810f08693f9e33e8fe58e6e19727f1c67d0c861974078466f82961c543ae866e8c971b7c3ac864a9fc3177c3194fdf808a0db27eec55b04913f6e25281848a7701ec04e453786ae3f6a153c4c3038e0a9c02e81ac88bf14ec22f85369fb714b404383c49fb317f417f4fd781a2033c0ab4fd58d3e1d643a24247866a091a78ac56507d51a260b68f148c93192434446d58d0e1c7436a4fd38c4a15c43af8fd18ec21ce2366c7590dbd18f631e86cc9f9f059c0c446ed8cce1cfc37646e786a61b9a7e6c7590d1d3f2e08281568dff190c37f472b896e0de2320c6410e553f2627384650b453f1e25183ac9f8b15ec28546cf8c821b3a7e1c5d119d93f062588fbc9f7f14e436f87590e651a163ad8684875b0d4c1d6836c8dcf12b41b74243866a090a323c6470dcd1a0e3ac86829f7b059c0c54fbb8972139a7dcc73f0ca9042e084810d0051041e08581070051040608080ff00510d1619783449f6f02b40614b0980c206b219fc327067d27be069826493cb279416482bb058e27ba4f2c9e516120af44fd49e5857e0b2c4f24fb5999608447324fb39966376c1058dbc9e4708446764f1581a616341324f0d9e2a3c8c1e78f0c9e2b0f341e58f149e6b0f3c79a417982be05e27d6cfad050609fc6ee4fb191260fdc4474faf9b9a09ec7404fad9b960a3474e4fab80b201740ab4fa9808a0dba7d3c04101ed3e96104820f1b79) (q (ReplayFast.packedGroup 6 0x45ee2b2917aa313090c0a982b6a30f14ac0fd5185849e407a174c24f05d1460e0698260a303043c21b517f9b4a09228bec24f1d0145ee05d8248a2e7075c824917305d545e62dc829ca2ef19b437c42cf859e0d1a8bac6690d5d45ce35686988a77010429d517183ce091a8b7c10520d145b608f8452a2d3067c12282430c5a45a28b5c19f049245a60a982b4863b0c741a2516783ca434605d90d0a2cb1934365411b81ca046a8b1c4e722c319043614af786622bda8afc03b213600a28aec03f06d5456e264838ca2b311ac23d85b0a2af12bc0c25155807a454e2558fbca2a30b441a1514f867e453609b914b8cd21aea8a4c0af0181451e03d9145807202828a1d12706c945060828436a27f3ee433846f18e2a1bc289ec4df218544ee1b883daa2730ed489bc6ef07b144d61e58eb8a237170c31950e5876a2be62a983d895ef17ec1808aef8b2218ca575c55304712b5e0238fbc9593139c544c6410cf128e6018809a93c717f41814973815a154483d48fb95d625cc47d89e315f20fbc57788fb015e43941a28ad712e62bac0498159018219443328a3920ba2b2251cc15921ca0d1456b80af0126030432786ef15ee18642a6855322222a2418c8a3903ca443c0a7906ea0bb0474186813693c7024c82e809313c62a24872834515ae056418c830d14722b240f2906f029e443c2a6856515de02bc57b90d301814176872834515ae18e40ac9111028a446a4f1d0e5068a2b5c31c8159015a1544889913320f60c64186864f1f72195c2988a39159240c435c87410bf241243a883270ae2184c0ea81b720ba08b44f181810b6144ce05680c0a263148c0fb512f82ba0254888512581224492896c04506d544ae12182490abe07ea894c17b224f1a043655125815a075c0609049224740c432751218be60ed422a511f820e0ad288ec0b107b5446e87a86bb0cd2056c5758093026d046e08d8134a233151424351178b7203f4214511582060aca875c54f21d5444e0569111867e43bc060510d8aa24432887c1e5048d443687a87430add442e16c8346a2131c4c3315107824217cc17550bf826e42fc060510582421152881c055035540a6814813695ef0f641da8af6a18305648605101898606aa87fc4a906d143f6877833ea1f712ac0c250f98a9e0f6287bc4cd07191c4680485388cc3198438845738c5a10da2b6c5730c3215b287ac15b21e718e419f50f1818643be32b86baa1db040c08b50eb815e0f62874c7370ae143964b9830721ca23ea873c37307b543960ac8aeb15ee438e049811f21811d0e35e8742a1c3013c31d86c0a1bf00f4858439f86e60e7a86ed09b00d9436e1fb8452a1b3153c2b850d78cb21c6a86ad0730185434e377864ea1a3159412350cf87220e641cb8dcf1ba2433601f90cb80ae01b276bcd931dad43263468742a18f088c82750c589460da2861c0c320e615c2860c137018a42fe7dc8666a17b1bfc36350bb8d9219ca348c6910ce942c62528fcea137014402981568017002c339508b893e142283fc14b0e4941ee060856f20e719643a15071893242aa834c37f086d417e05780c2a0af00f40c150539b9e12646ee50478166090a81fc55b048940f606f859704cd409e01e8fcea037003400c80f69ffb0d2c7fe4fc9891a3f22809c16921613fae19990729f6f0cd48344f6982d241fa3b2c165208d1d8e0b4908a8ec3364c7b4445188ae11423afc45721351d761e7905e8eb717dc80d436f86ae0dba3acc20f20f51d4619690708e9b057c82947478696415a39fc51b207d1cf61ab903c8e57115c813471f869a1caa38ec0331fd5197624d865c8e33057c80943418072403a193c327068108e6196823883c7058c0f141e182c607821dec34f07791afe0ae8fb686eb0d341ba437b869a0dea14fc32b053d066e0b0819a833305840cc419d82c2067211dc32d04750eee1a783ba82f7057c0bd417782be05da0bec15f02f9096e0b2825a867b0c9c19e433b864e0cea19cc32706710d8e1a5836286c30d2c1b0436786960d9a1fec35107f90dde1a6837686f30d341bc437d869a0df21fcc35107f10ffe1a883fe87f70d441fd445588ae11521ecc45b07b1113e22b844e8cdb1afc33646bd8d7e1af2346c6bf0d19196635f865882971c7c0a546698e3e19a237bc71f0ded1ac638f87188caf1c7c32b46818d621a02326c6b10c99002e38e800a8e6f1cfc39e46db8e7e1b6a34dc73f0d351a5639f86948e0f1d4438346d98ea21b6238ac75d0e291ab63ae86ac8e471d8439146458ec21912389c7610e251c0e3b087028ddf1d8437746ab8ec21aaa393c7370e8d1c3e39b870e8dc71d34371470d8eb61c32390c7590e4118ee3ac863a8df71d6437d46258ec61892392c7650c491c8e3af862488cf1c8c23347218e42119a33ac72708cd19ce3928466829719cc0a546718ce2052a336c67502951916336814a80171914005463f8c7e002a31dc63b00150ba619482e885d70ca4175445388ae114a213c459084d10a622c842887af116c1eb43db88b60f6a1dcc34f07710ede1a783b6a1330cc484c507d82d241f27d4c3531f51420e1a99082a10f05ac8435077866241da840c359210141360b3904ca09f059c827505b8a36416a811c35720453fb61a58feca007125c801500580ae401280fc329203d3f6e0b38fdaa05b) (ReplayFast.packedGroup 6 0x48940968bb317562e6401b849d04e60a6c0be86770d02119a0cbc16502c20cc419a819688cf03241a5896308ce2f7431d82e517d22e8a31dc34b02ca0584198833514fa065431d806f180d2fa60b2816106620cd41978257061a29fc0cbc197032a19d431d851300de07f25eec96d17af10645e1446786620cbc5158a2d061a24fa14dc1ff0402083c5d19131179104b65f79225025a309a004c00904b504b6198812d08ce2f5c1398ac505ca0a6a233c49d006e0cc4197828b158a2b44185830d02fa19fc82880f4825b04b45eb8419188d04b6139812d0536107420c8bdd093a00dc2338c93041e05f433d873517a12f76853860b18312f4628b83c90a71119e60a921318f90a6e24e803717a2484c8f290a708ce2f740ff8be90a260f24388817c825b09cc24e8037040205f433f905117a60b9419883331566059414d82950192307c20c841d06620ccc5598165066a29f40c789d7065e2afc16f80eb11f604b431b85db064e48c635e8756a45f18dc193496386620ccc1978ab3156a0c344b146a3819200d4351522d874e141a915c21923c948969128ba6a453146429a5227802e0282912c33106664834130522386ce3fd429a522186660cbc0e882e0a3970ae48e54c858832104c6424bf5893e2fd290fc01f04c1487620a921b8b0216a28c1c3310666460a0efc19703be1c82233c331066a119a90cc5d30b4d483e23d8262a41b004400f809ea14f0cc419a852308cd41ae1088178a013402429a4bbb9746484c5dd4c77896e1392635c58b20e9301e198833518a530160bd912706c505966038c0502c931662bd902098ab11ec0fe4c53846a08ac29181fc980b0ccc19a81c91fa12fd62bd850682cb301c5fa816498031a3c1b14bfd9f9a078a5fcc5d320d52fd60e091c482cb48340b28bf50922123c5fc4bf598d612746004165a41a05946034bf385822c7225ac6c70b061c9c2d3416582ca18bc25a8bf3243a17b25f9cbf311f6300490e8bf50bae2ff225ac16517e612d46024c4d883a429a602d21d1809312e01b921902f5301631785e918a623ea5fbc5d311f512d60b28bf318aa30ec6158c27096a00dc2538333066a05ec33c864120d6173c2d88475241d2fce63b8c4b17e62fdc90e8bf497ef09c41358c050c1a2fda625d21b189609cc1368c590c1a313490ec1c52389316662c81c52439312e63b860b18954876199832f23a9486e63b827b1835486633c864120d5485601c91ee9fef450c0bd416582ca306c63bc33106660cd4131826108ea00640d7416582ca30ea233c07b03f905965f78c2718aa00dc0b28c77238a07140d88c5704da1c6433c864120d6175c649416582ca119c6174afb8c821392233c467096b06c48e24467806e3154199833500aa06bc239921502f219fc3648c2b072a0d8c1e79023174d059601b834b096a05941d983c90a2e486c90c8afb0ce619d423386c90d021cd47fb8362896b0ccc19a84b5241d486e31583310c620ccc19a81ff242a11cc29781af002e07d290cc3c9006e31540be867f0d920d8c90bc39518552bee198833304aa094c57d521586620cd40ff820503ee303a909c331066a4846296808703f948366038333066a4834234920f80aa06ba906c369180e0ccc19a920d00d6069a906c055180d482e31d867702f5478e23983c499370cc419991f4991f123413e8c8e959312445648718992f032413c91e2991f160c8ff4c5586660cd42668061035d314e6298c55192e174c6474c558bae175464d4c5398a631542e88c58a41313fc2f352078a42408a902c017013d04d68a58134a40712dc1ba520180ae0e328ffc5d10836169a8fec4ad1f5147ee198833301be165c13443ad89460eb28f2c331066a4792898c331066a44c28fcc58301921a8c16291f781e242942d351f58b1a098a8f9c4ab044e41328f8c071013547be03e809ea3db475c0bd51eb894216c28f4c4a92109479e2e888faa3cb01ec0fa51e381e23f9c38c51e1895a0da28efc62f0bd941ae1ca84b720d54776260838ca3b7161406683fca3b305f48ebc5a70e4e19f2351c2590cbe1a8a8ead1c905c10eb601f83aca3a712b4842c03f210947462c185a6a39f277c1608ad0a39b162c84051cb82aa045a8e4c62f0bcd471e01e84af1f9d47161998335238701540d351c18c7244460ae9110a37f449c0bc51bd82d605a412251bb8a0215f2577c59515dd45c60148da522e146e60498159026d46de2568fdea36b16d421f85d895f302c457c51b38c5a15f28d8c39920d546be8778326a35b172415b45b98b7203f414f42db85b60d1a8d5c49d06c946a66ed81b91dbd469e67482111bb1469666d82111b953cc67988f2d0baa3e8a798c5d10bae3cc286cc4dd21b1468e6eb8edb0422339a8d0c10f0871467e2da85daa33b037406c81569f173e2c69983cb1ed9466e1d7915ca3330ec42875197833e092a8cac20317dd464e6e68cdd0406396a8bcc0fd22f1441e18581d7220d458e03d8694a20b458c1b146958a4607e2349c5f3220908560eb830b042a1a4c34a90310d7208e430c833ea3230aec480518f8b1a16c28b9c15d209218e481886b3064d40a608f87088a2317cc8b9450f8a1e11a4288473d82b2195c33490288347159486880bb04921cf40d081a3071a0faa8c6c0fd0b72052c354829ca27f44fc060518b87e6))) (q (q (ReplayFast.packedGroup 6 0x9f41488dea9b3b04242044d4d9afe35326a3cd9d1a8d4b5e0a383daa5434a840ab52d5896e2b22969c6310c5a0adc17b81569e1b036c0ab4cf79e1a33f467a83c919ed4b464a98317146d4b3e25d837ca59b0f243a352cb82461022964c10f0569458e7e69162a58f00dc0bd4d379a6e345c1ca8d1e827b00dc09e4199897606627c7cf8f1a6e0f2c7b852af81b64aba7b5cf9d1a620f3c7b552c58e2a1ad2961d19d081104f68df928e82773efc4aa4139827204f409d49c78126271a960c371086d4afe148841d0e414af61c580b7048500060008362a57723f415f88f08d47160c351405d80ba06b295cc9ed0576278295bc11302ad4ad613e8d3a9a8f385c6a3827d1bc9386e7078cc30796386a959c06103554ac691885dca543053c9508242a55f0bbc13352ad8c5a17b2955c27d1b694a9e16c92a6a5533fd43a352a785ba143a952c56507e54a8e1e683d8a5430bcc041912a8d1f458c347875ca53f0dcc214528387be14dc941529d8ba63e8294dc1cb20ad4a6631685e6a52f067c62352958b6e1772703c3ab00ae2f72682c74f0e75340668283c91a0132fe65f8e07079a32ea65fc3cf079232fa949c3cb1a153e467ba8f91079634e2941c567208e0f12626c27d189949fe02b838a84b71a7c12d52738a2e3ff290cc0c924e546c624791b0973300bc5cc51f9851247e28b8d1bd22e1463622c918c9ffb12547fe51c5891a48620efd22503bd134e01b84d289af00d426b4ff7891e3fda0cbc27b032d03ce24980f2992f00cc64b4c4b891e312a8d3d1a71dbd443631c910ca22705748894f69a38a3da23b2c27d0ec949c624a9282a4cf12f493f4721893a1c82835c02f20d548fe0199266a1cb00c491f50af891e49c2805c27d215d2f8e198900a82bf057c5f14c15897230525e8c49517a102c605890e4a2430484890529182ba44ca947c49d2521458e105928e988f040c623475d86961d7239fc1630e7d1c760af871ca06f00f481b42218442458a948c03706c54a3e038851903c14a3689581f4a517011c07b52899fae03da8c0c5cb23014a1e25e84bf0c654a162518fdea5070f241b05037839e40da940c05f071149fe28e849f090d437e262838a9dff016c0ab4daf9b5e35f41398d4a9b5f0a2c13a8de89b3b36bc13d82791b3936be6bb82911df135fe6d78eff052235fa6d7c27b04f236ba5d9c1cf21bd077e0ef8bb2a4fb2bbc133527b815e43c22aec55d090d49e6057854f07b549de04283c68e4300dc390505d82b6417293ac31f064609840088182a4e7160c12c5271872a42ca937c221014149b621191daa4d7032413c9090a4d30b4408b5267850a05ea932c1c100d9473e8e78ab8a4c700041b250af8192160c8578c8ea3db034c07b4bf785122fda894c03900f6027a855c4150b4d135e209923e89ab07048e344d388ba119426990ab06ca135489444d388ba119426984d723d93fde01b83991fed49860e2907ca4bf00dc7fb525d80f607e292dc4a91fbd49661328304a3630e648d8916106c5495e00f80f6a10712c48414b7588462dd292ac6cd0775494e2488178a4a3148c0fd5165a2ca0d8a8bbd17707b1493e37b83d8a49b1634925c0d304cd49260e590268537127414d5247895e491601e8fbca3e347c48b2874686f3013c25d8378a487070462352418446413291fc3cb06cd48f61128fbc8e430d9c893829a84ab0954390523b8b1a099a826c4af209948e61768324a46f00dc8df8366a14b03c485285a895d702c45755235888a48ce38686c2a44718e42a7815d243b0c9c874d0e90d711cbe393872ea4270354202520b8956409a8ffc29102f5479611291a189562b5a8a7c521078143de02b8388a14f11741b25045892a488a7f1cca31aca0f2c6b04fbf85ba0d1a649c16902ce074a63ec06121ed311e16982b4983303242c1827d01e2411412d4c158732123c5f6c5d7036e139a5f4c48d23fd0666027819897c7084438e4bdd89820e2a5ebc28d041a05f25e4c5230a952f0e29683c695132a240bc4bbf87aa0eea5ddc073079a02621ddc0730a2e0eea079c28f243a04bc3a4905101e52ec615081ac87770f341dd4ba3854209925cccfe3200529f60828432947f0f3c1b1463b8b9646822edc46b08d20f741c5801707890a6e01b817c84af01cc28b83cd1f7e0eea0efcbab03be09b408a8bac83bf077c3078bb083bf077c5e1840b239a2efa0efc037093a0a6c0be86770cfe1b241a581df006e12741b38bbb0792182c5e441dd83a2045a0edc637067a48c42ed412d825a309a0ecc01f0141065e24d858302f6096434f8676832b076c0ec8192825b04b45f7922503ba2e645eb9225175606545d180c904f2127401b834b02ca0cc4199833515722b145438257031e05ec33b8681032d064e0b081910326002a0cac0c904f22f5c0b2833106660cd455c8ac5032a2a1a0eec1dd0c76258e20c8c368c77183c5f6841717c5119e0ad914e83bb0774607821d23c9077660d860f17a618ec0ee860f18850776064849d006e0d2c0b2816106620cd42c181dd0e3a05ec0ff84670322064c0c78a9103b2076c00541dd81923f8a0cac1dd032918ee13d827917d9065624e8037069605840c781952415119e1988333066a2bf454681d7147d04b60968c2283bf05940b0833106660cd455c8ac5150e095c0ef412d97de) (ReplayFast.packedGroup 6 0x39449c2d385037206dc6d953a3a74628029dcc387263e4ede2648632a76b4a1c28353b3839606229d8c4b106d94b5e21f92d6a75f46f40148da500aa09229d6c013003601b29d5c15d26d934160ae833e8d2f136c2a88d05236908ee2a8823b0d2e4d2631a9348a5af153c31a84db0ae21cec3a0870725ad4ea68d780c082f700cc0bd8fe701d54b5e37b92d6a74f162c201535789b617726e1cdc326b24d5a97ac47925e943f687e80c4a74b11d49884e519d3239446e54d059a0a15c29d1ca1709b6285290bcc27242e30ea958d2b1064d4e86024836aa73f14a41e0539d86460d129cdc6290af94e6631385e6a72f189c30085e6a72b13d42768186a727040c15b539189de13e40c340f5807e01b2077c0f5000a03ba9c7c4c10756142a9bfc35526fd4e3620e9142a717137c2b653879d6e33a41e58eca81e700b40795365893a4d92760c5311d814c6e2ba931aa23b154c88e506b892e41aa964c5cb25914ace26692b2a2ef116c8bb465f8196197a58bce991d1e0e5474849e993d22c5c9c38b48962f0b041668b16a7130b0458a5387858a2c0a9c2ce3b036637629c1c3e321bd4d4e2ba93529ca306d47174db79ca206e40db8db69ca338840d98e50a7033a6c74783cf19b54dfe26284869b5315941ab8da92631391e72381b51bf53ed699f85d50bae3b82685ccb11a153ece7d9936f1f6a080c675537d836a38f26e1d3571b83105c20c8d6e999f333c108820b1b85333e6678205197533360dd868b0d6d32c66588ccc9b5300848334cb1842608241078cb0999b36a465c8205199936a61088dc08ec31d846c98419081636a29bdcdd71db206d471c5379893e152a9b0c05526c1301624e803718094dde5488a97061a257a854c499006a107485485aaa6eb33a40da8cc6a6e73aa46e681b51c614dc616189ea898f131c0d446918a361a4439f47438e864d1a735c5170a3239aa4f4ca0d13ea0b0c4f4536f9f6608147da4dc18416084c6e04b9981922e62499c9f3138a0c64499536d8e8643ca9a1c4e109be2e5a3a1c7432685002e027800aa2870a6c24e80372285387e2058e1ea6d7126471353698196104c84851278536449c947536789363b8a9b2c495091e38929b1c491092e12747b85361898e06aa9afc4b9036a2b22829d0530936127475d535d8b0616a29adce61040a3b6a9accedd083a35a29abcebb1d6a106c6b05355887e11044544e6f89be39ba9a9c4bd26a3127c285534f9cc63aa41008dd89c030c347005191804a05b484c81269cbf145c72f4f9b9f363db47ba840d1ecd3e6e8c8840b082e3e6a8c8cfa108223e52874c035083a41c2388c2110e213e962cb91909d83125481c4e659cca3e9476083931d6d3e961cb83991d5d399675f8eb5072a3b6272dce651cb52c8e6ec8e63040a3b7a522ca45130e29241898b229ccb3e9473282011bb5396e72d8eab040a3732737c63921d243d2522ce6f06320c345224e6f928e0c2c4bf4e01823a119a685cd0b1cde080c700534d8c624d2e8ce8404a693136c2b853478c720c9a09ec49d02794d1667485d319d92bfe08f811d15fd4d0e31c856ea6830c6419c533f9d2e3b642e98edca67b1d0c879532d8c5a4cb28bac311203e45d4814533b829a054c0448100a67314941ef83c0a58b4b14890524fa49e1aea99bc16b02ce08aa353c04f03351a6e34d86a6a46328ac8a685b0a33f48c48cf53359b063b9413c8deea6671524243533183a64aee03181aea323037c2044a7b85920b0c53d4a8f85762a3a477c8ef2576242a477d19105920b0c4775191a32223ea967c04f259d4cbe00a8023013d4cb61f19140a657004c010809ea40b003490252e388b64b8a63bc39518ed4ca61888b229e1b035c786532789b63532684cd091e920f2c79c5325898a0e3a594c3cb1b2d26462c68264930b261456a8b2906222642991c4a11e954c8600f8266a63f13141c3514d88d2453298ec16b02ce08ba589c2c916254c1e31b863916f12cde59b9307087e10f459a531b893e3d2a8a6c46b0acd2aee2da8aba958f056c18b914d25e526164c28971061a2b1a4c2c3170612261298cc52507894c5e42f87b3062e20aa98ac07900ee055a950c631047e090495053138c624bfc9708ffe85df036c1778260a623016c1c552d78b6a0dcc96b8428a61f149c0fc530d849e45e2985c08302ad4c26316930522814c1e59e843b16a52cde5aa8b3708822d32982c4c524fd4c0e59781aea603099c15b52ff8a4e07da895c017016e44aa8c4c16b02d205b48c452fd862e40a297dc18f0b714be637b86baa5ef12f428552f580360e2a6f4c3f10aae15646f452f382b60c5c19e4a2b88ea11ec2b34943928624fc1868a2a92870c5c18489428e1304741888708a5cb05a40b682b08c4b1c543125293897a14227a5c4bd0a0d158628e854a8abb15842ae4f3d9e964a4c79e4da79b4e102c6cb4a6d94da295c52d843d14a937a631692e494eb0b244de4a7184fa37a2536ca6d087e10ec5384a6d94da110453a52f18b1616c2977c3a922814bb616f85eca5d7024c68a52e9812e4172960c10525814b9e05e8156a5cb041493f8436a5c70ed48bb4d9d886e367421852e180fe07e296fd1210de202c296ec4e107410f4e1ae83d2a5b7024c4a352d9803e006405e4deb821e0ada6bfc19f03a535366bf8d4d1c4e)) (q (ReplayFast.packedGroup 6 0x52861f7927ea93f13242e59200a93b0b44849549b8bce52142f65499899216fc9005497986e0e64613549586ba0e72a3fc559260934c6698947ea927147428f863295f7127457d4d7d9b5a352c13d8d7ca91745ec98c948aa92337aca47c0df1fd1523681e81251fdd522e29b8244a91301ac95953659c1638742098d4aa6c70a1420c925e9c1f4d8c9b28e0f091638328dfc5ad0b5e121a57dc037237d118e33c846315f546fe8df8364a53b38842e98e229f434a747ce4f17a2f614da787cf0f081a3c5a0c5c217031536c610b929a9b573e846d584171b613e8620c841d1f4134ce699840b1a5934d66978d2b082234d20fac1f903ea14ac180548780d642e2a0fc16b00ae0d5401c941ea90b072c8e3547b80d627426fbc5232909100610f8694813301cc04c438188f651ea084c3550702042420040a583820292200c4350802121a468cdf70ba237ea467c8d10586233a92ec23500f608b232fc21924b9078e207865e80130b9400481e2a90b49440fb807f0491497e24e925e956b0b1455a42598b0609c412c504ba09603ba3acc7591bb608346754deb8b9637aaa41c3af00d9520674582791add51fe6cc8e10a8fb3b8c676820b1ccd51ee0f48fb697db12e45f65479879e466c74152dba5b62382940c3dd250151de04083e1078551d623a846d0a0d3f460d68fd100b2091a2edc5db07ba0db4006800f23c60e2a779c58b081135ce13d828d052235ca6c0cd8104f20a2c7794d819b1e09cc6c053cb8b824f2a87ec15d0632024487e50efa1de02fa9abc5b5087e4d5a4b9c159012625ca915d22b025951ce23a846d0a1951c613888faa8df2bbc134546d812e119aa0ac31711f547de2c080cb23ed48f6217838e97af126c5eb4141894e48f2062c03b282902fe05f814101894ad631a86b70d721d3c39b92b50bb951ae05791c0a8d30c8c1a1546784fa3772a32c0bb0b1e4b0aa31c1f5261701fc98554618ea2448c061502b8c524a1c815545f8b8217b2892c1592249504626e81ba99ab0334a084b9d89e613f424341df83be2e72661ccc304023352a2ec213196d3bd60b58fb30fe936660b78d311dea09e46cc4fa3892a123c24c8fa2a6d7123c9b54d2f8816105c6974f8188e611ac2844f599f023d62a2dc47708de1422a2cc47908e21422a2bc47308d6141aa2ac3731ef9514e8c092b32591514619a855b0c650b5628082d50bd9513e2e082b29ce342542be4ccf999e39c470782031a2d51361ee8e06813700b4097809aa013125c804906a89cb12e42724f9580764a226d3cda71b563db42098f949b4f369c20c840f1ecd4cce9998612a763063c71747298a3214e212cc4b9052a06dc27387290d061a7c0cd800704b1012e02593b0801705840054f819f0210447be544b85b2045a884d02922121d7a38ac0ad227d1c1618f90768c2f185c30a83f7084e114c38a87048ac70cd42b18632a89313041c3544781262df2a22c03b01ed510e2df85eca88302041e2543f8c7a0dd2a1ec2dd0685317e20c8c5ea0d316fc834543b8b164182a1cc55925ee3d2c0e885eaa86f1304900514ba2960cf2a12c499284950d625f85c3090d0dbe01f836ea8670e441b4543180863f3a001c45b08ae000aa17c03128321b7c1b1542d88b6115c03a851b077950ae239854aa38b0a248e243b98c7a480c63a40038da218f437186c10772000c1b15429882e2f12a0cc45b08ae5062a13c08501023fbaa12c41106ca42f4a11c45708b216041fc5421881a31a2a0fc07b00511d1e22b8459082216043a390bd07f1507637d870a8897112c38786d2876f116c22b8517076d480e22d84592405506e0e8806ca47f06e491f541980e60ee2a0bc45708b2032c1fd541581aa00a2a09c5bf20c150462c28258a81f1024a06c4052817170c8a04fc180963f02a04d02708d2440a348c1630d21499601e805524c9501e2d685af0ab9501619985c10c650a7e2d9862d053e063412451198a7e44629ddc6392775500e0438bc2a7f701849fd540189ea13b424341d9802207629ffc013004202826f1cfab035d34c66f1829104f635d268ecd151a3a0e5469853fda7fa237404b88c2a7fb024c04a893ea5b7025496d53f9a7f24f6c85653fb899a0e2a8c3c2f5230d378e6a2827d1bc54fe6197855b068e0d149ce83f127ea1824319904127f24fa40e382a91ed14fa62ad8fdd27d209129fcd10b27ef11cc235850ca7eb0c7c1a253f395de098a9f8c2a90c654fbe89093eda21246e28ecc49b23b14fae08f91b88b1f164c2c786328873170c319859308714fa605981faa7cf2d6c5bd837317014c465ee84c1262201847ee53e5839a3f6a9f1c4c3035945d61279174a7c304546d653df8b12161c31953dd87323b729edc6110689467e0ae8637233e0c9a9ecc5f906094f5e0ae80c2a7ab0574185833ea7a7154c0c78750a7a3127c28350738b7a16ec24350258c721afc8399024a6671504999456f8a9e15ba8d7c15d235d4f3e7928f2b08223c42925c2b52126171492553cd820617046ca82d7022e49342f553cb85ae3faa5ddc5bf0bcd192e5dd864b077546be8d780c2a7930b7c0e9425184a20a729e3c4f109f6061a9e2c5bf05ba4f0e0829141022e00ec9e0c3a921954ad630f85709b7f4ad46df53bf8b5a179a9dec5bf086d47c61e791f0a7771544056913c9ca3) (ReplayFast.packedGroup 6 0x2ff46bb8d0904c92ff6308883b0f3e22bc4548c4b2186222c240802706a60d5c65f8291050e34d4a5a8cf68f3f20ec4548c4b21860d4c1ab85cf26aa21e43cf861107da1efc455888b0f22227465f8093076a0a44654479f87e211bc24085b1004e0d646bb826700d60b8c176945b0f3e2ff42118f9897fb0d4c1aa83571ef634847ae8e171cea01cc1e5802f093a080c28d836717fa1b026bbc35506b23bec2118ef89a970d541ac8de70846379269ac35506b235ec2118d769a2b175467b4d0985ae33562e085ea989720ec4184bf98122119a41dc02706a600541ac860f105703dc3b046a18692026c3508dd6902b4d6c6eb46a19cc2080c67344d7902a135c94786a110611a1669a8d1489af1a8426b834906a60d646fa8f111e4a3cac24e80370b0a10442d390710e961a0434281b11f25205630783491bae026c753820f0c163b6a350c4d7049a1a84139827904f63c1430793e11ea51a8626b824d069237d43508dff022a36ba350c34909ae37d43078e2304fa4dba26bc34909ae09bc13690c31a95135e26b81b10692026c00e846f08ee375c0dc8ed906820ec47e291a28d0b127496344d79e920d241aa83591bae3b4475f849d18964b1c76c86770d3e335414982951c72072424242b18b820ac20a0c2950282335226ac5ef11f50d2604d81ff08de00547de41418d421a14353409b86a63ad404d83571d91026e04d883b102a34244158481004e11bc00a83551f9e3ef45d981b10396089410d8ea702821b043618fcd0c820d2482d82e305ca099c74243499ce639e47368bf91cf505061e5803121ca3d641b1409ba1862054684801509aa2ecc0a0883b10560f2c018835306aa0d2404d8e6506c5026e03986cb0c9a026c6b4434980e600c41a4835506b23d347a18d8d1c9a135c065816121c120ee40a848f1076073c76c4d09902a0d4c1aa8edb1a1220ec0e78e649a13145c41583cb00623ff2456c6df077520ee45688149057205423780151f9e342403588150382072c4158d9b06861e0441d8e969b3711bc82c8ce69a1320540e78cf986a60d547324c979e860e547a848159a123e7c40a8f93192e4cbc67c4c9780460d4c00a835503a2027c68e48159f3e3d241a9835706b2205470c8df5079604549b2888a902b34247a48c97072a3e7c1c8801d002a0d5c40a8f8928363c8240acd090722007400a8ff31e9212740188d090722120400e846f002a21b433f86c921ca01b46cd811505be16c440a4d9b9f3e3a5a64bcf491f3e34241c88481004e007400a835506b23df47098f1900da04540d882d303a2366c1328f7f0826325c77b4f9f9a120d4c1aa8e651a123d24240802706aa375c75f849d006e3e4c0d881c902f238e433b804f09761a0c0cd8293052a09947424f9387223e2e00e801500d93d661a9835506b23d641ca8f9308223e7a1ffc45908ae0ffa7a4c3531d6936b624e92369a133e2c7a48dd7004e008c00a80f7102a20c46d6809f06a60d5c7b086111a1136b6146828b1b593e2e7a4835306ae4cbc3058f609edf50f43c04d0986a60d5c6844f619f163dbc7b083cd1a293d267a4860f004e005444580f710294a3e08a88149ea73bac13d8f2a9e93375ca5b83531e724a3c36586810d8a1cd4a5f8f5506ae3d241a98f3917a2182c7a954bf86a63ce414d82870e3a3c1678281151b1952de41787b7062e0d143c054b585ae09929b7c1151a95430e013801501ed3dbe1e48f6e9f2f1dcc0fc4f6f879e34926c9c517079214d216ac5c105a920ee15d82c910764f2c43f4d818796339a456c46f002a3f3a436c49d02f121a62a8854f10cb205ca59888290c33ad41e48ec890bf401c1b248298c4e17aa353c4bb0d4d20561a983591b263dbc6d684131f2d203e31386128fbf025405f47b18a624dba3d5c32b065a203a3c0c7810f5621b43b988150f0202b43d8886902b2047c06086510cca04cc07488288f572194430479f8fbe22b426e88ae8ee7217c3b9879f0f55349e26e88fa8f5335cc6c0479fa7f21204149802704ca442c1a387cb0f3e11bc00a8fcf0f523efc3e6945b09ba0d143078d17822a353245dc63511751eae3b987ab10bd22ee057854f09ba430a453c2a903591eaea5587aa8ee71dcc42f47f78c7620fa3b9c7732966008c00a93f9013e4e74237847d06a60d5c1ac854b114e1fec40287ff296e1fda453c35306ae0d640488d171176229c44b88ad076a52d268bc09102b2345c29988931106047c05780c10ca2199409b831b105d345e1a983591a2e349c699888a9a4f0d4c68b83571a4e0d6469988ab076a22723b9d39d0ee60d14237802308fa005404e831f0c2207ec7de8fb290e31eac31d87c28de343e4378872a90cb024c3d8485fa9662194438878110c2008c1a9801506ae0fc43d8809f10da21a442f8093076a0d7468854bd8816348aa5dc0af07960f3c87c902f0add52e632b80bea96f0ed404994b59a4634942058d1090e321c43c094b310ca02bc43687b110c205641da80c321a643e2a59c56506aa0d5c05d83eaa9630d541ac8a7c9e2b02ec78a54af8796222aa56c46908ea13b473845938b26100a70dc2d721d929d64e18a75139d32fe65f8e1aa9570b441a354a998fa45ec87b4ded9bda0a346c04ded9bda354413b8d3e9bdb09d41478deca94f00f486554a58c0a18caa51c58f0811)))) (q (q (q (ReplayFast.packedGroup 6 0x1dd41ea8655013607fc1aa802306a600541ab83f310ea02842808f610ef3182c2f7477590ee0fbc41a8874890b0ae41aa86551f160d241f88835076217b43ee8db70b821212335d11d21a61afa237c6bf22461d421acc5a10592467a1aad4b106b20d547d8888a86b30d543db83550f121954011801506b2027c04d80911a550d561aa87790cd60d5423784810b621dd23bcc35306ae3ac23bac35706b23b1c1ab84111d9d0d5641a865506a60d5499787750ef2151c1da87c7100a025c1f8857b1a3a21f23bcc83507de1eec32a835306aa1dd42a387fb012e0fc42bd8d1d10ed1dd632a835306ae3d823b9c5f90642423a335c655105e1e74335863711561ffc3df811f06322fe43c8476b823e0c64a36466b8cd6214c9fa87808e4b3e446948f63079a3462358c2b9068d19ae3cb866b0ed61ac43b946258b6a18943af46b1824217cc22b83290f3a0d541ac888b0f1205643bc877507e2225c39286b102961d7c07c8433111d1dd6445865506aa0d6443a94b1111e0fdca2a47738cd61eda3b5c66b0f2e17cc22b83290f3a0d541ac888329660fbc1f68817112e21d42a8863509b61f347e9466b906a008c17180270ed6049c3cb812108ae0ca400e83ef0ee60cbc9fc80bd273a055c07c878d22424b7c38d87750fd219ac18991b88f1b1e3440c815901261c523b9c023002a027c1f883ef06a60d643c0830d0ee652c43d2878d10ee2284049835d07ee344a3d2c65522421c6c33592e901351dce090889d27de1e423b5c7970be6115c194879d0f7e1dac3b9882b0f4a4b7c3dd83ef07da1f2c3d9863509b615447e9476b8f3a18dc3cb94b10f861d7c38d86bd0caa026c9ea876a8e4b18d41aa835910d21c943e6c5b50b6e1fdc44747978f2e20d444947979156008c1a98015106220141f88797014221f4449809506ba337a3cec899115e20ec1f8887f06ba1e7432a802306a600543e6809f25d520fe208916c9077226441ac65508de008c23e835306ae026c0ff854b228a3d8234bc6350d2d20ce1e680c090631954417c1ff01351a1e828868690570d541ac85b50b6e21c240fc2bd25f51fb62a7936c8f273a3c74983c91d35195699786548ec33c3c20b840b1e5119c60a681168893112421180cd0b0a50741fe46558f2619543b08671111620ec45587ed0f220fb4049889d076a21ea3f6c879087e22bca1e8781062e20c2338c6550f26222c30886708ec31efc32ac7930caa1d8445b8793087a1fb43ce88990ce2024c3058d4a8fdb19543b0879308761fb420c943d004e11bc00a8fcf01ee01ac98b8cd28fdb1e4c32a8761287a1e040138353002a0d6468183171056182c338882e8ec3009c1a983592516183c3b047ab86e644723c2c6390ae11de605780ad10c919c61a9835506b219c442288a9079a22c4689467186aa0d6441987ed079634b42118d1e8cab1e4c3c28779049a0fb432a86710f561e443cb878d076a22a45dc83cf0c161fb2338c79306a60d6443d86711146207c44e47ab86a60d6404988b70f7e183c45a46718f261de41a9835710f60ed44558d4b0c1e182c41d8cbf04e620d232ac4590f12224c3db888b1106056408f843d015e22646ca883f065603f432a86708f0b1e4c3c288750876222a3c2c7930f561e4421d8784977322a41ab835907ee105c7c348b18846343a454c35306aa0d5c1ac8d06908b0f3c1e4887a90670d4c1aa83591ece108c7ad47ab8f2622c43c9809310f605644548779049a0d4c1ac8833023e1eac43c881f87ee352c689860b079234ca3d5c459087e10ec457889d1b2a52cc42287ab103e03f438a48a98f2622a4458c7b308761efa454c09310f60ed4419487b86aa0d5c1ac8d1b0846348a3cfc11f076a2ee48bb4793a9621f0c454879f10f61e4c447809306ba22c245ad0c30ec122c61a983591a26430c2078ca68f3f0fc445a8793111e1e7c1f688a08f3f056404980af0182193c37788b1076a43e23bcd4b10ef21e7c3e14cbd9e9e102c79f479f8ef21e7c45b4c4b815e195245bc35306ae0d643df87b70f8e10ec21e83f70f661f341f883ed287a1dac3e587bb0f020ed431c8f5f2976348a419c8ab087621f23f6c35506ae0d647c284231ef11de63f68833087a1e7c3bc883b11151de63f68833087e10f42e7879f116e32f441780930ef122de18b878106861204013846f002a03dc2d882d104ca37b241dc83b18960f2c68148338fda52c41a9835706b2223c45888a926aa21ec1f687931142024c1da94bd1a211fb6a58879f0fda22dc4548cc110663dba660c02706a600546608cd101ee361a419c31710651fb63cf802706a600541ac8d211a6a1e0418b83190fd9352e1a983591a5f34bc689840d1a311fb641880f70fda1d8430582349a6b12040138015068635dc07b8d3505a2099269acd350516352a6bbd43d11f534863cf8d211895334e1aa835919a534866818cd1295e20ea669cd890846362a668c027002a0d64660840b01ee362a660c35306b2103c20c8f36997b008c23e835306b232f42118cc11a26450c0ff831904021dcc0fc8cd2997b008c23e835306aa343c65e9143040207fc18c8f9719a1341e7af84231ead340e1a9835506b23cdc2118f3298970d541ac8d030846341a5fec1351a0920ee1aa835706b23d042118f468f3f52c4307883b0f3e22bc4548481004e) (ReplayFast.packedGroup 6 0x6c3e04299847208546af401b80361e9c11c816704f2373211cc16d02d6426400d87ad0f761e9c184939d0f5d006e1aa801a842b009400980f681f303a43c7401b803605b40b590990042004c1a287710f461efa00dc3450f0e05b40b590990042004c1aa809d0532006c1aa82b10f861e1c10a811f08ae03940ac80ad02da05ac84c832d01f219140a582390d661a7435787ef1a0a0ce480f8619052a1d4207cc16d02d203e417387ef055e0ae419c86bb0cd21ff497e87ea85cf03e4241802501fa20041f8840907de4bd421942158042004c0ff809d04290ac63e187870042004c1aa809d0562200c10ac15901ca02b40b3816b012232c410a42b182da05ac84c82998f2e1fc211cc0e5015a0cb40b681690c8a052c359869d1a0a0ce430c8637057208e4158885b03ae202200dc7c30f0e0a6400d88b902da03940ac80ad02d64264196863921e61acc612903120920b9c322811d10ad0b9e072855102da05a419680f9056e16cc39182e702da05ac84c8856803705b40b482991bd60ccc07287c30f0e0564056816b21320cb411b801b0042115c08f91910f96154431c90f30d6e1aec359874f029603e415782b7057216cc2e087230be6216c42a9357109a0fb497347cb82da05a43e58d05067218dc15c82b111791f2e0b6816b2132216407286b30d56441c1aa880685331f0c3c387cb0a620a6445c910d01c90a663e5853101ca1f0c3c3910d108e047c22b878702b24cac44a809305311f2e3c3816702d61f2c99582331a16201a3e5c7c30f9a04743e547cd82da05ac84c885910ae047c3e5c1590f0e43cc35d86690f0e059c0b5932b0466342c8dc87f48f870d540b6816b2132212c0108013013a1f0c3f94787868a1e1c186831306aa1fca3c3c16d02d642641a2884b06aa1e1a173c2e70f810a6607280ad065a05b40b48cc919e20a6489f47c781261fd23e1c3130f2d1f060b68e808f7f02743cb46b581161ad23dec4dd0ae11eee3dd87bd0fe20c6c3d647bd861e0c443d047bb8fd6209418987a68f6f04149de47b3a7b20c923d2c0af235d1e8e3bf877d061a1da23cfce451e5a06d46fc402382ba008a3c3c7870f420c343f8478786160c643d64767815e1e323afc2cd09ba009a337c16702d608cc183866f0f32229443787c9015e057404980c12222193c30c86ef07b20ed445c466f82ce05ac33782328e3705743f6466f860e0c84337878b0f2a1da43bf877d06ae4b14879466f8cde024c0ac871b10c6214431c8e008e37153c057946b018221ac89c864e8cdf1ee43e287af0a9e02bc1da815d249e43ca336d31d1de9039607291bd02d245ec0b5903f0486029c31691890cde053c314815302da05ac18288810f6a213c3c3883d07e6116c08e81590cda2234378c3a9086d19b60b6816b060a213c194888701fa19b438d875f112119be072816902d640fc241932b004a059c20486f11f664c7433788028de3059c238847f02d6152c308822a8cdf115c23880e502d245ec0b5903f237a18a4121814f090636a40b683050c5a46240a980a70a9a10d4378876707ee3b1c1da88410f1621443dc832b01fa056408e866f0ebd1d9e99587bd0f1e210c44d809302b203f43cf46f190aa1f04459889f0be6039e1da86f081cb039430880e70fce1d9c3cec16702d63eca098c2790261039607280e70fce1d9c3cbc16702d6464a072c0e70fce0394409831510151d9e9ff80e7a656039a35ac5312639039e07385472639167633286b506710cf62a3932b2639039e3d1819501ce20420cac16d02d60c8484c40e781ca204c405831702b6208431c80e7067a1aec33487091035039e072881302d20b2415d882327962032072c16d02d20394a4e880c81cb3efc07380e50f2e20440b6816702d6208c0ca880b049e0afc7788ee51cd2377c30683230b3a3bba2cfd4591ca1167610287e6832b1e5c408816d02ce0b6440587d1049e4e743f381711b91039607280e78f2e204440583110f4503963d1834701ca202c3cb881102da0b4416c880d0fa2093c07381710fce0c8c08a8d7281cf05b40b381151a7d03963ce88231016167c2ce879710221d9c0b6816702d205ac07180e50522039c13e82891bc236fc6da8ddf06460b4416c87e7101a06543e8479d82da059c405879d052209f414482dd1bbd1e764058797102205b4012816702d2004c07b82dd279620341278d3f050e35c23cbc16d02d60c7c84c47918abe092a3c6c637235d1e262df9141020a0b7408b803b21951c0e1b986ef0e060f6c30f929e8f03159498c47758986072483e476f806a12648fc46a98aee4f7a350cdd7081e375232ac4b9092206d42734643893a123c6ec4481806a120226bc5bd099d121601a80cb0903190c1b2447d9f5e3ab2005c4bb001511de13d91d886af056c0ac877e86ab4cac99b4349802a054c05a80b9018a045a04dcce31d620f3c76640278c724872011d27b268d007624c8364802b008c240802704ca0d542e7865509ae007400a82df1dd5007600e802308ee06b404d8f8b076219541a4937a86a73ee41a9409b80461f543b7801506aa173c32a94b10fc2026c26b91790d521f7432b87de86a71ae419c402386aa0b5c00a86551d2d005632a882f090a0d541ab835307220fcc32a802308fa0054a5981f901421a821abc50119f20d4e24282b900d6)) (q (ReplayFast.packedGroup 6 0x124c28c85a90e8a3f3434f8008804317441cc83610d8e1b0c39386411f91004e0908777024203e400d802102d6004c0eb87eb067a209c18f82990f4e02740488cca867b0cf431c83ef106d0cf63f580e5015a006c183885b0f4d075e090833d106e006c19188270f4e075c416412182420fbc07c42eb996e33fc13d8cee84b70a446b841d78c72006c18380e50126444a0cac5bf0bd504c61058e2882431fa4098879902421e6c0ca81d70eda516433741d7832a04c43cc81210f361fa40b6816703ae01ac08a93270f05075e0e88195826204842388479032a324c0358506832b059c0b4859f0ed9048609887e901ca05b46ca877b024211fc0c781d705be1db2098c16d02d20bac0ca81311092424c16987e528b21f7c3b2413186ae0bac3f480f900360c1c072816d02d204c484982b905a6516412d87d70fc6057419c855107da1ae43ec87372691096e0b6825b0fce04542d094808cdf05b40b384dd1a2d04c61ab87e905d604c21abc0f922160fb49d64195832a1fa40728121031e0d5c23f81d705b21f6a23fc12102da059c23f4357832a1fa400d932b06ae025404983230f4106563f482eb052604c60ca806b02610d5e0b681671966336413d8cec832b0b844f281d682631fa4090819505d611e4238850701ca02b43f4801b060e08dc0b6816726620ae408a8d4d02620574878833885d71fa40b6816702d23efc6ca812105d60b7c9e481d709a20d5c23fc2951d160a1c6e4435781ca20e4812884685d71fa47df812102da36540cac0e5015a006c1838357031e20e4423815d05d615440ca91730e86470410587ee86af0394056801b060e1f5c3f1815d05d615440ca91730e86470410587ce824305b40b3816902410bae16382bb0fa5085631c91ae83af05b40b381359d3a372c13d8e7e826321cc42e84db10dd04867168db304f638fa07cc0e5026219bc07c801b060e04d4191831f0f421eb409087c4826b03e43dc80e5026202b433780f90aa2006c18387af0c724eac8e08d050d761bdc87583cd0f6904c63b480f98cde04c410a878b0efa075c3b8811d00360c1c19183570efe1ddc31c833f01f204d20ebc11d01ca006c18381d715d61a6435682eb0be61e5210ac66f026208540108013013a056407280ad0d6a0304327865120621994824856908e211fc14c854b0f3a1fc438487fc8d6b02443e3421580360c8c337816d02ce00840098195104e085435a8d5b1a7a09eca40860d10e11ad60748866832b0394056855100360c1c0ca466d9ade356c13d8d3c832b4eac35a91c082630654072866f0f6202b42a8801b060e0084009809d02620c7c3f993ab238214c4049866c826319bc3d8815901ca02b400d8307012244cc8e086510cca0084009809d00360c1c0b6816702d60c7c9ec81190262209a3d8c01b060e03940b3802102d6004c190831f013a1dc43bf87b1221919be3fc87990f920564452801b060e03940b38021002619bc04e8807012244cc3278fb920621ae457581d710b20c7c4378215106e0ce46598285194519be3fc801b06461844995866f11291fe6010801310ea21dc009847107e20db4010809d08fe00841e2816702d63ecc336809b0ff20ed440148778c22006a43ac54710e3027c98e4131996604c466c486d850e23ea435c05f1dfd21a627d84f1090d2196049873c90c70b240ae802690b702448884857810e14b40fc4855815e057404a912f076a030430c91370c9d214e701827d1bc102e605c802890a3047c18d91b8909f183c2c5884da59641da425c07b24dd13ae86a934889d313ac22e84e8898b13149db4015802a46fa422c0152959210e00a917e870300541c040c5802a0312420c015173920f600a933290770054a1a4835802a39c2418c015275d20be00a9390905700549e34825802a4e52411c01520e5208600a911e90370054a034819802a500240bc0152231204e00a933a8abb00542ae4811802a499a406c01522e1202e00a9066901300548af4805802a428a400c01521291ffe00a8fb68ff7005482147f7802a40520c3c015030d041e00a810682030054080410b802a042a014c0150051121e00a84868feb136c8da47e784b61fa40b381691ca237749bd841b0fcd096e12d87648fcf045469e476582ce05a47288765022a1f9a3b2c16702d2394408a8d5284b7059c0b4937b0fbe1fa4072816d04b6063c3b2816d02ce37646e4900b1bb91d9601981b51d0e1d94770425b81ca05b40b3816902d636cc71d8e2d1c5638fc01985830192323c2e884770e8a075c12d47df81c61fa40b681670fbe35340da87eda8ce37223f4c60f00351f9e69e81b51ad51f8601984778b0611da3efc16d02ce05a43ef8dbb04f2390a3efc16d02ce05a414892aa8fbb13fca21415182a218ca3c2c5510f091f561838dec8fa300fca41466d82ce19b23e6c63120551f2e31a93568f870f2ca17425182ba4eea07dc0fb04a11f0605793d689074a8424147bf806e21b23ddc4c924791e8e0178bd68f2f12749b5478f892248fa3c3c15d268d1c8e0e094088d5f16ec9df45db8746176a34ec015046e03946d245b385723ed2288d32d2611120e293931286ab0cac8c642e782b64bf2158c50125d90a66072882503ae1faa090c1210a2108e60ae864f1f7240c435c87510c320c9a100cccb040232ca00dc2390532) (ReplayFast.packedGroup 6 0x225644a82bb162538662c784349c2f14042a3888086d70dac2f64e15942e4dc44fb4e13864207f2702c16503662fba701cc3f079e2e9a4c9c01f024a49624bac993058a25d2699ce31036e3aa2690c3991d0d22460458891250a04b2422c47b0a5634cc3194109908a15f42aa8d20804b00940844dff87321e0a6f6ca4914b60b245174c939c0e1eda417c82f0c6520162a18805030e446a42ec501192622046f3818d02ca150c29e885d11192ad655a92c89bcf45540e948af915e18ca6f2c82520811fb607187ec81c3162c0704d479a8e0e4c6984de382d2189c2e48f689b8b208c65485ff0c65293e1658da3149d0bc617882629b7f46041704085810a0f0a6dbcd3d036a354a6dacdcd0e423a7a6d7c2f124f936a60c78a289b4b4f7c8f54da3858e0b3447d4d9b8c6e0cea660c627198136360c681a9165f05945974b29898a2ca204ec09d1bd5259643c909e86170c4c4b34303880e3b5a15bc30b06322592091c30302461fcc17f41df83be04b2083c333020e00a40ab80db056d362e76b8adc9b1318dc7004d7393fa35cc54d4439887242242434d87806a32726c1c1b31ca935f62ad93609af74dd46594d0b9b9e3aec13d8e8293cb0cc40ab479b93ca1e6a498c01b002a184a496c93b125a0b0c4984cc380be04141c742079a16330c103820d1b8935de143925e9ae7063c5854d71820200a47eb8116869b14ac0fb400b869a002a67ec20d19f9352e107821119e534066a58d0093cf276c4f982bb13cd313619882f718990db6256836c9a9b2e9c61f821117dd352e1e68f349a733c1c67983cf1e01043e199810f0b96055c17e86329a6b37ac55ad3fb23011e6e3cd88fb059a2ad2699c4bf0b9933866748cdf072a3382696cd5f05223ab2100d193040208341038dbc9a3f07fc8988d1e9a531d646e68cdd04223aaa690c0152531347e6079195174d3476247848b1d71346e01a8d3c9a33125c9b34d1799b251e47444d118b924452687c153022d21a681b812c854f054c15382488bfb00e403645fb8bfa17ec4344d0da12e46b22eec6350bb9341e24c849d1d8238a2682c07d07d5340e2618de299f3524c2a5486f893e21ba678c4a520b1334e31685ea99a3523c7fc4ccb89824222458c3310c6640744584cc98c5e055421b4cc18a5e20ea65bcfff28c532a641185e685ab074c02a81d30bda18bc16a42f58a560bd2626c15717e7035c3f94bd7895e17ba5dcc82324110bd617a81f6973b163c83a4b2990d60e32586d3df0b6211a42e64b01854a18ca538c6090c6527662e48632917b189c17882b291730cd4122824700b222ca45bc059035920c600b8830916b37ec6ef827d1a8122ce59781ac916317ec2434831801a20c2457d11b0b8e121a3f3cd7d0fce29c471148ab88f607ea454c8a91c0a0e5c70648a987320e4c70a48a79e623e82452cb291b45228e6538caf079232a2450c4c5071517262e485c5090d158e11b80e50bc2158c00a489f8a5218ca44ecdab1ed9226e2f086329133405c53e48979c42382c1ca8e12909700e442546078c0e18ca32fc65f08d640ca44acb01057e2cf23ecc05f0fb1224e03f80bc912318c42be488f911e3cec1cb8f32911f0e4c1cc8f44911b208c2f4488b812e025446248878122261a441c06b20ad220695691ba84b3174c246825890ff132c453487d831a059457782ab2926121a418c019106121ee78482911b0521762a186a90bfe217243cc8230ff521de9ef848690eb044c98a48738522343207cc07f01f121c61448e0290df50ac28342d58a02418c16a930290cf4c54050485d965e121a42cc5ed0bde129c411482d81a600a23f6c82d0fd9214e673839719c1212614282891bb907ce12e81f30051211e6ee8f231dc520e616188fa906f3a9c6738edd1db603cc768482d85225202413c49b006647fa40bd1a51d35201e0858432813300bc04c48038e1e110a3fec2110a2e40223fcc2c316191fce57782648fe33fac9e584bf0a191fbe6668326847308e43e047eb85fa07f23f4c28b051a35ba3f3cd7d052209e477e47e584fe09b474047e3824a1f7e09180288fb717ac2dd82648fb310bc8ad47d798fa40d4a4447d38aa24d2211cc2c1031e08e227dc3330206055a278c2d70b8217b42f584f109f6141400a87fb0abe0d5a3e7c2df0b824f2c0e485ec8f531ea44298d428f9315ec24f938e8f8f0bb481e47c5820a045a3dcc69d0495165e06f859717451ed62468fba8f63127493547afa1264b2420347ad893242ca3d3c29127191e766748cdf072a4c14670479b93ca275447d82c313b116760ad830d22964282173c15b062e16741734799904617aa397c48d0b4e1cbc273479580aa0724880478b88ea11b4285450988da14223c1c49918991dfe2c1829524323f548e2477d8432413a3bdc4750b611dde01b849d07260d923b8c211079e04f23b6c29304c51da61e48205072a04f23b2c20b23e11c2610287288dd7130c28546b5806a412a356c34505c11a7e21190108d33126c13d935c8cdf0b345f945a9831a4f2a2cfc01700d911fe23d846d0a950f46006922686d716f42dd862d102e46ea1abc2d70b824f2c2f684c322050cf61b58369001a11a41c54299823e0ed41e886eb0dde1c4c1ec861d08a9075e2b2833528c9048669c82031cf903e604192b6813b4acc8c040098b06))) (q (q (ReplayFast.packedGroup 6 0x12fca5249739212232418689028217265c59a8b6f16b62a7c4b9890e811302240854fd18ba24d7a646c417081632327e4d28721150bee0ab82fb1e0d1c6e4da898b11921c6c4d64fc58f2e126c2488f729f6309849f982631e1a0f9c5154fad80322ec270ad4131fd20b82691c105086a189c31688ae8e2b0cb438a4a75812602fa36ac98b136a232401189ac8d4f1b5435349e593ca0992181c3030f51293e5278a7496ab104c1e483cf1a4514d67d6853492eb25d45aa82c905762c724bacb55160a0afc5a9492d92ea24b2337c66f1c2925ee00b925092eb25d416682c112f524767d8891c9f7b10fc5724fbba41a3e9a5aac8fb15a20b0c55c4187830e184a58fcb1f05762d52585cb0b16620b0c5b14b5d8b923faa530ca3114ce238c5308a4b06b2297a55bcb3116b624345b18b5d06b22b6222fd2a908bd225644a88fb156e0b0c5654cfd95ee33f265bd2e1196d3ede069927c9f6b222c8324fb1812226aa445c88b25b5227e44f808891ab0f840ab4887910e241237ac6f5223922fe45f893501222352682c0771a093ebe1e7803120893eb67fa83629f4302148374e19a62a027a665c761279d20ee6658487107638627aac58f08053d367aa8f3908223d32739cda3013d21864308eda9b4701f40f7852e94c7156c42149db9b4627cc4ed82c9140d25ce31c8972948f238c530894914c6297c5188a4702b239ca436c5d510d93e7e1f583f29f333e6404b809511913e664d18091123110e608288af087218b4a1d937e9f2f33cc47d49eb93d627dc15d89de8fb31f641f54f37820a460484481ac82d705ac7c948cf919e236a6d1cda3167a0b2c5654a4f9b46293c5164cf39f5a33cc79b8eac9b8f4a1c24342b58b920ad245fc097012a22fa6a5c5650176092a67ec9e3090d1f7e2618fd0826333140988dc68b5716ac3ef8cfd1bf1200e36385d1100516ae3ef8d4b28b916962d584610b493e4e2ef87fa8863136c76c405d9fd22c24218843309960172086d453034e4acc0d4810d211137be1388dc890f721ec6f74f37850e3732783cf0d04cd33ce7d68e8c8fbf33cc6f782111e0d0bfe17f830103e21f7a658c74f0f9507a60f485c8840f32c41034e0b9c22382c2068e088fab105c2068f368f531f543d44f918bfe27627c5c56526493e26145829a9f0f21247c2cf1911f53d166af8ead04fa3a02454cf451a79133e2ab84ce912f22a444b4d918c5e17a26a3cc5305ee08aa452cd470fcd228e45188a5079a0f3c6c84f7f88f60f027a3cd631e8e3b127bec9910b1a279606d80d713ca098a424c8491b9635741488e9c9ef73bd42e893869ef3227c1e34f6385163d8a7b7c04f1edb12e40ce4f698a6e026a7b3cfb305da34a27b1c2791d013d7648c8b8516823cb60118b7a81373cb404d4f5b9b9a2bec74f4f5990364a625ebc03d21622f5c8134f579d2e3a3c7a9c4191ab9227e292889e9e4b07fc7924f519ac63b141478ea09e233c447a7c0350062328a424c8491a7a3d261438d6e9e8f0a446e84f45851e3772544c65509222a223f6c7ed1bb13d0e0da8e3e9e835014459447788ee38b2303c7fb0c0e006a696cd2d1b993cfe58982669e3714ac293889a9e273e049bc4cf98522479a3f6cd6b05223b8225ad053096a19b63f6866c8ae733e42f344398ae610e2785cf0b1e260e4c78d488d8a922232785c39707323c2a3f0c0370fc13cee1ee91e324fd276619989d89e5b3cb489a8cea9e5b0f247964f35a0ea3b5a796c3cd19bd315675a8ce7079e3b6a3b7cf2d1d6e3b846b5876f1d0d09a617b8c5504d13cce868906d1e293c2601b8f089e5b06dc7168e331aa61dbc71f4d8788e611ac2854ca78062361a3f0c02f0066329a25ac7e10e420d9c6ee84b51b913cae9be8dda9e4b215c7d9450988ea1422791cd53081e38da790c49f0a1611cc9bc4f019e023ada78cc5b3267e3a642e88e9c9e23337c0168d609e1f33a46ec820d1d513c260188cb2980b37346028e9e9e0b26a426e89aa99f3129c67c4f019c6606d46e74eff970e282426e8b849dfb056445d4efb88d250aa410c5c910413be674791271b953bde7538edd051e35a277acebb1d9e0f2c6764d819d92360475a4ef19d26336c1e58e8e83e705ac0f944f1866613c23bfc2890efd216e18c885a9dd7040c980400984ee00221acc43d06b11216209848492870fc4a5042b792860c5415b4bf382aa2fca3ebc4cd0fad1c2624b87088edf10743b747f58c6a1fd23c4d10b0f11210e8de8842870311ac1c0476580621d923ffc0130ffd38167028c1e85e31654178465f8432197a772c03723553b361d290cc8f770eaca1b405f80be1eea763c46b078e007c23684089d870bb4236821708d64c840fd4ec1802600a2742c5430a7a004c2434b2f831a2cba5fec15917f939f620a91f69cf718b4a1c4e798c6a43625fcc31917f139d610890088d230d3c3484e738622442206ec0dd281d3616145828d1b0939c66e78eb90422337a736cd3d1ada08446514e699c7a3b0c34f8ed48cdf19bc58282c516a5395675a8d691bae1e9c76e4e45a40a08ba721cebb1b9e0a446b047e19d763a0c6e787e11ac138e601c809f0b3f003c2cf40e18b1a0382686cd0d0a1938a67148e390592368c5064e3993ea0b2c5a44e2993ba368c5664e21845e07f4589c22f05da08d2410d2e51041) (ReplayFast.packedGroup 6 0x4d0c45749d796422922189cd0720710c3e189830f13ae24a287dcb0d0c654066256901894770b1c15e8a3a8ef711a43bd50f981060bdc4558f069f47163406d4f73a95241227b8cfa321f23dcc2498f70a1f3122c2468f74a1e34ca44c34ff5892614e47fa8feca1c32c844a38a49862e2922590c3150636261a55ec2bb05922c8241cc839157934567b08d150e49436615782b30996440a436cf6119ee1c944368cbea1ab46a474d4a4394860c444a24f3d9a023cf24bec97d061542ce24690b2a19b34646ed848b1bb1430e589920f1c4142fe26d92b4a16717442d1426982ae3c3413450b19d72497c6ed40099d76397474180091d7142a6a3b80851f95335e1028cd69ed33da47d950a18226423e01c8e18a0f73da41184da39b4607bc11846438c86373c2488eb69133460444c421b8c16086a139c2731ab516c625385b0a0a7328c676827d19b13d8e6af8f631b991fce84787f29ebb3ad492f8dd6925f0ec4305892e89af15dc26b8e84925f24bc16e88930d5e179c2de8e85057204546e183ed0146453c7e48f5d0c22414a2d8c47f0b6124be30583f10437184410d430f86360c3c497487d90fa2d72449c61111253e862a38c2a9127182c4494d498816352279dc15d27512ee678c88fd11f5224e1f8889290fb21f468848938436004c44983b1185617ba449c5450a7e2ee211ec23d1125385e2a0887881130224219488d8a82223243dc1b710f5354629b8fa084d3020c1344d4d87523cea42ece1710b900261048008834f01640d34d1f9a3e35321c0c013070120b62938d5082db05b44164965a6a6259216ac50105a91e761c8879c9e27056485f4cc18c5a3302422c527108921f60b6887c9c3f1064848483d803620f2699cd331d1936be3148dae914f0ae44534089829a054c04449d7862227024bec31b056e0c3c4be48e581262392495c4171c3d00862468417004110be2178156860718dc3b5421b843601ac7898303234204542a4ccf31f090c0e1a28302862724ac4de831313ad0c0e10d830323d2370c7e44303868a086c03590fb0a9221c43d480a305c2040c15283ed23d21bc48a7830320a63d72671cddd1d5a08346764abf99c638fa06dc26504c6036c837430b856e2afc1858a2ca07702445184fc992da28d457a8ae315a22bcc31c876a9e2f02544614dfb9e2e215a6c2d2d31e0d354612092e09a8701a44334d41833e4b2243dc5d30f6921c643d85498a9235044388d429a830a0c1408d5090f721ec6c28dfb051e35026c7c06900ca00a247ed0a120f51526142827f050e363a10dc34504350b1616682c511f9086e61585490a82004c1f683c11f9201ac6798227043640ec8584fc9a152181461588fb00d6307c7e450b1822e01a440950a9985615248548cf300d61e6c81d90eca1531814615806b2151011e0239288a15323ec3cd83331f933f2478c50a39d1a3a7413b8e7ea143427c6b782811d59427e14182891abd41ee7468e9d051e357280fcf0d04c13f660ac809320f53f0e7e182629f8b147c1988fd902463f0e19982a529253e4602a80f49f0304bc67644c796123c542634ce39aa60a446d9407183c21cfc0388ce2985747a40854c079f8633a20d3c23d034d06860d0880c8f9b0354403410ba73a004c085849f03a2301c2f287cd05c23e047c84c0798560e44308810b03a2143c2f1859f26a62ecc8068c07294930ae3088fc48d3f0594615869f18653f1608581d11f8a0b5c2f18bb3022a370c1d8878b26a62b743d48263066252927e2c10b03a2127c0098f8105c21724199929329493ce680f82e0992f0ccc8ea488f911e325c79c4e11974611d45d84e0d89ba11323cbcfc50f2e38442468e0ca12f004c01480f920b51e068bd8780a12b013c6e8500b9b86402a847c33104c1402e8058e54a08f079c82d4781a08e1e02845c05707524e0a839c1151b85402e3368fe311f6174475d91431bb93f8e75b8d6b1dc21e0c7434f7b941e1e944fb48af96de13745b8410b82163994009810b0a82152484586d5984e30dc1cc8c3a8217004c839810b0daa4a949ce8531211d1b560858631022601a470c939d0c1618440859339022a0fb415c8dc30daa3d74825900b1ef5042e7f188af273a14c41f981152092042a7f1c013273a15042a4806b0c0a27641704f7ba0963f8c6c08ef51ef604bc8548cdea0e715042a49072915f0ea402b85410a92425c84a806d0b3e00f401c8611180e22ba84bc057270542560e2939d0a62462c847c115021522be308801b115d422e02b83a9270622be30288af098a4802839c60b19512aee2db8abaa0e334f43908d60a02b434480a93fb08d24af2836c07f00b602f2833c5ff2769419678b9210a0b71a74121505988063b5a829d00b209532f649d809311b51f563ea8cbca09f163c8405035a06a0922825ccdd1d3e0f2c75150478a6e411a824d0d128063c52085c60b1b86042a822c2751ec63722560cac115960c344b450439aa604bc663502b950e0c245484b2795a22c9c188898aa03f17247115015a1a24fec3ff93a50485402e7f1828f1de9402634e82469a4741843178d2291f325bc04988f89fff0a8c15282fb02a2055a263d2b3034e131c02c83ea817302d405c4ff3959a26241888b2492ff0c244bf4fd59e1a51ba711d39305c1235693b88d49c3b38742088e229fa7)) (q (ReplayFast.packedGroup 6 0x25447946dd9ffe279236dc46d08d23eb45d146d78dae10646a446d79c12103c6a24575894217fc29e85750adf4f7c6e34485807a073c865444fa2f64c421fac11f21b50f5e6b184851d790e7678392d904cd04fe2bd9378827723044a6813b12a60fc44a3813f12aa0fbc4a58949073a0f5ca4a843b129e1e242df9413128a113c0ae83f487af0f5c1cec13b12a604fc4aa83ef12960fc44a3837106e6227a09fc949118204fc4a580af129a04ec4a983f1128e11041ae839d0ade525496e83731252253c8859181128a250431b82c3235d15be1ce80a3129a04ec4a983f1128e04fc4a584410f420f5c1b9894f020a3324844915d100a42a47b043d78dba196436b86ef118204fc4a580af0276254c88e893d27f24f5c4a2439d929a04ec4a983f1128e0d74460813f129602bc2208371073a1b5c37788ab07ad04fe09d83ef12a504ee4a688c10276251409f89550ade251c22088450f5515be2b783ed129515be09f895502762514460815d117620ca09fc8c1027625140ae894912a204fc4a383ed1296417c1d0c3b50c9e1bbc875413f827625142b488c107220fcc09f9025127a075ca098f72827f0e4409d8945027e134426f93971252501416f89410bde17b48f094990ade2c5a09dc94d129204ec2a7894b07da251c1ae8551127a187c30c8569127e1b6c4aa84db07411b6ea1e831f11210e8622083a10b421b6c3a985d8912302ec1f6832f05ba50f416d8631279a183c1d6878b206e27940eb8e0b1f2a366209dc13b112218d44a68949118215c439d87410db21bdc1d0894707da252c87588ab876a25421d0c35d08820e82448c4dd09b6224449448a5831a45ea42ec2df10b9224603589468f5742fc3c34717876a43aa379c35d0cd70fdc7b246318c1e17ba2b7c2bb127d113e460813f0c6651441978cc9127a25141b8866a87eb17c446083ef129625241fa8951076a113c6258716885343240dd413f8c6225542b78947027e10fc452894e827f22444a9855b127a15644a588c10c6225542b78947114a253c2da83730f561bcc37c87070cb210a409f905e914b22446f48952912318c44aa856f128e153431693490e821bdc460889125ae229493c46318ade22c41f980a3116215bc318862d07be252445585e70ae6478404d48ab8aca24f446088b112a6134481288aa8e0702bc82f87030c9d22c62b789470aae18b42bc85e723c2250c73248ab9f7e2512452d2c1129d227e3db894e8adf15bc1f889528adf25342b4862d25de15bc4a7843d07da252c99c894912a20ed4764483380d624a23a1c7430d76195c37b92a3018115be1d8895312aa18b446085ed05720b744a2863902ba1e1c35d86b90cae1bdc39b88c10a9a0fb44a58949015e0f64419856e9123252c2b2893d015a159449e855912a6153431683ed265a251c4a7934904761cec0c6874f0f960ae47f58941057e24fa422c2c9127d1fe61d38bdc8f0b0984131801f11551d865108da9137916660189165147116266508caf040a32722c3c7e1194d0abe99e8784839b334c70b41879d1e36b46e54177a11615f200bc017001e403a0aad19d1de5036631982a527e5014e0e881870a061404862857b2216004c27c84ef0ad2073c2c38177090e144c06c80530222072403391ed055e07346138d1f02aa183c646415592ea315c7d78bac80a713e400984ef090e140408b814d02a6055407f80530206019c01485cd108a227a06cd07520f2036408b41778af205dc2c7815503ba019c85a41778b0e140c28090c5039e061c2bc857b22160fbc27c81770c5e18ac0aa81dd00ce183c8f6859882ef11ec2bf8b37002606c49ef8aef1a2216240bb8761112a23ec21d8b1e82ef0c4c5c38b1d1ed229b4117853719ee32fc39282bb23ae05da2c4cb370b1222c4164881714da08bc29b8d1516b610fc5c04589887a1d8422087f88b0f140c28090c5039e15e41f79449002613e4277808b0b0e121c7dd812d27be163c5778ed70b1219b4458458991f622945b84587a41a3e9c23d808b025a045c08181cd8b9a1d6a0c3c5030a0243142bd801309f213bc0c38487039a073c2c48587011601ec7fd812d022e040c42241cd89f2004c2778187090e1404281857b039a0b4c2c4858700f621147fd88908b0f08b472d8a6c830f004c277857b09f2161c0c348b195ba10fc5784589846a34a4536458788f6140c2808579002613e427785870b124f7c458945102aa07740e7806701ee007c90681fd0402314c536511f922e02444cf511b8022006403648058aee201288cc5470215443602880bc886f0e1421b413382b2024c0995109a2f615949f84cb98df60fea652cced079e3aea439cca510e632e27aecdc31bae35a476e82911eb9441e59a90f18632265a521c4a902150bd617a84830c6525f615190f902ad0c2e15b897d14860c2a245c49309163b8272fc5191cbd11c62878d8708e2127c9a988232949142628491ea9c3b18a4309492b925638747055039896632a2388c4970e2241aa64bc32f290a325a7fac5f90c25341e3008fe0964341dc4bf492b9256382a560c0dd14f92926262838c896b3c4404d84b493fb026c4fe497f958243c418b897e911b006c25981868fd751d48f5452b8c162232285d1cf058e0af458241518106054429587ea88f314647fa447188f211c428548afa746) (ReplayFast.packedGroup 6 0x127401881790cf61cd433a41df976630ea059c12d1f76077c5f780b3050e2f323a4cc15186d02ce0b284b9184e48940ef8bef025a00dc38c8fbb0cee2f345d58683052a02ca394c48f22091a4620e877e83bf077c347cfbb025919d61e787288cab09c48e84649a86208c22c9c5931dad168e77e8b4a8abf008c5c8451b8c6e146c35b868b037a137449187a5171d146e0ad922e89cf258c61344b7866222ac611434f9d523ab47408e9f1bfe3a9a1a6c12f1845090e99c894a833725f44f2419990ae518c1a692ff0b0e18ca0cbce8d19e637343f28285249a357a0b9c6350f79058e7dd8f5681c320c403640b3832e001c0cd40119ad2466c6b0839908d6105c00884ab1ada03843a486c9003a49c40598f1081c303848cd8d611ad2105c24485d10b4616047d28d6681c3466c6b08d69082e356c2c190b28167408c6b2407590ea08c2008cd690ba2466c6b08417073234f477286c30c8219540088d52804b12dc1cb84e6802300441ad859b1b8635a41cc80248023070401e805506b600442cd8723204e060c905823708d235b40d680b31af20b5c6e18d5b11f609dc6af8db1044601d2059cd6d046e00442688d691aba166c20b85ef11f6427c111821700eb328c3478d56804b004469e8ee50d8e1c3c2268d68802317446b4400b9aa6355c12180b302a600940b984891ac2002c6b784a1094e12bc6b58d6d1a7a06d43b4400b8016160c2c08d5b01be359a005cd610a3601d425d80c700220cd411b8691001607fc4338f4e804b091412180b70ffe054c0a780e1004a358c6a98d6f018e15fc6ab80b3046e358424c816302e7522c6b2416380ea146c0b18f11001500962af862d202a00947c541638a3601d41a781630976002c33a86910c9207fc0cc81b102e640cc69e436f9d8e0dba67ec4970df61d1490d4c779d960f248cd8eb6974703242c190a4961b2c3476583c91d6d2c368418dd883c719fc019829103c518be316862e90b315ec42c4a39803628e24f5c4951b2518ae2478c7685f718ac17d47d98c5a27aa2e3c3a91a99161e31687d8886f171c21b423d86b6161a02cc0590479295e3158dae890b0eac2424a438a8a290a529ce73014528f62508f9292cb127c4b24a238a3a3f124e2c525250514d624a8534903f006c67e41238662048a317c62f1619165623d8fc285f7165417d4761860e411217fc01b05fd05ae250816a8d4f1a9c1bc469b8b7a17b21ecc1eb174504ce057811f076a04cc33186ef0e260f6430e872a85eb0b7c2f74177a3364f6c3b0857d21160d1c08981772956442c2ac91b3215a0d14197869b273a0bd234dc32f211d0bd617a90571cca3ecc1f88a2f14ae288c52989c5147a238440f869b27a527169ce89c482ef4f6c3b091b322824f6c3b081769b8f041484749c78d9630643408dc91d12057c66c4761938e442ca55939d1b8e0fc451793f923861d8451a8a31218a0d747194dc7868e0d149ce93db22163efc1f893f727ca0c7c19785791b8e37ce0fb81fb054e4c2a6e3c0a31f65271e1a38115068a442c7df832f138e180c250928707e214324e3d39d068e0d149f2831f29560cbc2bc93f30cd922fe45f813b138e23326d4c4a917910e2e21a843309920e2a6cec03905be01b26ccc2351c2608ba6bcc6db204d35d6811847b28ee4b0a6a6c3dd24fd35261368e8a929314841e39339129134be0518cdc9a5b127c98d8fd30a0d34560e98b2f266134465758b589993151c0514c85990a2f4a657ce811d5a09c474644d585061352653c3451c293286851826b05063a2a646cc43082230ca62bc1151c092d7603e8d4c834b06945ae4575894e15d48334c539132101a3b2ce3d1c56331c3b28e32989709041174bad9db2103c76943d787ae3aba5d1c01310111f6e34487da885f10bc3194aef950e063c55c46dd95de1b7259bc27b1fa12c7e0178a89836a2a22522d23b10e128e63f1906e94673b5c5b84a21a23610224f5c2a50fe5275e1da90eb130340bc73c49558b0242aa312c4db204917ce31b82cd25610ca619485f308ae1892455cff311562604184896a91570c3418b8ac2900b418c9568f40870f054c455430387de15ec2a1860506d20c0c36a8387098a39921c3c57b002620141c38e64860718441a280130af6150c305853d1952151c05183691f6a255423a83030d0a42046e1430396b62dc44cb8b3514aa0c0c5b649558a8e3ed42bb80131d0a33745228331100a163c5368b370d0a43c23dcc01f001e07c43dc47ad883a1eb24a9c3ab219525460e4894f80aa17f22f4c5c10bd1253620c8f891fce03ba454c7350e5118ee170863b207a37aa3f4cd2d0fd222a24a5cf791293007ca514947a1de1e1a4a2c1c104691b5e36b9364928309fc79e48418b5a2102285c50b13d515be300856e927f367482c493d9be60f246fc4929904a4e6a472ca4f146623ec46e8767145921de3bd84af10ed23466bc83c91ae9230622c84571711206640c93988fb3054c3ec489f85a22792439c8e514bd1a16697868489534f6c46084a9113e24bc05185430956129c24f8dc31f92184477b87ed1c860e644cb8fb513ae21ca460c115113d22c67ca87c4915700ec08b489f894e127c2f784ab113e18447cb489f894e127c78c489191a2175c2ea8e26908b18b4a4f83ea906717bc7c247a18bde3e1a3c4ca2f15b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85c0f388fd02da05ea13cc391068e18b47f5879b0f023a3c74d8e971d263a7420b844d246649c205ec1b1007a01d47e7846d08d2415c8e3911b01c2416c3148217107901d60d881890362415c1a78075007a06c413c8223042e08949e080bd0bde39941b0909307b23dc474c8e2f1d3a3a3c66d8e7f1d364e0472c816109720d2c01883630b06146485d43d983620d1c3cd4361807a47b205ec1b1007a09e41a78075017a3f3c236832104ce03fc08b427988f209e40d88075069e17bc78c836107b212260bd88fa87b302cc069920b04620bdc1ec4361869e01d41b0447980ea0d3c7dd836191fa20ca13cc1b1241606c403a83431a660d3c13c859f115640341b042798bde3c6413c43618462484404d427987da02cc1a188ab20f6203c3098fbb1b8e3fac2c98278869f06c48e340bd83621dbc74e8e8f1aba39fc3c183912196399203ac5c707e206c42e380650722415c0ff9249091204549d994851b86482c05e8fe3002200248638db11e22095403a80c91d063a247458d1708f2395a12ad053069e3aec77183cf04a90d3e1b0827d1a2d01d68488ebb17463a0a004c115290a49249d98fe3002212246e19057241600f4009834f00ea00a406385f31d760024741828f0efa3c445d1466f959a2ba4570802311e902f6059866f0b8e492423681b10cf64abc95b80bd003e02d452b87d9229a18ca05ec0b3249211b495792b7014e431c032846b022a4ecca428dc32416044c15c80bd0d1e1a4605988d501351a3e5c28919042a2d0233dc1b120ae482c33d8075816603e403a467b8362171ca429057249211ac905867b002600f4032920d005119ee11881fd05f2184a337c1b1273a415a1b0c27d1d06395c23c8e8884ab3aec71f8ee31d1633b4733834b06c2058425c80c90a3241543608255212100460088d6e8be7424414782751d150d3e9d99485022a0d3c6af45c7a49211b40d88115276652146e1920b057200f4865911b00da399402885c70be63efc44f88af1fc517ce15c8b6f121e2a7c59a80ad0429171e7328dc302ee46cc8a0890f20ea2a7c59a80ad0f1a179c519455f8166425a273c48924921e5a272c0b31a8512de41184b182ee0b8224ec40b24bd11c60698fa6874b17446b7434d892a0f24600873e866b495433b41cd816615ec69684710216182c27981cc850343845178acb063225a2135c27f04d60a0469f433389c217ca198c93901222732197c3211fe90b967cc887302750a564928b970abe2d4a13cc66f142e2c749d88ab084b3224494e8df4808b02cc0228e1883c7018c03387e283bf4974806823482f732846574165892e124476f412d89623ea2059c0b3025a307c5d9849c816705945f780b3036a0962059c1e31886183c0f18c4301662fbc0ef8bd31936306c13c82e5052a30ec24880c902f60d348fe8ba6852b173c14a42e583be2f4c5f7812d183e078c6218c9b183609e417285e511f50b960ef8bd317de078c6218c9b183609e4059803302ca30ec9af839123c1078e61b825917de077c5e98291006605940da87190cfa078c3938c33191e47ec60d41df83be0cbc62141df97de315c7dd8d1f05ca2e9c01781df1876494c33b863d016612b480c92f1186e0e441d2869e865f2fbc7dd81df18762e9c0179183183602cc0b28c37166e0e449d042e582ca077c61d8fbb174e02cc2e78b1f072240648e44295825a488460f412d825a096661d81df875a02ca096c331066604b460d91f5025a306c8c18bd323f630cc0b281b7097202cc621848d0ba60a242c08955082a1d2c397868107221e3c0258bee825b04b48e58165052a06dc26882b9031a0ccc0ef8bef03a609b44ea41df8166521c80c412d89a20ae46218d910ba651c2059c16506620ccc61381df025a307c0db8259244a2e9c0598c1b1f761ef414a8bd3181e09bc3488c432482308c1728ab284b304b460f81df09a20ccc19784b704b2477c44a4259866a12dc12c8c43290e04b460f84b704b2310c64d8c1b03be309c2478bd304de032470f8c3684b3309c018812d183e077c247816504b221ec60d873123f6460c3648c8506c90cd661380310116077c0b2812d183e06dc5f78d1f24a619e43208748825b04b408a81df09a2127419a8d1f17de309c0b281b51b5a139c5e9412d984e077c268849d066a2e9c68f84e50ad204b470183cb125e3bec6178fb50b8e485a19ac08b0d1d04b60ff812d066a042c2b484e582ca077c613848f09a212745f781b50f7e19e432086d509c90cd661f8c2703fe077c268816506620cd424e8bef045e06d43df92110cf630bc39a8bd0825b077c268808b1f76127409644b7a92e077a24ec1cb192d077e61d877f0fca12dc24e8c2706620cd45d383cb185e48440ef822a8fcb12dc3f28c3b0ffe2e9c7dd88688fff309c1e58c59185d1f963f2808b1f76077c09647e5896e380c61347bd81163eec915477f81163eec5d9812c896f127419784b6869b0d345e9476980c6019c014449d893a30ec3bf8769184e022c3088e028eff127461d8bb30ed2022c5e987bd18361dfc61347bd984e47ec64d8c33191a310c24c8fed0d8e1c9c90d829117662fba3bfcbef1a3e09e427387208ed32e9c678812c893b12743088c3e893b309c0ef8bef093a315c7dd8ba70062347c0bc867b0e6a0cc419a8675181e48445e88c2e8ceb) (ReplayFast.packedGroup 6 0x43fc60c8d211e010286004937b009e02f406c841b0142433406e8dd91dbe2e6474340dd805a106c79585d101ba2e8c6e440dd836a084423b40d9801237747a18ee0819700246bd804f26e604bc06582351a5204ea065d1e9001235ec0279373025e028405e8e5126f6045478087971b861ad407783991fca3b846ec8f0f0cfa1c72064c0091af6028405e804f036239449bd938501b24dcc09780dd0196032206ec0b3202e40f416b82d105ee23ec4b392b7118618dc05391ae819704bc0168ca712de0374449813b041a3c3c671848d019503764b4843b12d9036605980091ca203e43e382ed0192087c92840c9809e00246bd802d014202f49bd90cd019603247708ed3234e1d32064c1b51c7e032471b40cb9bb237746ea80c98ba239f2050c0b3017a06c40048e5101f24dec08a87ed0fd22afc33681b50972433c0b087c705da37746ea848d06a216040508d7b0016100490881fd1e56374c289847b0ce60e743238bbe814300e410e80a0817b02cc0d880091ca203e4027937b0c1e4dcc06c80bd01920a2c3b08dd9219e032c06e80df816600248508e5081bb02cc11a8d471126426c07a9118819702cc2c680f9022607e4a31819b00a20d1417081f300d20a02064c04f019600cc06440cb816602f406c80090c1e4dcc0d88e5101f2013c9bd8dd90196037c34a90cf01ba35ec09787590275037e05980091ca202f46ec80cb0c1e06c407c937b01be08d401c80dd07220e5c8658dd081bb00e4004804f26f6004c06e80650052031c8fe8e1f1e0103760598039001206c486590dd01ba46dc6e740dd809e00249b480dd1ba9037e00480d9017a3764065860f26e6013c9bd8221112635ec09790ff1e0210641cc86b48197136447d40c98166032406c80090c1e4dcc72880f9036a037c065864323d2059206fc1ff041e1a5476f40cb8012183c9b9817d0cfe414436491d3009e00249bd8f010832253477280f1025e3994063941f1af5032605980d90012183c9b98e5101f2013c6d98e3b0066124414580eb02fa19fc82880df018e03240658e2d1c6e163413387d905f20bdc6298633256e0fa483640eb83fe083c34a8e3c81bf013c0048db3051600cc728937b022a03c40758419208647f471940bd81660364004860f1ca203e478d81fd01be053c886907701660be405e40df8166002472880f901b23c6c0fe93cb0bc2173c3079373009e4dec089811500264adc13481510ec216bc357884d26fe037c57786a1036a2eb206fce3b1e4638d47168e37072e112206cc0b30012394406f8f1b01b202cc0048e5101be03b69cb889a81bf00243079373009e06c4728937b01be3c04321841901da11a425381070ec223ec1a282e11c4637ac313862d236640d41248e65029e424418080c9130a1374743410781da11b400481b11ca24dec027860f01be3c0420c864326e6044c08382d104ca098c063911b03ca0e442728481025e35ea083c11305c20a940838129816618043194107816609046c240ed8166183c0048e510362004c076858d10160d143008b0105c103b6004860f1ca206c4009834522b23ce206fc013095a45648c783451e7103663148562817b0f9c44d400ba2f600240d88e5126f6044c08a93850016446c05e87d90f8e0bb4130843505ae0b44a5480d90fda2afc0da8ddd1ba237542e88b7481b32b6c47988fb0ece2b2a05ec00b001235ec72881150cda02f406c81ff0702087c0d8911b22f6037c01f8a6307e5037e0048e51022a004c81c900a81b306c4479804f001239440898115225628bc2418df701ea02448668f011b861ad205ec1e50f11002e0048e51022a0194034855f018e002c176866d075e1e5c05e400b81660024728806900ca157c06380f90226045400584831bee461c86680750cda0ebc05ec04f0012394408a8f011b86424203ac0b301b1002e05980091ca201a4032855f009e04540ff88930016312c94c8f0d075e402a027c0091ca204546db8d6a801706c49e080091af600b444990cd0492029c72880650abe031c11b811500160ebc7808dc306ca424436087ed157e1a0c7b681b52129002e0048893219a031c1d7802d0012394408a93851e02370c1b2909109021b043f68abf0cda04a4095863d036a12e40c8824d1ba20d541bd4009836200f403a823722f602f482b817b072201942af800b048a1df40f28db1022a52149248011018e11b423493b309ce482c00480df194e0e3c3b6804e801702f4a429299001500460088d6a809f3c446e18837009e03c40768f5101e60d943608683020e0a3c7c041079d523dbc71840f399be04bc74f404f8cb63f9431e86c71cd20d9466f8ebb1d6603cc74f400b836202f401e807502f601942af80c70722415c0ff924908da4ecca4284e7241604546e1823700160b4418e834504c6431c6d88fe31e22004412a80f12122196c75c8cdf22c63972005c0750ab618b40d880bd007a05ec032855f003e0e449d9948509ce482c08a8dc3057245ec0b7801305c2388c1499491020e097481e932504820a540c490c70016146c5a885a31211002e78880c7046e1d941eb804f0976002c0ce868701d9062605e81b1290a482c70e417ba49211b482b9485007a446c070905b0c5a4a646d881e51dd61ab205ec075007a06c40c4920b238e415c05e806517ae3c6447d8279048a)) (q (ReplayFast.packedGroup 6 0x2845138383155e028c55382e50a6606a4268856d0e8219a421843838142289c8858a9711da0fbc3a58aa7155a215455441a98bde17b48f0860b293234da050c0b501ca06a40508aae8353257c05a8fbf152e18e44768aa7155a024c08f873f08cd04361f88aaf016a3efc54b810d05be0b5c4e88a8d150e17ec555908d0f6e16fc8b7838303521fe400445fb91da057431c82b9064e1adc35280b501ca4c342dc8a91031a002426885e30bf6009c2a681a0821b51ec1f88aaf016a3efc54b863903620ec4004818d256604343a18aab11da02d47df8a9702ba0c9c7488e970d6e108c3528e950b72101c3484743858e2a1a348cd95151910de6c680088693150c29e84ba816b0d241f880b486932abc3488ab10692274426e88ed155e10dc54b922315520fb405a4691886e2a5c3a18ab0886f2abc55880b5154e0fb4554834711da0b644e889d7155910ce34f80c4869301ac05a433382ba0cca05ac349016a05dc1f9443191da257c543885115590d2655880b5152e18dc4768aa9015e1d0c8d740b595622a7c21883ef087e2aac0828437016a27442879103001102d65588a9f086210fc555810522ba2a9c3a688ed016a2a5c1f78aaf09b618d41a482b90f0e1ae439b856d0a6231dca2b80b30d210d263a68a97020a4cb447680e5022e038c1a483e502ae04640f1895f26ee2ff21a4c10508660d241f540b595622a7c21883ef087e2aac08280e522ba1d343ad82d928961a0c01d80b507ca0d24403475b954e2ac454f8aaf09b623b44e8850f18ee4e2c3a08657017e022c9c3474d820a0f741f08ac102ad1d2e18c895e886310c43a4c3ef155d10c654f8749152e442c2b4850f08622ac23a4c8ed153e2ac43d5874385922a1a39fc317150d1cbe1908a90886b0f6421a45758c1a006c2ba471993b21fca105c5890416084469d425b916a520413d825a8e1304ec0ad815911bd06ce38481b30372394a384ce25036e36e236ecc9f193a06d465640b38166371a121c0b304851b560598d748d6b02cc6f9419981660662356c0b3256d1aa60598948885f02cc2174575816615d2350c0b31a591a7e05994268d2b02cc985468f816621da2b7c0b30add1a1e05988048d0702cc458467b81662922339c0b30db9055605981548cb702cc8844647816643ea321c0b321f1011e05980468c6702cc68346078166407a2f9c0b3215117860598e168b8f02cc70c45a38166413a2c7c0b31fa916360598fb08ae702cc46a456381663eda2afc0b3107515160598f548a6b02cc6d2451b816632da21cc0b30871145e0598a3c8a0302cc5ce44f181663c1a0b5c0b302d5139e0598f0c89cb02cc2b944d98166181a262c0b31bc912ee0598dc4896f02cc5944481816635c223cc0b314e111de0598d02889302cc4504435816622ca200c0b311350fa6059887887b302cc7d543d7816621aa1cec0b3098903e605980f8871f02cc354437b81664fca1b5c0b329190d8e05994a286ab02cca524351816651ba1a7c0b31f290d2e059934a863b02cc93e42f981664c5214ac0b30b1d09e605993de84ef02cc9dc42698166437212fc0b3251109560598fca849b02cc7f7424181664a1a110c0b32339087e0599040841b02cc3fd41f781663f820f9c0b31fad0686059863282af02cc0ab419d9126496a0cdc0b31456163a092c12514b1064647d84db15b90626059930b03f90496048899c81db179c059817b002616bc2d685ed01da18a440581891e3607dc987801f024a26443078300831305ec2d681890c1e036e06d9098831302cc2f682df02f603b431485af0b5a004c4058d8d001215cc0bd91f505ba0b7c8ab860f1cb6270c4e089bd137e0c248be40ed816603b42f6400f801e495a0bdc2d70b8217b4059801309e205ec9e585c10986062428088250eb625944984189a796004c278817b1b2a06249e584c31b2a004c12f85f9280a204449881c91b0d062605981c92236099c93e8d7d0f1505f601d91ec82f70b5c2e085ed1f7e0c942e08d092796130c6ca858d00261284243810305ae22f480e940509e2072497b416582ba153c05787430f0d05867558cdd079e3a7a0a8c27504ee35ba095c0b31011041e05990a081eb0b647df817723310366007801f01b1037600780dc81e301ac1f940eb82b2056c48340df81664c2c6b840dd803e411a06cc1a11085032e28b85348193151c8d980b30a8e20bc2be40bd899617b2050c50106d5013e2a2853f0af6004c6544045816605a44ec84b70c65002e00481b11f21002605980091ca2028405e8edf0016466c78083cf214235ea005c0090142002c05e80451e0237649bd804f0832398c76f816500660d9c36287350e110116022800b075e028400480bd1646394408a8369095a1fb451840458012394405e800b0226011411740bd814202f48f48eb6817b06c40048e5106b624bc2cf861100124dec02780a11bb2002c9b9934f05162534097900d1af50286005804f00124dec06f8d7b005a02f48cd8f010c860e641b286c70e1e028406485d10c160362064c399089902861cc802d06ca1b1439a86c70e1e02847d98f2b079e383491440bd809e00249bd841b083203648e98f00814338ac0da8dbc801702cc0048e51214202cc02780091af600b4728937b017a036420d80f90192032c0508401043e002c928839105c6) (ReplayFast.packedGroup 6 0x2edc93287f107262e841258b0f1406063c5504295837a1b7c96641cd827e07345cf8bc5027e311420b8295178203bc5e58493022a2ebc2ea828707721b1c39383b70b4d0ee609f8c45006e105c1de8bc701de2f2c9668ee5177a0e4ca268bb6852b04fc0778bcb188a1044a118cfd050e04545d741cd827e07345e0813f188a2ecc5e38bc50822508c37e870d08b2110a0e6c13f052a07345de4295a1024ce414a41cd827e03bc5e5845707922e0c09f94291889057e22d845716be2df41c983dd18e504fe0e6815f027e0f3c1b7c45717050a764608927012626e2146c45b08b22e043a68b7a827f04fc8ae8c2882bf073409f8c45051a0a740af93a101aa0dbc6329081086250321b7c45b06de4a2c5fd436f8926084412b415f853a057c20d915d17b1057e22d8c6900964e841b78bff17ca31fc19a815e853b105c20e8be501aa0a74249845b04ae31fc99c8362853b08449458bfe851b45741468031082e321c1e78746849f116c22c92ce839b03bc620413f81de04fc1d78c6f006232540778c45053a073209fc3af076204fa0cec459088904fe09f8c6d079e067209fc391188a112c018813f049e0a741dc86c0889731141c884590752318c63492030ba2112a218c3dd1efe42021d3c437049d07361d88c98833b0fb422d845716f904fe1c88c4509321f0c077845b08ae0e9c0ce81cd193204fc640419d81de311422d8457082e06720e6cc4509321f0c01880ef08b6115c1de819d992a31fc09fc3cf07ba2df2077c19d17520734077813f0a420fc4254854a827f31148f4813f093203bc1c887c318610a7620b83bc827f03bc1d8813e8537304ca168c64827f31a40ce8bb501de0734622845b18da17441f6892f0bde29ac4d8809716fd03be0e68c45033a43fc09f829b01de114c2188bb51f6a31a41cb8c6d0af640dc3088da9053a2fea218c453095212642188bc5082e0e4c271942d174a0c0c5e444e388b6116437086cd0d9e1b04269d26306ed114e6318c75176e126420b84d281df43fc61481cd09521234622819d21fe03bc09f84e30b4610c45e284531781138e5ec8431173512362bb856088a7311420b819d0b02508c37d874521660acc5e344318932134c20b8c38827f43fc14d819d188a2ef46328031027e31c463f8417077a0acc640413f853631140e6819d177a43fc63280ef17be00c42548c7f082e0ef41c98c81284a15ec3508c7b08fe1584302821f032a41e2077d0ff053607340ce8c4501de2ea4016813f18ca107463f83bd88b210c209fcc45033a073414d90ff175203bc2468453185103be22c84e301de2ef45e3849f0af604fc5e49457174a173ca168bc50dca1c3c22340ef89c60ef4640857b093e04fc2b0851f28ae087c2e78c7f18a2184414480ef18b9138e20e841b18d10ef61de849909a50ef60398c6d0af6127c22d8457027e1584289851f28ae0ef42e7821f0dca313c39382890b49114e20e84d2888717441cc8442853714840e6813f188a12a42a58c3d187217440098ca908a60e6414d44d38796506436f90e48937004c411445388b60fbc5b5428da842319a0e6c19d188a004c449828d1752073461c4437a00e480a0e6c4ab08b2012c6148031082e073461e84318732200c00e428d833a0a3462243b78afe4202077c459025e111c33080ee853b00bc14e428d851a2fc214dd0ff18510a360098ba9053647a461483cb186214841db8291051a2f521dbc89323d230a40098ba905360f2c61883b70cfe1b24218857b187a15a433c86410936446461085d3037213a4271835d09a510c61f983dd185a30e420b8776851b0a34143827b184a308460e8a430216034c52b8430876f1e8c3088c248537126c01781ff23d230a495f8bd5076e1e8c14d8c25050e09ec6108c1d1486042c0698a570a7e10c62bb8718876f19dc33f86cd0d9250641b38c3108221aa461a429d9826319462d829d0cb90676051822717e231141148c25051a212c60881ff033a30a414d86770d9a50b49038c3087073eec3e242fb872a480a159c4c10af61f249e881d1293217aa14ecff12859094e018824f892a28fa0dec3c9076d06ee31382fb056506a6377871307b6187422941939a52451c72d4175961a3e3a086ccd30a3a005207dc34b0a8a0f9c1f9855b269a4b6420240b58f0e4be493c40a981362b8a050c0b511da028415c82dd152e05740548339060e06a2054c10d153e23b405a80a105be274454382d7151a0b7454b82b9103a1aec32b87c115521d2435c87370d6e1a9434584df0c7215b48d78571037a06ec24b81470152187c28a8175053a03ec1298192835323b405a80a105ba2a5c0ae8a8705be274415c810d153e257c18b83390d76195c3e08aa9035215342ac8e6f155d06a605a80a105be274416b91c30352178c00441a997c623b405a80a105ba2a5c0ae8a8705ae2a3415c8a912056093c19c86b70d4a45e45559413207a3a02050c0b51f7e02820cbc5bb0bd5028605089d1016a065c2f690630b8210da0cbc1a9016a23b454b815d0142274407284d112be2a1c1ab82c7062e2a3419c86b70d761a2c3528657037a1f040b78aa9070617ac40d81f70bf2180c0cb4383816a189c2df85bd0b76177c555883d261a1cba0d4c0a1152e274405a8a2702f62a348e182c1001240dc6e58171150d02860868a9f016a))) (q (q (ReplayFast.packedGroup 6 0xaec4df40b78cda0a8442440999b1a132c0d6897b1171013e4949404808f28b44de8a4f058205ec514404187160e22014c40b1d49001e2bb8007005217fc2004029800e212c014857b0aee0e3c02080392782135c014857b017a440a020c247207e02dc3434029802600a429f82df10b100a68f491f303b20f442bb80391096402416a892f1b39001e027857b07a2001c6ce85ee800f47a42bd892f0bdd001633987a88007128413c8486800330e40018029008e00040778b5d000a300c020904c800b00140038419006a116414d4041800600a40028007083200d40238c031902089c14a8c98800700a400280070832000c1cc8c3c805300040238039000a038c4a987bb020a0772000c0011859001e000804701de001c8fe8c62800f30a4023802901dd0016000804701de00140038bd917b600a625683a31fbd001e1ff8005808e03bc002858b17aa41e404c80470082004c06a901b0051001622b845902d22f8420580cd17ce0e640038445000a32e438540cd80022f6c1d484c1090a51343dd8bcf17be504c01b829517ea2faa03ec4a1098248b2001c4590005001e22c840b088a115c22c870b0e1e1bec36383f908c20d92001d2351dc90006000816917a9000603e80cd000e011c09f8c8719220e5417d86d10dc6000c000942d192a212c60b413f80fa116c22c8393083211141de813e80fb03341db804718da31a41cb92030da21b8c03e900c829318340a4801b102105262ba85ff03ed033607781490b16011c1d880cd0af606f4114801b1022063c25f85ff0341063e40884a127a2063c24341bd8942123477d819d8bfe07dc9e840cd8762033464a83b718de0e4c023845912a2303412786d30e1e05a45f58419088905a67dd80468293001c61a40cd876e001c02380cd18ce321c1c98001242a31ea066c0ef0b16004c29884a106e2011c9069215225241d46609140813301dc03c82548007011c36a8c7e8003116c22c8495079206f400186cd06ee1b04000400781de474c003809918d1001e04c8047000e103c7dd80cc800f026422c80070dfa1b3c386824f076e3024222804707220e5c4a88c6c800f0264023845b08ae1164a0b83fb07f2001c232837d0da61c3c0ce83971f76011c5ec90b717cd033602380ef23fa2f6204cc45b08ae116404c840b072603341fd83f9000a0dba066c45b08b21bf437f86cf0d8e0dd41bb845d24c5026602380990826081204cc099282e081402340998dfa1b3c12782fb008e302c64883b112a1011e0778ba902d2011c04c829d019a0a341af8be50826505c12586fd0dfe324436786c7049e1d746058c95076205221afc28d053a03345d481690062116c22b845908160e4c1af83fb07f20dbe003846110be0dda1afc169053a03341c9828d08162ea4018845b08b21bf437f86cf0d8e429c1ba428d853a0334077809902aa011c0b48be1190e1064125839319120ec4146429d81320f74042939f07ae0ea422440cd819a31d20aad47702a903360b4804701990a3622b8b6c819b2f6c20c8ba901de0dbc1e7860b18f102660b48ba901de02641b783cb079e182c6414099975205a422b80cd01320f2c4d34099808e05a404c8bde819b03bc3078047053a357c5d480ef0c1603345f5821305190a760b48ba9025e317a146c047175205a4018845b17be192c5f540cd808e05a45d4845b08ae02440498b7d07da2d7c1af80cd025e2f7c12b8bea819b116c630825718b9026620c8c7e808f2ea422d8457008e2484a2389ae808f0fb40668169175203bc8e6829d282629f41f2860b008e02641e583cf1905026622b8b8316be2e2c220809917fd057e2ff87f70341033607791cd085e0f7c1ee83ed02be182c066415f81de09e40af8c75074e10c4648415f975205a41e7828d0816057a066c0ef085e0f7c13c91cd02fa10c4066442f81de47342178a7d086d10be21b939f010a51dc99c842e819b2ea40b480311916312464a8c99019a102c85e83b8886f116c22b8459172510c68f593390c651046300824100290e9e5d4816900620e541d3409998fe026464a4169985203bc25694330821052626181690af64d449e885211081050e25081f70482143204cc45b07761b3439986e90d02193431081430292186c24b821120d6026489e9000853b115c22c829c88232ea41ff83b708222f641f6845b08ae26bc077812f0c1e316a208c3ff076e2ea42088b5b17b226540748ad88823115c20880931335104622b891287ff30a437380ee877b1174a1f870a819b161406683fe87730e642478364876f474c077429b891e0e6491a836484970e5421b90ae839b4e7c0d0418f8a3e07da077d19b01dd01f603e807b053503be0778c28827f116c22c8393088a1c2c387863d0d8e134a077cc45027e063c7dd9215039a105c1cc839318623eec077824b17d62f9c5ed8295090a00dc5e7424b81de00d414a8c40839b03bc6228c9517ca31fc01a841d0529063e09f8c45031e073420e82059f762f920e6c0ef031e325409f8fbb17ca00d414a921518fd063e09f8fbb031e311420b80ef17d607345ef81bd0dbe49c20e6d215027d063e622841708b248d43d6413f827e03bc6228bcb176a07345cd8035083a0a545de8bc5077a2f1ca01933928ee2e94a26818f176e2e7c1c982050f4d063e252813f08ae0ec424281cf2492) (ReplayFast.packedGroup 6 0x14c28340038af604240018017176603842ad8831101a00e4027805300d251cc79f830702ee0eb408a82a7057213441708d0d094202a40c6866d1b8623ec56889df0c6e333419d40a98af604240018bb301c2156c418880d0072013c029806928e63cfc08a82a702ee0b8468684a1075a37ac79a917b045e19b429b80a881c3014c1f8911a802f000c029855b0af6005c1d880e0802f00e401e82348007043c3dd810900a63f6c02781770ab620c408a857b0026005c1d8834127ee0b2c0a181fb27d23ccc7d984c311ca000c05b414382120b2c1d8804f00a605dc08a8143048e0fbc4724247848e042416580530ab620c41a080171fb615ec6948fb3230e196c29b4247809e0424029811502ee0ec416581430ab620c41a08017021e1eec7ed83ad0af63c5404d88e51a5239c4123836506260b0a0a1c05327ee014c7ed855b00262f8c0a182a50cd90b2e027805309620422087c10900a6013c0bb83b127ee043c6df42c385c604fc7b38e711cda211c4e38366821f0ec4029855b10621fe4a269015089e02ec263810f0d6909266ee87211d750426029855b02120ec401d80e0821319c46878fdd09f61dd2027c1090ab6004c26281090af6156c009804f021213fc029855b0eea03841c382488213156c009810885673a9c1cc8e9e813b3fa47d2809d03ae34d2061c0ad0186434c57c429f91b6242c160890081bb0374a45419d89820acc845819c834b004c23484730349050e0018143098617e49f4427786ba4baa084c349021106ee17882ef086903162c1827d21d101760628277058606ec49a805d134a16d446383f1132a0ccc14f42c3818a01744d28277087e0e22062c05d134a09dc062843d1345031613b85cf037624d478289a9018a01744d285b50bba1d5c3a986bd0e6e0b0c4c4836b07da39e44d042c3818a1e1c46341bb84ee442c4c4805d134a231c0ae82c307e2265421f82cb12ee03f40dd42cb84ee01744d282c307e2265421f80c505a63a5a161c0c52216262413b8637118e057419386b70e9e01744d289a90f960e2a062c0c5131209dc8858935059625aa062c3a704ed017602e829f058609da02ec05d04ee0dac161898880bb0174062438b80d6265213bc1ab135506ee46383ef0e0626820d5c1ab126a06ec4c482dd287a4f14a3486310c1e25ac7ed89a302760eb466981710a8a24aa0ddc277035624d41c7839513420e2c0dd439584ee26a431c88c7035624d41ea83f3056225dc16087a485630b5c1d8945e84ef06ac49a88c707e20fbc4ca89a104ee25749fc89890f82193c7dc86ef0d720ac41c5c2c712d50ac6463815d015e0c9c1c5861921ce269213bc3ef134206ac49a8277053f05dc4c442778aa6231c11c846f0b5225da0d5c2df05b626240d5829f07e20fbc1588053132a189c17a827723c2399214fc29f05be0b6c4c481ab00d63dcc1f9429f85b6262414f80f086d71ac41a3899513520b4416c92a712ee24d42db836b0eae1a34a08818d00110dae26d83950bb906ae19b80c50b7e1edc1c785ed00a60d7a062c3a313110176032806b00d242340098105076e06ac3b1805d06de0b4466880c51ff21a741b543bd820a0b748348c9328850ede0358935076200221d1c06b126a0e8c15c82cd13561f741c743a3918e0e2c1f689a08587231c1d183ef07e226841c582b905862ad44bb43a387460e9e164896a874726a4463838b13420fb44ca87ab072b11044d1438f8b7e0e3c14f8394871f16fc1c78395a5de0fca1c7c1d728250a7e1f689951352231c0ae895d0aa2094449a82df0f9e25dc4b582bb0376009c2689442837726a446387870d76195c0dd86bf12b906ee46389a90f0e1adc35289a50aca02ec0dd81a1280a25dc07e829e837702ec1c7897705ae040c0dd438f8176159446387870d6e1a9438383ed134a16e40c68d4b071e500c1f5438f932a26941b891170876268a1c5c15d015e1e9482f878d0c32193c4d586ef22761eda1c4c3f113290df60498f3a86ef0ec43f843759c8e3cba0dace41036a3bb20dbc1b71b750dbe0819268852317440198291104e2b2433e84650e4e2fa21b2cdc126b10d7e009810520c2045c02b859f01890bee4e2809a800f0bec003805311020b7c17dc00705f615f408392ac85f713fc71c42738c6e3cea125d0df17ba15f20eeccf5073233ea07fc3811041014e27c850306d2014c17d8eb5049635a4277850307de15e40ee80ff020a330c2808ebf1da2104c9f3424b839e014c2bd85690362092c7dd827319ce3b6c6eb8eb507de19d429b8e6080a713e4009857900a604142af81dd08f60d7c8408a7c86bf13bc4a1424b8496468a17dc2fb06be02cc029435f8af60fbc1d6809b05f617cc02942fb8a0615ec8628861242a315216ac60f03bd0aae49e8df0853b35741368d5a85372c4c1a8429587c24432146c2851e9109e64458e7484e73d846738dd71db61ff4764424f9eca0f247c1424b83fe14ec40a42479f66461c0a141419d063acc71981411d5d08a67d2884e840b18b407641ad965e06aa00cc2ab099606b400c835083b302b479d41bd80262002072c23701ca202a000c0010e29063e000907e829700040a541698002191209fc13f1a36373a09fc03700663582077cf630ec209cc69e40cd9ac235941e48d6c817b15ec4374047949e011c0bd8a3b1386)) (q (ReplayFast.packedGroup 6 0x360c7134187a07623d204bc0970b424ff204bc09511d2025c4654139941a099c4e78187143e14cc0ce8a071276025c50b88fb049e0f4c18d86ed027106760ce8a0d04da274c9fc8a1f11b6099c4e785331276287414283ed14250a162a780af01ce18547ec426d91b609b41f88a1e84db099c4e7819d068a0c7c49d912513e1099e9ce819c849f23ec49d80e9142d06764fd8187143e18e449d815b049e0cfc35d819d1419093e49d941513f5067643288da830f24ec50688db197a0fbc50980af142e287414c835d07e2281a0b1c5470af904f645287ee815702ac8d74079980e339a03bd215019a06c40b7813d014607fc03c807703a206740b18186833b0744029900d1d1e3a4c1e48e9b07620fcc0ce849f0292065e73d8d0480ef04f403b900c80f340341d6807780f201dc3568e98827b04f48cd900d00ee01e43568e9707323a3a09ed19b019a06c4051900d03fe01dc03c8fbb0d5a3a3c0f08afa819b40342cf83af00f7028c806859f11260e4403b8079049a07fc083920d00f6033409e9143032e369c1c18c6a83c33d4c74b413d814640342cf807b11263ae2066c893059501ee083900d00f603342cf807700f2093413640cda40a0d0406680a3201a167c1c881ff027a449c75b81b913b904f6051900d0b3e01dc03c824d00f607fc0839215241a04f2066c0a3201a167c449807700f2093403d806f03fe4854902920d00720d0463b826703c20a1406641e183721efc33c86410cee18f47e6839115f60f2424b828d1b4239dc9b487a7278214640f0824f1f1a3ddc11b8c6b084246048e190111c9d0a360dc9363093a37045f68d551b3e4f0479b8c6a84cf40342cf83a9242a31dc0dc80a3201a167c449839100ee01e4126807b03fe041c906816f027a04fc43082671d5d09b61c880a303fe48546ae80331cd63a4c74783c91ff904f61a3839102de09b41468285066a38a414e813f1ac235946ab8991069a04f49e5823703721e546b5433591a243b44c842cb9ada0a1474d41a5891e069215bc8fb167a0c5c4cf42af855e0ada15fc2bf14f62a3c47d42bf951629fc15f8a98856f2c1c56a82bf16ad0abe55e8838854b43cc15786bb0d660284355892b054a050c47542a590ca0a944ad8959230a258214dc33b013504d609a81431bde3772124d18b1b3108ce1388cb483eb170427e820c832f22746d58d9708363dd20a0c24920e205046ed87211d7105060a087210e3a3ac419a8cde828332cc6e98dcf115a1d72095c0150f16361c88d83ad00262ecc208812b0572045416b82dd0282099433688f715ea25b45718ad10126251a095c013002a361c208859f223617aca4c8197029e04ac6874197802a0fcc0098d870822334c2cf83c707d505062048ed6802b00540098579098900565d98053032e05ec3ba814103ea19c4687859f22360eb40098fbf002a013c2bd84ed0b9e1fcc3d9928d10ae05ac04d83131b860b0c25a401589da155400a8cd2832f15e42bd822f09ea014c165837703fe050488d83ad09da004c2e7816b05361e640cb81950a5a3cd425a41f58af62ecc11a823300a605043388d0f0b3e446c0bd8775009e4a3498781f515ee0992119cbb300a60504338857b2236081c119817b0eea40fc029943d09ea13b41f78579103e0d44077804711ba28b415b83668283014c067c03b203601b205cc581081a108c1fe402b871205040ca85ef0f76004c1b5802b04be02e405d80ce82830fb4009838906d600ac80d806d04be1f3c1f380b901760e2c68a801307620e1c88d40cf86d6033c069944f01aa034401585ef076211dc7e3911b03623c2468581411d1d0e2e414838720c50e2608a836a870f13cc28b436b847a00b41d7823d22ba00b21b3c15d06721aec32b905f0d7e2a12016c7e1197600b46a243658342418c0b585ea8337066c2044221a5b208821a4c55b0ab24b62174c6370c6a293208ec11d05d10cee29b852d0ae50cce7538e8d0bae3aa2178c2df22350b8e6af9335050a09bc6f042678bae4b520e1c39324da42f477241a587322fb48b083b8812b024c04a813a814b007c3dc82668037006c03580a50c22182c0d28bf50a910296302860b19a6501200dc60b003617a40e193ca803701ac0d284ab002e012c308801b0c160b8c1aa887d0a82028ca4f80a50f5e2b5c76b82e519ba338417842e3820618b492141dd85c6224c0ee82410c22006c295860b21fe3a5c74e8f191d1e105c5b8432980ba3c5c09d42f18686441c52a42e383ba028c0708fb519b5090607086050482127c171801683bb18141c882f103ba127c10541dd83ba0e4474b832923d23c2a194c6050c22182c1ce883d0652170c90043298a8e0d541f183f283bb0e44302860b21fe12a458b848d073a0d5458b8e9707224804051842b03ba332c17242f18ef20e44302849f04820b8e308801b0c160b8c66985e085c7182c2f790ff0c1606542bd80a308fe100c66582e519b5029601e80a4859701543758003220105260a485ad28e907361f681cc858b3a8c74f83c91d550a9e239846b002d082e12080168407082c2c48d4f04063562152c96712ae25c40ae82ae853f2ba456682af150501061f28040835b06b400442478c6a0ca2002c00510e1050e1438d4881c30384087d1e9125d03861f883b10c1617bc10d40a9919e0b1414f40178a1a) (ReplayFast.packedGroup 6 0x3374674808d126502ae1598ea8811f015c33d408d87320da466f402785be1edca0981952886162c2d783870aba4c12011c02316b601ac027402382162e1409e8b410c72246402e802321fa297a011c10b027a023402e8b85170e136c5a0891902ba18e4027808f05720b4c1938023004e2b8c58a86b316f618742a886ab014204748b38b2c811f042c09e808d170a2e1c26d891916822b8c43182c90a9e154474b8b7b014210fc05d868317010236571804f0f9e2c5408580f103560b7c2e7813d168224640ae8b850c72221444482bb062e0c9c0558e970d6e1aec35286690cae1cf408d808d011e18fc38684470b7206348bd86bf014104f6885804e8217042c42e804e8217013c8858b41170e18dc02983910216058c086c3ef1bd24c7c8ae8e64821701745a0891914be216c05783ef16f5037e16e943d28d20c54318404f9412037c0278fbf168224641588b1505820fc41f68f2d1709013e5ad80df14123efc0d58919168205640278b8507e6137c1288639014243f42b280bb22f6297c0c6910f0fde4f349c4404f81be3efc5a089191412013c1f780a116f608e41ab8b1481bf2e1c06f891907de2dec057817716820dd43c640df9dfe282406f8b4115c64e740518a5f05ca33a40b890371965037e48c805d02b22e1c5c286351dfe28241ba875f244615445bd813d014102f680d825f01ee0354020409f80a601fa041d24905ae11a4930407f876201fc0838fbb01060e0c68792150f763e7a041c6290c5a2ecc03f8107068e25447dd808b017a027c1d68feb201a077c894860f0bd6370c424947511f6264c562896d1b122b4203fc0bd03fe027c00983ad063e073c0e481d100ce018c117810b07e60f5403f84bd26460bec1ef83e701be04446e18849028101fe08582a7063e02f404f81cf045e0724124808700fe020c086410b863e02f404f81cf046a0c1c117910b03a2072400983ad09a213f427980f122f6042c1b2816b0b76208ca4c908703de0fac3b48d0f01a6026c09a805d01d60a7a085c22f0a4e210466940bd814602f40e8831e817b042c1a39037013e0eb4268833107e60f7c0e4917b013602f2086c3eb04aa1eea085d037013e004c1d684d101460cc41f981c922f60d1c0338063017a315404d83e10e9a3c942408a6d077e13f427983e8817b028c02e80bd01d63ecc3ac8d290332183c1768135053d02f604a8a4b144a4094471409f81c2042c00981d1021a065c05e849f1df61364a4c8149032a07245e4824503ea0d1c23f90210a96073c04f83ad09a20fcc1f5814f01f61844120820113c633cc1318709146e0c2c52382a51459043624f84bd021a3d2a0cbc0e10292042c0e8849f002615043cc821a82170384085409f80724814051809f112601b204fc1d10072127c04f80a311260e0c0a487bb032e0fca10dc21b0d41042e1d6834102163c821a0c50f26a205242de85ea86630ec418f429986820dea121c9390486286414c81390b6a285421e88d902b227842d0833113f20c5c16481da8533090c14c8a19142a281421d8a0b22ba286c07d86f285330a6419889f905624ae214cc243143228541b58e970876281414c89e086d70cc44fc82431432285446c82d713c227b407e8299140a10ec5058a1b0126047c30b8ac68533285407488d907da284450581331435090e50a88d91416286c049824306d604e42208a0507da2844057813308320a621b5ca1b066227e450a94131f4a36544f089ed05760b9a121c8d91416024c50d80b3142a0daca0985bf048634944f083b501d22844655932d0b450dae50d811f11b2282c049833113f204e44f0863705922b1a198d39d012a0cc418d89e08663282c9ce88d90662286c08f91b906d6199a1bbc11f012646e423386630c2a1c4c22a437594120b345c341e9a2d607a48b4434184c20d2430341938af62ecc00a81070469005605193e50af6064c1d683f107de014c105857b022a00542cf8dc3054e0f1404d8a5e832707fc0c9420b8942179430083b104150ca63ea8f4c80533a9c0148e9e862b08f41e88340842304c41088cd683cf4e7494d834681ff45a40f380fe85d30c54143c5ef0271096e2cd85d509a9025609d88e7012a29940ac8a6f04b629cc53b828707da29a405783b50182435c228428784b6239c04a80a314de29cc53b83f714b210ec07d8d2a84b729bc082825b050e4f14a0983bd289614442d14287827628dc074825b0146239c53c85a1068e0b6416889cd050e35bc809850922ae025436e428784b6099e08a834684b7239c526825b14f205ec5208a370276056418882bb06721aec04a873c84b72934174813b11ce29dc04a811f25a2119a04ac095012229920c3c32927fa061a110c053000e08f20dbc25b04ce0a1c0db419b8442066a1b5cfb9017d05d639288a319ee2fdc0ba4367994633b420e8cde86a3007c3e6434d80120cee78c8138866b0a3c6ad415182a23d1218fc23d0a1d0c5679888a71d2d0c4618b831502750476188811c847b0ec409541c38816070a016c23d00590c0e27f801485d7053c32142cb81c20c0a0b3c1670d1d082610488a8853b0c1c590428d989a163a0d9c1b30f3d0a26250856e850b040c86c426d8a46288a0dbc271051234fa0cec375033a06e40db42679ade3a2c137825a849f4d1466d423385d6050c1198cc4833b)))) (q (q (q (ReplayFast.packedGroup 6 0x1b2439a825319b6028c81681ff13d63a4a0fccd7d001204e44ff89f30ece234a0f4c90d16b22cc454d8d730aa611ba027c19307e2466c71c800322ae07749c08e9703ba205c7488e8f07262942001c3f11c72013c001419387e20fbc4a190f709920d7a027c3030bdd000e8cd905703ba0fc41f78e39000612cc009804f08f620d2027c3472336167c8a29057223607741e2886d1c52013ca22819283a3297452588e30ece299a001d473054e415c2cf817703a2000c4728849026a00ec95782688007415c0ee8fb3000607e20e8c1dd1a5233cc4724167a2b2059a0dfc4a52491067e20e86a281ff06fc6bc40a5814a0c5c56f40a5a60e2454049911322222a8c0578b6901fe090c19b8013014a24540499307033e05145fc8e01012a459c595419f86fa245207fc915260e2de4166819f028a03fa0cfc91501262b1c56f41958126452207fc37d16c1029603180a5050208ac6f640a5912a067c15c90931a82101c94b862d0b8a029411081d101fe06540f487eb094621246c5422b857222546a080630456067c84992970c5a06c411081ff047208fc1249197014e0944164824116d509464828987110e2cd40f780c10ca219948148b38849307fc44a82b92126088414992391c623a843538241110e34ba120c2c9122e2de488f946a847f02ec6a582eb09f508e611088f3159625a498390fc8443088411c81dd13b6014c8568a93154a0b2454042218442241211cc2b9112a07744ed81ef015a014c8d9857d1fd615340c69460845731f41c684c91fd5088648b82c911e508760ee821b80a642b2058cb330162434c8a441ef82b205744c341eb9cca3ed467341dd87de151c2549245199215dc2a384a906aa47a42bd81ef002601140bb853d0976077430585c903d6378c8a7806b16160b2c6c041ef8af647a40f7420d93d224b40498ce083eb02b40578a9c83df399407081f503de446ca3f80130a8614f41b18d2283eb51fc90084c906a907be0f783ef27f507be2bd80450a8e379a0f5c1d306990606171826b1aba0a2c13a8dde82ff430c11781eb243d03fe0bf8181033e03fa0e8c895033e35fc081838103020ad20b1ced718a6058a0e3c2c5180906be21485708357376c7718edf052235b20cccc771f1d065e1da8376809301248f64195807605b20c9ce971aba106c74e41879abe228c455417b80760454009869f07c212020b8c5ef069905ae0bd8689287a3eec01d80f704be034406a919b20ee182ca3b830b1e7a00a401141639a6237043f3415f8c9208b200ac045046a00520a4c52d0f2105064f78d0f13c9005e260837f002d049e40d820c823b3934724840b1c95006600c811d05520504093411d824e00640e3832305c2178c08e8141847e11e208ec019038e4f8c252849f1c8900660e4801909ee01fa00cc951029200bc0a08127023a128c252849f03fe15e423c8019270204d477c4149824e143c18f821d0c12334ca0287de82831dd40a0819f0f290506093832302920ec40a0414999aa1dd20a0c50f005e276a09ed0d1035d049e24f84a503bd047624f832e821700bc03f40f5802620940fb402f805e0e4403ac0531c7100be1c88221075a01d45d9810902160a9c2bd80530ad2167c6cc817703f23ecc0238e971d36336c9c08e8f1b963a74017841708bd01d65d9811d0722042c07a87730af608840c9805309620eb42bc860908f201d42e582a9045e07fc83281151b8619b404d8fbd096904762bd80f50722042c0ff83ad0ad2315408e8eb481eb0e4408583ad0af615a407a8c551d6a468c08ecedb022a3c246e1845e81eb08840c98391054e15ec07a8fb30006044c28d40f580a608840c984b10af229b42e58be301ea0c92085c57904420a9c0098288812f042c9ce8096823746e40114097924626d40ac8b51012e2bd418b8243058e0ce435d86690235043e0ac80df86721aec32b8a74812f26d44918097012a02440ac8af506361cf435d80df16a2043c19c40df85b6037a087c0df012e0aec0bd8b1a8217042c4da40df812e025406f8b97136a248c31b90fc812f025c06fd10b16a1025e06f80970f9e2c6c15d8af481bf01ac4da8af5062e043c491811b004603c433380930346037a087c013021e009e16f94430a0a009a082c10500ce511405e8350821f2e5c08786bb0cd226d457a8317023726d44918b9527d6008a087c637136a4bcc57a410b8046025457a831b1246024c5ca811f2182248a06fcfb92522028204bcb9705922bd2046c0930045016630a861d0ae101160468547022a023400985430a7a011408790ff014615dc0af82df00a6025c1728ce919da01640e58cb319f2328a04bc08d0026150c29e8045021e43fc051857702be0b7c1b38fb5030e025c6b780e900ba0d7475d4097830e025c2d0891d14cd026625c8728811b023452184a8811b30ac2a5861101460d1413685950616337474081870c1611f48d0815080b3028c6e182e519cd01167d080a3008a11fc0708f2100260fcc02c80df05ae13942548da91eb2184430280db011a026400440599f4201142d880e121fe3c8483980a3115e0b94674404582ee18442bd8045021603841f793fb014645747328fb505023372022c10b148614fc2bb83ef008a0384905894f0b3e446c089822b00b2055c17e81268217151c07084a90012028c046c8bf19ce) (ReplayFast.packedGroup 6 0x33c132859108ea264402280e10bd62fd406b821b0699035e070801b019e099423a826103ba41f495d81ad03e243441f940cf81a6035c022811680370384022801b0206033c08b422582fa045a110c1dd00fd086e01081d28423466c6fe420d9bba33b47718771075e3aea0fdc3af033107d60ee802f0af9062608980f90312443417986ac80ef01dc36b82ab004507be022948503bd078e6b583a51ad1076e20c8eda839f31dc7ce4013802620d20e5c0131b1d019e0098066824f004c09341ad80261da2082c0130209009e00980268317004c81c40c9802603220bfc01303c505d600987e282df004c40c4089802602220afc0130871050600988068263004c41541258026206a080c0130ab902f60098100810f14cc0114049994635ac6b68d651a3a095a010c021017a021c092804917664ab42f79247095e418c687801300ce526c411860b1b45049601080bd009204941a18d0f0ce22ecc84187c509f6180425b8f7d1cca225414e8e8c824b012405e802117662ee2043c0bd24ca2ecc0048bd7010d02f69328bb3009200840e5948524924ecc05e94a7223611b41a28009024a0b82024c049176618c405ed265001200840e5948524924ecc08982f1294e11b49de80bc8093008493280492536072ca42924917664ecca53911b08da0024092832305c104968c080bd9e6a39945004087a38e0cea024c03d0026008408b810103262ecc0b78049042e062c0438fc122a63c646e18175170d012601086711a1e0d1c27d8049248a1ecc23681408093008408b8193002600f440986711a1e2ecc1a3825509f607fc11292812106399478888951d1e4e0474d8e590a323ff2010c0490c1e0082024cbb3022a0d0c01e8013009242e40318125017a25fc2fc87e306c20c0205ed019017901269328009022a04c478c8286804304547dd8111007a49948f28bb300123c642f781392106099c05e80490002245c59e863902be3a5c74e8e8f270200820afcb3d133e225492590fd0642296a05ec111017a3992098d083022a0d0c0318125039e17bc78c803d02be06c4098817f1d2e3a74747802180423a620bfc8fb056e0a0c0b6cebb27ba3b82098c1cf022a3eec098415f8d3e05b424441319b023bc412d8ef4824b466c74f8fbb19ba00c475381151d1a4994718803d002601b40d881cf1d520ccc25c81a5236200a4219904a824302ac0148f5a81630354a22407b8092000203ac13104220482003c3f100ea02c40358007240a1f42003c12503ba028c0af810700f6001c09c82d504b1057e0ee90ad240a04ce0ee939b035904960ee80a3215a088c32f857d1c3a12bc0af40b1a40a17f4896920503ba0fbc024824b1cc9012e02583ef02ee24145988b3302ee261c5658b3501d204cc59c404b80060ae402482d70162231448b88f302b60c5c04e890f1222168402540b187de000c16b82b9066e01240ae809d024a18dc05882b706a504960ae8049066e276c19386bb0cae04945b28997032a2d6a092c15d00920cdc4ed83270d76195c058815d066e2adc0bf8195024a2d9a0bfc99906b225a2092c35915b502c64cf8b63032a2daa025c5b5087a076a024c1dd0092014c2be93391bd2012c42e80b1066e088455b81cb0f2501260ee821b03ba07d41068125045e014c18383ef0a6e21740588337044207ec359903103aa08ac04d857d0aaa1aec0f791d302fe388402487a105461a52115cd11153507be0ee809b060e183c9d0866d11e621944b4412581620cdc7da885d04420fbc09281ef122e231448686370ed6244a106d15d10ba02c419b822103ea0c1c0fd86bb0cae022c0ee8077242a02fc6e78dd31bb60f2448641f583ba077c05181f483f7366c19c815d122d07d6058833700a606c42b482811d5237342488cdd03ea41ac231856904f107d60ee8eaa83df05740fa8f3b018218dc7dc899f0d724d02092c8e114b607d413940b1a216087402981dd152624142be898703de1564598809301622ce2052c1dd236500060528fbf1676267448a8159014a049400983f316c22ddc049811f03f62dcc10687cf162203f40008f73154508365bb899d012e090c56f82c705cd07ee2df8027278502964ce80a5068e04960fd812505ba2cea092c125133a0c1c15c815b06721aec48a886516c102960528b3a83f7025c56f81250572267407481fb06460c8459d8b2b260e16720fdcb79012e2b7c2d081251f6a028c3078cec824b267456f8125062e0c6c59d939d0129049604b8adf01d201146af891503f6022c106812483fb456483b81fc841b00ec11a80f70096035401441fb812e2b7c0748d5f1f763372052c0a516c1064e11180a2830335b45fb8ee282131ab417b84f0819707742be40a9948a0602027c1ff1f6639c47368847053607ec20e82c28007466c1f8834703ba013c0018053236615f42f6908b1cca0882001c04f07e20d1c71c80a9047a1e6c1f883ef1c7208f4a39859f021244343ca81dd0fe2424c27d84a1094a4abc0ef800281530fc40c98e39009e0d1c0ee91b30afa17b46be8feb04420834054406780ce018c240404f9d2e0fc41f781dd0ad208ac0298e071c72167c027823d03fe0a9c1e28cf71d223a3c74d8cdb1d260e4c01880ca84570fc41f7834703ba15a48d9857d0bda422c2aa8b171d223a3c74d8e9903f206c431587310e5a)) (q (ReplayFast.packedGroup 6 0xfca03ec0271686008c0178b3100ce2d2454a807d168e034c34b407d804e2d0c011802f1662019c5a4805d07de032459f931f002e0dcc2d080e91d8a02646b1406780ce2cc41f883ed01e1019e013839105be466c04e920100fa087407880bb0aca027c06c8066813f01744838a4b0146024404f8ce080fb0b7c03e809d89e61a6a03ec12b05be0e4495d809f0435009e013812b013a01f459880270b96241c5a49181188e4a5c0c693fb152a0fbc056823b168d027603e809d004d01f6013890707da460459f837100fa2d241f8806b168e27d44c0927881a7168400b407d8256009e0138b4701ca014c6f480ca804f008c5a2805d023e15a40758907004e2a540568b030656034c5a4863500fa0fb459884db0fa608ec220873b0e821d3c0a582972529034e0698906804f039410e80df00ba241c01380eb20be2cfa06fc0bb168a039412a802302fe01740758b03164a45d400b4027968a008c02e8b470cae1d0432787130ca61d3c36c80e51606037c0138b490b6e01f41f6874d16623c5422084db06e2176402c883f073501f603e83f281cb241c01180d313ea008c07382e1000601fca218b490882039459840e7804627d45818907002e0af474b80d305c1039602e80eb120e0fc41f68b4711762cfa040c0810d5901f602e83ed167e0fc45a380eb120e01ac45d89f4805f241c1f68b3f00ba2d141f880eb07ee01f401780e9169210f42d0841f0e02196482f40df968e241c31a8b4901a701d4598802f8762466c01580130d5e18c45dd840301c9005e00b800711e2259c1f883ef159a2b2c049802f03ea33a43ce833d10a5005e03e83ed15aa2b2c478807511f6136c4b38acb159a23c40498ad10882005c13b83ad19d101f64788ad315aa2b3456787170df219640ca8966803302bc0734017959a001c56a88f102b2022c00b8acf2292193c37780d2802f2b3490280070146022c47880bf0c9e195c389874115aa0fb456588f100ea23ec26d80df017615942b6805915a61cac1d983eb18ee477403e801722f6006486840df95aa23c40ac808b14fe02b4060864f0cae1bbc3a080df159e0fb456587d300ea23ea06fcad511e2034e38b8ad2813351140f983490a6a032a03ac075008a0ae41c8802b060e004c16b8609233602ac07d809902ba0ce435b86bb0d4a195c08a8ed70046037c4b689b3047202fc19782e481330e4407d83070132034c072c1151dad034e0ac8b4f21c6008a055cbbb0a22087a04cc05d13160d744c78391131a03ec21d866a80eb004c08585ee80c701d4667402b8026006c30985f90bea20a49cc85f702de04c4a1e81bf057204548628dc3012e1fa44b688f715a22b1431c830d021e43f46da40138b5a16bc009802b0c1e018c1d892ad03de018c01583b10409018e30081a10b7e034c072860f23364e9c014402b81a61804305860f01ca16bc8f083f3024a068420081f70b7e126c754805701560084079802b1a1e0fac1df80668057018c0d885cf016205ac7dd817b03fe25140158f3d023a2a2404c82108157183c06991e10c020fcc09281f7287a06842de8401280a41f405540578202015c44740ab9d1a02ac00489e681e70e7493f9499024d03b6079812f0832339a06dc31b01d235b46b092731ac9034e2d685af01a606f4307862d00fe03b40f785ec81a7183c30084010686180420094050c1e16b406980f501b60464687828d060103d62d780f50616182c16a40d38b5e180420080f5280a034c307811906020c2c30581de823305340a7834f022d04061c8867b111d03d606b902681cb16bc300811b01ca040430780f50046182c0d0849b080250148cd81191e7a0ecca0181231a720aec57e88ff163225e457f93ed0d25046601c8a5281eb08f407a83108203180407281a10b7e16f40fb8401280a046c7df890913162c145a68159065603f48cd863100462d3c08f810107da0fc45a58097015e153c9714101966a480458b888f04fe142c06b889681cb065c0b28fbf0b5a16bc07280a10202242405681191e26047c5a741199f7e0404484808d032d04060cb81650b5a16bc07281bd012e028408090f50d761acc334903103da247c57581d50232022c00d919b0c1e008c99c8f3c8233056c09b905d0232240c307906e83db065c0b285ad0b5e06f404b90f50d76023439e419782ca3efc2d685af037a025c08088c9131626b438d815d0c720cfca3586bb0dee43ac1e6802282cb16b42d781bd012e040408d8fbf032e23244c589ad0046059415d812b12f1065e7df85ad0b5e06f404b810102360c5c5a589090046065c5a7411b8c023efc2d685af12da23dc568811b060e0c641868a35158a03d408081bd15da025c0118af3032f0e840ca40f5a80a068409181ed0935004e0de80f50025046e5798fbf15a223dc4b6811b07de008c0cb8aec823725b408f8fbf15a223dc04b90f50d7619a408d423f964e08f61848317130508e64c1897905764c32009c1dd0025067e13e819e832b05640ca41278b5e049a115c60f1f4501060a980408443020414a420383ba2f220d6c1dd215904ae70d87cf05ae517c158812b08e2365209ac01b10d9034e06987da80b70a642c6404180b60102064c053019101d6101841d00e9035e035802080370884305801b008a038401081350c16011441940cf8bde3c64244401b8036) (ReplayFast.packedGroup 6 0x2c0008d6f0326399c28c85311d7600d4a3e8ca51ff900960058d6f00663a2c13780251d3900ce10b807c804b36c4005c0011d760204424816d008a00c46ee80250012002a012c09f109237740408ee100023aec9ee81b1008a00c4005c771020e33b2000c3ad075e420c424804500621fa47708edd020e33b40008ddd1a3219b4005906b0cf219040128f471d9a0b4c089901705de01040ab40019e324ecc0018f191dc23b7400d866d020e211c00084db072e02547a3822f210a40141f2846d021100060018ced108e35bc6ee80331dc200c424583af00020fcc26e83d502f219dc31e86cd07763b3c2ed8ec50e3e0de40268abf038a1f42036c0532535018600180990b663c646e180970c6a018404589df11ae027c92480ff08d201b483e8db106de43447bd409f816e19b40dd87e88133071478c40619e3201842668b0917620a4c78c85b303c60dc46e1809905a2000c46b809713ee0fb405a8a0e8133000c2e788af1dc23adc0cf8e868117000c03f82b91b86028404b8e650116002409c88d70c6a02b48d789f705a2277c04c8fe30fda49d41a240999b86277c5008069027202642e88f5d1dee0c8c0c14099808a079c083820c8117000c03f82b91b86025c0508551031a022c46b91c30e4602dc237836f002d022e001818d012e02842a8808b0ea240c435987390f0e05cc5a9836f2385022e0018097124a18d426e81ae80ff0ae46e180a100fe0b5c8e1407f9b86002446b80ad0006370c0048fbf012e235c10a89f680db3d140a883351d15014e04c8fbb00da000c04b8223068a010c113808b0056014c7fa812d014247bc01185c7058a040c11f89b712e625d400b863503b101b60968dc280a708640218223044e38749069008806f0f8496c40319db600c48cd8eb88063027c029800300fe01b474d80371dc600c46ed8edf21aa3fdc13f80a480db045404f4037813e00dc08a8e9a806f000c0368e3d082e00c46ed8037017d01b620b809f007601540608391073201b40e48ede8183000c0188ddb013e045474d80c91aed02fe0d280c08063027c7dd8ceb21063ae401881151d3600841d88edb1dbe02fc71e8053034902fe841802107623b7c68e809f022a3a6c76d85d71f7633ac75c80310722070485c8ee3082e007436387270caa0d84744409f9db6000c03f8d6d23363ae420c80c3013e0e440658ddb017e06aa065c0c3013e01ac1c8919b1d7235b404c803508323b7c1dc86c30c823b8c17485d10f0649243da8e890db638f2061c09f00d60e448cd8eb91ada030c04080090196376ca4280ff1dc61e0c74440cb9d723b6c20c8edf07221ec474482a101963b8c4c884e7034e08aa065c03508320ee4363870f0ba21132061c00300fe3a6c76f90d5013217bc0c0409f9db6000c04f80210186032603f90d48187000c04f919b1d7235b403f84190362446c0108ddb1dbe00241cc80550f623844744409f8042466c75c8edb01023b7c1cc809f0355002e1d6800a818301fc76f409f9bb635b404f80bfa1620a2c052c60f1d55027e6b681db1d710206001807e80a7105c2058ee3239a3b52028d21328164202027c02b02cd001e04286ad25b2001a025c2210d5900fe46689c9018626ea003c0810395000e1f88007000500560f0809c801b370c01140078096014c1f78015007e00342cf800703ba032c0d68557263204cc04f89fc8097014c1f78015007e00ec2cf800703ba0c0c153820b078a370c04d8022802b014c03680552196005405284cf00960294029817700060fbc06585e70572457404f81f880970054029806d00aa446c531817700a2432c00381dd06da000c1f78e650d5a0214025809b03d1005600a820b000500561d681dd00a6000c08a80210626167c05e800706060a9c0278015057201b402a911b14c605dc1f783c50312026c11781d080f70e44010405380d6014c2b4807b021a032a057cf6b242a073a053cedf1d6e31dc1e7921519d1027e93f8e64813b466c74740998042024603591c680fb0bb43c28ec3030a0b3c19240759dae008a033c52900b349dc2b9944102ad00be00985ee803f006c017824d022a000c03f80211f764e841f9801f00b20f847b08cf7197e06642eb80130c1e250447d40598bde0f8409a401f805e0934010803b04d2041408a800300fe044411283f30176511406a93a1003606c40538fbb00ba008c00f85ef1f361a14665892b02861c4447a8ae915b223ec28a815909d5007e00f80130c02183c0fe8305046a081c523402f822a0462013c067168e0fbc59f8b45005e2cc40138b4306e6241c057805913ea0174075905f0c9e1bbc1ed86230ca61b6408f81a902d203f42128b03073e04ac2708b4880cf00bc598890700ea00bc598805913ea137c2b4802716862d24287843f1db100be0138b43005e008a02cc05d004e2d0c0338b490b6a241c011802f087a2cc403e8a4b0122016410e83ef152a2cfc05683730de9016602e890700fa292c04880271686008c0178b3101d6019c5a48b4709b60264060864f0cae1c4c3a0805907ea2d1204ccb47004e2d0c011802f1662019c5a4890700ba03ac03e8a4b012202643fa84db087a16d40a28147013a194c32886570e0e19943a084270ada105484e409d920e017403e8a4b012202fa04cd4b90ea901f60138b43004600bc03e821d0346))) (q (q (ReplayFast.packedGroup 6 0x6c01080810026203c0028ed720c223ec578800300462b7426d843f015d004e02180bb0aca00ac009877b0252161c422811724c245ea00bc0150056006c0328009003a005c04083a900d201ac01280190006008c0ef80a303f6228c79e8cbf0516349c18740258c0200ac1148a3903e205d417f8a7d03ca02f4760815704ba20b43234019805601ac1d4806500321f1479b83450c7500661c880090036007400b802b075201ac01283ed274e18bc36b9151020603340c3811700320ae402e80e900a90096015801b025245042a693a70dae0334016801900ba009407480db1abd009647d803f15ce2b941238ac28033006c6d38d0111463d841458b55081e23ec689843d11f1005e00d801d00120fb440786131fea17d400b8ed70b2624fc21686f0802f184c2f88e1d0006008c00b920d063a1ea400c401d80264ce440781cc802f228c79e80030c261c942f88026802b006c00a9083002e007440786131c3a17c401283ed039a017c0378ed70006008c39288a3004f0a3c00cc96d11ee2bcc00c8aec804b008400a401d802a00ac8ac877b009e01141f68020802f014c0514015a3360204015801b003a22340098029274e00cc02183d5002a00940519205241a44a4083803900164e7451c8077020602a447782bf112a016447d8625002d009600d8e0f004a009c65f40158036007444680290066180401580150686045c08c8d0f156e040c7be805720ee22aa00ac02b05720d1400a40338c0200ac1f6804d0c8e4544081800b022e01b40f7803514c100a600d801d111a004c3e280b300520fb403483a900be050407c8088805300ac00d801d111a4564300815f08da1f1405980130052226453e8ac120ee288411a81b105b203bc732830b038d00a600d802b003a223400980b3004a1444094804307aa383c21586d7004e0174036802901da0122013cda711463cf47b08b55041e103c68982571ebd0096001802311463cf465f81990516064200ec02b00361dec407801d211a45041c28042803b006c015877b0c2617c47fa859300460074081800b00ce026a00ec00301421544196805b0f5223ec55c8abb12da23dc5788af30c6a056405680fd023e063a00ac02300ba2adc01380eb002a007417386b7007e23ec6588ae4803b48bc9a38040802b246c5c48b8b06b22b9a005c2f9201900060008009072201b42d98849001639546e1801522863aec75b80251ac1005609f8ddd1b9e0074363870f089900061c8809d002a00c46ae80331dca1b2c340806d0e3a450c000803300620e4400a809d00da3b9436586811aba3e243078e8c806700246e5403181c200c41c88009013a00546fc80b11e4e3b9436086fb00da2bec01d8e9702fa097c777926d23b63c7421083ab0fae06ca018c0091b960e440708009013a005401d91ed288a097c06880311f763b94362873506b6183c0099077068616ac5e88cf7224e08fc7814031a88a031c01d91ed01623eec1c88015013a3b9436086fb1d2e002401882330ee200cc7948e8b0386476c78f842107561f5c0ce40338722005404e8ee50d821bec74b827b1dd2160405c83fd1dce10841d587d7036900c677286c70e4e1b2c340900319de1a6467f4015802a027474b840b01623a52004c0910012220a008c10312e9002601b9083176600f4035800917ae020c94c824500fd002603581e7007a00dc84180e1072201cc6e1902700a62ecc00880330062002446b808d126d00c601880030572420c39180ff21a23f8c2b5806116a624943d28b9080e700dc5d981e700d6409c23490ed05c241f40b8403d842e00dc029908301c201ac6e1803d022601c614d8022807b2ecc5eb8bb8806f0d8408a8037042e2ecc0674037822a01ac1b0805303fe420c01e80e11766409c12f8bd71ee211a401b8073050a08dc0188e5f1e32026c29c88fb0e663f340388e571cb209c47334073916e05c201bc06b204e11ac01e800f006e43441e2403784be00dc07b406f86523cf4011406d83fe028c039806f00f2184442391a3006201b420b919b1ce101e6037801b1a5101ce03781ff0c1e34a410084a70405018626e806080df07fc06b905680db021c001c003012d017e001819a80b3000c1574055800619ba026c0032461012e00188ae808b000c2b3404380060fca020c003171900fe0018ae880274ce4094947700260f7402f808502ad004e02080430c16183ca01822d0102002405183451cb64ce412281550026474c090803f07da011201fc0810012028c38483b31aa200fc455803503a5010e02194030095010e02191ee8097183c3058231248d011602681ea8083004c8ac9339025249dc3008b2f28060f0402c83d9055a04f201ac045013600d40e28055022621fc02c8525025100d6022809b290a00d4020822f0416002408a8c550c1e0584009813b009a01ac4e588bf0095013600183f30e9a29b2025c0ed19450106022809b1bf614b406e9277009500d60ff8dfb1f6500ce8cd8ce719da106c03c8ce901c6337c78883b907321b1c36180c50e4e190466c803319ca165c67480090f6a331a019cce70b0242ca012c1b90521002e84183af27421e82000c00b00f6002c0008081004a23f4756804500da00c47708d6f1d76123c6768ca504a6084c09786c50b32082403780731cce2f0c7674025804a006c0184025804a) (ReplayFast.packedGroup 4 0x3c1e181351c5251a45234003800600047dd90b90036007c1a1806d006208d40234003a336006c000801f003a0d0c001802b1fea203c70e800f0ac63fec88a806f0f3633dc4554003a10247342fa86128003006c00186090c1e001423c919b0012020400583ed00ca00040358107022621fc003800d1776062c2a2852f1dae01c2006c00b07da0204001860f00020194002847900d621fc00381070012466c00680130a8a01d2003d47707820524003400d820e17cc006400b810200248cd80030c1e1824021800b0f8a02ac059874d001b004c006400b80860204004919b0006001423c860f0a8a3b5c011800b022e00bc081858717e648540db88fb12da23dc049824e8017000c307919b000a151476b8609011e010c040800b05ea4124045400b8226041c0118043010200248cd84790c1e006c009857308e611ec2e682d30096029a002c00500130024010400580060014191919b267218b4307801b0102422c2f39141002a008c009920d020e002c202801100ed0056040860f1dae03ec1a5840500020fb40838c4b25b100168cd93390c5a000c307801b0146020484585e72282001424180130046058c0318a308027006c4518f610e4a32fc67c8198800b000c307815302260d2c09a80748007466c00a80170086075c05d85650056)) (q (ReplayFast.packedGroup 1 0x466c0048fbb010200ec018802f23da003c08c800507861c1409a8e28800b000400f803b2782014453e8081005e00c47dd80092336000c30783ed00da) (ReplayFast.packedGroup 0 0x408a8003000201ac00f40038002007c1f680030c1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27163 : (runProg 6 (evenMask 217) (s27163,get4 s27163 0) p27163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h68 h72 h76 h88 h90 h102 h108 h112 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u126 (R u112 Z3293 112) 126) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u110 := (R (R u112 (R (R (R Z2503 u80 80) u108 108) u111 111) 112) u128 128)
  have u104 := (R (R u112 (R (R (R Z2505 u80 80) u108 108) u111 111) 112) u128 128)
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2386 110) 112) 126)
  have u78 := (R u126 (R u112 (R u110 Z2390 110) 112) 126)
  have good : Claims4 f s27163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4290,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1081,(R Z5270 u106 106),Z1081,Z1081⟩,⟨Z2125,Z6222,Z2125,Z2125⟩,⟨(R u126 (R u110 Z3209 110) 126),Z7246,(R u126 (R u110 Z3209 110) 126),(R u126 (R u110 Z3209 110) 126)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4590 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1300,(R Z5421 u90 90),Z1300,Z1300⟩,⟨(R u113 Z2537 113),Z6619,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,(R (R Z7490 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4836 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1496,Z5598,Z1496,Z1496⟩,⟨Z2691,Z6982,Z2691,Z2691⟩,⟨Z3715,Z7633,Z3715,Z3715⟩⟩,⟨⟨Z903,(R (R Z5129 u78 78) u102 102),Z903,Z903⟩,⟨Z1799,(R (R Z5796 u102 102) u106 106),Z1799,Z1799⟩,⟨(R u49 Z2920 49),Z7106,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨(R Z4008 u72 72),(R Z7790 u108 108),(R Z4008 u72 72),(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4358,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1112,(R Z5313 u90 90),Z1112,Z1112⟩,⟨Z2189,(R (R Z6355 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u63 Z3244 63),(R Z7284 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4628,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1369,(R Z5468 u109 109),Z1369,Z1369⟩,⟨(R u113 Z2569 113),Z6886,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3555,(R (R Z7513 u24 24) u88 88),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4878 u72 72) u109 109),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u126 Z1535 126),Z5650,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u113 Z2732 113),Z7008,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3765,(R Z7662 u108 108),Z3765,Z3765⟩⟩,⟨⟨Z949,(R (R Z5157 u78 78) u102 102),Z949,Z949⟩,⟨(R (R Z1844 u4 4) u40 40),Z6039,(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨Z2981,(R Z7147 u108 108),Z2981,Z2981⟩,⟨(R Z4126 u78 78),(R Z7848 u108 108),(R Z4126 u78 78),(R Z4126 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4438,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1171,Z5349,Z1171,Z1171⟩,⟨Z2256,(R (R Z6395 u24 24) u88 88),Z2256,Z2256⟩,⟨Z3320,Z7320,Z3320,Z3320⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4752 u72 72) u78 78),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1399,(R Z5522 u90 90),Z1399,Z1399⟩,⟨(R u113 Z2623 113),Z6911,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3632,(R (R Z7536 u24 24) u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z728 15),(R Z5075 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1631 u24 24),(R (R Z5718 u102 102) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u126 Z2788 126),Z7041,(R u126 Z2788 126),(R u126 Z2788 126)⟩,⟨Z3831,Z7697,Z3831,Z3831⟩⟩,⟨⟨(R u68 Z999 68),Z5196,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1918 u102 102) u109 109),Z6079,(R (R Z1918 u102 102) u109 109),(R (R Z1918 u102 102) u109 109)⟩,⟨(R u127 Z3051 127),Z7191,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4520 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1282 u90 90),(R Z5384 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2511 49),Z6527,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3420,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3420,Z3420⟩⟩,⟨⟨Z455,(R Z4789 u72 72),Z455,Z455⟩,⟨(R Z1442 u90 90),(R (R Z5551 u90 90) u102 102),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2667,(R (R Z6950 u24 24) u88 88),Z2667,Z2667⟩,⟨Z3663,(R (R Z7565 u24 24) u88 88),Z3663,Z3663⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5097 u78 78) u109 109),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1733,(R Z5758 u102 102),Z1733,Z1733⟩,⟨(R u127 Z2849 127),(R (R Z7085 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3881,(R Z7743 u108 108),Z3881,Z3881⟩⟩,⟨⟨Z1046,(R Z5232 u90 90),Z1046,Z1046⟩,⟨(R u104 Z2007 104),Z6147,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3101,Z7216,Z3101,Z3101⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4306,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1085,(R (R Z5278 u102 102) u106 106),Z1085,Z1085⟩,⟨(R (R Z2134 u106 106) u109 109),Z6255,(R (R Z2134 u106 106) u109 109),(R (R Z2134 u106 106) u109 109)⟩,⟨(R u126 (R u110 Z3213 110) 126),Z7251,(R u126 (R u110 Z3213 110) 126),(R u126 (R u110 Z3213 110) 126)⟩⟩,⟨⟨Z244,(R (R Z4595 u102 102) u106 106),Z244,Z244⟩,⟨Z1304,(R Z5429 u90 90),Z1304,Z1304⟩,⟨Z2541,Z6663,Z2541,Z2541⟩,⟨Z3506,(R (R Z7499 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4852 u72 72) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1501,Z5606,Z1501,Z1501⟩,⟨Z2695,(R Z6987 u108 108),Z2695,Z2695⟩,⟨Z3721,Z7642,Z3721,Z3721⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z5139 u78 78) u102 102),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1813,(R (R Z5802 u102 102) u109 109),Z1813,Z1813⟩,⟨(R u113 Z2943 113),Z7119,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨(R (R Z4016 u72 72) u102 102),(R Z7809 u108 108),(R (R Z4016 u72 72) u102 102),(R (R Z4016 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4380 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1122,(R Z5327 u90 90),Z1122,Z1122⟩,⟨Z2214,(R (R Z6363 u24 24) u88 88),Z2214,Z2214⟩,⟨(R u127 Z3254 127),Z7292,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4652 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1376,(R Z5481 u106 106),Z1376,Z1376⟩,⟨(R u113 Z2573 113),Z6893,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3578,(R (R Z7519 u24 24) u88 88),Z3578,Z3578⟩⟩,⟨⟨Z676,(R Z5057 u78 78),Z676,Z676⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5660,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2743 113),Z7015,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3793,Z7677,Z3793,Z3793⟩⟩,⟨⟨Z965,(R (R Z5162 u78 78) u102 102),Z965,Z965⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z6047 u24 24) u88 88),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R Z2990 u62 62),Z7162,(R Z2990 u62 62),(R Z2990 u62 62)⟩,(R (R Z4136 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1180 u88 88),Z5363,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2266 u12 12),Z6443,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3328,Z7343,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4761 u72 72) u78 78) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,(R Z5530 u90 90),Z1407,Z1407⟩,⟨(R u113 Z2634 113),Z6921,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3639,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5079 u78 78) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1659,(R Z5723 u102 102),Z1659,Z1659⟩,⟨(R u126 Z2797 126),Z7047,(R u126 Z2797 126),(R u126 Z2797 126)⟩,⟨Z3848,(R Z7707 u108 108),Z3848,Z3848⟩⟩,⟨⟨(R u68 Z1006 68),Z5200,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1930,Z6094,Z1930,Z1930⟩,⟨(R u127 Z3062 127),(R (R Z7202 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4178 u78 78)⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),(R Z4528 u106 106),(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨Z1287,Z5394,Z1287,Z1287⟩,⟨(R u113 Z2525 113),(R Z6551 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,Z7411,Z3456,Z3456⟩⟩,⟨⟨Z478,(R Z4797 u72 72),Z478,Z478⟩,⟨Z1470,(R (R Z5556 u90 90) u102 102),Z1470,Z1470⟩,⟨Z2672,(R (R Z6956 u24 24) u88 88),Z2672,Z2672⟩,⟨Z3670,Z7572,Z3670,Z3670⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5105 u78 78) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5765,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2859,(R (R (R Z7090 u24 24) u88 88) u108 108),Z2859,Z2859⟩,⟨(R (R Z3978 u72 72) u78 78),Z7758,(R (R Z3978 u72 72) u78 78),(R (R Z3978 u72 72) u78 78)⟩⟩,⟨⟨Z1053,(R Z5238 u102 102),Z1053,Z1053⟩,⟨Z2022,Z6162,Z2022,Z2022⟩,⟨(R Z3119 u128 128),(R Z7222 u108 108),(R Z3119 u128 128),(R Z3119 u128 128)⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4322,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z5289,Z1095,Z1095⟩,⟨Z2144,(R (R Z6295 u24 24) u88 88),Z2144,Z2144⟩,⟨(R u126 (R u110 Z3223 110) 126),Z7256,(R u126 (R u110 Z3223 110) 126),(R u126 (R u110 Z3223 110) 126)⟩⟩,⟨⟨Z261,(R (R Z4602 u102 102) u109 109),Z261,Z261⟩,⟨Z1308,(R Z5447 u106 106),Z1308,Z1308⟩,⟨(R u49 Z2545 49),(R Z6679 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3525,(R (R Z7503 u24 24) u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4862 u72 72),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1506,Z5614,Z1506,Z1506⟩,⟨Z2699,Z6993,Z2699,Z2699⟩,⟨Z3732,(R Z7647 u108 108),Z3732,Z3732⟩⟩,⟨⟨Z925,(R Z5145 u78 78),Z925,Z925⟩,⟨Z1818,(R Z5821 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2953 113),Z7129,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨(R (R Z4024 u72 72) u106 106),Z7817,(R (R Z4024 u72 72) u106 106),(R (R Z4024 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4396 u90 90) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1126 u88 88),(R (R Z5331 u90 90) u102 102),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z6371 u24 24) u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 Z3261 127),(R (R Z7309 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4676 u109 109),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1389,(R Z5492 u106 106),Z1389,Z1389⟩,⟨(R u113 Z2577 113),Z6902,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3613,(R (R Z7523 u24 24) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z692,(R Z5062 u78 78),Z692,Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5708 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2753,(R Z7028 u108 108),Z2753,Z2753⟩,⟨Z3799,Z7687,Z3799,Z3799⟩⟩,⟨⟨Z970,(R Z5170 u78 78),Z970,Z970⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6058,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7172,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R Z4148 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4482,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1238,(R Z5373 u102 102),Z1238,Z1238⟩,⟨(R Z2317 u46 46),Z6463,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3393,(R Z7389 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u65 Z437 65),(R Z4773 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1426 76),(R (R Z5535 u90 90) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2647,Z6937,Z2647,Z2647⟩,⟨Z3645,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5083 u78 78) u109 109),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5735 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2815 63),Z7052,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3861,(R Z7724 u108 108),Z3861,Z3861⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5215 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z1946 u40 40) u46 46),Z6110,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z3085,(R (R Z7206 u24 24) u88 88),Z3085,Z3085⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4544,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1292,(R Z5401 u106 106),Z1292,Z1292⟩,⟨(R u113 Z2529 113),Z6571,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3464,Z7451,Z3464,Z3464⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4815 u72 72) u90 90),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1480,(R (R Z5566 u90 90) u106 106),Z1480,Z1480⟩,⟨Z2681,Z6960,Z2681,Z2681⟩,⟨Z3682,Z7577,Z3682,Z3682⟩⟩,⟨⟨Z875,(R (R Z5112 u78 78) u90 90),Z875,Z875⟩,⟨Z1765,(R Z5772 u106 106),Z1765,Z1765⟩,⟨(R (R Z2884 u24 24) u40 40),Z7095,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨(R Z3986 u72 72),Z7766,(R Z3986 u72 72),(R Z3986 u72 72)⟩⟩,⟨⟨Z1063,Z5256,Z1063,Z1063⟩,⟨(R u112 (R u104 Z2073 104) 112),(R (R Z6179 u24 24) u88 88),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨Z3124,Z7228,Z3124,Z3124⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4340,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,Z5300,Z1108,Z1108⟩,⟨Z2151,Z6346,Z2151,Z2151⟩,⟨(R u63 Z3234 63),(R Z7267 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z270,(R Z4616 u102 102),Z270,Z270⟩,⟨Z1355,Z5462,Z1355,Z1355⟩,⟨(R u49 Z2549 49),Z6703,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3538,(R (R Z7509 u24 24) u88 88),Z3538,Z3538⟩⟩,⟨⟨Z618,(R (R (R Z4869 u72 72) u102 102) u106 106),Z618,Z618⟩,⟨Z1514,(R (R Z5633 u106 106) u109 109),Z1514,Z1514⟩,⟨(R u49 Z2707 49),Z7000,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3739,(R Z7655 u108 108),Z3739,Z3739⟩⟩,⟨⟨Z940,(R Z5151 u78 78),Z940,Z940⟩,⟨Z1832,Z6030,Z1832,Z1832⟩,⟨Z2961,Z7136,Z2961,Z2961⟩,⟨(R Z4038 u72 72),Z7841,(R Z4038 u72 72),(R Z4038 u72 72)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4426,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1153 u24 24),(R Z5338 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2241 u111 111),(R (R (R Z6383 u24 24) u88 88) u108 108),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3273 63),(R (R (R Z7315 u24 24) u88 88) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4698 u109 109),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1394,(R (R Z5514 u90 90) u106 106),Z1394,Z1394⟩,⟨(R u49 Z2598 49),Z6906,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3617,(R (R Z7529 u24 24) u88 88),Z3617,Z3617⟩⟩,⟨⟨(R Z696 u46 46),(R Z5070 u78 78),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z1627 u24 24),(R Z5712 u109 109),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2778 u62 62),Z7036,(R Z2778 u62 62),(R Z2778 u62 62)⟩,⟨Z3826,(R Z7692 u108 108),Z3826,Z3826⟩⟩,⟨⟨Z985,(R (R Z5178 u78 78) u109 109),Z985,Z985⟩,⟨Z1893,Z6069,Z1893,Z1893⟩,⟨(R u63 Z3037 63),Z7186,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4158 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4502,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1259,Z5379,Z1259,Z1259⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6490,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3399,(R (R Z7399 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z447 65),(R Z4781 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1437 76),(R (R Z5542 u90 90) u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2662,(R (R Z6946 u24 24) u88 88),Z2662,Z2662⟩,⟨Z3654,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3654,Z3654⟩⟩,⟨⟨(R u15 Z760 15),(R Z5089 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5753 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2840 127),Z7080,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3866,(R Z7736 u108 108),Z3866,Z3866⟩⟩,⟨⟨Z1031,(R Z5224 u90 90),Z1031,Z1031⟩,⟨(R Z2001 u40 40),Z6131,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3092,(R (R Z7212 u24 24) u88 88),Z3092,Z3092⟩,Z4214⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4564 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1296,Z5415,Z1296,Z1296⟩,⟨(R u113 Z2533 113),Z6595,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,(R Z7480 u108 108),Z3489,Z3489⟩⟩,⟨⟨Z512,(R (R Z4820 u72 72) u90 90),Z512,Z512⟩,⟨Z1491,(R Z5584 u90 90),Z1491,Z1491⟩,⟨Z2686,(R Z6977 u108 108),Z2686,Z2686⟩,⟨Z3688,Z7604,Z3688,Z3688⟩⟩,⟨⟨Z887,(R (R Z5120 u78 78) u106 106),Z887,Z887⟩,⟨Z1788,Z5786,Z1788,Z1788⟩,⟨(R u104 Z2891 104),Z7099,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨(R (R Z3996 u72 72) u90 90),Z7774,(R (R Z3996 u72 72) u90 90),(R (R Z3996 u72 72) u90 90)⟩⟩,⟨⟨Z1072,Z5265,Z1072,Z1072⟩,⟨Z2104,Z6194,Z2104,Z2104⟩,⟨(R u127 (R u126 Z3154 126) 127),Z7236,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩,Z4282⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4294 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1082,(R Z5272 u109 109),Z1082,Z1082⟩,⟨(R (R Z2130 u106 106) u109 109),Z6223,(R (R Z2130 u106 106) u109 109),(R (R Z2130 u106 106) u109 109)⟩,⟨(R u126 Z3210 126),Z7247,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4592 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1301,(R (R Z5422 u90 90) u102 102),Z1301,Z1301⟩,⟨(R u113 Z2538 113),Z6623,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3498,(R (R Z7491 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4842 u72 72) u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1497,(R Z5599 u102 102),Z1497,Z1497⟩,⟨Z2692,Z6983,Z2692,Z2692⟩,⟨Z3716,Z7635,Z3716,Z3716⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z5131 u78 78) u106 106),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1800,(R (R (R Z5797 u102 102) u106 106) u109 109),Z1800,Z1800⟩,⟨(R u49 Z2921 49),Z7107,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨(R Z4010 u72 72),(R Z7803 u108 108),(R Z4010 u72 72),(R Z4010 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4362,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1119,Z5317,Z1119,Z1119⟩,⟨Z2191,(R (R Z6358 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u63 Z3245 63),(R Z7286 u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4632 u109 109),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1370,Z5470,Z1370,Z1370⟩,⟨(R u113 Z2570 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3560,(R (R Z7514 u24 24) u88 88),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4886 u72 72) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u126 Z1541 126),Z5653,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u113 Z2733 113),Z7010,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3769,Z7665,Z3769,Z3769⟩⟩,⟨⟨Z950,(R (R (R Z5158 u78 78) u102 102) u106 106),Z950,Z950⟩,⟨(R u104 Z1845 104),Z6042,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2986 u62 62),Z7150,(R Z2986 u62 62),(R Z2986 u62 62)⟩,⟨(R Z4130 u78 78),Z7852,(R Z4130 u78 78),(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4442 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1176 u88 88),Z5352,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2263 u48 48),(R (R Z6398 u24 24) u88 88),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3324,Z7331,Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z4754 u72 72) u78 78) u90 90),(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1401,(R (R Z5523 u90 90) u102 102),Z1401,Z1401⟩,⟨(R u113 Z2624 113),Z6915,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3633,(R (R Z7537 u24 24) u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z730 15),(R Z5076 u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5719 u102 102),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u126 Z2790 126),Z7042,(R u126 Z2790 126),(R u126 Z2790 126)⟩,⟨Z3832,(R Z7700 u108 108),Z3832,Z3832⟩⟩,⟨⟨Z1000,Z5197,Z1000,Z1000⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z6082 u108 108),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u127 Z3056 127),Z7192,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z4522,(R u76 (R u68 Z175 68) 76),(R u76 (R u68 Z175 68) 76)⟩,⟨(R Z1283 u90 90),(R (R Z5385 u102 102) u109 109),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2514 49),Z6535,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3451,(R (R Z7408 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨Z459,(R (R Z4790 u72 72) u102 102),Z459,Z459⟩,⟨Z1447,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1447,Z1447⟩,⟨Z2669,(R (R Z6951 u24 24) u88 88),Z2669,Z2669⟩,⟨Z3665,(R (R Z7566 u24 24) u88 88),Z3665,Z3665⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5102 u78 78) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1735,(R Z5759 u102 102),Z1735,Z1735⟩,⟨(R u127 Z2850 127),(R (R Z7086 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3882,Z7747,Z3882,Z3882⟩⟩,⟨⟨Z1048,(R Z5233 u90 90),Z1048,Z1048⟩,⟨(R u104 Z2009 104),(R Z6150 u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3106,Z7217,Z3106,Z3106⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4314 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1086,(R Z5282 u102 102),Z1086,Z1086⟩,⟨Z2138,(R Z6275 u108 108),Z2138,Z2138⟩,⟨(R u126 (R u110 Z3220 110) 126),(R Z7252 u108 108),(R u126 (R u110 Z3220 110) 126),(R u126 (R u110 Z3220 110) 126)⟩⟩,⟨⟨Z247,(R (R Z4596 u102 102) u106 106),Z247,Z247⟩,⟨Z1305,Z5432,Z1305,Z1305⟩,⟨(R u49 Z2542 49),Z6667,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3510,(R (R Z7500 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z555 79),(R Z4857 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1502,(R Z5608 u102 102),Z1502,Z1502⟩,⟨Z2696,Z6990,Z2696,Z2696⟩,⟨Z3725,Z7643,Z3725,Z3725⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5141 u78 78) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1814,(R (R Z5809 u102 102) u109 109),Z1814,Z1814⟩,⟨(R u113 Z2946 113),Z7122,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨(R Z4018 u72 72),(R Z7810 u108 108),(R Z4018 u72 72),(R Z4018 u72 72)⟩⟩⟩,⟨⟨⟨Z35,(R Z4384 u90 90),Z35,Z35⟩,⟨(R Z1123 u88 88),(R Z5328 u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2229,(R (R Z6366 u24 24) u88 88),Z2229,Z2229⟩,⟨(R u127 Z3256 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4656 u106 106) u109 109),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1382,(R Z5488 u106 106),Z1382,Z1382⟩,⟨(R u113 Z2574 113),(R Z6896 u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3589,(R (R Z7520 u24 24) u88 88),Z3589,Z3589⟩⟩,⟨⟨Z682,(R (R Z5059 u78 78) u90 90),Z682,Z682⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5669,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2744 113),(R Z7022 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3794,(R Z7681 u108 108),Z3794,Z3794⟩⟩,⟨⟨Z966,(R (R Z5163 u78 78) u102 102),Z966,Z966⟩,⟨(R u68 Z1854 68),Z6050,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2991 u62 62),(R Z7165 u108 108),(R Z2991 u62 62),(R Z2991 u62 62)⟩,(R Z4140 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4470,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1181,(R Z5364 u102 102),Z1181,Z1181⟩,⟨(R (R Z2267 u12 12) u48 48),Z6446,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3372,Z7347,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4766 u72 72) u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1409,(R Z5532 u90 90),Z1409,Z1409⟩,⟨(R u113 Z2635 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3641,(R (R Z7543 u24 24) u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z741 15),(R Z5080 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5725 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2802 u102 102),(R Z7048 u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3849,Z7710,Z3849,Z3849⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5201 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1931,Z6095,Z1931,Z1931⟩,⟨(R u127 Z3063 127),(R (R Z7203 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4180 u78 78)⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),(R Z4534 u109 109),(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨Z1289,Z5395,Z1289,Z1289⟩,⟨(R u113 Z2526 113),Z6558,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,Z7426,Z3458,Z3458⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4799 u72 72) u90 90),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1471,(R (R Z5557 u90 90) u102 102),Z1471,Z1471⟩,⟨Z2673,(R (R Z6957 u24 24) u88 88),Z2673,Z2673⟩,⟨Z3671,(R Z7573 u108 108),Z3671,Z3671⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5106 u78 78) u90 90) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5766,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2870,(R (R Z7092 u24 24) u88 88),Z2870,Z2870⟩,⟨(R (R Z3980 u72 72) u78 78),(R Z7760 u108 108),(R (R Z3980 u72 72) u78 78),(R (R Z3980 u72 72) u78 78)⟩⟩,⟨⟨Z1057,(R Z5240 u106 106),Z1057,Z1057⟩,⟨(R Z2029 u111 111),Z6163,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R Z3120 u108 108) u128 128),Z7224,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩,(R Z4258 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4326,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1096,Z5290,Z1096,Z1096⟩,⟨Z2145,Z6311,Z2145,Z2145⟩,⟨(R (R u126 Z3225 126) u128 128),(R Z7260 u108 108),(R (R u126 Z3225 126) u128 128),(R (R u126 Z3225 126) u128 128)⟩⟩,⟨⟨Z262,(R (R Z4604 u102 102) u109 109),Z262,Z262⟩,⟨Z1341,Z5454,Z1341,Z1341⟩,⟨(R u49 Z2546 49),(R Z6682 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3527,(R (R Z7504 u24 24) u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),(R (R Z4863 u72 72) u109 109),(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1508,Z5615,Z1508,Z1508⟩,⟨Z2700,Z6995,Z2700,Z2700⟩,⟨Z3733,Z7649,Z3733,Z3733⟩⟩,⟨⟨Z926,(R Z5146 u78 78),Z926,Z926⟩,⟨Z1820,(R Z5823 u109 109),Z1820,Z1820⟩,⟨(R u113 Z2955 113),Z7131,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨(R Z4028 u72 72),(R Z7834 u108 108),(R Z4028 u72 72),(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4400 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,(R Z5332 u90 90),Z1127,Z1127⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z6378 u24 24) u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R Z7310 u24 24) u88 88),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u79 Z340 79),Z4682,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1390,(R Z5509 u90 90),Z1390,Z1390⟩,⟨Z2593,(R (R Z6903 u24 24) u88 88),Z2593,Z2593⟩,⟨Z3614,(R (R Z7525 u24 24) u88 88),Z3614,Z3614⟩⟩,⟨⟨(R Z693 u46 46),(R Z5063 u78 78),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5709,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2769,(R Z7029 u108 108),Z2769,Z2769⟩,⟨Z3810,Z7688,Z3810,Z3810⟩⟩,⟨⟨Z972,(R (R Z5172 u78 78) u106 106),Z972,Z972⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨Z3018,(R (R Z7174 u24 24) u88 88),Z3018,Z3018⟩,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4488 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1239,Z5374,Z1239,Z1239⟩,⟨(R Z2318 u46 46),(R Z6474 u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3394,Z7395,Z3394,Z3394⟩⟩,⟨⟨(R u65 Z440 65),(R Z4774 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u76 Z1428 76),(R (R Z5537 u90 90) u109 109),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2655,Z6940,Z2655,Z2655⟩,⟨Z3647,(R (R Z7554 u24 24) u88 88),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z751 79),(R Z5085 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5736 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2826 63),(R (R Z7054 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3862,(R Z7725 u108 108),Z3862,Z3862⟩⟩,⟨⟨(R Z1018 u88 88),Z5220,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R (R Z1950 u40 40) u46 46),(R (R Z6114 u24 24) u88 88),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z3086,(R (R Z7207 u24 24) u88 88),Z3086,Z3086⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4546,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1293,Z5405,Z1293,Z1293⟩,⟨(R u113 Z2530 113),Z6579,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R Z7456 u108 108),Z3465,Z3465⟩⟩,⟨⟨Z484,(R (R Z4816 u72 72) u90 90),Z484,Z484⟩,⟨Z1481,(R (R (R Z5567 u90 90) u106 106) u109 109),Z1481,Z1481⟩,⟨Z2682,Z6971,Z2682,Z2682⟩,⟨Z3683,Z7587,Z3683,Z3683⟩⟩,⟨⟨Z876,(R (R Z5113 u78 78) u90 90),Z876,Z876⟩,⟨Z1770,Z5776,Z1770,Z1770⟩,⟨(R (R Z2885 u24 24) u40 40),Z7096,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨(R Z3988 u72 72),Z7767,(R Z3988 u72 72),(R Z3988 u72 72)⟩⟩,⟨⟨Z1069,Z5258,Z1069,Z1069⟩,⟨(R u104 (R (R Z2079 u72 72) u102 102) 104),Z6182,(R u104 (R (R Z2079 u72 72) u102 102) 104),(R u104 (R (R Z2079 u72 72) u102 102) 104)⟩,⟨(R u63 Z3140 63),Z7230,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4342 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1109,(R Z5304 u109 109),Z1109,Z1109⟩,⟨Z2152,(R (R Z6350 u24 24) u88 88),Z2152,Z2152⟩,⟨(R u63 Z3235 63),Z7270,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z272,(R Z4622 u106 106),Z272,Z272⟩,⟨Z1356,(R Z5464 u102 102),Z1356,Z1356⟩,⟨(R u49 Z2550 49),Z6706,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3540,(R (R Z7510 u24 24) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4871 u72 72) u102 102) u109 109),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1517,(R Z5635 u106 106),Z1517,Z1517⟩,⟨(R u49 Z2719 49),Z7001,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3741,Z7657,Z3741,Z3741⟩⟩,⟨⟨Z941,(R (R Z5152 u78 78) u109 109),Z941,Z941⟩,⟨(R Z1839 u40 40),Z6031,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2965,(R Z7140 u108 108),Z2965,Z2965⟩,⟨(R Z4042 u72 72),Z7842,(R Z4042 u72 72),(R Z4042 u72 72)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4432,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1154 u24 24),Z5341,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2244,(R (R Z6390 u24 24) u88 88),Z2244,Z2244⟩,⟨Z3317,(R (R Z7317 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z346 79),(R Z4700 u109 109),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1395,(R Z5515 u90 90),Z1395,Z1395⟩,⟨(R u49 Z2610 49),Z6907,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3618,(R (R Z7530 u24 24) u88 88),Z3618,Z3618⟩⟩,⟨⟨(R Z697 u46 46),(R Z5071 u78 78),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R Z1628 u24 24),Z5714,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2779 u62 62),Z7038,(R Z2779 u62 62),(R Z2779 u62 62)⟩,⟨Z3828,Z7694,Z3828,Z3828⟩⟩,⟨⟨(R (R Z995 u4 4) u24 24),Z5193,(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z1894,Z6070,Z1894,Z1894⟩,⟨(R u127 Z3045 127),Z7187,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4506,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1260,Z5380,Z1260,Z1260⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6495,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,(R (R Z7400 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z449 65),(R Z4782 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1438,(R Z5543 u90 90),Z1438,Z1438⟩,⟨Z2664,(R (R Z6947 u24 24) u88 88),Z2664,Z2664⟩,⟨Z3656,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u15 Z761 15),(R Z5090 u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1712,(R (R Z5754 u102 102) u106 106),Z1712,Z1712⟩,⟨(R u127 Z2841 127),(R (R Z7082 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3868,Z7739,Z3868,Z3868⟩⟩,⟨⟨Z1032,(R Z5225 u90 90),Z1032,Z1032⟩,⟨(R Z2002 u40 40),Z6135,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3094,(R (R Z7213 u24 24) u88 88),Z3094,Z3094⟩,(R Z4218 u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4568,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1297,(R Z5418 u90 90),Z1297,Z1297⟩,⟨(R u113 Z2534 113),Z6607,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,(R Z7482 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4824 u72 72) u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1492,(R Z5589 u102 102),Z1492,Z1492⟩,⟨Z2687,Z6979,Z2687,Z2687⟩,⟨Z3697,Z7622,Z3697,Z3697⟩⟩,⟨⟨Z888,(R Z5125 u78 78),Z888,Z888⟩,⟨Z1789,(R (R Z5789 u102 102) u106 106),Z1789,Z1789⟩,⟨(R u104 Z2897 104),Z7101,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨(R Z3998 u72 72),Z7775,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩,⟨⟨Z1074,Z5266,Z1074,Z1074⟩,⟨Z2105,Z6195,Z2105,Z2105⟩,⟨(R u127 Z3163 127),Z7237,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4296 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1083,Z5274,Z1083,Z1083⟩,⟨(R (R Z2131 u106 106) u109 109),Z6230,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u126 (R u110 Z3211 110) 126),Z7248,(R u126 (R u110 Z3211 110) 126),(R u126 (R u110 Z3211 110) 126)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4593 u102 102) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1302,(R Z5423 u90 90),Z1302,Z1302⟩,⟨(R u113 Z2539 113),(R Z6654 u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3500,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4849 u72 72),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1499,(R Z5601 u106 106),Z1499,Z1499⟩,⟨Z2693,Z6984,Z2693,Z2693⟩,⟨Z3718,(R Z7638 u108 108),Z3718,Z3718⟩⟩,⟨⟨(R Z912 u90 90),(R Z5135 u78 78),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1808,(R (R Z5799 u102 102) u106 106),Z1808,Z1808⟩,⟨(R u49 Z2932 49),Z7117,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨(R Z4012 u72 72),Z7806,(R Z4012 u72 72),(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4374 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1120,(R Z5318 u102 102),Z1120,Z1120⟩,⟨Z2193,(R (R Z6359 u24 24) u88 88),Z2193,Z2193⟩,⟨(R u63 Z3247 63),Z7290,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4638,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1371,Z5471,Z1371,Z1371⟩,⟨(R u113 Z2571 113),Z6890,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3575,(R (R Z7516 u24 24) u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4887 u72 72) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5654 u102 102),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u113 Z2738 113),(R Z7011 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3773,(R Z7673 u108 108),Z3773,Z3773⟩⟩,⟨⟨Z952,(R (R Z5159 u78 78) u102 102),Z952,Z952⟩,⟨(R u68 Z1848 68),Z6043,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2988 u62 62),(R Z7158 u108 108),(R Z2988 u62 62),(R Z2988 u62 62)⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4444 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1177 u88 88),Z5353,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R Z6399 u24 24) u88 88),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3325,Z7341,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R (R Z4758 u72 72) u78 78),(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1403,(R (R Z5525 u90 90) u106 106),Z1403,Z1403⟩,⟨(R u113 Z2632 113),Z6916,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3635,(R (R Z7538 u24 24) u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z732 15),(R Z5077 u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5720 u102 102) u109 109),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2792,Z7043,Z2792,Z2792⟩,⟨Z3842,Z7702,Z3842,Z3842⟩⟩,⟨⟨(R u68 Z1004 68),Z5198,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1920 u102 102),(R Z6083 u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3057 127),Z7200,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4170 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z4524,(R u76 (R u68 Z176 68) 76),(R u76 (R u68 Z176 68) 76)⟩,⟨(R Z1285 u90 90),(R Z5387 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2515 49),Z6539,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,(R (R Z7409 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z465,(R (R Z4792 u72 72) u106 106),Z465,Z465⟩,⟨Z1452,(R (R Z5553 u90 90) u102 102),Z1452,Z1452⟩,⟨Z2670,(R (R Z6953 u24 24) u88 88),Z2670,Z2670⟩,⟨Z3666,Z7567,Z3666,Z3666⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5103 u78 78) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1736,(R Z5761 u106 106),Z1736,Z1736⟩,⟨(R u127 Z2852 127),(R (R Z7087 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3885,(R Z7754 u108 108),Z3885,Z3885⟩⟩,⟨⟨Z1051,Z5236,Z1051,Z1051⟩,⟨(R u104 Z2010 104),(R Z6151 u108 108),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3112,Z7218,Z3112,Z3112⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4318,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1093,(R Z5283 u102 102),Z1093,Z1093⟩,⟨Z2139,Z6287,Z2139,Z2139⟩,⟨(R u126 Z3221 126),Z7254,(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨Z249,(R Z4598 u102 102),Z249,Z249⟩,⟨Z1306,(R Z5436 u106 106),Z1306,Z1306⟩,⟨(R u49 Z2543 49),Z6670,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3515,(R (R Z7501 u24 24) u88 88),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4859 u72 72) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1503,Z5611,Z1503,Z1503⟩,⟨Z2697,Z6991,Z2697,Z2697⟩,⟨Z3726,Z7644,Z3726,Z3726⟩⟩,⟨⟨Z917,(R Z5142 u78 78),Z917,Z917⟩,⟨Z1815,(R Z5814 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2947 113),(R Z7123 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨(R Z4020 u72 72),(R Z7811 u108 108),(R Z4020 u72 72),(R Z4020 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4386 u90 90) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1124 u88 88),(R Z5329 u90 90),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2230,(R (R Z6367 u24 24) u88 88),Z2230,Z2230⟩,⟨(R u127 Z3257 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4664 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1387,(R (R Z5489 u106 106) u109 109),Z1387,Z1387⟩,⟨(R u113 Z2575 113),Z6898,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3591,(R (R Z7521 u24 24) u88 88),Z3591,Z3591⟩⟩,⟨⟨Z683,(R Z5060 u78 78),Z683,Z683⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5673 u102 102) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),Z7025,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3795,Z7685,Z3795,Z3795⟩⟩,⟨⟨Z967,(R (R Z5165 u78 78) u106 106),Z967,Z967⟩,⟨(R u104 Z1856 104),Z6054,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u126 Z2992 126),(R Z7166 u108 108),(R u126 Z2992 126),(R u126 Z2992 126)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨Z88,Z4474,Z88,Z88⟩,⟨Z1235,Z5370,Z1235,Z1235⟩,⟨(R (R Z2268 u12 12) u48 48),Z6450,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3380,(R Z7348 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z426 1),(R Z4768 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1412,(R (R Z5533 u90 90) u102 102),Z1412,Z1412⟩,⟨(R u113 Z2636 113),Z6935,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3642,(R (R Z7544 u24 24) u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5081 u78 78) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5732 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2806,Z7050,Z2806,Z2806⟩,⟨Z3854,(R Z7718 u108 108),Z3854,Z3854⟩⟩,⟨⟨Z1011,Z5205,Z1011,Z1011⟩,⟨Z1934,Z6098,Z1934,Z1934⟩,⟨Z3068,(R (R Z7204 u24 24) u88 88),Z3068,Z3068⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),(R Z4536 u109 109),(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨Z1290,(R Z5397 u106 106),Z1290,Z1290⟩,⟨(R u113 Z2527 113),Z6559,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,(R Z7429 u108 108),Z3460,Z3460⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4806 u72 72) u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1478,(R (R Z5559 u90 90) u106 106),Z1478,Z1478⟩,⟨Z2678,(R (R Z6958 u24 24) u88 88),Z2678,Z2678⟩,⟨Z3675,Z7575,Z3675,Z3675⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5108 u78 78) u90 90) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1761 u102 102),(R (R Z5769 u106 106) u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7093 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨(R Z3982 u72 72),(R Z7761 u108 108),(R Z3982 u72 72),(R Z3982 u72 72)⟩⟩,⟨⟨Z1058,Z5244,Z1058,Z1058⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6166,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R (R Z3122 u108 108) u128 128),Z7226,(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩,(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1100 u24 24),(R Z5295 u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2146,(R Z6330 u108 108),Z2146,Z2146⟩,⟨(R u63 Z3232 63),Z7262,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z263,(R Z4610 u102 102),Z263,Z263⟩,⟨Z1343,(R Z5455 u102 102),Z1343,Z1343⟩,⟨(R u49 Z2547 49),(R Z6683 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3531,(R (R Z7506 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),(R Z4865 u72 72),(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1511,(R (R Z5618 u102 102) u106 106),Z1511,Z1511⟩,⟨(R u49 Z2701 49),(R Z6996 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3735,Z7650,Z3735,Z3735⟩⟩,⟨⟨Z934,(R (R Z5148 u78 78) u102 102),Z934,Z934⟩,⟨Z1821,(R (R Z5844 u106 106) u109 109),Z1821,Z1821⟩,⟨(R u113 Z2956 113),(R Z7132 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨(R (R Z4030 u72 72) u109 109),(R Z7835 u108 108),(R (R Z4030 u72 72) u109 109),(R (R Z4030 u72 72) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4404 u90 90) u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1128 u88 88),(R (R Z5333 u90 90) u106 106),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z6379 u24 24) u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3269 63),(R (R Z7311 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4684,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1392,(R Z5510 u90 90),Z1392,Z1392⟩,⟨Z2594,Z6904,Z2594,Z2594⟩,⟨Z3615,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z5064 u78 78) u102 102),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5710 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2776,(R Z7030 u108 108),Z2776,Z2776⟩,⟨Z3813,Z7689,Z3813,Z3813⟩⟩,⟨⟨Z974,(R (R Z5175 u78 78) u106 106),Z974,Z974⟩,⟨Z1873,Z6063,Z1873,Z1873⟩,⟨(R u63 Z3024 63),Z7175,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4154 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4490,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1242,(R Z5375 u106 106),Z1242,Z1242⟩,⟨(R Z2319 u46 46),Z6482,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3395,Z7396,Z3395,Z3395⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4775 u72 72) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1429,(R Z5539 u90 90),Z1429,Z1429⟩,⟨Z2656,Z6944,Z2656,Z2656⟩,⟨Z3649,(R (R Z7555 u24 24) u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z752 79),(R Z5086 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5741,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2834 127),Z7060,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3863,(R Z7726 u108 108),Z3863,Z3863⟩⟩,⟨⟨Z1023,(R Z5222 u90 90),Z1023,Z1023⟩,⟨Z1977,(R (R Z6115 u24 24) u88 88),Z1977,Z1977⟩,⟨Z3087,(R (R Z7209 u24 24) u88 88),Z3087,Z3087⟩,Z4204⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4556 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1294,Z5406,Z1294,Z1294⟩,⟨(R u113 Z2531 113),(R Z6583 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,Z7460,Z3467,Z3467⟩⟩,⟨⟨(R Z485 u12 12),(R (R (R Z4817 u72 72) u90 90) u102 102),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1482,(R (R Z5569 u90 90) u106 106),Z1482,Z1482⟩,⟨Z2684,Z6972,Z2684,Z2684⟩,⟨Z3684,Z7596,Z3684,Z3684⟩⟩,⟨⟨Z878,(R Z5116 u78 78),Z878,Z878⟩,⟨Z1786,Z5777,Z1786,Z1786⟩,⟨Z2886,Z7097,Z2886,Z2886⟩,⟨(R Z3992 u72 72),Z7768,(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩,⟨⟨Z1070,(R Z5259 u102 102),Z1070,Z1070⟩,⟨Z2083,Z6186,Z2083,Z2083⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z7233 u108 108),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩,(R Z4278 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4343 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1110,(R Z5305 u109 109),Z1110,Z1110⟩,⟨Z2156,(R (R Z6351 u24 24) u88 88),Z2156,Z2156⟩,⟨(R u63 Z3238 63),(R Z7278 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4624 u106 106),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1364,Z5465,Z1364,Z1364⟩,⟨(R u49 Z2551 49),Z6884,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3542,(R (R Z7511 u24 24) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4874 u72 72) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1528,(R Z5636 u106 106),Z1528,Z1528⟩,⟨(R u113 Z2727 113),(R Z7004 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3756,Z7658,Z3756,Z3756⟩⟩,⟨⟨Z943,(R Z5154 u78 78),Z943,Z943⟩,⟨(R (R Z1840 u4 4) u40 40),Z6034,(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨Z2969,Z7144,Z2969,Z2969⟩,⟨(R Z4044 u72 72),(R Z7846 u108 108),(R Z4044 u72 72),(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4434 u102 102),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1167,Z5342,Z1167,Z1167⟩,⟨Z2245,(R (R Z6391 u24 24) u88 88),Z2245,Z2245⟩,⟨Z3318,(R (R Z7318 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z349 u72 72),Z4722,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1396,(R Z5518 u90 90),Z1396,Z1396⟩,⟨(R u113 Z2621 113),Z6908,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3619,(R (R Z7533 u24 24) u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z726 15),(R Z5073 u78 78),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1629,Z5715,Z1629,Z1629⟩,⟨(R u126 Z2781 126),(R (R Z7039 u24 24) u88 88),(R u126 Z2781 126),(R u126 Z2781 126)⟩,⟨Z3829,Z7695,Z3829,Z3829⟩⟩,⟨⟨(R (R Z996 u4 4) u24 24),(R Z5194 u90 90),(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨Z1897,Z6071,Z1897,Z1897⟩,⟨(R u127 Z3049 127),(R (R Z7188 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4162 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4514,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1273,(R Z5382 u102 102),Z1273,Z1273⟩,⟨(R u49 Z2509 49),Z6503,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,(R (R Z7401 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4785 u72 72) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1439 76),(R (R Z5544 u90 90) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2665,(R (R Z6948 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3660,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3660,Z3660⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5093 u78 78) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1723,(R Z5755 u102 102),Z1723,Z1723⟩,⟨(R u127 Z2846 127),(R (R Z7083 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3875,Z7740,Z3875,Z3875⟩⟩,⟨⟨Z1037,(R (R Z5226 u90 90) u102 102),Z1037,Z1037⟩,⟨(R u104 Z2004 104),Z6138,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3096,(R (R Z7214 u24 24) u88 88),Z3096,Z3096⟩,(R Z4220 u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4572 u109 109),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1298,(R Z5419 u90 90),Z1298,Z1298⟩,⟨(R u113 Z2535 113),(R Z6610 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,Z7488,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z531 15),(R Z4827 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1493,(R Z5591 u106 106),Z1493,Z1493⟩,⟨Z2688,Z6980,Z2688,Z2688⟩,⟨Z3699,(R Z7626 u108 108),Z3699,Z3699⟩⟩,⟨⟨Z889,(R Z5127 u78 78),Z889,Z889⟩,⟨Z1791,(R (R Z5791 u102 102) u109 109),Z1791,Z1791⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z7102 u108 108),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩,⟨(R Z4002 u72 72),(R Z7782 u108 108),(R Z4002 u72 72),(R Z4002 u72 72)⟩⟩,⟨⟨Z1075,(R Z5268 u102 102),Z1075,Z1075⟩,⟨Z2107,(R Z6214 u108 108),Z2107,Z2107⟩,⟨(R u127 Z3165 127),Z7238,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4286 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4302,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1084,Z5275,Z1084,Z1084⟩,⟨(R Z2133 u106 106),(R (R Z6238 u24 24) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u126 Z3212 126),Z7249,(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4594 u102 102) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1303,(R (R Z5424 u90 90) u106 106),Z1303,Z1303⟩,⟨(R u113 Z2540 113),(R Z6655 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3505,(R (R Z7498 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4850 u72 72) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,Z5605,Z1500,Z1500⟩,⟨Z2694,Z6986,Z2694,Z2694⟩,⟨Z3719,Z7641,Z3719,Z3719⟩⟩,⟨⟨Z913,(R Z5138 u78 78),Z913,Z913⟩,⟨Z1812,(R (R Z5800 u102 102) u106 106),Z1812,Z1812⟩,⟨(R u113 Z2940 113),Z7118,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨(R (R Z4014 u72 72) u102 102),Z7807,(R (R Z4014 u72 72) u102 102),(R (R Z4014 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4378 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,(R Z5320 u106 106),Z1121,Z1121⟩,⟨Z2212,(R (R Z6362 u24 24) u88 88),Z2212,Z2212⟩,⟨(R u127 Z3253 127),Z7291,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z300,Z4640,Z300,Z300⟩,⟨Z1375,(R (R Z5474 u102 102) u106 106),Z1375,Z1375⟩,⟨(R u113 Z2572 113),Z6891,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3577,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3577,Z3577⟩⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R (R Z4889 u72 72) u109 109),(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5656 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2739 113),Z7014,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3774,Z7676,Z3774,Z3774⟩⟩,⟨⟨Z964,(R (R (R Z5160 u78 78) u102 102) u109 109),Z964,Z964⟩,⟨(R u104 Z1850 104),(R (R Z6046 u24 24) u88 88),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2989,Z7161,Z2989,Z2989⟩,(R (R Z4134 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4458,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1179 u88 88),(R Z5354 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2265 u12 12) u48 48),(R Z6430 u108 108),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨Z3326,Z7342,Z3326,Z3326⟩⟩,⟨⟨Z406,(R (R (R Z4759 u72 72) u78 78) u102 102),Z406,Z406⟩,⟨Z1405,(R Z5529 u90 90),Z1405,Z1405⟩,⟨(R u113 Z2633 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3637,(R (R Z7540 u24 24) u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z735 15),(R Z5078 u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5722 u102 102),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u126 Z2794 126),Z7044,(R u126 Z2794 126),(R u126 Z2794 126)⟩,⟨Z3847,Z7706,Z3847,Z3847⟩⟩,⟨⟨Z1005,(R Z5199 u102 102),Z1005,Z1005⟩,⟨(R (R Z1922 u102 102) u109 109),Z6091,(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R u127 Z3061 127),Z7201,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4172 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),(R Z4526 u106 106),(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R Z1286 u90 90),(R Z5388 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2524 49),Z6547,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,(R (R Z7410 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨Z476,(R Z4796 u72 72),Z476,Z476⟩,⟨Z1465,(R (R (R Z5554 u90 90) u102 102) u109 109),Z1465,Z1465⟩,⟨Z2671,(R (R (R Z6954 u24 24) u88 88) u108 108),Z2671,Z2671⟩,⟨Z3668,Z7569,Z3668,Z3668⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5104 u78 78) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1737,Z5762,Z1737,Z1737⟩,⟨Z2855,(R (R Z7089 u24 24) u88 88),Z2855,Z2855⟩,⟨Z3915,Z7757,Z3915,Z3915⟩⟩,⟨⟨Z1052,Z5237,Z1052,Z1052⟩,⟨(R u104 Z2013 104),Z6159,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R (R Z3118 u108 108) u128 128),Z7221,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4320,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1094,(R Z5285 u106 106),Z1094,Z1094⟩,⟨Z2140,(R (R Z6294 u24 24) u88 88),Z2140,Z2140⟩,⟨(R u126 (R u110 Z3222 110) 126),Z7255,(R u126 (R u110 Z3222 110) 126),(R u126 (R u110 Z3222 110) 126)⟩⟩,⟨⟨Z258,(R Z4600 u102 102),Z258,Z258⟩,⟨Z1307,Z5441,Z1307,Z1307⟩,⟨(R u49 Z2544 49),(R Z6678 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3517,(R (R Z7502 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4861 u72 72) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1505,(R Z5612 u109 109),Z1505,Z1505⟩,⟨Z2698,Z6992,Z2698,Z2698⟩,⟨Z3729,Z7646,Z3729,Z3729⟩⟩,⟨⟨Z922,(R (R Z5143 u78 78) u109 109),Z922,Z922⟩,⟨Z1817,(R Z5820 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2952 113),Z7127,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨(R (R Z4022 u72 72) u106 106),Z7815,(R (R Z4022 u72 72) u106 106),(R (R Z4022 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4388 u90 90) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1125 u88 88),(R Z5330 u90 90),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2235,(R (R Z6370 u24 24) u88 88),Z2235,Z2235⟩,⟨(R u127 Z3259 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4668 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1388,(R Z5491 u106 106),Z1388,Z1388⟩,⟨(R u113 Z2576 113),Z6899,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3595,(R (R Z7522 u24 24) u88 88),Z3595,Z3595⟩⟩,⟨⟨Z688,(R Z5061 u78 78),Z688,Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5691 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2750,Z7026,Z2750,Z2750⟩,⟨Z3797,Z7686,Z3797,Z3797⟩⟩,⟨⟨Z969,(R (R Z5167 u78 78) u109 109),Z969,Z969⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6055,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u126 Z3002 126),Z7171,(R u126 Z3002 126),(R u126 Z3002 126)⟩,(R Z4146 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4478 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1236,Z5371,Z1236,Z1236⟩,⟨(R Z2316 u46 46),Z6455,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3392,(R Z7372 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u65 Z434 65),(R Z4771 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,(R Z5534 u90 90),Z1425,Z1425⟩,⟨Z2645,Z6936,Z2645,Z2645⟩,⟨Z3644,(R (R Z7545 u24 24) u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z748 79),(R Z5082 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5733 u106 106) u109 109),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2814 63),Z7051,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3860,Z7722,Z3860,Z3860⟩⟩,⟨⟨(R u68 Z1012 68),Z5206,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1943,Z6103,Z1943,Z1943⟩,⟨Z3071,(R (R Z7205 u24 24) u88 88),Z3071,Z3071⟩,Z4190⟩⟩,⟨⟨⟨Z194,Z4542,Z194,Z194⟩,⟨Z1291,(R Z5400 u106 106),Z1291,Z1291⟩,⟨(R u113 Z2528 113),Z6563,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3462,Z7442,Z3462,Z3462⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4813 u72 72) u90 90),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1479,(R Z5564 u90 90),Z1479,Z1479⟩,⟨Z2680,Z6959,Z2680,Z2680⟩,⟨Z3680,Z7576,Z3680,Z3680⟩⟩,⟨⟨Z864,(R (R Z5109 u78 78) u90 90),Z864,Z864⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5771 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7094 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨(R Z3984 u72 72),(R Z7762 u108 108),(R Z3984 u72 72),(R Z3984 u72 72)⟩⟩,⟨⟨Z1059,Z5245,Z1059,Z1059⟩,⟨(R u112 (R u104 Z2064 104) 112),(R (R Z6178 u24 24) u88 88),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R (R Z3123 u108 108) u128 128),Z7227,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4336 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,(R Z5296 u106 106),Z1107,Z1107⟩,⟨Z2150,(R Z6331 u108 108),Z2150,Z2150⟩,⟨(R u63 Z3233 63),Z7264,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z267,(R Z4612 u102 102),Z267,Z267⟩,⟨Z1349,(R Z5457 u106 106),Z1349,Z1349⟩,⟨(R u49 Z2548 49),(R Z6686 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3536,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3536,Z3536⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z4866 u72 72),(R (R (R u76 Z614 76) u80 80) u108 108),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1512,(R Z5623 u102 102),Z1512,Z1512⟩,⟨(R u49 Z2706 49),Z6999,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3738,Z7651,Z3738,Z3738⟩⟩,⟨⟨Z935,(R (R Z5150 u78 78) u106 106),Z935,Z935⟩,⟨Z1826,(R Z5850 u106 106),Z1826,Z1826⟩,⟨(R u113 Z2958 113),Z7135,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨(R (R Z4032 u72 72) u109 109),(R Z7836 u108 108),(R (R Z4032 u72 72) u109 109),(R (R Z4032 u72 72) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4410 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R Z5337 u90 90),Z1129,Z1129⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R (R Z6382 u24 24) u88 88) u108 108),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3271 63),(R (R Z7314 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4688,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1393,(R Z5511 u90 90),Z1393,Z1393⟩,⟨(R u49 Z2597 49),Z6905,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3616,(R (R Z7528 u24 24) u88 88),Z3616,Z3616⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z5066 u78 78) u106 106),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1606,Z5711,Z1606,Z1606⟩,⟨(R Z2777 u62 62),Z7034,(R Z2777 u62 62),(R Z2777 u62 62)⟩,⟨Z3823,Z7691,Z3823,Z3823⟩⟩,⟨⟨Z979,(R (R Z5176 u78 78) u106 106),Z979,Z979⟩,⟨Z1892,Z6067,Z1892,Z1892⟩,⟨(R u63 Z3025 63),(R Z7183 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4156 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4494 u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1248,Z5376,Z1248,Z1248⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6486,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,(R (R Z7398 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4777 u72 72) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1430 76),(R Z5540 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2657,Z6945,Z2657,Z2657⟩,⟨Z3652,(R (R Z7556 u24 24) u88 88),Z3652,Z3652⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R (R Z5088 u78 78) u90 90),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5750,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2837 127),(R (R Z7068 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3864,Z7733,Z3864,Z3864⟩⟩,⟨⟨Z1025,(R Z5223 u90 90),Z1025,Z1025⟩,⟨(R Z1999 u40 40),Z6118,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3091,(R (R (R Z7210 u24 24) u88 88) u108 108),Z3091,Z3091⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4560,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1295,(R Z5409 u109 109),Z1295,Z1295⟩,⟨(R u113 Z2532 113),Z6594,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,(R Z7463 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z4819 u72 72) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨Z1490,(R (R Z5579 u90 90) u109 109),Z1490,Z1490⟩,⟨Z2685,Z6974,Z2685,Z2685⟩,⟨Z3686,(R Z7600 u108 108),Z3686,Z3686⟩⟩,⟨⟨Z886,(R (R Z5118 u78 78) u102 102),Z886,Z886⟩,⟨Z1787,(R Z5780 u109 109),Z1787,Z1787⟩,⟨(R u104 Z2888 104),Z7098,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨(R (R Z3994 u72 72) u90 90),(R Z7771 u108 108),(R (R Z3994 u72 72) u90 90),(R (R Z3994 u72 72) u90 90)⟩⟩,⟨⟨Z1071,(R Z5261 u106 106),Z1071,Z1071⟩,⟨Z2084,Z6190,Z2084,Z2084⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7235,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩,(R Z4280 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4344 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1111,Z5310,Z1111,Z1111⟩,⟨(R Z2159 u46 46),(R (R Z6354 u24 24) u88 88),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 Z3241 63),Z7282,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4626,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1366,(R Z5466 u106 106),Z1366,Z1366⟩,⟨(R u113 Z2568 113),Z6885,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3553,(R (R Z7512 u24 24) u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4876 u72 72) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u126 Z1530 126),Z5641,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 Z2731 113),Z7007,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3763,Z7659,Z3763,Z3763⟩⟩,⟨⟨Z948,(R Z5155 u78 78),Z948,Z948⟩,⟨(R (R Z1843 u4 4) u40 40),Z6035,(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨Z2980,Z7146,Z2980,Z2980⟩,⟨(R Z4124 u78 78),(R Z7847 u108 108),(R Z4124 u78 78),(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4436 u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1168,(R Z5345 u106 106),Z1168,Z1168⟩,⟨Z2250,(R (R Z6394 u24 24) u88 88),Z2250,Z2250⟩,⟨Z3319,(R (R Z7319 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R (R Z4751 u72 72) u78 78),(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1398,(R Z5521 u90 90),Z1398,Z1398⟩,⟨(R u113 Z2622 113),Z6909,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3620,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5074 u78 78) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1630 u24 24),(R Z5717 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2783,Z7040,Z2783,Z2783⟩,⟨Z3830,Z7696,Z3830,Z3830⟩⟩,⟨⟨Z998,Z5195,Z998,Z998⟩,⟨Z1913,Z6078,Z1913,Z1913⟩,⟨(R u127 Z3050 127),Z7189,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4164 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4516,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1274,(R (R Z5383 u102 102) u106 106),Z1274,Z1274⟩,⟨(R u49 Z2510 49),(R Z6515 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3418,(R (R Z7403 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z452 65),(R Z4788 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1440 76),(R Z5548 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2666,(R (R Z6949 u24 24) u88 88),Z2666,Z2666⟩,⟨Z3661,(R (R Z7564 u24 24) u88 88),Z3661,Z3661⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5095 u78 78) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1726,(R (R Z5756 u102 102) u109 109),Z1726,Z1726⟩,⟨(R u127 Z2847 127),(R (R Z7084 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3880,Z7742,Z3880,Z3880⟩⟩,⟨⟨Z1038,(R (R Z5228 u90 90) u106 106),Z1038,Z1038⟩,⟨(R u104 Z2006 104),Z6139,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3099,Z7215,Z3099,Z3099⟩,(R Z4228 u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4584,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1299,(R Z5420 u90 90),Z1299,Z1299⟩,⟨(R u113 Z2536 113),(R Z6611 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,(R (R Z7489 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4831 u72 72) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1495,(R Z5593 u109 109),Z1495,Z1495⟩,⟨Z2690,Z6981,Z2690,Z2690⟩,⟨Z3703,Z7631,Z3703,Z3703⟩⟩,⟨⟨Z902,(R Z5128 u78 78),Z902,Z902⟩,⟨Z1796,(R Z5794 u102 102),Z1796,Z1796⟩,⟨Z2912,Z7104,Z2912,Z2912⟩,⟨(R Z4006 u72 72),(R Z7788 u108 108),(R Z4006 u72 72),(R Z4006 u72 72)⟩⟩,⟨⟨Z1076,Z5269,Z1076,Z1076⟩,⟨Z2109,(R Z6215 u108 108),Z2109,Z2109⟩,⟨(R u126 Z3208 126),(R Z7243 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4288 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27163 ok27163)
