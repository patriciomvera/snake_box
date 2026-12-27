import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s27912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 108858899480644) (lf 57349)) (node (lf 126455515504774) (lf 9298023806540972556346) (lf 126455515504774) (lf 126455515504774)) (node (lf 100949364644900102929465358) (lf 972882534818578482) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 108856349327372) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885787659) (lf 7084252365015470014480) (lf 9003002015344788996178) (lf 2885787659)) (node (lf 101716973740181) (lf 9298122896727891165262) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106587159) (lf 134153237332036) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980599019) (lf 81368424349716) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981059645553156114) (lf 7379562406379015110684) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1564859) (lf 1099000913752653832) (lf 1564859) (lf 1564859)) (node (lf 139103322218701) (lf 1099005865245966440) (lf 139103322218701) (lf 139103322218701)) (node (lf 3252619) (lf 1098976173398310954) (lf 3252619) (lf 3252619))) (node (node (lf 85835946946058649289785356) (lf 900815588623450158) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 57729259970569) (lf 990873288258060308) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 990866690986770440) (lf 15503777959) (lf 15503777959)) (node (lf 3440961) (lf 990893079265837112) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597575) (lf 3441021) (lf 1044950569250865220) (lf 1597575)) (node (lf 11142328850567594852366) (lf 9298077853035035983936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843434513) (lf 122607895183416) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104664576181) (lf 990902974870536204) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3154255887) (lf 900799095949033488) (lf 3154255887) (lf 3154255887)) (node (lf 101717107859607) (lf 1135030266030424154) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549287205854937160) (lf 1099000917913403462) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 114852675792889672658288700) (lf 891794095449096212) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642899) (lf 1008923974744850460) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 6375899148) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 666607515668217864) (lf 1827031) (lf 1827031)) (node (lf 3375377) (lf 127550328799274) (lf 3375377) (lf 3375377))) (node (node (lf 778255) (lf 1008906384169156660) (lf 778255) (lf 778255)) (node (lf 1663051) (lf 122606687060006) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 8117513223126915891208) (lf 1925227) (lf 1925227)) (node (lf 3375433) (lf 8560235107285029503032) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1543577607) (lf 900827139535339566) (lf 1044943972181082182) (lf 1543577607)) (node (lf 92484965266054652776169490) (lf 1008919579651063880) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102158438020455122562727954) (lf 6375997500) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 120953527566348) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143082815497) (lf 1008926172962832400) (lf 18143082815497) (lf 18143082815497)) (node (lf 12953526453) (lf 666607518017028104) (lf 12953526453) (lf 12953526453)) (node (lf 121510733439179) (lf 14966161488) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138689183988937637950) (lf 8117540251321749930004) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12416458889) (lf 100061195714600) (lf 12416458889) (lf 12416458889)) (node (lf 98531217821735768226848834) (lf 127556167467020) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925349) (lf 74774038790152) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 891810587452407858) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627507527822) (lf 9298059832039456702516) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8043708269824413548682) (lf 1098983323579875366) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211023) (lf 81369229328396) (lf 7584211023) (lf 7584211023)) (node (lf 3342673) (lf 134148203774012) (lf 3342673) (lf 3342673)))) (node (node (node (lf 22541129293831) (lf 112163272949836) (lf 990907372917112912) (lf 22541129293831)) (node (lf 1482805) (lf 963882476215369804) (lf 1482805) (lf 1482805)) (node (lf 51132995624981) (lf 122608834625604) (lf 51132995624981) (lf 51132995624981)) (node (lf 15638143161) (lf 801722102096216084) (lf 15638143161) (lf 15638143161))) (node (node (lf 10134659219) (lf 7084360458003596869660) (lf 10134659219) (lf 10134659219)) (node (lf 35738222026781) (lf 891787499385962504) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605909) (lf 1044953867785855064) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067569) (lf 972868784883204134) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361547) (lf 15033073704) (lf 10537361547) (lf 10537361547)) (node (lf 1646665) (lf 1004403881905946644) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 8560117987306438590472) (lf 16443580645) (lf 16443580645)) (node (lf 3277107) (lf 9002983983354093436978) (lf 3277107) (lf 3277107))) (node (node (lf 1482885) (lf 7527136373262611120182) (lf 1482885) (lf 1482885)) (node (lf 44535388872717) (lf 127556167467050) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577380161132323242064) (lf 97863783038988) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3318163) (lf 1098993765584617532) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548869) (lf 3482023) (lf 972888576092618820) (lf 548869)) (node (lf 57728185999399) (lf 1008918479199895610) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532717199) (lf 1044957721042681906) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 118753161936908) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624369291) (lf 123154966315024) (lf 9003002018643323879512) (lf 13624369291)) (node (lf 134702322573461) (lf 981902372551442516) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804250415315) (lf 122608834707526) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315707) (lf 1044916484390223892) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312403) (lf 9298023790048298139676) (lf 10537312403) (lf 10537312403)) (node (lf 35738222010401) (lf 105014500835340) (lf 35738222010401) (lf 35738222010401)) (node (lf 1135030266232520908) (lf 134148204101727) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3326211) (lf 972878680487821354) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682645) (lf 927837186387722286) (lf 121506840682645) (lf 121506840682645)) (node (lf 57730333745161) (lf 1044957719029415956) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129453998121) (lf 891787498379329544) (lf 62129453998121) (lf 62129453998121)) (node (lf 3547567) (lf 891813886658396216) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3383707) (lf 1044953867785797700) (lf 1089541)) (node (lf 1071961176664227982) (lf 1135012667535818816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62127843385361) (lf 1004421476508172344) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104664461493) (lf 118753162035212) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956871) (lf 918813494458548240) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925142) (lf 12818571306) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 111057922941002) (lf 15101272279) (lf 15101272279)) (node (lf 1153060609606975708) (lf 909808495837659156) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10134659209) (lf 1135030261869674524) (lf 10134659209) (lf 10134659209)) (node (lf 1728707) (lf 122608834625548) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942040) (lf 7748299118475156291592) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178773) (lf 134148204101674) (lf 3178773) (lf 3178773))) (node (node (lf 1319055) (lf 837768492375031860) (lf 1319055) (lf 1319055)) (node (lf 99740291179273090748661770) (lf 1004411579695415334) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 8560262102494514708488) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 9003002001051137835064) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4765048839) (lf 900827140072210486) (lf 8560280150977884684358) (lf 4765048839)) (node (lf 102816619602099) (lf 1080973869248577608) (lf 102816619602099) (lf 102816619602099)) (node (lf 133605361344659) (lf 120952655151164) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577798361) (lf 747678906567671828) (lf 16577798361) (lf 16577798361))) (node (node (lf 10035389081661512728588) (lf 810733698323644444) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1531963) (lf 105012487602184) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 972892981051457618) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105567) (lf 9003001981259928535060) (lf 2105567) (lf 2105567))) (node (node (lf 828750302433935496) (lf 102260219002920) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 118211393167559) (lf 7248535564) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990887) (lf 7305712368694143107080) (lf 1990887) (lf 1990887)) (node (lf 3424553) (lf 97863783186482) (lf 3424553) (lf 3424553))) (node (node (lf 4362346513) (lf 123157382594612) (lf 4362346513) (lf 4362346513)) (node (lf 1679437) (lf 105015708942378) (lf 1679437) (lf 1679437)) (node (lf 16175194343) (lf 828753594659684364) (lf 16175194343) (lf 16175194343)) (node (lf 3293523) (lf 972888576092618812) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9740205138888510980100) (lf 123159128334414) (lf 118754504278096) (lf 9740205138888510980100)) (node (lf 33538661834773) (lf 1135019264605585484) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133264076869) (lf 115461539381316) (lf 51133264076869) (lf 51133264076869)) (node (lf 1108019664322756792) (lf 801722104780570644) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12013723795) (lf 1008905283046899740) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860061) (lf 945830694914506760) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605853) (lf 122610042896472) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050865) (lf 91264834371622) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111123) (lf 138553498501160) (lf 14698111123) (lf 14698111123)) (node (lf 40136939708425) (lf 105013293121556) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986815079) (lf 891787497708158984) (lf 7986815079) (lf 7986815079)) (node (lf 3473719) (lf 101159633649720) (lf 3473719) (lf 3473719))) (node (node (lf 30239724216359) (lf 7527172402059630149686) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625468997) (lf 134148203995178) (lf 59929625468997) (lf 59929625468997)) (node (lf 17248952553) (lf 101160438923276) (lf 17248952553) (lf 17248952553)) (node (lf 3260771) (lf 1098997064119550012) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 548883) (lf 3277173) (lf 115454224498756) (lf 548883)) (node (lf 10920940896786378440712) (lf 1008923976758116410) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1071978770998050958) (lf 1099000916571226162) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936101522781798484) (lf 134148203773964) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15944059559941) (lf 9297969740255699828752) (lf 1099005860212736104) (lf 15944059559941)) (node (lf 1098979476296319124) (lf 1080983764853276756) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 118211661586583) (lf 1004421477447696454) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 909808493555908628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12147925125) (lf 9298059818845317169180) (lf 12147925125) (lf 12147925125)) (node (lf 96718788228421268288241696) (lf 105015306240012) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135028616763637916) (lf 828737101985054728) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3260681) (lf 120952453562410) (lf 3260681) (lf 3260681))) (node (node (lf 120957017759898) (lf 123156979941422) (lf 120957017759898) (lf 120957017759898)) (node (lf 119310502125705) (lf 1098959680724262932) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282128667113555558440) (lf 891787500258377736) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3260741) (lf 7969903268128231079992) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409392645) (lf 112163272884259) (lf 120953527566404) (lf 1409392645)) (node (lf 16174669969) (lf 1135030264285593664) (lf 16174669969) (lf 16174669969)) (node (lf 1728595) (lf 105015709368376) (lf 1728595) (lf 1728595)) (node (lf 2023667) (lf 134148203872268) (lf 2023667) (lf 2023667))) (node (node (lf 11745222791) (lf 8855355968876922372112) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558581) (lf 122608834625599) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272265) (lf 118753631862864) (lf 15101272265) (lf 15101272265)) (node (lf 140754468896988) (lf 1044916484390387732) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 14563860617) (lf 837768490630152232) (lf 14563860617) (lf 14563860617)) (node (lf 97926681079912863791333380) (lf 115461539381260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 9002677715489687502856) (lf 876645) (lf 876645)) (node (lf 3326229) (lf 7969822200036403380274) (lf 3326229) (lf 3326229))) (node (node (lf 1269903) (lf 7527136372163099492404) (lf 1269903) (lf 1269903)) (node (lf 113813212455051) (lf 1004421475300212774) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930661) (lf 990866692060708872) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359055) (lf 108856349327420) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355786375) (lf 123158187737123) (lf 111057922818122) (lf 13355786375)) (node (lf 133603213615283) (lf 1008926176720928840) (lf 133603213615283) (lf 133603213615283)) (node (lf 1089990970752647314) (lf 12818677820) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17248985305) (lf 9002758786880050085908) (lf 17248985305) (lf 17248985305))) (node (node (lf 87970662170760) (lf 85767544438812) (lf 87970662170760) (lf 87970662170760)) (node (lf 94905178124558541550665754) (lf 74771019038728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407790235) (lf 1004423677276291154) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056415) (lf 91264834158630) (lf 2056415) (lf 2056415))) (node (node (lf 972878685320429704) (lf 105558753935400) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 118210990497927) (lf 134155384815628) (lf 118210990497927) (lf 118210990497927)) (node (lf 1089999768121016514) (lf 828737102253850632) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3244331) (lf 7969903264829696196658) (lf 3244331) (lf 3244331))) (node (node (lf 1319057) (lf 1080987067951743028) (lf 1319057) (lf 1319057)) (node (lf 51132458688581) (lf 6375899178) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943791) (lf 91266713174028) (lf 16040943791) (lf 16040943791)) (node (lf 3424599) (lf 118753162035260) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9731907719) (lf 131954482479188) (lf 1098999263142838352) (lf 9731907719)) (node (lf 64325524332597) (lf 8855419052257054507084) (lf 64325524332597) (lf 64325524332597)) (node (lf 48933972254741) (lf 122610042732612) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389615731) (lf 7305739396888977145876) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161436819) (lf 7527091322972686172188) (lf 14161436819) (lf 14161436819)) (node (lf 68723570810909) (lf 1004423672310235144) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718491165) (lf 1044957723861254236) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105569) (lf 91266713419814) (lf 2105569) (lf 2105569))) (node (node (lf 8043618171440365453450) (lf 819750795330633774) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57730333745223) (lf 1004413777510744084) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 990866690986704904) (lf 16040927463) (lf 16040927463)) (node (lf 3391803) (lf 972878680487854136) (lf 3391803) (lf 3391803))) (node (node (lf 56628003266567) (lf 123157516812342) (lf 56628003266567) (lf 56628003266567)) (node (lf 14765629642) (lf 97862910705714) (lf 14765629642) (lf 14765629642)) (node (lf 7852679219) (lf 4563894284) (lf 7852679219) (lf 7852679219)) (node (lf 3309929) (lf 127550597431356) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 7248412740) (lf 1204357)) (node (lf 10994736881380117200906) (lf 1008916280579260480) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843434573) (lf 101161445654584) (lf 62127843434573) (lf 62127843434573)) (node (lf 112434676543674628493180980) (lf 108858899480588) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9887797112474035109892) (lf 9297996761853464100880) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 93696104730989123407757334) (lf 8855419057754612645974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061472918) (lf 1044957722384859206) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329235005) (lf 990873288056537108) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237127) (lf 7896134290838605381660) (lf 1237127) (lf 1237127)) (node (lf 1153027620231119008) (lf 12818284556) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 778327) (lf 990866690986311688) (lf 778327) (lf 778327)) (node (lf 3244301) (lf 127550328700970) (lf 3244301) (lf 3244301))) (node (node (lf 778273) (lf 1008926174976098350) (lf 778273) (lf 778273)) (node (lf 118760746303624) (lf 1004400584578973734) (lf 118760746303624) (lf 118760746303624)) (node (lf 132506789388489) (lf 1044909887320621064) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211591) (lf 101162318168120) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122437) (lf 123158389719056) (lf 134148204101700) (lf 1122437)) (node (lf 131954281660560) (lf 8043699260418551283784) (lf 131954281660560) (lf 131954281660560)) (node (lf 50033618214931) (lf 6375899196) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880279) (lf 990910671452045324) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 981863889644453904) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 105012487356424) (lf 12416639157) (lf 12416639157)) (node (lf 51133398278219) (lf 127556167467088) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007727) (lf 8117513229723985657876) (lf 1007727) (lf 1007727))) (node (node (lf 14563942549) (lf 123157382332456) (lf 14563942549) (lf 14563942549)) (node (lf 47834058006599) (lf 118753631862796) (lf 47834058006599) (lf 47834058006599)) (node (lf 942183) (lf 74770817564680) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 972875381952970802) (lf 3359007) (lf 3359007))) (node (node (lf 1564823) (lf 900818887158333492) (lf 1564823) (lf 1564823)) (node (lf 129207314800843) (lf 1044926379995160614) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314408012) (lf 828743699054886924) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3178833) (lf 118753161936956) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355901063) (lf 963880284506996808) (lf 9002983996548232970314) (lf 13355901063)) (node (lf 1089973376620331187) (lf 927853679062138956) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 64327403610195) (lf 134148203995196) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443449529) (lf 81371108556820) (lf 16443449529) (lf 16443449529))) (node (node (lf 5570207763) (lf 1134992876326158364) (lf 5570207763) (lf 5570207763)) (node (lf 137451705688242) (lf 105012487815176) (lf 137451705688242) (lf 137451705688242)) (node (lf 9224371956933029609626) (lf 122609640243282) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023615) (lf 828753596270444582) (lf 2023615) (lf 2023615))) (node (node (lf 3959660571) (lf 123158724673576) (lf 3959660571) (lf 3959660571)) (node (lf 7896134315035445444742) (lf 122605478952980) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047258181) (lf 828737103596027912) (lf 7047258181) (lf 7047258181)) (node (lf 3440943) (lf 1098976173398556722) (lf 3440943) (lf 3440943))) (node (node (lf 15101075617) (lf 7527109351664846848054) (lf 15101075617) (lf 15101075617)) (node (lf 51132458688525) (lf 14965932074) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974385) (lf 7248101388) (lf 1974385) (lf 1974385)) (node (lf 3490139) (lf 134148203872316) (lf 3490139) (lf 3490139)))) (node (node (node (lf 110510650499205) (lf 1080983770423492698) (lf 8117540285406610391122) (lf 110510650499205)) (node (lf 11363716799950966136882) (lf 981897974504915022) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327672045589) (lf 127558314950724) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255332411) (lf 8117396136133673811988) (lf 8255332411) (lf 8255332411))) (node (node (lf 29139004465157) (lf 7527109337371195686940) (lf 29139004465157) (lf 29139004465157)) (node (lf 516155) (lf 105012488142856) (lf 516155) (lf 516155)) (node (lf 139103322218715) (lf 1099000919389798492) (lf 139103322218715) (lf 139103322218715)) (node (lf 3162371) (lf 91266713518118) (lf 3162371) (lf 3162371))) (node (node (lf 33537050976269) (lf 9297996778346138517550) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729796874309) (lf 945837291984273428) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 891787497708224520) (lf 16040911047) (lf 16040911047)) (node (lf 3277117) (lf 891813885987291192) (lf 3277117) (lf 3277117))) (node (node (lf 100617059360903) (lf 7379562422871689527354) (lf 100617059360903) (lf 100617059360903)) (node (lf 14765629642) (lf 1004411580500721714) (lf 14765629642) (lf 14765629642)) (node (lf 16577896691) (lf 120952453562380) (lf 16577896691) (lf 16577896691)) (node (lf 3260781) (lf 108857020432452) (lf 3260781) (lf 3260781)))))) (node (node (node (node (node (lf 90117) (lf 3408241) (lf 1098987168514752580) (lf 90117)) (node (lf 126456052375686) (lf 900822185693216826) (lf 126456052375686) (lf 126456052375686)) (node (lf 100949364644900102929432590) (lf 1004421476105519154) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 111055641018380) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033271307) (lf 1008892088101863440) (lf 9003056058540317540434) (lf 5033271307)) (node (lf 134702591025331) (lf 1008926177123582030) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038939215151126) (lf 134148203995204) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599003) (lf 891794094777925652) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981059645083369476) (lf 7527136358968959959068) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564855) (lf 105013292728332) (lf 1564855) (lf 1564855)) (node (lf 123709890863261) (lf 1099005860212703327) (lf 123709890863261) (lf 123709890863261)) (node (lf 3285391) (lf 101159096746026) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280084) (lf 1008916279371300910) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57730333810761) (lf 1004423673115541524) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870068535266164902) (lf 1044909887320522760) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473729) (lf 1044936275599589432) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204363) (lf 3506557) (lf 115455969345604) (lf 1204363)) (node (lf 11142328850567594819598) (lf 7896134310629814681664) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843418185) (lf 1004418177973239864) (lf 62127843418185) (lf 62127843418185)) (node (lf 16980549861) (lf 111057922768908) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301739535) (lf 8043681215233716191248) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669479) (lf 1135039062526099568) (lf 135802102669479) (lf 135802102669479)) (node (lf 189121973370952) (lf 111057050402890) (lf 189121973370952) (lf 189121973370952)) (node (lf 114852675792889672121417788) (lf 8560181044298291658772) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159239) (lf 1008926173768138780) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 14965833740) (lf 680003) (lf 680003)) (node (lf 1827023) (lf 666607516205088776) (lf 1827023) (lf 1827023)) (node (lf 3440913) (lf 7248412714) (lf 3440913) (lf 3440913))) (node (node (lf 86441664369572614215221262) (lf 7084387492795500675124) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081278475) (lf 105014501081126) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742795) (lf 945830695786921992) (lf 7315742795) (lf 7315742795)) (node (lf 3408201) (lf 9002956965054864048184) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2617319431) (lf 123158389964846) (lf 7969939304621831503942) (lf 2617319431)) (node (lf 92487031319406406334308386) (lf 963880277192114248) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102158438020456222074355730) (lf 122609640030268) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577896681) (lf 127550597431308) (lf 16577896681) (lf 16577896681))) (node (node (lf 44531361882121) (lf 8855419019271705673744) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953526453) (lf 1004384089891045384) (lf 12953526453) (lf 12953526453)) (node (lf 138003542139091) (lf 134153237332048) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105595) (lf 972858890620960788) (lf 2105595) (lf 2105595))) (node (node (lf 14563942537) (lf 123157516566568) (lf 14563942537) (lf 14563942537)) (node (lf 98530627489893313900199942) (lf 127550328922124) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990885) (lf 6789203534629336137736) (lf 1990885) (lf 1990885)) (node (lf 3211559) (lf 97861904138290) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 1008918478797242420) (lf 1318945) (lf 1318945)) (node (lf 8634004080183119200394) (lf 1099000915765919782) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210991) (lf 972858889278226444) (lf 7584210991) (lf 7584210991)) (node (lf 3162451) (lf 108857020432444) (lf 3162451) (lf 3162451)))) (node (node (node (lf 22541129293829) (lf 963882483530252364) (lf 1098993765584617552) (lf 22541129293829)) (node (lf 33538930286643) (lf 981896874993287244) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135158341) (lf 111057050353732) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153056760913527000) (lf 801722102901522452) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10403094675) (lf 7379508363183486566428) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311931) (lf 1004411577682149384) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398294557) (lf 1044957723592818776) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067521) (lf 1044926379994873894) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550643867) (lf 123159664312360) (lf 12550643867) (lf 12550643867)) (node (lf 44535120453701) (lf 105013293056020) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908965) (lf 828737105475076104) (lf 1908965) (lf 1908965)) (node (lf 3309875) (lf 990889781804892210) (lf 3309875) (lf 3309875))) (node (node (lf 1876149) (lf 864791189650931766) (lf 1876149) (lf 1876149)) (node (lf 59929625501773) (lf 127558314950698) (lf 59929625501773) (lf 59929625501773)) (node (lf 13577380161132323209296) (lf 1098976173398310924) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3514795) (lf 990910671452045372) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 90119) (lf 3506545) (lf 990902974870536260) (lf 90119)) (node (lf 57727112241161) (lf 9298077849736501100602) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532684431) (lf 105015306715186) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224480056519836713138) (lf 120952453627916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 111061010333835) (lf 783705505637187600) (lf 1044953868054364248) (lf 111061010333835)) (node (lf 12416622741) (lf 123159664312404) (lf 12416622741) (lf 12416622741)) (node (lf 135804250415303) (lf 945864779774967878) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250203) (lf 81371108704276) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147925139) (lf 7527172387765978988572) (lf 12147925139) (lf 12147925139)) (node (lf 70922862567481) (lf 122606686879756) (lf 70922862567481) (lf 70922862567481)) (node (lf 1008927827197264028) (lf 134155384815724) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3350935) (lf 1044936275599491114) (lf 3350935) (lf 3350935))) (node (node (lf 87971467575444) (lf 1008919577906233390) (lf 87971467575444) (lf 87971467575444)) (node (lf 99135754491495030974873608) (lf 105013293449236) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 13282160193960349040712) (lf 7969885227341442498568) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178821) (lf 7748524324844804292664) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 3441023) (lf 118754504278084) (lf 872488965)) (node (lf 1581231) (lf 1008923977160769600) (lf 1581231) (lf 1581231)) (node (lf 12396716465226540220488) (lf 990893079467360312) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1135041812513980596) (lf 120952453726220) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892722831) (lf 7896125277042280857616) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651826838) (lf 105015306608690) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 1099000918181838922) (lf 14564384969) (lf 14564384969)) (node (lf 140754468946164) (lf 945837291111841812) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12416376981) (lf 837765192095219752) (lf 12416376981) (lf 12416376981)) (node (lf 46734412161093) (lf 12818448396) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564941984) (lf 8117233999950018412552) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227925) (lf 828760191998033970) (lf 3227925) (lf 3227925))) (node (node (lf 1564833) (lf 1008908583192444980) (lf 1564833) (lf 1564833)) (node (lf 99740291233316286277107722) (lf 122606687223846) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250187) (lf 972852293551194120) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 1044936275868319800) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9597689991) (lf 123158390030390) (lf 9003056051943247773766) (lf 9597689991)) (node (lf 100617462112403) (lf 1135017065582329928) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089990970954113218) (lf 127556167467068) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577798329) (lf 7748380189865518874644) (lf 16577798329) (lf 16577798329))) (node (node (lf 10035389081661512728584) (lf 819740897712603164) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 33539064487979) (lf 860285394489851912) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855819) (lf 972892974609006674) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 9003056024455457079316) (lf 2105535) (lf 2105535))) (node (node (lf 972865490509791368) (lf 123157785034792) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 127007486189767) (lf 14966161420) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892547) (lf 8560090965708674318344) (lf 1892547) (lf 1892547)) (node (lf 3457321) (lf 1098976173398458418) (lf 3457321) (lf 3457321))) (node (node (lf 1319069) (lf 1135006070466052148) (lf 1319069) (lf 1319069)) (node (lf 44535388921925) (lf 12818284586) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194319) (lf 91264028819468) (lf 16175194319) (lf 16175194319)) (node (lf 3342675) (lf 1044946171204288572) (lf 3342675) (lf 3342675)))) (node (node (node (lf 79791760605864921497911300) (lf 15033073699) (lf 1098997064119550032) (lf 79791760605864921497911300)) (node (lf 64325524299827) (lf 8043744298613848326220) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672078421) (lf 115455096930372) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153056760108089528) (lf 9002812830075578630164) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 14161207443) (lf 9297969746852769595420) (lf 14161207443) (lf 14161207443)) (node (lf 35738221977629) (lf 1004418174752014344) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718556749) (lf 1098997069152944216) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249050849) (lf 945847186716393510) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627467) (lf 810743596075876398) (lf 12550627467) (lf 12550627467)) (node (lf 48933703852103) (lf 81370236354580) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 74772159889416) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 891813885987225656) (lf 3506487) (lf 3506487))) (node (node (lf 56628003282983) (lf 900819986669961270) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132458639373) (lf 134155384815658) (lf 51132458639373) (lf 51132458639373)) (node (lf 140753663541480) (lf 972878680487821324) (lf 140753663541480) (lf 140753663541480)) (node (lf 3309923) (lf 1044956066809086012) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309941) (lf 118753162035268) (lf 77978150488493595035746308)) (node (lf 1333122668064743432) (lf 1135030263882940474) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1071978770998018190) (lf 105015708975160) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936101522781798452) (lf 909835981346619404) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 42333143965709) (lf 7527091316375616405520) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 131956428636244) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 990900776048754758) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 81369229721620) (lf 2072701) (lf 2072701))) (node (node (lf 810733704834072708) (lf 918820091528314908) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11806492703664705601568) (lf 122607492284428) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1135030266232406172) (lf 74770817318920) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3293449) (lf 127550328635434) (lf 3293449) (lf 3293449))) (node (node (lf 120956816408724) (lf 1080959575597416494) (lf 120956816408724) (lf 120956816408724)) (node (lf 128106595147913) (lf 1099000914557960212) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145191) (lf 9002902895471056437256) (lf 16175145191) (lf 16175145191)) (node (lf 3293509) (lf 945857082321141816) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630618117) (lf 900827137522073616) (lf 1098999263142838340) (lf 4630618117)) (node (lf 1581201) (lf 7600977402648716738632) (lf 1581201) (lf 1581201)) (node (lf 50033618231379) (lf 122607895412792) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023655) (lf 972892974139195404) (lf 2023655) (lf 2023655))) (node (node (lf 13892706439) (lf 9298077826646756917264) (lf 13892706439) (lf 13892706439)) (node (lf 31339772813353) (lf 115461539487826) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272265) (lf 122610042732624) (lf 15101272265) (lf 15101272265)) (node (lf 1056891) (lf 81371108868116) (lf 1056891) (lf 1056891))) (node (node (lf 14564139159) (lf 864790088797028392) (lf 14564139159) (lf 14564139159)) (node (lf 97926681115941660810297348) (lf 115455096930316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 6789149491433807593480) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 9002839868166017318962) (lf 3375389) (lf 3375389))) (node (node (lf 1564827) (lf 864790090139303988) (lf 1564827) (lf 1564827)) (node (lf 129207314784459) (lf 990883183862710310) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930637) (lf 9003001974662858768392) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408207) (lf 111055641018428) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208351879) (lf 123158187761728) (lf 7969939306820854759498) (lf 11208351879)) (node (lf 102816619585683) (lf 8855419050058031251528) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 7248535612) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248985273) (lf 828743699055067156) (lf 17248985273) (lf 17248985273))) (node (node (lf 1204243) (lf 963856087935942684) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 105012487749640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675210) (lf 1044950569250971730) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056383) (lf 9002812839971183280166) (lf 2056383) (lf 2056383))) (node (node (lf 972878685320413320) (lf 123158187737128) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 127008023109831) (lf 860278798225293332) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876069) (lf 828737102790721544) (lf 1876069) (lf 1876069)) (node (lf 3260715) (lf 909824988512075826) (lf 3260715) (lf 3260715))) (node (node (lf 1581217) (lf 1135030263480287284) (lf 1581217) (lf 1581217)) (node (lf 59928551710789) (lf 14965833770) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911055) (lf 101158828195852) (lf 16040911055) (lf 16040911055)) (node (lf 3211609) (lf 120952453726268) (lf 3211609) (lf 3211609)))) (node (node (node (lf 110510650499207) (lf 123159665205334) (lf 127550597431376) (lf 110510650499207)) (node (lf 64325255864341) (lf 1080987069562355788) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 120952655151172) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389615723) (lf 828743700665794580) (lf 8389615723) (lf 8389615723))) (node (node (lf 7748434236364146507923) (lf 9297978754052024352796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11658900734477227950108) (lf 1044940126038065160) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 12839492372788973043788) (lf 120953527591004) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2105537) (lf 1098969576328691750) (lf 2105537) (lf 2105537))) (node (node (lf 1286173) (lf 7084387489496965791790) (lf 1286173) (lf 1286173)) (node (lf 48933166964745) (lf 105013293219860) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 1044909887320457224) (lf 16577798375) (lf 16577798375)) (node (lf 3440955) (lf 1044936275599523896) (lf 3440955) (lf 3440955))) (node (node (lf 56628540137479) (lf 1008923976489680950) (lf 56628540137479) (lf 56628540137479)) (node (lf 14765629642) (lf 122607492366386) (lf 14765629642) (lf 14765629642)) (node (lf 7986896947) (lf 111055640952844) (lf 7986896947) (lf 7986896947)) (node (lf 3178861) (lf 1099005860212703292) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 134148203872324) (lf 1597573)) (node (lf 1433647) (lf 9298059838636526469184) (lf 1433647) (lf 1433647)) (node (lf 44535523155985) (lf 122607895085112) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724936101521842143284) (lf 111056043720716) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1171471) (lf 1008911879311458320) (lf 1171471) (lf 1171471)) (node (lf 101717107957927) (lf 1080987070233444438) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 108858899685446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68726792364093) (lf 1044916484390289428) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1499287) (lf 1008919576698273820) (lf 1499287) (lf 1499287)) (node (lf 1597507) (lf 6375833612) (lf 1597507) (lf 1597507)) (node (lf 778319) (lf 1044909887320064008) (lf 778319) (lf 778319)) (node (lf 3260685) (lf 7248314410) (lf 3260685) (lf 3260685))) (node (node (lf 221199) (lf 1135030263077634094) (lf 221199) (lf 221199)) (node (lf 127556839325832) (lf 860288695038050342) (lf 127556839325832) (lf 127556839325832)) (node (lf 15638241481) (lf 74774039101448) (lf 15638241481) (lf 15638241481)) (node (lf 3227975) (lf 1098979471933440056) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1220741) (lf 109964249595944) (lf 909835983628353606) (lf 1220741)) (node (lf 1466419) (lf 1008918480139419720) (lf 1466419) (lf 1466419)) (node (lf 102158438020456222141603906) (lf 14965833788) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 118754504278028) (lf 16577880247) (lf 16577880247))) (node (node (lf 9346855575561) (lf 123154966675472) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639157) (lf 74773166129160) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608357357961290) (lf 127550328922192) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007711) (lf 8560235087493820203028) (lf 1007711) (lf 1007711))) (node (node (lf 12416360585) (lf 1135006070465789992) (lf 12416360585) (lf 12416360585)) (node (lf 47833655336967) (lf 122610042732556) (lf 47833655336967) (lf 47833655336967)) (node (lf 942187) (lf 74771354435592) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 1044932977064640562) (lf 3440927) (lf 3440927))) (node (node (lf 1826967) (lf 7896107282434980642868) (lf 1826967) (lf 1826967)) (node (lf 120410416439435) (lf 1044957720237375526) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788191944845590604) (lf 81367887151116) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3211601) (lf 120952453627964) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13356032135) (lf 123158725681224) (lf 990902975944425546) (lf 13356032135)) (node (lf 1089971177462849682) (lf 7896134317226884448332) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 48933972369429) (lf 134155384815676) (lf 48933972369429) (lf 48933972369429)) (node (lf 17248887001) (lf 1098959680723828756) (lf 17248887001) (lf 17248887001))) (node (node (lf 3422740499) (lf 6862972507520915324956) (lf 3422740499) (lf 3422740499)) (node (lf 1126004372998078618) (lf 74773166587912) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9224371956382669815962) (lf 1098993765584724050) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 828753598149492774) (lf 1958111) (lf 1958111))) (node (node (lf 6107144219) (lf 1135017065582231592) (lf 6107144219) (lf 6107144219)) (node (lf 8486430125394151096454) (lf 860285395295158292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 7748461248061741924360) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 945853785531105330) (lf 3457327) (lf 3457327))) (node (node (lf 319523) (lf 1008908583326662710) (lf 319523) (lf 319523)) (node (lf 59928551710733) (lf 122609640030250) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722695761) (lf 97861098684428) (lf 62129722695761) (lf 62129722695761)) (node (lf 3539291) (lf 990907372917112892) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13490004101) (lf 131956429316208) (lf 972892975481421906) (lf 13490004101)) (node (lf 11363716799950764785684) (lf 123159127425102) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 64327135043605) (lf 12818677828) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255266875) (lf 8560117993903508357140) (lf 8255266875) (lf 8255266875))) (node (node (lf 46732801187861) (lf 837755298235498524) (lf 46732801187861) (lf 46732801187861)) (node (lf 516151) (lf 122604674187272) (lf 516151) (lf 516151)) (node (lf 139103053766861) (lf 127556167499880) (lf 139103053766861) (lf 139103053766861)) (node (lf 3187075) (lf 9002956955159259398182) (lf 3187075) (lf 3187075))) (node (node (lf 51129237020685) (lf 864786791604420654) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535120437257) (lf 1004418175557320724) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 74772159954952) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 101160439021624) (lf 3350935) (lf 3350935))) (node (node (lf 127005875364007) (lf 7527136375461634375738) (lf 127005875364007) (lf 127005875364007)) (node (lf 1802445) (lf 97862910869554) (lf 1802445) (lf 1802445)) (node (lf 16846332147) (lf 127550328635404) (lf 16846332147) (lf 16846332147)) (node (lf 3309933) (lf 972886377069330500) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 111056043720772) (lf 155653)) (node (lf 1035927981531652230) (lf 1008916280176607290) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131405532717255) (lf 1044940128856637490) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 5369266188) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033517067) (lf 8855139796094808195088) (lf 1098993765584830546) (lf 5033517067)) (node (lf 12148170901) (lf 1080987069696573518) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038939215052822) (lf 134155384815684) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 81369229656084) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980840616371454885892) (lf 864776895999770652) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564847) (lf 81370235961356) (lf 1564847) (lf 1564847)) (node (lf 139103322218653) (lf 1099005867393450088) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293443) (lf 101159633616938) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280076) (lf 918829987132964910) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 48933703852041) (lf 1044940126843371540) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 74774039003144) (lf 1908841) (lf 1908841)) (node (lf 3506497) (lf 101162318069816) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 3539325) (lf 1098993765584617540) (lf 1597587)) (node (lf 11745419407) (lf 1008919579114192960) (lf 11745419407) (lf 11745419407)) (node (lf 44535388905489) (lf 972882535221231672) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980549813) (lf 1098989367538040844) (lf 16980549813) (lf 16980549813))) (node (node (lf 5301985295) (lf 1008916277358034960) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 105012488036360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509769) (lf 1044946171204460618) (lf 123709622509769) (lf 123709622509769)) (node (lf 139105067245789) (lf 9002902902068126203924) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642887) (lf 9298140883638609985564) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 108864469516300) (lf 1630403) (lf 1630403)) (node (lf 141302345474265) (lf 7305577260705321746440) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490065) (lf 134148203872298) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 7379535397975390371892) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385855918146) (lf 91265841004582) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742763) (lf 9002956938666584981512) (lf 7315742763) (lf 7315742763)) (node (lf 3424585) (lf 8560262128882793775160) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4764803079) (lf 1080971124630487086) (lf 8560262136579375169606) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 981894675970031688) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605361377491) (lf 118760074313788) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896665) (lf 134148204101644) (lf 16577896665) (lf 16577896665))) (node (node (lf 10035172900632860393480) (lf 1080987065535823888) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1515701) (lf 860278797419986952) (lf 1515701) (lf 1515701)) (node (lf 121510733439131) (lf 134148203995216) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105591) (lf 9002983966861419020308) (lf 2105591) (lf 2105591))) (node (node (lf 14564139169) (lf 864793387331960872) (lf 14564139169) (lf 14564139169)) (node (lf 98531217785703672605851654) (lf 127558314950668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876163) (lf 801715504489578504) (lf 1876163) (lf 1876163)) (node (lf 3309863) (lf 972875381953036338) (lf 3309863) (lf 3309863))) (node (node (lf 2214830097) (lf 9298077846437966217268) (lf 2214830097) (lf 2214830097)) (node (lf 8634058123378647646346) (lf 105015306240042) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449731119) (lf 81371108376588) (lf 7449731119) (lf 7449731119)) (node (lf 3227987) (lf 972886377069330492) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40133315338245) (lf 123158994116684) (lf 990910671452045392) (lf 40133315338245)) (node (lf 31339638579221) (lf 123158993207372) (lf 31339638579221) (lf 31339638579221)) (node (lf 46734814781461) (lf 6375997508) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153056760913526968) (lf 7748434233061047418900) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 12013707411) (lf 7527082315773431414812) (lf 12013707411) (lf 12013707411)) (node (lf 33539064504349) (lf 122604673957896) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718605901) (lf 118760074477656) (lf 68725718605901) (lf 68725718605901)) (node (lf 8657969217) (lf 91266713354278) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698127515) (lf 123159932780584) (lf 14698127515) (lf 14698127515)) (node (lf 48933166964805) (lf 81370236289044) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007269) (lf 9002839845076273135624) (lf 2007269) (lf 2007269)) (node (lf 3424565) (lf 9003056040948131495986) (lf 3424565) (lf 3424565))) (node (node (lf 15302295684) (lf 1008911881861595190) (lf 15302295684) (lf 15302295684)) (node (lf 51132727140365) (lf 12818677802) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577380161132188991568) (lf 101159096745996) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3162467) (lf 1044953867785797692) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 155655) (lf 3539313) (lf 111057922768964) (lf 155655)) (node (lf 57728185999369) (lf 123157785247802) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998051014) (lf 122607492759602) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 127550328700940) (lf 2007157) (lf 2007157))) (node (node (lf 15944059559947) (lf 7084360451406527102992) (lf 1098997064119713880) (lf 15944059559947)) (node (lf 16443187381) (lf 1080981565829988436) (lf 16443187381) (lf 16443187381)) (node (lf 119311441649815) (lf 1004418178912763974) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250171) (lf 1098959680723976212) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312389) (lf 900805693018800156) (lf 10537312389) (lf 10537312389)) (node (lf 11806208975238779568160) (lf 12818137100) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1135030266232520860) (lf 666607512983797768) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3211529) (lf 4563894314) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489084564) (lf 963865983540953134) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99135754527527676485877768) (lf 81371108990996) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960349040680) (lf 8117459179931387346952) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195205) (lf 7969885253729721565240) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1098997064119550020) (lf 1409359877)) (node (lf 1433745) (lf 1008926176184057920) (lf 1433745) (lf 1433745)) (node (lf 12396576851988690042896) (lf 1044940129259290680) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986896951) (lf 127550328799244) (lf 7986896951) (lf 7986896951))) (node (node (lf 11745222795) (lf 8043699229632225706000) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 12818571324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384969) (lf 115455096930384) (lf 14564384969) (lf 14564384969)) (node (lf 140754468946140) (lf 972858889278717972) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14563860629) (lf 95663149137960) (lf 14563860629) (lf 14563860629)) (node (lf 97926681115943860034904130) (lf 6375997452) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1153045214564909216) (lf 8559955857719852957704) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3277077) (lf 828760192534904882) (lf 3277077) (lf 3277077))) (node (node (lf 1826977) (lf 9297996781644673400884) (lf 1826977) (lf 1826977)) (node (lf 120410416455883) (lf 1004418176765280294) (lf 120410416455883) (lf 120410416455883)) (node (lf 137454927306954) (lf 9002983960264349253640) (lf 137454927306954) (lf 137454927306954)) (node (lf 3293515) (lf 9003056044246666379320) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10134560903) (lf 1080971125167358006) (lf 1098987168515063878) (lf 10134560903)) (node (lf 133602945179827) (lf 8043744296414825070664) (lf 133602945179827) (lf 133602945179827)) (node (lf 981902380672499858) (lf 127550328922172) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577667257) (lf 7969741118750436147220) (lf 16577667257) (lf 16577667257))) (node (node (lf 10035389081661512712200) (lf 837755296490520604) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 33539064422427) (lf 1004400582565707784) (lf 33539064422427) (lf 33539064422427)) (node (lf 120410684874907) (lf 1004421478253002834) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 1098959680724369428) (lf 2056439) (lf 2056439))) (node (node (lf 972878685320429716) (lf 1135009369000722472) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 113812943986823) (lf 134153237331980) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990891) (lf 801715507710803976) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 8560181060790966075442) (lf 3162411) (lf 3162411))) (node (node (lf 12953329821) (lf 1008923976355463220) (lf 12953329821) (lf 12953329821)) (node (lf 59928820162635) (lf 14965768234) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194287) (lf 91264834125836) (lf 16175194287) (lf 16175194287)) (node (lf 3359063) (lf 111057922768956) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205152082650513412) (lf 15033073731) (lf 1044956066809086032) (lf 9740205152082650513412)) (node (lf 64324987412501) (lf 1008923977966075980) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133264076821) (lf 122609640030276) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153055660596461752) (lf 828743699323617300) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12013756563) (lf 6863008536317934354460) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311925) (lf 972852292678778888) (lf 68723839311925) (lf 68723839311925)) (node (lf 51132995575837) (lf 1098997064119607384) (lf 51132995575837) (lf 51132995575837)) (node (lf 17249050817) (lf 972868784883269670) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698111115) (lf 1008905284254859310) (lf 14698111115) (lf 14698111115)) (node (lf 57729796874311) (lf 122605479165972) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 945830694041911304) (lf 7047274535) (lf 7047274535)) (node (lf 3522871) (lf 101160438956088) (lf 3522871) (lf 3522871))) (node (node (lf 30239724199943) (lf 1008916279908171830) (lf 30239724199943) (lf 30239724199943)) (node (lf 59928551661581) (lf 860288695843356722) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 1044936275599491084) (lf 1990771) (lf 1990771)) (node (lf 3178857) (lf 120953527566396) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 120952453726276) (lf 1106053)) (node (lf 10994736881380318601250) (lf 7527172407557188288576) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8781650092016033906830) (lf 122607895019576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101522781667380) (lf 108857020432396) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 9887580933094851559428) (lf 7084387473004291375120) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339772796967) (lf 138553498501204) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 1004423676470984774) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366109) (lf 945837291111743508) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838921751) (lf 1008918477186629660) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705568800) (lf 105015708942348) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1826911) (lf 74771354189832) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 5369266218) (lf 3326217) (lf 3326217))) (node (node (lf 120957017759892) (lf 1135002771931168814) (lf 120957017759892) (lf 120957017759892)) (node (lf 128107668906121) (lf 105014500868134) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257865) (lf 909801898767892488) (lf 15638257865) (lf 15638257865)) (node (lf 3342661) (lf 972878680488017976) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 918841536031588368) (lf 127550597431364) (lf 4630683653)) (node (lf 1974465) (lf 918844280784126024) (lf 1974465) (lf 1974465)) (node (lf 47834460741651) (lf 1099000916973879352) (lf 47834460741651) (lf 47834460741651)) (node (lf 2023639) (lf 115455969345548) (lf 2023639) (lf 2023639))) (node (node (lf 13892968591) (lf 1008919575892967440) (lf 13892968591) (lf 13892968591)) (node (lf 35737953558569) (lf 120959097626716) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843417) (lf 120952655151184) (lf 1843417) (lf 1843417)) (node (lf 1056879) (lf 1098959680724140052) (lf 1056879) (lf 1056879))) (node (node (lf 10805747849) (lf 900818886352863272) (lf 10805747849) (lf 10805747849)) (node (lf 97926681115943859833552900) (lf 122609640030220) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827427) (lf 747672308961034248) (lf 827427) (lf 827427)) (node (lf 3490077) (lf 97861098766386) (lf 3490077) (lf 3490077))) (node (node (lf 1826971) (lf 1008911881727377460) (lf 1826971) (lf 1826971)) (node (lf 120410282221707) (lf 1004423674323501094) (lf 120410282221707) (lf 120410282221707)) (node (lf 13429788193594314408036) (lf 9003056017858387312648) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440975) (lf 5369266236) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355835527) (lf 918844288233209928) (lf 945866979670638666) (lf 13355835527)) (node (lf 133603213631667) (lf 1080987069293920328) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076883) (lf 14966161468) (lf 51133264076883) (lf 51133264076883)) (node (lf 16443580633) (lf 81367887331348) (lf 16443580633) (lf 16443580633))) (node (node (lf 1543675923) (lf 981870486713860124) (lf 1543675923) (lf 1543675923)) (node (lf 138001260109979) (lf 74773166522376) (lf 138001260109979) (lf 138001260109979)) (node (lf 8191345281055680184474) (lf 1044957723190165586) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023663) (lf 828753594928267302) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 1135012667535654952) (lf 1269787) (lf 1269787)) (node (lf 118211393151111) (lf 1004393986301149204) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315726437) (lf 7305739390291907379208) (lf 7315726437) (lf 7315726437)) (node (lf 3309867) (lf 990889780731052082) (lf 3309867) (lf 3309867))) (node (node (lf 1843361) (lf 7084387493895012302902) (lf 1843361) (lf 1843361)) (node (lf 42336231399437) (lf 122608834625578) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 4563746828) (lf 16040911023) (lf 16040911023)) (node (lf 3277145) (lf 127550328799292) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13490004103) (lf 1080981571400237142) (lf 1099005860212703312) (lf 13490004103)) (node (lf 64325524299797) (lf 1135030265090900044) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045637) (lf 122610311200836) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615707) (lf 7748461254658811691028) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 7084387479601361141788) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1044909887320743944) (lf 1564735) (lf 1564735)) (node (lf 12839352759550854397980) (lf 122610311331932) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 17248952545) (lf 8560181054193896308774) (lf 17248952545) (lf 17248952545))) (node (node (lf 15944730714125) (lf 837765193840148526) (lf 15944730714125) (lf 15944730714125)) (node (lf 57729259986953) (lf 81370236452884) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 74774038937608) (lf 15638257863) (lf 15638257863)) (node (lf 3473723) (lf 101162318004280) (lf 3473723) (lf 3473723))) (node (node (lf 88859811084653856798556166) (lf 1008926175512969270) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679562) (lf 105015306387506) (lf 1679562) (lf 1679562)) (node (lf 8255332403) (lf 5369200652) (lf 8255332403) (lf 8255332403)) (node (lf 3195245) (lf 134148204101692) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 972892974139195460) (lf 1138823)) (node (lf 25841409253391) (lf 918839882737614912) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434569) (lf 1004411580903374904) (lf 62127843434569) (lf 62127843434569)) (node (lf 16980549875) (lf 945866977925742604) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973579) (lf 9298023783451228373008) (lf 1140973579) (lf 1140973579)) (node (lf 101717107957911) (lf 1135030265761988694) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777753) (lf 122608834936902) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419804) (lf 81371108769812) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1761431) (lf 123155771981852) (lf 1761431) (lf 1761431)) (node (lf 565315) (lf 14965768204) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 74774038544392) (lf 1843423) (lf 1843423)) (node (lf 3293453) (lf 108857020432426) (lf 3293453) (lf 3293453))) (node (node (lf 778267) (lf 6863008549512073887796) (lf 778267) (lf 778267)) (node (lf 1044953874296258696) (lf 1004403883113906214) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175145161) (lf 1098953083654373384) (lf 16175145161) (lf 16175145161)) (node (lf 3260743) (lf 7969939296925250109496) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 15033983016) (lf 972886377069412422) (lf 1105927)) (node (lf 32439284441139) (lf 8855355999663247949896) (lf 32439284441139) (lf 32439284441139)) (node (lf 102157552558725185994768402) (lf 122608834625596) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781975) (lf 1098997064119549964) (lf 16577781975) (lf 16577781975))) (node (node (lf 44531361898509) (lf 8043744265628499492880) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953526455) (lf 122604673400840) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 127558314950736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 945837292856688660) (lf 974959) (lf 974959))) (node (node (lf 14563844233) (lf 837769590141796392) (lf 14563844233) (lf 14563844233)) (node (lf 56630687948871) (lf 120952655151116) (lf 56630687948871) (lf 56630687948871)) (node (lf 106994141370981130044981282) (lf 74772159741960) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 97863783120946) (lf 3473695) (lf 3473695))) (node (node (lf 1564815) (lf 8043681235024925491252) (lf 1564815) (lf 1564815)) (node (lf 129207314768011) (lf 105014501408806) (lf 129207314768011) (lf 129207314768011)) (node (lf 13429788193594314358860) (lf 81368424022028) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3244369) (lf 127550328700988) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7305658333200028598407) (lf 1080973874818842696) (lf 1098989367538319434) (lf 7305658333200028598407)) (node (lf 1089973376486105234) (lf 1008919579919499340) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 51132995625029) (lf 108864469516356) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248886969) (lf 6789203541226405904404) (lf 17248886969) (lf 17248886969))) (node (node (lf 3422773267) (lf 783712102706954268) (lf 3422773267) (lf 3422773267)) (node (lf 137451705688218) (lf 122604673859592) (lf 137451705688218) (lf 137451705688218)) (node (lf 1810525) (lf 1099000918718709842) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 91264028999718) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 123158993141800) (lf 6107389979) (lf 6107389979)) (node (lf 8486466154191170060422) (lf 1004400583371014164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693637) (lf 7969822176946659196936) (lf 7315693637) (lf 7315693637)) (node (lf 3162419) (lf 9002956961756329164850) (lf 3162419) (lf 3162419))) (node (node (lf 352291) (lf 9297996782744185028662) (lf 352291) (lf 352291)) (node (lf 51132727140421) (lf 118760074313770) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577380161132323242088) (lf 97861903990796) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3244381) (lf 1044950569250865212) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13490069641) (lf 6641530507245635469328) (lf 9002984000946279481426) (lf 13490069641)) (node (lf 11363716799950966136852) (lf 8043744299713359953998) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1761367) (lf 7248535620) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 828743702544842772) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182836931262867980292) (lf 1008908581581832220) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 516143) (lf 1098983321566609416) (lf 516143) (lf 516143)) (node (lf 121510733389981) (lf 127550597431391) (lf 121510733389981) (lf 121510733389981)) (node (lf 3219847) (lf 972868786225610790) (lf 3219847) (lf 3219847))) (node (node (lf 51131384569877) (lf 1008911881324724270) (lf 51131384569877) (lf 51131384569877)) (node (lf 57730333745221) (lf 972882532805312532) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 945830694041976840) (lf 16577781959) (lf 16577781959)) (node (lf 3375425) (lf 945857082321043512) (lf 3375425) (lf 3375425))) (node (node (lf 100067236438150) (lf 864793388674187322) (lf 100067236438150) (lf 100067236438150)) (node (lf 1695823) (lf 122607492530226) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 7248248844) (lf 16443662547) (lf 16443662547)) (node (lf 3342701) (lf 990900775847247940) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 945866977925742660) (lf 286725)) (node (lf 31338833174537) (lf 9298059835337991585850) (lf 31338833174537) (lf 31338833174537)) (node (lf 113813078204559) (lf 1044932977064927282) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 115454224400396) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624270987) (lf 9297861653864642740240) (lf 990910672525819992) (lf 13624270987)) (node (lf 16443154611) (lf 1135030265225117774) (lf 16443154611) (lf 16443154611)) (node (lf 119311441748167) (lf 108858027147334) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315739) (lf 972858889278554132) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981059645553156100) (lf 1008911880116764700) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1581121) (lf 122605478772748) (lf 1581121) (lf 1581121)) (node (lf 139103053652125) (lf 134153237332076) (lf 139103053652125) (lf 139103053652125)) (node (lf 3318163) (lf 101160438923306) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230805) (lf 1008918478394589230) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729796874249) (lf 1044916484390510612) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243881) (lf 1098953083654275080) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522881) (lf 1098979471933341752) (lf 3522881) (lf 3522881)))) (node (node (node (lf 873778601320824964) (lf 3359103) (lf 990910671452045380) (lf 873778601320824964)) (node (lf 16040452263) (lf 123158187900992) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418129) (lf 972878680957845560) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443547829) (lf 115454224498700) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956875) (lf 7600977371862391160848) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925158) (lf 122606687084582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272279) (lf 1044957722653294666) (lf 15101272279) (lf 15101272279)) (node (lf 141304224719069) (lf 7969903248337021779988) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429905047) (lf 1080987066341130268) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 108858027065356) (lf 1663171) (lf 1663171)) (node (lf 123709890961569) (lf 666607517010395144) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522833) (lf 118754504278058) (lf 3522833) (lf 3522833))) (node (node (lf 1319063) (lf 7527109350565335220276) (lf 1319063) (lf 1319063)) (node (lf 99739700883462732043010058) (lf 122606687125542) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7181262891) (lf 8117540244724680163336) (lf 7181262891) (lf 7181262891)) (node (lf 3539273) (lf 972878681830260792) (lf 3539273) (lf 3539273)))) (node (node (node (lf 2617434119) (lf 123158390014004) (lf 972886378411655238) (lf 2617434119)) (node (lf 92487031319405306755432466) (lf 123158724771912) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120410953375891) (lf 120959097602108) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577896633) (lf 747678906030800916) (lf 16577896633) (lf 16577896633))) (node (node (lf 10035389073414974177288) (lf 1135030261064368144) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1581241) (lf 1004393985495842824) (lf 1581241) (lf 1581241)) (node (lf 138003542139083) (lf 134155384815696) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 8560280123490093989908) (lf 2105583) (lf 2105583))) (node (node (lf 14564139145) (lf 900822184887795752) (lf 14564139145) (lf 14564139145)) (node (lf 98531217821732469624815622) (lf 12818677772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 801715505026449416) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 1044932977064706098) (lf 3326247) (lf 3326247))) (node (node (lf 4362346525) (lf 1008919578308886580) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 122607492284458) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 1098959680723648524) (lf 16175194347) (lf 16175194347)) (node (lf 3277139) (lf 1044943972181000252) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40134926016521) (lf 1080976073842098252) (lf 1044953867785797712) (lf 40134926016521)) (node (lf 64325255864371) (lf 1080976068271833164) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158293) (lf 14965932100) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153056760913395896) (lf 7969795161945964691476) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14161191059) (lf 810733700471226396) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860085) (lf 945860934235734024) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398229021) (lf 118754504335448) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105597) (lf 891803990382641190) (lf 2105597) (lf 2105597))) (node (node (lf 12550627475) (lf 131956428636200) (lf 12550627475) (lf 12550627475)) (node (lf 57729259987013) (lf 122605479100436) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 74771354583048) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 1098976173398786098) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 9298023804341949300790) (lf 1368103) (lf 1368103)) (node (lf 59928820162573) (lf 14966161450) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194345) (lf 101159633616908) (lf 16175194345) (lf 16175194345)) (node (lf 3228003) (lf 118754504278076) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 155659) (lf 3178869) (lf 1098989367538040900) (lf 155659)) (node (lf 1333122667058085896) (lf 1135009369000935482) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 999912930287337614) (lf 1098976173398679602) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329169461) (lf 7248314380) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 42332338626571) (lf 1008905282241593360) (lf 9003056064037875679324) (lf 42332338626571)) (node (lf 16443154581) (lf 123159932780628) (lf 16443154581) (lf 16443154581)) (node (lf 135804116164807) (lf 972886377539240006) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 891794094777991188) (lf 16846119099) (lf 16846119099))) (node (node (lf 12147990677) (lf 1008916278163341340) (lf 12147990677) (lf 12147990677)) (node (lf 11806492703664705601592) (lf 14965620748) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9298167940976811278492) (lf 747672307484426248) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3227913) (lf 5369200682) (lf 3227913) (lf 3227913))) (node (node (lf 990879889489084564) (lf 981880382318870574) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 128107668906183) (lf 122605479493652) (lf 128107668906183) (lf 128107668906183)) (node (lf 108807456308923179341512744) (lf 8560181037701221892104) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227973) (lf 8560181064089500958776) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 1044956066809086020) (lf 4630585349)) (node (lf 1974447) (lf 1080987068757049408) (lf 1974447) (lf 1974447)) (node (lf 12396716465226540220432) (lf 1044936275599810616) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7986667575) (lf 7248412684) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 1008918476381323280) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 12818571332) (lf 1515577) (lf 1515577)) (node (lf 1777879) (lf 122609640030288) (lf 1777879) (lf 1777879)) (node (lf 139105000128732) (lf 990873288056635412) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 12416376969) (lf 819754091852234792) (lf 12416376969) (lf 12416376969)) (node (lf 97926090784102505085681668) (lf 14965932044) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 666607518889443336) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 828760193340211250) (lf 3293461) (lf 3293461))) (node (node (lf 1269911) (lf 7379562419573154644020) (lf 1269911) (lf 1269911)) (node (lf 129206509478091) (lf 972868785353195558) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930667) (lf 8560280116893024223240) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342667) (lf 1098979471933669432) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208302727) (lf 918841539252813888) (lf 972888576092667978) (lf 11208302727)) (node (lf 102816485367955) (lf 1008923977697640520) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089988771729391762) (lf 127558314950716) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 17248985321) (lf 747678909252026388) (lf 17248985321) (lf 17248985321))) (node (node (lf 9731956873) (lf 864776894657396764) (lf 9731956873) (lf 9731956873)) (node (lf 94902964506261946789871642) (lf 860288693024784392) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 138003407855771) (lf 990907373118521426) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056431) (lf 828753594659717158) (lf 2056431) (lf 2056431))) (node (node (lf 972878684649324680) (lf 900825483422728232) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 127008023060679) (lf 134148203995148) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 9002812823478508863496) (lf 1990851) (lf 1990851)) (node (lf 3195179) (lf 9002902918560800620594) (lf 3195179) (lf 3195179))) (node (node (lf 15100813469) (lf 1008926175378751540) (lf 15100813469) (lf 15100813469)) (node (lf 44535388921869) (lf 12818350122) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943823) (lf 1044926379994693644) (lf 16040943823) (lf 16040943823)) (node (lf 3408215) (lf 1098989367538040892) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9740205152083120300036) (lf 15033983060) (lf 120953527566416) (lf 9740205152083120300036)) (node (lf 33538930286613) (lf 1008926176989364300) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610181) (lf 118753631862852) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056315) (lf 828743699860488212) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 7379517370382741323804) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311901) (lf 990866691188293640) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556701) (lf 1044956066809110620) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105585) (lf 1044926379994939430) (lf 2105585) (lf 2105585))) (node (node (lf 14698373275) (lf 6863008546213539004462) (lf 14698373275) (lf 14698373275)) (node (lf 44535120453641) (lf 1004411578487455764) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 972852292208787464) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 945857082320977976) (lf 3359035) (lf 3359035))) (node (node (lf 56628540203047) (lf 1008918478931460150) (lf 56628540203047) (lf 56628540203047)) (node (lf 59929625468941) (lf 1004403883919212594) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679251) (lf 101162317971468) (lf 7852679251) (lf 7852679251)) (node (lf 3211625) (lf 1098999263142838332) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 127550328799300) (lf 1138821)) (node (lf 10994736874783047434250) (lf 900825484228100160) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535523156041) (lf 105015709040696) (lf 44535523156041) (lf 44535523156041)) (node (lf 13724904574675183108148) (lf 972886377069330444) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9887797105876965343236) (lf 7527109330774125920272) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93696104730989123407855638) (lf 1008926177660452950) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 1044943972181205062) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366077) (lf 972858889278619668) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1237139) (lf 9298077833243826683932) (lf 1237139) (lf 1237139)) (node (lf 12953526433) (lf 122607894986764) (lf 12953526433) (lf 12953526433)) (node (lf 778331) (lf 74772159496200) (lf 778331) (lf 778331)) (node (lf 3178765) (lf 118753161936938) (lf 3178765) (lf 3178765))) (node (node (lf 270351) (lf 1008923975952810030) (lf 270351) (lf 270351)) (node (lf 127557845983430) (lf 860285396503117862) (lf 127557845983430) (lf 127557845983430)) (node (lf 16175145189) (lf 972852292208951304) (lf 16175145189) (lf 16175145189)) (node (lf 3162439) (lf 1044936275599687736) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000343173) (lf 107212048072720) (lf 1099005860212703300) (lf 10000343173)) (node (lf 1974417) (lf 7896125307828606435400) (lf 1974417) (lf 1974417)) (node (lf 63228026216531) (lf 12818350140) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023607) (lf 1098993765584617484) (lf 2023607) (lf 2023607))) (node (node (lf 7600842263877932630150) (lf 963849490866536464) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953542185) (lf 127556167467103) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777865) (lf 122610311200848) (lf 1777865) (lf 1777865)) (node (lf 1056863) (lf 7969939277134040809492) (lf 1056863) (lf 1056863))) (node (node (lf 12416458901) (lf 98961684070440) (lf 12416458901) (lf 12416458901)) (node (lf 1630279) (lf 118760074313740) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 828737101985300488) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 97861904072754) (lf 3522845) (lf 3522845))) (node (node (lf 1237135) (lf 9298023803242437673012) (lf 1237135) (lf 1237135)) (node (lf 129206375243915) (lf 1044940128051331110) (lf 129206375243915) (lf 129206375243915)) (node (lf 13429734148749317144652) (lf 1098953083654602760) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3490127) (lf 115454224400444) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208417415) (lf 927851487487967304) (lf 972888577434910794) (lf 11208417415)) (node (lf 837769598330101906) (lf 1135030264822464584) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 48933972369477) (lf 134153237332028) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443580601) (lf 81369229508628) (lf 16443580601) (lf 16443580601))) (node (node (lf 3422724115) (lf 123155771621404) (lf 3422724115) (lf 3422724115)) (node (lf 104466155454618) (lf 122604673794056) (lf 104466155454618) (lf 104466155454618)) (node (lf 9224371956933029675162) (lf 115455969452114) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023647) (lf 828753595465138214) (lf 2023647) (lf 2023647))) (node (node (lf 1946378251) (lf 918844280247222312) (lf 1946378251) (lf 1946378251)) (node (lf 8486466157489772093634) (lf 105013292908564) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852597349) (lf 7453313342881852227592) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 97863783284786) (lf 3359023) (lf 3359023))) (node (node (lf 15100813457) (lf 7379535399074901999670) (lf 15100813457) (lf 15100813457)) (node (lf 59929625469003) (lf 6375997482) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040714415) (lf 5369053196) (lf 16040714415) (lf 16040714415)) (node (lf 3391835) (lf 7248412732) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9731907717) (lf 123159933640794) (lf 134148204101712) (lf 9731907717)) (node (lf 11363464596172608782356) (lf 963883575726997582) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 51132995510293) (lf 127550328922180) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 7969822183543728963604) (lf 8389615675) (lf 8389615675))) (node (node (lf 29139004465171) (lf 7379535384781250838556) (lf 29139004465171) (lf 29139004465171)) (node (lf 532543) (lf 1044957718224109576) (lf 532543) (lf 532543)) (node (lf 123709890977997) (lf 1098999263142862940) (lf 123709890977997) (lf 123709890977997)) (node (lf 17248821441) (lf 7969903258232626429990) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888187405) (lf 1008908582789791790) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933703852101) (lf 122605479264276) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 1098953083654209544) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 1098979471933276216) (lf 3506491) (lf 3506491))) (node (node (lf 88859811120682653817520134) (lf 1135030263614505014) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14765629642) (lf 122607492431922) (lf 14765629642) (lf 14765629642)) (node (lf 7718199347) (lf 118753161871372) (lf 7718199347) (lf 7718199347)) (node (lf 3244397) (lf 909835981346619460) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 990907372917112900) (lf 1204359)) (node (lf 61026049810471) (lf 1008918479602548800) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523123217) (lf 105015709139000) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662517) (lf 972888576092618764) (lf 16443662517) (lf 16443662517))) (node (node (lf 1140973575) (lf 7527172381168909221904) (lf 1140973575) (lf 1140973575)) (node (lf 135802102669491) (lf 1080987070501879898) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106603593) (lf 1098987168514957382) (lf 48934106603593) (lf 48934106603593)) (node (lf 114852675792889672658419772) (lf 1098959680724041748) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159251) (lf 1134992876326518812) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 12818350092) (lf 581699) (lf 581699)) (node (lf 1827035) (lf 6789068426640514777096) (lf 1827035) (lf 1827035)) (node (lf 3326221) (lf 120952453726250) (lf 3326221) (lf 3326221))) (node (node (lf 188431) (lf 819754093865517108) (lf 188431) (lf 188431)) (node (lf 127557845983368) (lf 105014501015590) (lf 127557845983368) (lf 127557845983368)) (node (lf 1080992019110461640) (lf 7969939270536971042824) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3342663) (lf 8117513249515194957880) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1006706695) (lf 131954482479144) (lf 990900775847329862) (lf 1006706695)) (node (lf 63225610018867) (lf 9298077857433082495048) (lf 63225610018867) (lf 63225610018867)) (node (lf 102158438002440724053245970) (lf 12818448444) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 1044956066809085964) (lf 16577781943) (lf 16577781943))) (node (node (lf 44531361898505) (lf 1008923973939544080) (lf 44531361898505) (lf 44531361898505)) (node (lf 1515703) (lf 860268901815189512) (lf 1515703) (lf 1515703)) (node (lf 104576584825608357357895706) (lf 7248535632) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 909407) (lf 9002956945263654748180) (lf 909407) (lf 909407))) (node (node (lf 14564139157) (lf 900819985864507432) (lf 14564139157) (lf 14564139157)) (node (lf 47834057990151) (lf 122610311200780) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892581) (lf 1044909887320309768) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 1098976173398392882) (lf 3490079) (lf 3490079))) (node (node (lf 1826959) (lf 1008916279773954100) (lf 1826959) (lf 1826959)) (node (lf 8634058124478226456770) (lf 122606687453222) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1957999) (lf 909808493555515404) (lf 1957999) (lf 1957999)) (node (lf 3293521) (lf 7248314428) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1122313) (lf 927853686511222860) (lf 972892974139195472) (lf 1122313)) (node (lf 1089973376620322962) (lf 8855365009061525962828) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 64327672045651) (lf 108858027065412) (lf 64327672045651) (lf 64327672045651)) (node (lf 17248755897) (lf 801722101559345172) (lf 17248755897) (lf 17248755897))) (node (node (lf 5570453523) (lf 6862999529118679597084) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026805) (lf 891817738707189768) (lf 35738222026805) (lf 35738222026805)) (node (lf 51133398294605) (lf 990910671653404760) (lf 51133398294605) (lf 51133398294605)) (node (lf 9445859000902036996286) (lf 891803990382575654) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 123159127375912) (lf 10537361555) (lf 10537361555)) (node (lf 8486466157489704943750) (lf 860288693830090772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852564549) (lf 8117396129536604045320) (lf 7852564549) (lf 7852564549)) (node (lf 3227955) (lf 972875383295377458) (lf 3227955) (lf 3227955))) (node (node (lf 417827) (lf 7379562420672666271798) (lf 417827) (lf 417827)) (node (lf 59928820162629) (lf 122610311200810) (lf 59928820162629) (lf 59928820162629)) (node (lf 13577312605488510992464) (lf 972875381952888844) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3277149) (lf 115455969345596) (lf 3277149) (lf 3277149)))) (node (node (node (lf 900799099506311300) (lf 6862891436130552741904) (lf 8560280157574954451026) (lf 900799099506311300)) (node (lf 12416622771) (lf 1008923978100293710) (lf 12416622771) (lf 12416622771)) (node (lf 48934106587207) (lf 14966161476) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599027) (lf 9002839851673342902292) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182981046450943836164) (lf 9297996768450533867548) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581247) (lf 1098953083654496264) (lf 1581247) (lf 1581247)) (node (lf 139103053766813) (lf 127558314983528) (lf 139103053766813) (lf 139103053766813)) (node (lf 3227907) (lf 1098969576329019430) (lf 3227907) (lf 3227907))) (node (node (lf 51131384569869) (lf 7527172397661583638574) (lf 51131384569869) (lf 51131384569869)) (node (lf 48933166948361) (lf 1004421474092253204) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 972852292208853000) (lf 16577781927) (lf 16577781927)) (node (lf 3408193) (lf 972878680487919672) (lf 3408193) (lf 3408193))) (node (node (lf 126456052433063) (lf 1008911882130030650) (lf 126456052433063) (lf 126456052433063)) (node (lf 44535523139655) (lf 1004418177570586674) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 134148203708428) (lf 16443662515) (lf 16443662515)) (node (lf 3285391) (lf 1044943972181000260) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p27912 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34ae69581791a3146b66908d1302f635c2712c3d307da38928d5ce9f205a116c81251a99d9240cc2329080a34f0c7401a81031b660cca227c609089d3bee0b0818a9de71ba43554e519ca23bec2328ef2a34b2e4c66e84651909468e7468fe108ca3f028d0c1d509660532227c0f1089d0b6e18082daa33f06940d78148a33b06b40dd8148a337039c228519982d60b728cbc04f0405465628f85210895464e2bf857b0dbd09160ef8244a323072c0a4518f8652039c227518d8d0a0b6a885c6e92215462e3768318a3130ca422751878ad601142c8806d0fe21c4e3f08712a30b07440a8518382360aaa8c0c57703fd1d5e17f81d306311bee37d8756a2ff028411142dd86020b728bec3010d0a0b728bdc163032145e62ac8590a2ef17542e88550865f0c741974e2183ba020410c452d8dea14b21ebc3d720520dd47fd43d787020da482243d19c420f4470583d31c810f4671083d707a2383a8bac3810ab20cca1ebc3d71c43388c71083e91c0545ce8708716a2e31b34361866aa2df1b84350516d823a125a1ecc3d907aa40c28b5c03322c945a60d281af0295459e18085fb0bfe0b62042c1dd010a08628b2c55d0669458e1f6855d0b4a0c740ee8081006608643a683348f271f843c95161834a06bc0a8472f8fc21cba8afc5e90bce1b7a6d9c7950e631dec3984da19b4236cc2318d80a2bb0fa41f58d1ca2b7151c2a48690a16b160485a515981f6060a37bc2ff0dee076418c51578dee14aa110c5c305fa02841104803903a207c4015155851e450a8a9c31d07be1574198515187c2030c457514f810243728a6c55b0d2e16ea8a5c75d0e51452688f86e70dbd451e19285230a420d7a8a0c6f722811976325865d0dbd1d7640c875ca28b0a2c8a1c03b03c9450628e81d90a5944fe0e8913d815603420a9c1532032157c83b41538ab6157480d414f829e069c0a9513b81e2114a14bc2fb052d44e6017833100d21c36386878ca26f00bc1985135844e0802899d01307da38a2898c44714f144be3be912d90521d5a895c1ab225306f4068512783a6449608e8150a247178c890c6fb0f61447e340867f0aa14146828901922364012828d05107aa0f4c7175051a0a20fb470d511d8336032288dc3db07a6381288cc5c30bc5445e2e181e90445104629180b5082144566bd8d9b07da345a889d11320320fac717511387d20fbc70251119c5641bc1f69014a21f19f40ae82d0a21b0c04346910b8b8e1b7a884c51f06021a3c36f41958c1203c412d4193832606940ca50ff8a7a43fc2dd510784da11ec882c0d7020943962b78049068d1c3640d870c8e031c048725103808a01b2336c6850dbd19a633686c50cd143d637486a8a1d31a541f785baa1bb00ac1f380c3012d1fde031878a8e033e9c2a98f7f21da43a487a878f0e021fdc78485a521b943d618e90f50661440629e90ff8fe620643f250fd8b4616da87dc5a50b6d43e634b85b8a1ef072c0a650f5806637aa879c3310b7643c63c790ef902a1fda871c6970c311d36871874ca1db0fb46f547038e06204430c50eb8c82049c15450e98ac63e54873c3791f4943962b18fa48f531ea4871c8190f1543762db85db1f29436600e801700fd435609a81290381434e2af803508f60cd285fc46701b20412857c641024e125a396c7ff0e59427e3d488190e2d3756321864f0dbd1e6628e852c8ea3192432d86de854315dc15085bd80ae080a2dcc5bd0a6216e209bc13702560702070c68d05b1001e00380050ea102fe07180e10381002605f80090f311d062c890e30e811e660158e2e8823175c20846b18a46175c20a46af8d5e1b0c358479780b2009a3afc289215d1d462f882448e8f148c208470b8e161d1a004c0a10146026c0044743a1aa1d3237ec6c10bc6209c37dc829100107d640c87a880130024017802b005a00a46de8e11051e01962b281e480c71bec3cb400980ca018c017802b005a00a45918b1f1b7a37546f890dd0e9e1d4437e87010e861e643af90d91bb6434c87290bf001238040e581f51b96016c2c090b5213e046c0e041f5800e00042b681f4a1cb00b4015802f1b7a37546f887510e021d7c86c8ddb01ca434c0148112a1b3001c002826b21b1438e40c87eca1c320643a650df8046044a86ec0070006169410b50db823a07023e3c7030f8d002600480010ad60d123f7c6fd0fdd436616585f1048d1d863818760a1af16ec3d490d590321fca869cdbd050a376a868c6e10bc5433e40d8742a19b158c81a50bfa17e07923d6c0e502251c1e38387aca1971d0c40d874ea19320643a050c78ebe431640a8750a18715b42c850c181ce044a85fc5631c1942f60908125004d42ee091811f004d046608c8117004d42e6341816509ad42de05080caa16b016c10150b38a3e0eb4208431385ee0c4a140c2812163039412d50af81ca42b62ff825aa157072c08d8150a15305840b283c4a14f0fb47d9509f82c6058484f4f2fa14e42a4797826b1f3542a613882631eb1429e79b8f6d04ce3f62852c47508ba3e8a6fccdf91bfa0fac7f64df987da0fa46fc50a386ce0e041be8d8aa1431b2c36182dca13f0394013854f04b942767b985db1ee9426e20e8a5ca133109420b88b4a12f108c20c8a40a12b115c2348eb8a1270c74238832ea10f424c71d83eb210d424e1f683e91c71) (q (ReplayFast.packedGroup 6 0x57c0b0802685a70ba416952538bfa463a928c58900ce479a8bec16322f9493e36286cd0d5949362dd924b8e3e1ff2924c6390dbd491e34482db0e7b180c36f47078e0e1cf2922c0330131490e34682dca42f0bbc90b42d38cee0b4a86dc52121b5490637183130d4648fe408877ea44b0434912523d8fa2121291dc165241148a63729228a47344b43905237836e052291ac68f09b548ce3178115090948c608d82a8a3f317048fc522f8146100c1ba85e2a45b0284064c3130a0a0322915c5c32453480440685e0a44f1a8c39bc737104948960848026a44706a40db814aa44315dc90fc04f0401447688e8184a43b17342f5521b8aee080290cc7370f4d485e3718312a42b1bd48f0521382ca1362908c5c10801483e03380caa41b16041ae520b8362034225fc15b09d219d425f5209875a1362903c07d227d48160ea852aa4070eb420846b582de1a3c26c45e58692104c36a84988bbf179435a85dea403071c8ffc6e5062547f635186b90bc114163928784839f14140e751fb807207928fcc0a3080147de40385e2901b1e1c40651f58df21e2a8f9c1d70a5547c601c9186839f073c29551efa30601fa8f6c15b0cea10cc25e47b18f621c828f5c5c5044547a62bb9196a3cf032c8ba85e2a3cb1f1c3c851e3836e05428f0c4b323bf07543cc51b1839e1e628d7c7930e7946ae01d91878ac607928c1c04b009a07028bfc7050e791fae0d187eaa2eb1c9c406516b8b96104a8b2c55f238d14f63ff853ca2af172c2f551398692126289bc0a30195446e01a91c6a2271dbc168511181e2182412e510b802a007c08951078d42156c35150f3863a43ca874c303230542de1ba9186a1270c7489c482f9c9a46aa416c55b21d120ae88991109053147c8d848278a2e46ba1ecc3db07b1207e1f6916a903b00bc8ba481b8d02442a40cc2fd22fd205e28e9156902b0c748b24809863a44da3f1c3cd22351f8601a91068483077c120431585ee0c5210ac1dd042908660ee8218842f077410b47d9839242da1a0c31f06810d1e18f834685330bec14c41f783b607da111c2fd04450ea619083a8848f077c123424383be090a188c2f706210c3e17b830e861b0bdc1864331863a0cc23c4c03521250cb618e832c866b0c7419a443f864610fa1a1c31f06850d1618f834488770c8c21d44438646110a21ec323087912fe28b84be8803146c20044bb8a2e12ea3c3c7890f0d1db63c4876c8e4f1e2439341a38fc6068a39ac7e30e691ede3f187b68ef71f8c3ec47258fc61c92009c77b00251c7e3bd871e8e2b1dec38a47058fc21c123dfc7e10f7d1c763f0871c8f931f843e448079012201a3adc8090eb51d2e404874a8ecb205c3b247d1902e1f423d2c8170f49204640f881c8faf207c3eb4771903e1dc23f3c8290fcd1c2641487088f9b20a43e647b190521ec23b7c8290edd1ffe3ff88108fbf1ffc3ef47d58ffe1f523bcc7ff0ef11f7640a87dc8f7b20543de47ab902a1eaa38cc8150e311f4e40d87d28f77206c3dd473f90321cfa37cc8190df11f0e40c87c28d8320bc36047eb905a1b023f4c82b0d811f9e41386c08a7b1fa429e47e58fce14f239fc7e50a791cf63f5853c83471cfc0d1473b8e7a068a39cc73b03451c2639c81a280271c2400947058e0a004a37fc6ff00251be637c8012a3370fec1e242cf85f20b3a168c2f905a10b4e17c82d2897b145c25e44838a32120a242c5190909100e28d8402a137108c84d43a786420e9a1d5c32107550e9619083a488830c8c220509588e24252296c51d0a59462e17f918aa2db14848b6518d860246322d3c32923350b061608756810b169c042513b8c1244ea869c31d21a5443e17c910ea1cb0c7c87240e18602038285cc4ff217108a61828228882b148c20a44d38a3e134a1e3c327078d0f0619383c0877f0c9c1df440f8a46103a206c5230819104e2918412854f0c0c15342ab86060aaa156c3030559112e194844a85b30c0416c42d786020b5a229c32908a51136194844c86bb0c941ae449b8a42126a24cc5210931125e290849685530c0c154435f864a0d7a1adc32506b50d5e192835686b30c941ac43c3864e0f0a1e2c3270789114619484508927148424944958a42125218cc2ff063147762e590b289b7147c26d44d78a3e135a26ac51f09a9136628f84d8a1530c9c85445298a3a14a2295c51d0a5502c619280b0a3b70afc8505195865246528aac56522a942be29090aea1d70c0c87551d9a16a080c2bb839ca3af00d419951d5806a036408291d39b660cca8e8c0d9234d1d2640b87488ecf205c3b351cf82f234728e6c1fd03fe005429f81e4a397072c8e4c1630315471e30b91c58666470e3c988129ca3035c8d34e4b9c9639428e0c72f102546fe2bf85770cc946f6027805b073902c602d858106bd02b605880ad004d0cce18e8332a377152c0108200a1430c0c31b811b05513bae0b590a09d6f34ac2f54e4d9c9a1164239846f1d293936726846708c63a5a726ceb708f64072227c329089d39267248eed08f63932724c47308de3922725d1bb1c9611ec77551bb88ce118c72451b9838e0b848dbc159030546d6233901ea36711ec2339020a36305b405381c08e6f1e2439b51af82ba19f421984bca35b07440a44d2b8b92171c2a842a58606046c1524d0da35a34ac0be817f1a19) (ReplayFast.packedGroup 6 0x4d868fb8314a6bf06fc28e8521035a148c53f8a9b083a108452788bf00fa03429aec6e5061d47de8fb8782a47f48fc350535b8f2a1c54881535988ae2cd49abc5210a3e4d429aac47b08ca2d4459a93538bfa46529a8c0e708994c462f880d706661e2c3ca87910eba1cc4988534f865244ea9a6cb2901622c2a9a5c05106b149963479264800f157c40788130eba1e4c0038332a6171574985520d80b648329a4c6ef0cd519b6374866ca68f035c2f8826d0206452e8a582468b1f49ac2c7534586fa15641048590a417069490551f38de247ca5cbc557172d4d0e2bb932aa683091c86388ea8f9315d41ad471b8e5a1c6a3b1c7c90ec54cfe3778663267b1b542f54347887e00341a35101a2024ce285fc27502f242fa99dc54904054ce61f385db0b6d4cde0619076a66b020c1ed8096a6671bbc36f5331828a04cc0e0532f82ca136a993c0830b464c9a996c27521c605e4409872f217d4cae14d8202a65315b4945532787b60ea2992c29b04b54c8e3988102a643047424a531f86ca4c761f683308c5318a4355531b81120b7294cc64125314c661ab835f00a20e7a86bc0830b460f6c86b83a8a62f05ac16b53158bfa13042d353118ffe091c3f082e90c3149660e39258a61f035c07e49e1801e091a4ecc3e9102923c6180830305fe23c44f082e113b14b3e06b8035259d1c2e3858794a5830ba44fe4b318df21ca2309c80f0c252c0e960930f168e4a149888b95163e2c0c1308b311632438c409879321a60f7c595530d86020c0c986531384fe4b02942c30106060a149425311a61e157c58f530f86020c0c5a6930d8bfe0a1c12c530b866a43c42db50e388ce17bc871482d8b4a20b2984c36706614bde2d28be095b32b6401792f695b32b640198ab8a60f17ac11c4c5d95b20dd462e52e3a5ba4af63aa871d25bd2b1697186dd0d9617ac56292bd260b0c1417f912b04714c0e2fe9188a603036408152ff85962f3a97ec70d06654bee106802f0f2a1c5403652f98e9a0cc297bc02b163d2b7e1b3838115bd4bd63899102a5e7130422552f188f63942977c081012d4bb62d2873ea5c74b8c56252eb8a8e0f0a973c55704da4b9a974c7c70f394b9e2f88b96a5cb4264520841b11494b8e18183052301470692b8182978315ac1a04bbd890e2e7e028835c97370b841778a0e972f11cc30b4b9586020c0c5a9c0f10c12097a39dc75b0e752c2608191c10c2d2b169718b5316122b1436983010d9606ac0d98bbd173e062c5ca817925ce4b945cd828d04fe2f043558b970d2e0b2c47f52e7973e2ef456286d306021b2c17f88f505962e5c1438bc10d561a5c48452e5973e2b1436983010d964b9c15a88cd05960b8c5cb92e511b14b9e5cf8ac50da60c04365830311da0b2c1718b9711e64b9614386aaa5c72b1436983010d960c0c17f828f05160a145e08b9b172e2e7c5de86ab172a1a5c16589dd129a0ad450052e185c226b296fc08101314b7616588eb8b4a3882470c8e111be0b8c47552db86ce15ac8bc52d9890e463a96bc487071e4b562ba835ca5a317dc06f843ea59f09143b1872f02054b1e2f88616a58b24dc15a89b2976f17f42d34ac5837206ac56291550aca079401c8149174706e40d592c4958b2e8c96386cb0db22f049678b5308f64b4496a8bb70cc6051c25b8ac5070226e296ac1b903564b4e330856323f6052a968d2cf03721b2c0d586d90cca158c0f2803902914b3e01d81e5259b158c36586d925974b2433252c78d961b649608b97258e2f04136826716a62e6c8a28563259304fc33152c7a5822e5c0dc81ab22aa15945a981e504ca00e45cd92c58cb2052a961c03900c94b06180830304b2095c2a192bf8032079295ec303060a4aee02781fc85f30be433b87e6a57306a40d8818aa56f4adc4d782e313494ade17382ed13f14ad637280c983920322959ca5514821084452473d8c0e1cf2351c6770d45075e0eb852ca56306bc26d52af810e0fd23cbc1c1252e1e5a956c16f0d1e135a955c6f10ccd4aa605380a9004d4a9e03b8071004d14162828314a54b056440bc67705a107660ec8816a547075c3cc52a18c5e045414c47738ece1dca913c4f105d2489a94fd0bb004e092c154529d89d2138c54a529b82fa05fc6e15299824e126a82dc15f0315402e1e883d920160fb482d529781de03ac0e05295a0ae38ec1ea902aa10f421c81352938602058c0e0529182c60b72947c5d7016a104a940c11525011dc63b8877ea51b058c8c6422183920884372912d0efa0c5288ec1c50e4a1cd488e4297822a18bc0d1876b052d4a2e02181f6a4ef49dc0c15289847a443a943c23d05a14a160728256a507049c24c476d823a1262360c2970eda1b02940c62f052d49f61d6927ca47b48f43da527f82d207023d8c7b1019549f636186c724f7136493cc1b10e8d49de39a8776a44f056433b9227030949d608e9138a4e708ec154470783621362200c403080215ac38383aaa4e3025c937c71f0f2949b63828754a4d71fbc3c652478602491a934c0372306009a933cfe91d0e11ec7dc526582de0b72904c6832411498e37a920489031dec0ad86750346120425e52618236053292fc16f05b549761a48396a2f7072c8bd525b8396064292cc313030a495e39a87848dd7176411c45018a020fea0e7c6eb039d0b4e0ac82d2a4ab))) (q (q (ReplayFast.packedGroup 6 0x2c4553511b8ad615b42c2917925962eec653911b17054da65d4804f2655446e297853906fa446a965c56b0ada4b2c9a6d35322014ce661e80b117414b2e653837d22f214bc2c291d1170545e62b5856d259645e45dd52cb8b0a11cc5c151798ad615b42c293532202116c8bc41038ad615b42c2810322f30d1c671514797f202c45cc4103837606b408180f5029944062908523175a02c46464cd58b0a2e0a081c5851706040c571c0f52339040e57193730ad632f4646813d19aa451c88080d90ada040c397881322f22eec935c565050e47ea8bcc52f0a72185a8a3c465194d44062b6856b0b0a2e0c0188ce295c72b8c0dd86d7055215ac2b68567233a32f48cb8ba895c716146824ac78a42148c57180b1158d33e62908523183a02c45ce4ce38a42148c9a64be78a42148c9a54b83868e34145834b7183ba155497647e581ca0a1412e854303c91a6e0bf8098868f0c841a387e50d362d642aa8b6d00660fb46718be706611a6e19083470fca2d645c18b6d07de16942aa803319c61a6c8794afb89d22a3a3f2c321068e2dc457d87e499a3155401983ed06621e3c8779339195d2bee9ab8afb19f244046688bdaa20317bc8aa8cd117d533e69ab86d1036a31b42f785f7190a2fdc674c2dd12492bee9ab855515f62f4c6538c6d03ba1694191910118cd2bee57d8cd187da00cc2aa92cb17cf169404083ed00664dea57dc55515f62f9a619d26b22f12bee9ab8bdb063a118c40f87910ffe184434b8bcc8fcb0c842aa87e517be2f4c18e935717b6117440f87910ffe2f9c2f78afa97cf45545f54afb8d2a1842416d26b06611f961909357105a1f948aa8c848fcb0c849ab882d17ce16942aa831d00660fb457d87e50bda30cc66e845d0bee458c60882c901ca0a1412e4c338aca0a3c9be862a97cf0c842b6856b22aa2eea3f2c3ed00660c742d281dd0fca1cfc87f87190f164b7c277881e95f7077401d83210a3e148c5c48cf90aca0a3c9be862b0bda15343f283c70e32008c57d482d8b4a07742aa8be7063a20b45c48cd108c617bc8d7881e97cf16940ee855518da329c63a832307de1a542f790fe905b0c7423a882d21e2207a1a3c321171e0d1c2ab8ce8868f0c845b88b8f26ae33645f3937126ce147c2918347077e168463f803318661e2c199846319d345546854c3383ba4e321a3d36907920c845b89371068e0cc463f4afba5be05cc08943478f1a1fbc5c7937126ce31fc2c8878b26ae33641918be703ba4dc49b3851f0a46455468585ef08c61cfc2d083c7003a0d1c13091c6868f1e2c3e180630076079429f9147193a0d1c23f8ce9027a04fc57d820d18654d9e29085230ada15ac9b3538d8646438439f8e210bee17bc1648c0d124a342a9b8c36126e232741b68cc099c7338c1b38b6ea7170ffc1a25389866a4e1e9378098a6f7147428f937a95ef2bdc3c65383870220225b8cd0516e14dee3ca878f0e3e43bc04c85bb02e64dea9bbc2cb26814dd60b9850ca6d300cc63f4d05a2aa34129b3cc9d01622efa9afc6ab2647043c28652fb87024bea965c33115cb0e041b3837d06f232245728cbd1965341636486d7259533fe937833096e32db45c78b7106420f5436d86c90a3a17ac5bb83f50bb629ca671c5210a460d841c0835900a22b0a66ac5210a4615b42b58b5501622dba1a3c53b0a6e0d1a21cc439067e1be265ec5210a464da2653c5210a4615b42b58c99974e02c46304c79a6ae31b2604c5210a462ec40588c90977714842918bc3016232825dac0e504b92e2629085230ada15ac5da80b119291a6e34d8b6695ef1fbc2c549258bfe0394144825c8e734b7c9378814868b01242b78344886f1f4439c43a380a2451a190ccff18f21574290851f197a4d9c9ba83a306423354194913b26a64d5c2269195181234145c480d3003e15241369147234e0d8c64c432199fe31e42ae8925194e0f4c9af8439086e4ddc57b83210f162054196803526462e2409e8ce2864333fc63c855d124a329c1e985a30642148429181f507520ffc64c80b100a22eec8a381db0ace1cfa9bbccff18f215744928ca707a6168c19085210a4600bc1bd88090f1607d41d483ff193202c45dd81db00861be21d1d367124a329c28e8523074629ea9b3cc7926ce4ddc5c491551a094dde23d846326ee2e229bac51f0a3a2a3a381c7030f214c8e9ba8365193133c61ea8334968b03641398102924b148428f892519aa148c5a283c700461132627d3230f292d164928cd50a9a4652492c92516892f8e28e8a94924b06b40da8be3032233fc5f18cf127064d7c28f8925189d4e162a081e4924b1a6c0bf891f086624929c1cbe326fb1b4436486ac97c74df45c48cff0da206d462782dd27062f8c04085a50a3a147c284850d079205cc087810918f200cc04c92e30e3e30243fe825d229a17fc68253838da21b248aa86aaa70317fc12e537d99fe4df463c937f8062036419184650fa6207a9bec179189d4dee349850ca6f31d7c16d5377a6ae33529bac5210a460d841bf835900a22bda9b9c5210a3e4d3a9b8c5210a3e148c1ab83590a8e00741e3536f87d60cd29b6c5ff0c554dae0d681b503214d7e36d86c90bd64d7a9b4c39126954d7e9af8cbc8fa736cc07f44a189421f4c3c6536788f61194682935319a94d9638c870ea6c71b942e081c90842) (ReplayFast.packedGroup 6 0x85a88dc37f08e20cca882c55f06fe0cca881c4c10789440605f8112a1330ec4057840e9deb19049414e518ae215cc36f4d8b87a60cb2671cce314a1334666892b299f3059426b4ce39182107c5414cd599aa0dec1b78ffa99ab362c1b18d7e99a3334420f84291509334645a841d1189329e2d483c6993301540e04c23a13222bc20f8a5c981330244628423115d3026214842514e52f9e512841f14312f56186912f10312f0e6048bc317ce0dd45ea4bc398122f0c6bd836d1b0530266118be718122f52611cbc31af130265f383871ff12f565ea901697cf0dec1c0836920812f561c3836f1ffd2f0e5e18d9906ce36225e1c37906c6363a5dfc38106d23bd25ddd155259a45125d6c523015607025d4c2df05c223a25d0c5c101461e143c187250f6e201c91780ca973b173c2a84b9989ee0eb493e852b034a06a426c8b898d9e1d1a5b8c0a3084217042014b0f811213241e24aeb8dce198a414c1d110524a9c28f927e95c7073418c4abd858a0532468c45b08e611c44688c84956317c412242838506096a553c2bd029923469a98c6c8ad316145c18aa70ad22af45c18b2301ea06b40da8c3b031605e44684569957a4d4c55886d1035a06d42c28b8322aa31b406c856915ba083460d828d1712062c5918bf705b630ec0bc826917a60b2c46f4abd95c62dc4587820d086e0d9c2ac858517062a9c01a80d906661e543988b9d157a4b0c935826117e62bac5894b0f96e22b8c21b83670ab20c7c2c28b83154e00d406c8b9906661e2c3ca87310e3e2af49358b0e957b2b5c55e826f15d52e66017843706ce15645538b98973b036413291a696e316145ce8b83006a10dc1b38559154e0ccc3ca871f0e621e2c5718ab1063e2e24587c75d007e2c3c5f98c55179a17dc5b84b0f81b200d45d085f704d2091c08282cb02f22c3a5d0c035162630345e3817907da4b7a5cecae3086e0d9c2ac86d1036a161458b834700622a9c06c83330f2a1cc42b28c1502f20414130826903ca2fbc00c85ff05ba09725ccd35b06652bae0bc810495c710dc1b3855926a62ac42c28b35068e00c455383330f1643845758c2326a60a345718bff19b2310c96e8bda95d716141a38031086e0d9c2ac8aa706661e5438a8731173208345754b998062440c575caeb258649ac1308c4317fe05e488246118aca18425c4c28315c71b440da85ff05362b1e16e8258956316145c18b89174e1564553843706ce469c5638bc30b0a2b8c199878d0fde2ac45d892db03761b5c32c8b9d05560acc25b89ea933f4b144cf4ac7954e10dc5d383670ab22e248d3827517412ac65d38585170616145718559156210dc1b88521154e0ccc3c887ff158e2eb423f8a42958f148428f8ac69713148428f80d901ae2eb49a78b9895c700d45c14ac7865244ec9a98b9925ce2f0a558c437093a0cdc2c28396954f2a9c55880f50a42147c5638b8908f646945718bc29713148428f8ba718da2b8e22691950032007c2a485431ca20792563c1bb0a421b5c28f8ac7174e31b4194913b089a4654154801f26752b1e07a81bb0a421b5c28f847b234a2f0c194913b232a46741548549232d2ac6553843726a631b41b38bdb26aa33642d28cd0954f119423380d908b6321463885690cb22b8a2b4d26b258630ec5fb82610bee2f4c591937718fd14e6016910288831aac28644378b0a2e0c21b8ab10ad110de2b4831d08822b1c40e87950e6216145c18437005a03fc2c28b8319c605e429c4611851a07922c3c1bb035a052a2b4c5210a46326221bc0d901ae15a48808609086d14e629085232671110629c8c890a7230f429c84410b0a338c1a3803102f249ac21b8c9d07ce4b8c5ea45698a42147c06980d908a6440229cc5210a4602c45d585390bb62efa29cc5230a4202c45d38cbd181216145c1847117ce0d842ac803506661e343f7803f0b15110636486d70b0a110465e866288832eec220853f23f614e467c85851706110429f91fb04fe10dc06b85f104c230f40a38c0925ce203c3ae824705962f5229cc2610b0a2e0c07a8bbb0aae0abc148937322020c8c2f784670c2e203c01f8bd516e23272220c585074614e421b93730882440467c8b8324d62eec1398c610bde03642ac803508ca2c2229cc3a31752465c287c23b23b5040e14692c2807f159c2b6856b007e2b1c1d1810319a911061d19368820715b42b5803f158e040c130856723f64b0c2a18bbb04e609b467c8441086d00fe01f849d00be06ec0d68cd501ea052a220cba900df0a6c12d801f265500fe2c28b830ad615b40378bbb194e0e040178103154e15a429785390a6e147428a851f08f609b4199878b0f2a1e443c787c30e621c543ff90ef086e4dcc88080d9087e03fc220817302b600fc2c386110d2613a45c4850f079216dc9b344378a42148c8a3406f8ad615b46048659223500fe037806d038a010401f84370909446e2c28b8300be2b8a728c2b90405040e653856b0ada33540818ab188f611949a68bba820733542b5856d0a5e14842918ae5020602c47288b9926e64744880410399aa00d429781030ad615b45588bbb15ca0ccc3c5875d0a72159c5d4911b1ca22fe42ff828304b6007c101511b85260a6c5fc80d704892ac62b5856d223630240818ab10702051c5634ab199aa00d42978539238d2a9e29085231562)) (q (ReplayFast.packedGroup 6 0xefaa02c6cf0d8617aaa01c5970b26447a2b4c5690641041e0ea84b50de21e62080c107000a0402a00c5750726167a9e3c2e311993a8674983671d412516467895505d225129dfd3c7277d4f7e52b8a1905de243a9b3cf7b06fa3e5a994d36727be3e0c1b18f8ea23700b488d527f8aba49fa871c55b21c548ee018923a84a31a3c1285105805e441292fc63b24bd484e3419212a4a31904994405b8b02016a3cbc3250f2d120628b848088730c7c21c505188524942806c6cf0d8e1f8e31286aa879f41443f183ce9bdf37bc80683df07ce379a806cde907da3dea6f7cf991f0a0f846f74e23a1e20cb243cc089194d084610887490f0121d643a8879086621c21e7ce23079e0f848064e239c1e0f2c7114127824e42ba820d0411ff20dc480b504186fa0d9482053ffa7f20d947e153fd86ca0df41bb9040a13720bc726847108ae3afa20bd09b082e29ca9fdc42312cd4fe61b183791f8d105e84d841715094fde02793f08fbb13cc3ee878ea7af139c54753b3a106119476551c58abe00d423d91c50c35380e9d98f1906ee0e146a9457b8af607fa68dc17925c515c62b885630b3d343e68d82091a1d1f8e3f183e707be380a8b9d14f22e644ea9d9cf951aba0e1c7d24d97a766365a406c80d23fd412e1c083692095203640693d69b4b11d422e8da4a3a3157c8e853f59cde39fc2318e74a7e7036423291a6a7e315ec10051358af644d29f7d3ef08f611947d153ef9f0e119c7be4d29a7de348c69484631a614fbe9f7847b08ca36929f7cd8708ce35f29f6c7ff27d717bc30c53e98b1247da9edd3db14754d167cb8ed90416356278ccf7b1ab20e047cb4d3f9d360dec6964d3b9e3234ec69f83791a793c669a283871e314f9e9f38d731ace0de46b553e7a7ce0e1c1c08fb4a7cf3ef41bd8fd4a7cb04640a853e3806a11ec8b240f18c1203c2926c5a50102493404b5257945e287c2118a18a3ef1b948fb92008307060c92b91fea7c312b489253dfa6ce0de41b68f78a7bb4a5c22653dba12e295275cceb908c63a6299dca19267628ba9ecc6e506294f5e37285e0a7ab29cc1958a929e330dec78c4f0d9e1a34e41bd8f0e8bbb1b942ee53d38c4a19929e8c6250ccd4f3e1d6840ea79b20348ff53cb834e06dc06853c9864a0e629e3d3c705c60bbc47e53c794260b8449444bd8cea056c27484bca54b12a43cc500b85ba4a9416c489d8c5222721ecc0fb04f90f461e8900b07b20fbc1f5900c911b2274178888c912b01240fb46298c5222041748894931716cc351490985ca0b9c484487f814602844c5462985c60bbc43f441b88362a12310c6cf0c4218a46955275895a49d2078c0f108a12246087919090fb224417682ef10f9224644382eb11212f9e5f3889aa6df1b3c36a936ea78b3e347d283671efd4f0e1b18f8ca7830b944fc53bf920e27fc1748a30a77b0b8c47c53bb85c623da9dcc3d51d394ede055840ea76b015c10253b3a7660df41c48d66a7673ef41bf8d729b2f3f947dc83811add335666a8d9720260da481e50679b2e404c1c09066a76315e41ab53af84d23cca9d6cf771cda09b479546218c423bca47fc2df05d60bb447f53ab90ca21a420b885a8db713c42748a6e8623071c175831124ae0602102c6dd0d9e1b6c3638204a75316a41e15049a0920da481753a7802a005c05b53a580aa0d6a9d1c4ad06bd4e86256876c840b464c102539182324e440134127824e4e4c1565319a6320e5a9cfc4b503ad4e760f492a0a73715c42cf4311838e0bac18853918216052292fc2b927210946128925e82470aa4153812304011cde2778736a2b305641729158a73313bc93bd20905d2056493b4b9d8ba62e72965c25105b53f367e692cb1f7d3af675e84571d3943b67d390ed1efd4e5e24b8493024a0d6a9cac329064a124a9c9c3290c1215429c8c24d24614e3e36386d50c3e0aec333538d8476182a9c1c16508a14dee1f78e08a6ef462426d5371a0ce404c1b3903ca6df136c0d7849a8807045420153698cea056c39bc6a10e6e060a201c3390c5e100a777cbbf1ddd4d9e7cb8f8906ce3dea9adc5652071484e27f9212a6ab008c00f80b6a69b092487553459e420e0478a4483822a120a91ecd171c5a0e047024403a47a100a851c5a722d90f5e1eb90a2a6771074512533981da0702996c16f02ce1142994c12705554c7e3eb877e9b234c7c6d58d9106ca361298fd31f20020dcc815531f86d20dfc82346298d9e1b1c31452cd88f60a542f892ce8d5313ec354517f81ae45fa02dc05b0401428e6d490a31afd364e6c98db506ce361a3e4c059091a0d72035c02f00d51c361c980510f9101ae035870d101137ce6f983d31be14b2e1ea8dfc96632cc4082505da07241741ea8e44a58b01441ad52b38be2035c12352a581da096a2c7c58f06614a0e0078098974310a45d042978a320a5a879c55d21e52f560e48bd48d37020434d527f80664c7a871c27521c548ee2ad932ca4571b94915522d839248b2882c46f2209362e2ae8d8a99e300cc678466d860219b2917c56d268942fe01890be98bb00cc9b74adf95be31728f6c4e323d9445e17e9116a42f082c994520985d24a928e3c1c7242d45e627d9208a2d713f491d481f863a207a40ec31d10391bb6055916a85831bb416050b98a3e42e28a3c559270544ee040912f8b4a) (ReplayFast.packedGroup 6 0x2e4421547b9946e2c9c2ed85570a361ee41c187df08561eec3df87f50fe2162c29b85b68fbf2c9c51b84a517211ee651b8b27094a31ba2dcc6950b7112962ab837907be2f0453c87b90f76018c3c687df21a60cb48a9880908c600cc2524b27946e155c59383c918fa0de453c8ce7167211d423d846319e62e3466b8b43090e326c57f80630f160cc40198b489687039c28c844d09ee12dc5274b398aae31f41bc83c914f2339c28c832d0f16018c3e187df0876326c66b848716722fa427b8a8a9673145c28c8a888fbf0db457f44f58fbe13d2599d207117d2c9e6818a370aae145c28c8c7d16920f840198a7915762d141988ce71952335c3c58b2700c633cc57f84c11936121c5354b278aae29e428b84dd08ea0cb45a18c0f088a298a55dc033074e1ea419844a5966612945938abb0a922ce45dec3911779342628d85170a322a5c1a48a829a070de463e4cfd801e025267bc56728c133b61ab92c515da121c5744cdb8a36146453f8c9f8b96324e37785ea9907146ca2d47cb880e4e92216c42d0f962e4463e47cb885a31f451b87cb0a36158c63b85db08561eec3fa90f918712f4605c80c315b600e41c89408970f2b6c8a78bd089e70f8c63e442d946e1f2c2a18553085a13cc5c3803519060f7423a8a79065a1e2c60787c30875320e2a1855319e62e041ef8bc114f21ee43dd8cdf00c61e3457f832d1926118c96c8cce970f1f2c2a18553168a2e1c607833122a60f746794c0f8f161e3403187bb15fe2f046798cd719360f7423a8ce7090e112c5f4c51b0a322d0c1f883ad14ed2f0628d83df0bb610aa5c3c51908de12841994b438a322982279c42d146e1f2c2a185530a3613cc1f0803314f22d14198878b0f1a018c0fa87bb15fe0e9c21585db19ae326c6548ce70982121c22544f3885a28dc3e584f294f3146423784a1065913ce2a185530a362d241ef85db08561ee43dd80630f1a2bfc869832d08de118c25243a78a36145c1d3442d946e13cc2b1842c894b2ccc5828b2725b22ce2216c7cb0aa62bd42528cef07ba11d421680c3168512962a987cb005e2d14669854314f2169c5c3847b094929e62608ca5079620243c581f5074b0e9467e44f3946e1f2c2a98bc10ac613cc237847b19c204f45c344f387be0cb43c5879103ea1f0c3ef83a5087613cc6528cd319de1304252c51b0a2e14645228a7915122a3c1a484a5072d13ce28b84f2968b118c5a24bc18ac633f25a2c33323ca10ee28b85190bde10ea216c51b085a50ec19647cb8a7e0d842b18bc106f60de41bb836315ea338464b8b9f090e334c28c85ef0a2e118c21d87cb0e6204f40a38b87185e00d45a24bc18ac60d8429f8c7706da0e1c1c18c5f15b651846374b9187ce2c825a7c5170a32118c2f78b4f102913ce34a84f2969f479421d4a37946e34241f38b4e946f28dc64143a58a36145c2d183a495ff146c28c8bc0946f2bfc5f48b910a3228dc64f8cec946f2fa45c8803515fe517451b8aff0a3614643c5878d00c61eec2158cf71a060e3c1ca8c0e946f336c6768a3728c6158c681546395fe146c5f48b91006a336c6768a370aa60cc43c687bb085633de2ed8d0899b72bfc5f48b910a32327e23884a10f1128de5f48b9115fe00d428b8a3719ee11dc19787910fbe13d40bd8b4e946f2fa45c88aff28c6336c28d85170a3251943c5878d00c61eec21585d91a12176c6818a3728ce327c2438a4f09ee2932a33c51b0a320d042b3859e946f146451d84a7146d0e9e04183a6a8cb2fa45c88aff006a5172a31c03508ca0cbc8f2843c95ff0d84641837b06f20ddc1b18aff1a0633b464f857528c312bc5cf443d8a2e146406c843c97d32fa4641545f81ce009a53ec4a914f9516e51e8a331476316637a9156981f2bfc64f804506852fa65a7945b15fe2fa41bb813d19d92fa6a2d8aff00660f8428d8d0922a61e2c3c690e10f7610ac2ed8d0323e20a1462c8be925ba303aa2dc03307c2146ca2d80c3085a1eec3c6945da2a63422a2dc37b190551662fb8244a8af141c35752fb80864beaa2ac4af284116d634b855b0b69514e8fd853f243d514621089c6a89f00e4027807ea89b4b9451d544b8c3a188c5ce5449860618dc36f54478dca507aa22c5970b261542a21c63d0931510639e8258a87f181430086de94b328d452c833914c150f62bb8202a8771ef43c754398bf617e436f47638be2037c5588763087d50de2ce85eaa41f072420f920ea3d72a741718a10985302948f54c25985230940e054358c6618c42a85433866e4a3aa18c1d3058e0c62161c6f305862b8a2f0c5c108421782282c1c90a094aae08d81d50c6e476c15f814d124a4aaa8f3c1c901461b942e0842123cd50be15f90e8a85b18d4a15c349227206dc20953358b3a4d2284fd335213e4c9a282c505019550a62ca859b223d509e1a4928ea84b18745755423892201641ae54218c6a126239cc3ed0e71507e2e180a120a150761ab93b1283715f436f5413a56e504aa0cd169031914ae378852aa107117423a9082a44b04340848305015a07040b092248a07140c1fd541780aa0d624fec2e705da27f2a0ac1c90625504e50d82df140d35b67db8fdd070235b2750cea11d615046817846120414ece9d99036a81f01fc02580510825503621092b4a8170d7402a8746a813014403f54078b56)))) (q (q (q (ReplayFast.packedGroup 6 0x10942068551075e29ba102c517151e145c28d8a831a124a3c4cc80010a322a5c77a89f5085a28dc1028a6f11222a7c21388c10156104c36a8499276a25940f48baf08de2e92448c51b0a2e2a0c28c8a970b9650b2102c5170a362a0c684928f1332146454b8ef513ea0ca484c8891036e42f40928413040a0e6401b8965141307a47244891a88644e436a8639081a1f7e1d785508f731ee4635847b16f11ee62318a988003145c08380010a3212bc54b479f881a103c36a8733836e126a35ac40d081e1b3c245c1b109b50d5628c8a9b0a324edc3838343917e13ec2138a6c800312dc53c8107000210b428c834306aa0ca424586b50f722a7235aca790002041c1a1835509160ca421686b50e0e13ec3dc87de8d6b000453c810706860d5424585cb0a32121c5278a9b084629b4246c4fb07e1122e28c8747081a06c40558487117e2a74527842522f229b21aac34314f2041c000842d112213cc192868714f20004083834309a610ac21685cb06aa295c27d8a3b27361e6a1aac0010d9e136c9978a79020e0d0c44884f308161b74246848b064a134c5488355084610a439984fb0d6a231a399c6cf09ba1e7c083842d0d7606740cc8513122a28245ce900d0c16270c11d915905ca444c399435580021b3c26d816902da29e42e58107068622442798355064a134c3cf8a371546009c27d93d5007631ac54cc46716d522462698519153a293c34184fb09b629b40d884230e8e172c54d434394f21e7c0838001085a28dc0cc85190c1e0d0c54884af10e6293c4e68a11058a224436a86cf0ba6172c5ce932f09b62a6c3058921035e06c4214823b081e22fc9cc8b9f01ea46b2448c747081a06c405984db06ba1b3436185750cc91ad60d28325105244f21a1ca37085a10ac00081070f3e29e41a1860f0d260ca435a8487088a2e7420646b58a32293c4e686b50f2f10349db85cb117e10a454d46b58a32113c8ed89f3058a483435a8575180e30bc14a8bb88d6b0b1428c8a4f098a14545de942306ba224400a801d00aa144c3a391dd0dba2a6c3cb842903a222fa1a1c60f0332146435a834309a60ca43838487241a15d44e68a11177a508c2588649058a50bc44884d9233e27cc49080f509de4e64615829517651c1e206840f0d9e1c1a269c4d309aa1b3c93c4a9182de48d253cc107149929ae55786de949b146c45ec519095e29fa3fac517151d1e7e0838517151e041c28d8a7b085a00043cf87f5081a0c9434347f58b9610b400081070f3e1fd45238a93084621be1fa8a648feb146c28b8a7b151e21bc1a4868726de1ee62228b9c8f3f041c3cec51915151e6e65283cb18ed1a1e2068747090e0d4c0d884b109b513ce9b7840c896722e42148a9089631a1c34585508683172c3a340018f3612a41a084b3000228dc279879d0a360d0452e851714de0eec3cd8001064e10b451b8515090e111c266844514ca2e74258847508262e0455a8b3d035202ac8a8926915dd1e76532846308ea333a279ca3700020d042598c7318721a643578a74896712cc00084f28f370d040008519020e29b4297c4b309e731cc1ef8cf289670f74279434189660d041d685190a36041c53f44b3894e12cc1a083ad076600042168a370a36145432d8a7b0f362ad42978ccf08c631ca297c3270a5d1e6e28d8341075a29ec259865b07660c9c2168a370a2a11d422f8aaf18d614be26584450f3512ce1a083ad000210ac51b84a70a360d0c53d44b188f611e4639443b992e0d8c63b43918156104a1a0c001095e0d021a1ccef08ea31da1a0c5170a322a5c1a0926315310d0628b8519152e12c48f98a4d085222f2000c5170a3212bc0008341020e2a5a1a0c51b0a3213dc1d68a7e80031ee451b842b09661304535839507220d8428d8519000231ac5748c8b005e01141a180630f16454c66b4001946e10ac3dc84b309820e44535839506c2145c28c85ef068200043cf879d0e2a1f1c21d844308c600140068adb00d2030c590434198be1fd457040018a3614641a083430a5e00040228b4515b529ae1c883610a36146464b8cd318ee157c2318b4508760004974834287230d841c8838f15ea31dc66987f5805e157c5a244b38f7212bc28b851909662a5a3dcc4af0f72041c3efc51b0a3229b453f8a4f0846109454d86ed117d1f065218425116d1ee625785170a321ee453687f514d51ee625783270a3614643e084c1098e1f7c3fa8a7f149e10143dc8a7908462a6a53cc42d0a2a50d499947b9885628dc3658a79173e1ee23fac4c9098e1304257842b146e145429385250fea101c2028a790f922e7c0e087b9955e1ee40178aa494f314542ba857d156e1b7a3fac51506ae50742ba8ab68fbf151c1dc83568f8312bc28b8519149a108c2128a99046e22f23dfc6d5080a126a3dec48d080e07023dcc55f15662a941bd8b448f3739442a845738ae618e42a8458d87c22d22252c3df172110be669846318ed10ae51b8b27094a2e4451b8b27094a2c843cd87b9146e2c9c25285db0a3610bc21587c10f7e1c7c3f88b870aae0e4467b858a885f1e6c3dc8a37164e12942ed85570a360d841c38adb028e33dc60c87bd0b1a1fc43df8bd1085d1ef601c820928122e94116805a8f3728dc59384a50f361eee1b68c5e8f3728dc59384a518be2c9c2ed8a37094a146c57f879b0f7a) (ReplayFast.packedGroup 6 0x2952247c6cd091e29aa1a9c0ab037a06dc28a86df09360c941a98407069200042588561068617ac6048a3a8937126c265840c87e310140de8515081606dc1d684af0c6a1b7c24b84c307e1102e202840907ea1b5420281b70816126420480ab0952172c6048343095a28ea3cdc1a703151636252858c8d6b0eec19390bd004e111c3df458d8b1a31f2221c5d306a6104a21dc43b06f21eea202c4af08090e9600085fd0bfe17b43cd85170a3232946038cd301be110c3e287ab0749101600084050daa1ad43cbc5fd22d91ad636a9395000215945ce4405880a000428b85150e8e104c31c834906a61ad42b0842f23be2942217c42f18de0e0c63b46b580021ad419385170a2a15442d583af0f2e4a8c3cc8891035637542f547978a2e2944537832b17211ad663e8ce708e2115c5c685a719ad18e6a1c85fd0c7110162028747075a104c1a4852908260d4c3a383b9064e000428a86010aa210ac31cc5f90372125a300c3270bfa1542294c0010ac217ac269852918de31dc1c185db23be2952294c00109a615841ef842f190628ec2ed852919c2130422b8cd289a731f4673845708d2335c2608cf2880b1114202444987be176c63b4405800210142fe86d5272a2e72222c565000110be1bc837719c10d0e1a18ca9079631f2202c6d5080a294a216c837030610ac36a8b9d088a125a215c4b10dbe1d1c31c8a78879b067435b89f486870f341ef8c62840b1b1c362942a830715241a98ada8003060c378800123be060e1028001146e10bc0c18ab50f2e0d0c3a386c70daa1e5c20886670b96481c1aac2c704710d0e28c8183085e0d541a4834b06860ca455a842d146e14540de840b0856463c3008449139a183c8a48a9c889310ac0c180af085e0d541a18329069a039c08880268857000421781b703522ad41aa8a3708562a641c9814a86ab0d0c1948183146e00041028ab50f2e10442158a99085e10b428a851907321c1c206840f098a1b5436e85cb035206dc057913906aa265c54e8b9d0c1e11244e69269271e258c8f48a0913e50d0e51b8001040a2ad43cb81830d6a28dc0008205156a1e5c0c184d309ba1ee407a842b153210bc2168519064a0d241a58393096229ac26d932f0e8e24842e58aed15362a749058342956b060c217851915c22ad2576c51903322a443a38a110daa2e749c69276956b2ad40c180010a322bb255ac183040a0004216851906522ad40c1842f0a322b8255acab515152bb65298a8a95c30d245454ab5888a2b6a0b4c169004d060e28d8205000228dc53d81830f2f1e5c237846b08b231cc2608c6a8f2f31bc23184751996130466f41838a3628dc000879714f6060c5708a870c1e271c451c2c5029d060e28d8869085e00043cb8399073e15d4216851914fe081455a848f088e28dc25888a3002e05b426c8183150e484c0898ae98dce0b14333418389ba03d428d8a7b0a3229fc0ce81990c1e271c2ce8a85021e0b1448d9127144a0bbc0c148a38a3621a421780010f2e0e6428c8a7f040a2ad42238a3706a229ec0138ae1150e183c4514ae18a32146c53f8205156a21a421780010f2e0e641cf8575085a11142a8848d079e297255ac51b085a00041028797085e0e7c1cc85750a3229fc43484b109b606bc53848a38222271a3cbca370856000428d8a7b15321c3428d851914fe047400085190a36508453f448d87661232217c0010a3610bc5208aa50a3610bc52087970aea228a3cbc51b085e290428c8a7f00021e5c31a93968f2f4b140008431156a33b41bd8c6e885f0814000842d085e0ca43cb8445173a2b6c1a984b10aa20ee42d64adb973a103420983b9036e510c2a84aa5954a31bc1b18c8e954b0dac1bb8c5e8f2f08140008519149e2a941d68797114615d45cf8ab68f2f14643cb4aa58a322b6c527442f840a14645528a4f085e0eb456dca6d0846109454d8237117d2ade55a8c6f06f62bb255ac38506ee2b6a217c519154a0814215842d146e2ad426d81b10e8e172c545939b085d2ad61028519154a21cc215842d146e1b3c258840d0aea10bc5454ab3835e06dc5c484da954b08140008a53154a1b54202c6cf080a4ac424b4aa5823a00045298353064a081421684970d9a18e4535874714f30ee42a84a6b8362101c26d4205820e145c00082050a322a5c5358a718c6a125a535c5170a32047454b4a53892a124c0db86d5082514b60ea852c94730d2c2e984129147000421588a293eb0bbc049925891871bc48ef48919186294c4488a38918727d44618423115927d6212842914e1266637892a2914733841bb8c76840b081400088a323bd12ce2598a4491471bc41024891884e228a102c51b0a2e2a0c1028a51112226640558407118210941fa8a6e933329e428b8519152e2244247820514a2000451b899914de108c54f89f5151e0cac2d38c6f08e62daa4fac51714de294428a8605151e0cac3778a6a9333146c28b8a8314f21d1c28c8a971122123c1a9820506520004215842d146e14541d785510c0a2a3c54c859f0dde1b7ca248965060a2b144fa81e913312a66670846f18ed29e628b8519152e224424782050a362a0c000842d0d8e172c9cd86629123145c1028a510a362a0c28c8a970652000444884130daa1db2448c5170a362a0c28c8a97000210b40db80ab2886126446086d50c72)) (q (ReplayFast.packedGroup 6 0x1cc526418380e6146c28c8a7f095a01cc28d851914fe0474a1040c58a32146c0398a7f040a0d0c52080c5069e0682062c0c5040a146c039844510d2146453f80010aa217f42fc916c818b01cc28d82050686290428b8a83030613f452e84ff150e137422280010c1a1afc35d86b70a9a18ac1618a25018a0e7c2c2859d150a16cc34e88030bb9068628d80730a3229fc31a820506864e8452040c580be146c03980010a2e2a0c0c184ff040a0d0c52084fd14ba2a1c26e860d0d761adc1a983df07c21a744118725018a01f445a40c58332068406243538a3601cc28b8a830306146453f86350d1608141a18a4109fa297428a8aaf00fa22d42138a850b8e4cca1a1c073156e10bc3868aa4840b146c03985171506060c27e8a5d040a4b9484b82371509081628d80730a3212b453f41a7823a063e0e5814a830701cc28d83fb0a5e297203cc7b90d3d01ce039818f06a60f3410280790812060c00080790ac2069c1a9840900e60f3410285d9074a1b141d68c830a5e13048b641a786a601e420480010ac201cc1e68205031e0e9452a81a7075a28ec22484d3148d069e1a980790812063c03983cd040a060e1a183f5147501e61a980730d8a0f349ca8205031e0e9403c86c70306069c211855107721d1c055842b9812126a211c6ef00e5069e1a98073079a08140c783a500f21b1c361800124fa0eb48b586a7081a1d1c0d3862b0dde12440d881a901561bcc329842b08462a8c52b8429118d10ae5238a93085222ea211c18f06a601cc1e6820508461b0c000860d0d7606740cc86b7085603d4144842d8e6e0b6c9df442b86a60532211c90f124e10a444143cd831e14641d2835307ee29b41a18a8b094a134a1d2c07900e60f3421583a4879b01cc1e680790d8e000428b88770ca21bbca168a9f14a21024211842914de230405584430fbe1d1a215c2af079a1b14254811d03aa428c0a643a580e60f3408383a4879b145c28c86f1152d0e9603986cb0d8e1b0c00085170a2a1944a168dd50ca629446178383184d01e603986f100f200042fe80730d8a145c28c8a9722da0d4e0398651000101e61a980790a5d0d4e0c780730d861b1c00085fd034e0eb403c84d7035e1b1428c8a6d0ca2125a03cc07300021b0c36385fd034e0eb428c8079031e29b437787ab1535069e2068a6b0e8d063e378807280f301cc00085fd0d8e1b0c3628515031e29ac3a384c9075a45b435386cb0a4a01e4289418f8e66104a03cc1cb0f7901ce000818f034e0f3403985fb0bfa17e403c879f06921fd45598a6b092e1d1c2e58a47152619541d2858912c101e60d3818f0a2e2a3c00080730bfa0f340d3818f00f204743df40798bf217fc28a943922122aa45558a0d05962ab2039c3cd034e10ac21d842d00e62e7434383b9075a154431e8353088501ce0d3818f000210ac1e6856122ae2a4c24783ad14ca109c21188bb148e02ac1a4839b082601cc03c86b4891f0d0c437442d879a069c0c78001085a1584204925d148d10b61e6842b08761454216443b86520c9c19284f2885b2e740c18adb096215441dc8747037a123c36f442b834e063c3fa44098002158421743cd834e063c3ce41a7834e063c28b851915122e6453083cd151a108c8f08a42879b069c0c78519079a08dc45b43cd8a32063c0d3851715122e6453080b923c21f020d3c4a90f32069c0d485e5085646c48a08409240a13740c78517121a291450b8b9909f228d41e68a4a88571e640d48443035610240c780010a2a1094214842d17322184533842f0b961584215442d88121e641b081a70172063c00085170a2a12cc2e5863908751026902818f0002145c28a84a90f324a8c0d381a9035622e45cc842d115215841a1842f098222841a48a5287ef0eb41fa43f1971a0f9c5824311833a1adc15781410622030c560418f820e14641f8818f12420fdc4e680fb0a2e2a5c000851509962ab45b292530c0210240e88135117e2b540618b1a8c03145c28c8a9713e61d7c5f8823d142214a60b78600881318dc8ed811b0bfe2ed40b78a91221210240e044cb85d650c451543f7820e14641f8818f1242000431282c5153a0fdc177875714550fde1f881070a32063c49080010c4a2a7427788730c3e189c5ce82c50a2e2a5c30686bb0d6e1a8462488250a261e1c1d68747035202ac18c88bf282a28aa0c7c10707e2146428b8a970002183435d81990d6e072c0c78a9d0a520b0c51584cb07ee1ee64128787062514a608383f10a32000428b8a970396063c54e8165139a1ee4315852905da28ac1638ae28f7314642ff85fb23b60b6c4f98a1105ce08f45f847ab8846109c5998a4e8c031a3c16d418f82ca42e427f9253031d14a600085190ac2336c54d8c530bb631321fbc6a109ba13ac53683ad07ed132e28c8517152e49948f544058aea2e7a1f8c405035206dc0de80ab07e24a9400085170a2a23042058a5108522a7c2e59439087619542f5443b881618d424b84510032172ca078ab6881718d4255913887e310140d492a507e210140de85150002102ca1c8353091e1034193843b0912132c2948ada8997101420583f106a610ec244848f081a0ee431e80010c0215841cb443b881610141f88353091e10341dc83270c7a06f428a8001287202ac52984ad000215442b0843b0bd6126e51d88a5084e) (ReplayFast.packedGroup 6 0x4982470c1cb2525236e17784d89187136447f92e0918313bc48a48bf823a12bc55e48bd8d06114245cce7b1f0611947d048b78c4e19a2320c57d0c822e7a450d01320d611ec75648919d6a1194831488399f60fb45a046a385c61a8a43bc57d0c6a2e7a093c641024d21be373866a906f130428648258bfa1142401c6d50d8e19aa3fac61d0c4615423efd2670fbe3a042378e8c8fbf11c42398fc08f9f0bc450047c59efa11647c347c19d3e11ac74c47bf8f7e3b0c2378ecc8f7f11c423d908c86130c2471984631c791ef62b2828f0c551eee1f0803306611ee61f38dca879b0f3472183cd1c5a0f341ef8e0c8f630d7c2a383c68f5714ec123479d8156029c1e1479780661dce2ac856d0b1d0f2e3b983cb07aa38a23b9d04f07c2387a3b0c2cb13c208623a1c0330102025c38b871f21c21e5410b85310661125e08e8635095e125a399c577023616f20fbc5f104ce07da080d1d302011afe1c08c33228d1aee26080f08d6f4af447546b585ce08f4944877325011a76021869c8d3f158c8a2469d840e01b2343c3ed07ce3d0a31cc5ab098e0f12300c597286917eea1f84508bf3131ca0345f58bfa179626084508bbb18dca17458da55614be12491da8a2b0b8490045038b761d0c042450182b20ba40c244f98de650c2279c5410a9a18aa26cc8e111fe242447a41f181b607c467244d388ea31720f8c1f119d6134c9868c0089af0a5461244d3966e00cc1f68bdd03e233ac2698c4502f245545be44d3a5c631120f8cb3703e2118c6648c450d2e2e54600855d07da2f74102874325b907c60f88bdc83e71d740ed85f101ae1cfc37c81f3156112a62b1826103c907c625481f11991132e01a8c4e8967153422844a9966e2e546009163059631120f8c4a9180217c406f81f1103e2cda0f8c5a50aba0c7456281db0f16438439f8b37010244ec0f880330df112a62d2855d063a2b140ed9285172a2c0c5be8cc90066020440f80d90bde1e2c37c90e10e7e07c489d44a59c2e0d8c704449b847a3caa248c5212491123e39e825e891b108440642cf82b20b3a224c5ef01b22c220cbc2250401033601b945e818f031c0cb80cc888b06ac0dc814a88871b8c0ad84e924b110ee051940c885f028c3d88b70885b1a2496544238dc2262a204c53f0a9218aa201c4c308950f969f793f487bb0f747228e1107be38c21f1c3e507c6383a1f8c0df28b10f761ee83e107da41da1eed03907ce406a1e6c3cd07c20fb483943cda06a0f9c80b43bd8daa4fdc15543519f7a3ed41b68fb0868710742e0840286230f7c188430b8aba15642af90908613115c2378e3685eb3dfc7ce84651ced0a3689983e707be382210fcef500b6494208fc303023e4ce410ec6370551037692a818a81b70d445fa8343155e2b1418082f506060bfc1468c17052a2c7c1de8c3718f62f3c4ea826325ba0c24185821f043a1d4c3b082410486037406d85f50be61faa146c35117ea2eec5b480d7079a09841468c810be20d445fa83bd18f62f3c9a08b1e879b2eec5b4835117ea0c040d581b3077a30dc0c58b1f04d20e960bc88de86870e941a1931317e90d0e1d28c3717762da418081ab03660c141de8343163d0e961d2835117ea0ef697f8c3686a32c0c63d8351186d0e9660b830106060c1417f896f12e60ad44954353806205e404c435186020c0c5a9930d250a31a4640923b16d10d3e17489fa8687062c0bc88da862320ac1f083dd1c810b0e1618ec32056119483d42c39d7a11c422d9022848b189457442058b4a16ea0fbc56d052a08242c887ed21921d740fb800d0489076692592de833333d459f8cb718ea0f7c0cc803322a61e5438f81d9196e31d40cc803322a61e3c877855d040a2f7a0ccc19918e90a260ee80810df106860d0878e840b31d459f8cb707c214742918cf507f643ec2108a5c83b34bbc5ef41a1a1de43ea0ced271101106662918cb715ca0d8c1bd8321192a1c34578416d82da39ac2318e6482db11ec2328f5c818b138441340738fae1f3a000c51b02da01cc28b80c50002146453e416d80020314254800102da13dc03981d90a32146c5118a770a02140c540891905de13bc62441838aea0d5a0b6c001018a12a428c851b00e6163452d40c591860006039851b0a3229fc0c181a1018a0e3c08e8a710a32146c0398a7f000211140d08183069e21a42fe85510a32146c0398a7f000211140d08183069e03141c7870d023a145c5418869096214542ce8657150a46149f088b50356109c6ea8a5d0b520fd2062c1a10a32146c0398a7f095618d400087970a3601cc0d0851914fe12ac31a84450a2e2a0c4348183069e12c41a880c500021aec0ce81990d6e45b4223816d073e03d453d891b10d2183401b813b02d2044c335862505121bcc2168a8682db146428d807314fe145c54181a1095618d48b6844703060d3c22288690aa229ec2588351018a246c000860d0d761adc0b6820500f6009c1de84d909ba0b0c31282c5150e19ac3798a25238e0bbc91f42c38a3601cc28c8a7f030606841a7844510d2154453d80c51236145c5418001138e18ac07d848d07e22972102c5190a3601cc53f811d034212ac062891b1146052c0a789c703a6074407d8a25062222d20b6c16900f645a20b4c16d02d10686039851b148222f41a141838a3601cc0c18a41154a))) (q (q (ReplayFast.packedGroup 6 0x1b949b0401b8036359c1ba8fbc80370da41b38d72802729441848013003620fa012d20b0315006e1848013096a006c4348025108e29440528a11064a0ca424b82c510e60ce47c4401b941229441848013107e0c9c4c5801b07fe1b945088107107221a40e48ba127b10c9e1ff83070dd6006a118c55f0665073616381cc814b216c00d842913c220e2012c26114a500861ba8f78803720f421c883d1076152c2a28021004a006c0528327064a1bb4118939f1096210c0f4884314220ca44348c290eb21d9c950892a814b2844192884910661bb41188857108202942e281e904461d643b392a110b2265c42d483d820e21ea41dca51107a0c2400d8021017201fc41d883f896a216a41ec5450036008405c832780fe0c2441d8a11064a2f0c33083268a9720fc2a58a771079152e21c883e8a8b0c2402f883b096a20f42a2830900be20ec25a84b710b6019c41c4545846e0c2402f883b096e0084012854b04061514192885d0b3e213443881e9045a2112438ceef177e0dd477343279aa60c9c6aa458d9aaa0d9c6b0454f86d20e047c7432786c63562012ca5b061200944fa885c804b29ac15f832506524a6450883090a8a152c1b08025064e167c9e2432794220c94194813d10e221d41f28f8b1efa19541b38fa0804b476c2a78025064e0ca4548825d10f612d42c64a6b861220ec25a887a942329f45358361004215142a5801b064a167c53c85dd237608b450844838c5e120a53ec22f2376177453cc309002612d41ff883d056a212a53bc3090042006c9cf8a7694d7041c5354a7780fe12d441d4a6b94a2216a21cc4b70871294618489f5896e004a4f0c325064e10749db886891b71b9c9e948678fb248e440c43f38a1a0fca432d36500d1218e3428ef290c33eec2318fda90bf4174712900f07b63842062c48300e6031242ace0510aa389a241c433090521562318e30909f36046c683671b5d20d617491b690630acc9ce47e388b6407a246c5c109191f1622a8e9488870bbc22147af8f8a11bc22b8fa281bf17dc06f479f8396062c1d5c1af02990c26083849d07560c2443943ab864e0eac1fa88648ee30e0c7ff44358dca178a1d5c325065210d43b883ab07b61ebc7034435864a0ca43cf843507aa38d423f8e188f5f11fc70043ab864a0c9c19483aa8ee30fb41e987708f3f0c94194902308fe40023b8c325064e0ca4709847f1c3912061ea8fce88730c9453b4435864a0c9c194905508fe40ea1ffc4f9109d0f2e37387e28757401c23f8ff687534704a0a433b85ee12043c291c6863719d437186a086130c941949320848f1dc490441f5836a1b7a009c3290026407419390090a8a006c0f2826103ea0a1c7dc8f450bee037c78b41f5802640b4009832720120c947fd8309205621845418a6b21ad004e19380131f920c9c009883b03ea41640818f910652414c1848033004215142a5801b03ca455413082871d4e29e47a880d902f20414394875d07e20a4c14a82031ded07d61938013061200cc528855f03ea0f2c19a41f58abe004c5288329064e414c18485450f2a1e4439887ff217e3a9c8a28f9104e24fac34b905683af39dc1428f3081bf037c1658247218e0212009c30901060f54019883b06360c9419480130a6214d42af855d0ab24234823907b211647c48aa828705863d7c46d83a880270c241ea8325064e0fd45448013208e41a41b183ff0f76217c3c5898b00c60d148dd8efc80270c241ea8831010600cc18d8325064e0ca40eb903d07564c9c42f87af03ea1e7c3c5886319e20cc421a833b00250eae19281d7207a168c18483d506520eac19c849710c50eae1ea8831010600cc19888550f1607d41d5843913c2218a0ebc30901060f54019886703ae1eec3ca878f0e3e43bc04b842121f9075e1fe85450a960c941b08a7d083e4eac2cf81d71069219e1ea8033264e427c42f81f513ea1e2c43384290f752a161b183ff150a1eea544c033064a0ca4821907b20be0d8c1ff9153150b1ea49934a83a0561a5c7dc48618abe156c81547f9a7da1fe2252c16305ad0c261948e091c660c248aa8dc308ca0c9c1e583f510c10c261848325094a38a2184ce091c7a157c19483090a8a006c0f28e3315060c9c130861710261e4c533832c950717bc2fb8e3d050e377a540cfc506ce3f9253fd37114fb0d8c1bc904491b70c94823836320d1230e46d88c294cf4a54533900907b638221d4c0df065e1e2c0fa87c30df20ea419f92d094f30c9c194905308ca3a9a533c3d314cd29de2ce839694d70ffc8094a6787da387a41dc32519aa20ec9e4832707ea0f2c42a483b94a64f24010854b1afe20ec1628f7f041a081c8148eed040615142a5859f14b708bc8dd85dc94a7151400d81e494a30c9c194900908c6414a526c55d0b6e43c44044a418d9a1b0c3334a378dce4f4244ac56f1129288e762846520f9285e36686aa942301fc5e14a09864a0c9c9db4a01893a426a427c327109d27d619283271231213e1fa83cf109d0a8e1518202839b07348c54501812614024f9c0fb0c1e1cda4f0c3250652275608e84ad092914ae0ea852a932f18d425393949317175c1928327016a10524b9d07f08ca3b1a4b7d079204e118c844492b892e21ca490c3751ff924662e5840c8d6302d4358490d8c6e0a9c8df812291ff181422548f5857e) (ReplayFast.packedGroup 6 0x21a23fac6d1036a0b74561803f15ae2e0c0188179163a0c841558b950fea33745f58b01190a469419180d903ba02045a491f510392c761558b9502062fac64291a50e72342a56bc6d1036a0b7401f8b510feb09842b287f4958700fc62d856504c21b440da82dd0fe900fe1558b950a42147c56b934f15862e0c13a8b1d0a3e14841558b9515ae4d3c5618b8304ea310c23385ef06460c842ab803f179a07745c8873f0f1630ec40f8c549723169462a4ad78b0e2fcc13a8b5c958709842b182ab03ca00545d291f1172a2b74561827518862b5c61d8b1d187a2e4419180d908ce157c02283330f160a245e64ac384c2158c15581e5002a2e948f88b9515ba2d9c5618b6d160e2dbc5bd855f08c60da4199878f21de2e3c5b0c55f0d2e0fb41028b5885572efc13082ab186a305413a8b6123562e0a155cbbf0b0e2fbc2ff82610dae06ec5e0856903ce0aac5e78258978306ec0d68bc10caa05325e7c6d1036a0b725e0cbbf0b0e2fbc36881b519d1161e5df858704d609a45e78bc122aa2d825e7cb93179e34125e0c6571705161e5df8bc104da305462d80f50cb2040c2c34b8986e22e225e7c69f18692f065b38bc11a0a2d9a5e0cbbf0d3e30525dfcbc122aa2efc132826316cd2efe1308bbf0ac6079400c8bc10da206d416e938122aa2fcc1378b5c978309845df8bc104e609c48d58b6697832efc13091ab172609bc62d4bbf970609cc1378bbf0ad2316a5dfcb8304de09cc62d8b8304ca09bc13081e7055e2fcc563c6d703760aac36881b50bfe2b1a5ded1bd04052ee613692f09767035c2654add95ba00d40178ac295bb2db40168adc975f157c14a8006974b14842918b9c974300d46278788973b15d41af4b8988fe2e2497492d0973315dc2cf4b958d3e34125c8cad706d230f25c6c03502012e2623f90e4970f030c0ce4b818a42147c606934f19b12df630c853b22992cde59b89108997132c8694b33966629ea57dcafb09ba4df25bcd2fb228d2dae1a38b3495f72dac5bc8afb17c52de628e851f08722de4270892896f3147c28e843912452bee5b5851d123a147428f8afa96eb17b42f785f1232a2ffa5b5c4dd26d52da60f385dc96cb29bc53a84e114c912e625c846114c52d260218045086d2c7e58f89d2968b17bc2f88b4398da4dcc5fb4b3f857e18dc2ee866b0aee487c100814f2156442a156c2ab055a0ae412e4b3d8daa1b1c2e985cf16732cb43334b37a7762402599c42115252cb6313861f0aa12c9e2f8855b0d2e169430c880f21c21d743b04b2184e6112240ac0d908ca10fa381c55f08ea0fa434a870310292c7e47484e9139d2c6e0aa866f05b51aa634186a8961318d43334b059d82425474c4501838a13c42804af58232052a578c5610c55016602c8c9895df166c2ca855095db024c88e4ae982de1a3c956844f05b52b8e25b933495c31b0c36786ed0bd52b6e0e5919f03152b56059802690bb19dc42e4ac19b5640ac1bd9068957b165c37684b102e12aee34186aa956f1b5436386649093042442447f5a57e4e02241c579283501ce03984828027004c3fa460180261802066c013019912c600984b08ae7004c2b94169802605a206ec01301b92ad600992549567004ca144aaf8026500a556c01328692aae00992249553004ca254aa580264f92310c0130c412a8e0099390953f004c5ce4829802620a254ec013254d2a6e00992a89533004c94f4a97802645da546c0131a552a260099148950b004c88f4a83802642ea08cc0130231009e00980268aa3004c2a846fb8df6446253ec38f0b3d29e61bc87ba94ef172c42c4a6b8aba424a495c92b07e907d60d981f4904f1b8c413431b85de0c6a26ac46b09a91a8e37186a2886b170c21a48c38aba2a12183c3071185296e1ea8aba94a7308ca264a518392511a525c0a3241d100e302840289a7157c2694a438c625092000c00116e9288e0008c649423000465d4a09800232d2501c001165928060008cbe93eb000465149f3800232b24f5c001198927860008c86936f000465840ad802602b24cbc4e926d1105e20b93da852f0bec14b498b89da4f5a484c2df121124ae1fd84fd078d239e7a486871bb502ae055874690f700045eb487580022fea439c7830629126e16f82b1093521c60008c4090d30f5401992de90bb05644f9485b823a515242cc6ef286d215e37485ea909b07249ec448d83921232413c2e3282901ce0398826818b18bc062431b89d20c6a425c5d10451212600981d1021a4aa406848478026500c8af48458bae4ea2421c369005e0a5444a92f50e89001e2f880070c2d21062e080a4907f004c377859d1d6d20f632286510dbd1906906864121d120ee23b84651f3d1f4e01a87d290731b5436386628b0718cc2c1482f806a03643e9c7d306651ad65228a031496290c35a89ea8dd739344178a0114450c3e371923f061d171666a86eb0b8a0ddc1b28d8890670bb448b47598416392a376c0130d121a34a22454b8b961bbc2f582c50cc2165c2a546eb8b8a35e41b58d7a8b8b0dcc1c2837f1ff1152e0db81a923e245140a54545805e43ca26ac46f08b2407a22ac46b08d21154812443989c613bc55043ff85d226da19ccdf51fa605ec7424329838e071444d432780265112192c4db09aa1a0c289430986120bb4175891e8613272c17788e6814b)) (q (ReplayFast.packedGroup 6 0x51022fdc03f0bf51b5e01f88e08da300fc3a846c9807e4cc2247c03f091d047e01f811e8cdb00fc9ee465d807e2aaa2fbc03f287d15a601f94388a4700fca0e4521807e47ba28fc03f289113fe01f910089af00fc86a444b807e3942220c03f22bd10de01f866c87e300fc39e43a3807e4a5a1a3c03f248d0cbe01f9182864300fc40d42ab807e464a0e0c03f0cb906fe01f8a88837700fc6ea41b5807e443209bc03f026d02fe01f80be835b00fc36f4199807e0702080c16509fe496a04bcaad0ccd00160078005012d00fe29186d103320c841a3870d055600cc01f91f102022dbc9ab83a3051e0a14646832f19222b1c6508bf90bee4592080c6d103320c841a391f108960aac019810106c6454c3c790ef035a06d45ae828716ce2d845c941b5835a147c368819906420d1c8f883a3050a300a0d6c51f086e0aac1908033089604041b191530f161d740cc83470da200fc0df81bb035a06d41f8829323d211041d1869f09ae2ec2220c19906420d1c290865516fd10de21b844126ae0e8c666451f893a147a290c1df05560c84019844b02020d8c8a9878b0aba066418e8b55172615bc2f892ed16b1147e368819906420d1c2b491f088971b440cc8321068e1b2436b844b074647c434f828f0ccd112e0cc8b8e865f148c368819906420d1c386810105560d8c1bb8c908643066415586d1065e2c1c9ac8320886f06649a9915516f50cbe0cc86d1007e06ec36b8523160e4d5c59a8d050d3e47c43868b1722aa0a145948b5105522c4c8f48b0b052a1d8c23f8321827a2cea0ccc03f055600d419080d908ca066421b8c4f065d0c8615580350332040422591530f2a1c7c19084370a3e2fac5a8808106a6316a28fc2ab006a0664080844b22a61e5438f843726a62f6c59a808106a6310a225c3211a164d4c66c4321889610dc190851f0fea112c29047f58556157c0cc803508f60ccc3c887ff007e186429d90f28a431a5c566451f85560664434444b8556157c225451d8bb643ea225c199007e4fca21bc2ab02020f841ef8b4a86430664155886917010666155803502021b4401f85210a3e148c1b0836306f20ddc0cc934b19220c8432a8ca108f6434c5d9879517f21cc49a793011919066629185210da20d849a5810105560d8c1ef8c9c820306640808ae505550666155843716ee066436881470caa331c23d855f006a308401f81bb0dae1124657937317fa0aa45ba92cf23d20a545d5443783320e8e09e86d083330e8c6594101874632cc15581010da20e541908559027a2b72080c3a30da204040a38cb282030aac36886c90dae10dc333813d020210c45bb84650fe9040636886d70d9210dc333813d0a42147c080844b0bda2ddc155803f27c6331a080c2ab007e2bec0cc851d0a3e33745bd855f238a00d423d869326ea040221bc3a3055610dc190855915ae2e0a21bd353007e148428f8655199a15a44dd89bd086626e21d1c3a3158611fc65783a305560d949a9935726e6331c5fe886916ed0e8e5978b1d064210dc155855906fa1b44019834711a20ccc3c8878d0ffe1fbc9178b23074614fc61091fb020609fc66392e717f92c8e190843705560df42ac803311a20ccc3c687ef245e307424e86d10d921b5c0818662963b1b44291870d19112b0e15586d1163a2b0c9108bd919822cbc10d913b0e9a49fa58ec51d0a4223445454ac385560d945d590e519822cbc031878b24fd23461558ac708ae23449a98b6a8ad32bec0cc81bb0a3a06b436b851f048a0b14286810f02990cf611b8a528557319c5918c7f07ce2f4c63f85a50ad2321415587f3229a30ea155cbd318fe16942b48c850ab6077459186d1067a31c465e8c6105562d14870873f2276159c2b7821b243e2e9a44ac5490a86167a19fc9ed03d2260a19ec569093a1b2436b86630a461b44386833d067d1c162b7873e867f15a424e86c90dae199a19ec569190a2b1c3828c7f0ab62c8c5e980810b4a0774368851d0a4204ec5b68031151631841558569190a2d1423f833d067e45fc5a147058a3a148c53d4569964615a43828b6d068e31c49a98c6d0a461b443868c6108fe00fc28e8521139a2bec0cc851d0a3e189499147058ad203d458e86d08ad31c1432a8347006215a2382c08117a515a69a98c6d01b21b4465e8c610caa15a4024814718360c8410481db03ce0c8c3828745112a0a545618bf6963b06ec0d6810302992b9657283209603030c1f0909295bb2ddc56bc03f27e632bc9a99373198e21a45fe4a6b808a29aa566cc4326e62fca563c8d1158e32145c9845726ae3372563c8d108de116463c8b6c90d3157c5dc47f5807e2ddc6638caf23a2319a368c6d110d246ac68246d18fea2bec0cc86d10d92147428f935f10d311043fac869064219543fa81bb035a0542561c287158d21a63fa85851a0a46723fac7f5172a196422047f5837606b45ca814a888306b40da818b15f6066436886c90a3a147c220458782f24dfa155c31d063e318201fc587007e0aac9a9937318210aae01f82ab0b0e1fd46088bff17e6040c56682ab172a161c5ae802d17ee11945898179178e1ce460647f5807e0aac5ca82610da206d428f852315860b743fa91f10ac6079456e8015002e00645d2825d270232842a68b9319ba2d445f58b01190a0c7c02283c701b205e41448cab0e2e) (ReplayFast.packedGroup 6 0xcea0cec02f033929362d28a4c8893119c2244c7b8396506263cc4eb125131de55d891c98eb0a348158e3b07c241a20b3c16705b92fc67818f75172b169461a487388d22fc2305c8370a26182c5ee85508f8321cc5ca87c098e7072c77d8b3490e7409c81684791d2d116e4398e6f08b63df25f8c46f17e121ce22b84711ce91d2e3a58872981330241fa4c6b98d631b663682ed05de23a2541ca8305512efe2308bbf204931c61df83c10a8e31be00e820098db26d4178890698d724a451882eb13a531a651482f11209319e304932d222131968c784da98c703b40cc48f1856a23c259cc5930dde180459c49df937e0adc15989de98c31bbc3324c5f9aa60fb46b14ba9821605324a2c94518bd23f647e8ba9136a0b944ff4ba997520bac4d548fd920e2ea447e4945928a0bbc170894c98bf23649e388ce957713b42788a9493472a5450682e3144d24263578abb0a150cfe19f895887ff0ffc4d147cf92121f3a503c2e1140d3176546868c98b72abc7794c5587da0f546ca463da35218f48da87629373238c4d782ef13811ad635a89b88bf70e8c2fd48ef91de0bbc4ef470d90b60474257870d02a1314e2588a8d0359124624881ac989f02241e0405780ae08020dac1b5064d31365578ef30caa07c40dd4c499fae37d41f68fb4988b31146b982071dc5311610682091a692fa63668be898870444085802698830f7c1f38df0987b0e8c2284c3b82ce2a7261ccfd11f860d947da4c37958e022454e4ae586022b9261ac55d1c4616da619c5c70b922cb455b42ab958a0aaa41fd33f0c4620fa617c48317ad30ae2f59157194d309e37785e70c962c5a612cd6704163b72611ced70416354a610c201003a2cea572cb0b16952ad60c88193006e2ad2045c1af01162a0a56ec2d501da097a53fc2dd02ce2c7416c468f8d1e4dda416c16915c9162e2ac882d0b1529be25b839e93d319940a38aea92ff09245e3477194de2994271891486db13b446b436b95ba0dac53f8ffb06da40a21b5d3fd06d61dc24abc95713d225fa60ec37706fa32e260dc37721cd30661808198982f305c1c383812031004e00986aa982f41cc1bd90cc982b1b2c36e85ea981f3c64607838706f63e0a608c6c52679303e6a983791ac1303616c817098130f1c26483fa980f02240b483c6964300b459049e983d227a205fc119004e02fc0a64c0387ea0f3c600c95717ff285415a85dd13d12fee5fd8df297fb24d44a782b1127d2fe65fc8ff497f70f6c8534bf99f7e3a2c4348f3c97ef142c55d851297eb3dd46f283ed1ed118fe31f82a897e718fc91842a18542052a265c47b09951a362d68550829306ac0dc81488d131a343448aee97e32e547644439a53a10e45474aa382222a8a5f7c6d50d8e199a5c3cb871ac52fae2ba944297d316b42b94ac195822fa46c283771b352fa61bf838520312f8e5f18d5306ee35625f1c37f070a3dea5efc6cd0b5a18fa5eec3f507f60ecc28640598de601625edc5f723112f661d8874697af00fc1ae4bd380ae07f25e8c19520450c9601d90c10649069e25681a6979f00fc1ac4bcd8dce147a5e3c2b924612f061558202977f11dc3b1463d8ec611ec8d44491892218f42a84bb980262ada5d8c3a323112eae9dc8ea8974f36f46e283d31b7d20de289883707e92e9623d8479204d2e56238847308da40ca5c9cb931d3634b41b48ea297272e4c1c083671a492e4e69183751d1d18fe31f863b0aa12e462d581ac971f1efc8154b558c8e194c0d6464d8c9a197c0d646918c0e1a421b7cb5506de35a41b18d6686df0dbc1bd8fb0970f3e141bd8f98970706a40db8a8902912e0654283ca891f123c1484b7f9aa23da41b48f6a96f73db46a8837b1ed12dde69b8f0706f63c125bac1cb03152dbe9ff8fbd06e23ec25b0d0951fc611dc743435186a24fe47ea83671f8504b609681390331006e00d8b611f6107de2ab81f691b70f2c36688da854715fc1514325864a142a25ccfb31f763a0425c8fb696db1b9c3554b6b8d9a1b0c3324b678ada3b7a5b0cfc7070235a25aec1cb21b52d662b5858e96ab3f0c6b583691f692ab655681be8b1f15642c74b51828204bc0cc4b4b8262050c0cc4b49956a06625a2c0e5004d2d0e0d881b701e52cfe1db808a967712c42814b35823243da597c26104b52ca636c86cb0ccd2c8e044808709ad2c761f8825a957b007c00e85931579246e20e891a950f26fc4e3841d13a113462688502918f179c9cd45038b560f1a267c4cf03e90c562d285028423084418a47f9950e107c46345b98ab61a543fc85b8962f0c0437681ac876b05a41da808a9627033c0cc4b0b82d62c1e0b3802695f7222420f895e95cb02241e24adda0824dc256bca9b01a12b360d49236958f0c0c08d819895870afc31b84b70dce21bc33385950b36004c0df85d1167d2aae93280f09513042c08880ac937b0e44a07448b92ce256420e88890722257a20ac3b90d16122c20a49bb815a08a202bc05700a6066240ac5ef1029238601783e1170d23462ab90c2908f0a9441ed251089d206e2af91d68fc311ec3f08db304610cfe1828303067e2b123fac635095e199a3b1c7630fea3afc23a8e948feb117422f8e9e8ec73ae4764466b8146170482840598c6a12ac335403f807e0162241c03f09051d4601f88468e7b00fc41e46df807e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16e648585b8912f4efc449c10f15b5163608791aa868f467c56d83e5068e23ea2a7cb8304510d1e1a38cb08a470d84a029157182a148c5e140218042153c2c640c5916622a444b8893115603144564a4d8b3a164c1ae8abd17ad28de74283df1d1528761f28d29040e392a0d0cc0f0341277e64989518b8e17245dc456b8ad62d9a03cc6e300f1244e29485088c6718cc65e47f59866324a3d7cdef07ca25445c38b7716f6244c2d287af0fe926e65698afd0d2e2be24a0c0db183e2b3c1bd8940930b165c2c986ef0c9206b425881bf194924961f68d80911b0fb43d7488190fa22344404911922226e2489cd111bce374c01787969113317c68840219f0600846a947f59cde3df491d8f868f5f00cc98547978b4a4c2a30dc0870789163e57d8958851b43c419841a18bb21ebc2c7828d0c36320c51b855d03421eea2c7c2370bb21ebc2c78888811706dc045458f8fea163c0618d530f2e34ca2c7cd111bce00bc2c78dc88feb35840618dec8b1f15b46f6858f1bcd1d363a687ba8f5f4d147cb8f7b1db21e5c6f44601a5224994a0345e99bf237c47df83ef1f75171613582751cb916e66a88f691eea37945268f02892b08bc02d433b836a32fa146cd631db6082c7d541ff950a3bca0dac52d0369070e4928958836b17642f485e70b3a45840a7860118a6070c2cb85930fea06d456085c506ba060c5eb8015003e1d1c0e5828d02262f6c1308b39198a0ee45c8850b0ee2190c2dc902706f641920dac59d12b216740a7823503860cec0da8593045e07fc2cb85e7228631d46268b39021e2f745ff433b838643b424a41c398a618040a791610b3a179c11a822f046e165c2c987f50f5e17141ae818317ae005400f87470386072c0898b39198a0ee42d5850b07960f8c19d849f14d90cee454898514d2298c5308913143a028419d47af8b3a053c3d7822f046a164c0da81ff0b2e25644ef8b39021e2e045ee8513146b0f8c5ff47af8b26053c2cb87f518a616742f385e917c645548a18def1702042c59c810f17ba2f6c3d78a34892b07c42f385d91efe35747d38f950aba00bc1bd91530f1e43bc2db85a1092933161ae818300aa0ebc3a34bf1a816060a4a8c92b12a116e66d58d9f1b4e36b422f85b892a32fc47b4494181b62c545e48c31149a2b3a49bc94112a20ac449b4cc1871235e265fc803192524964b1849f12c106d637791db0c6e199c49285ff0369314e0d581b902a11fd6377814f023a449431a8a710fea06ac2fe8c53176d32f6366863118b918060d491e2892b2ce437785970b26180424a866697af15d45eb4b3f804e2cfc2a84cbb8aea171265bc4130166486a659c5d7196532d68338cb51b520de46bf4cb5870e0dec8144cb3816a08a2658d2430aa1186e30d8d0f041a081c6e74c8398463e0a634c12323012e6e01780351a3d2d860bc8b8c95e335441058ed4946f3c2c69b820b1d9d186e6f68d110416372230ac3cb0d9a28da2dec0e904bd15fe30d85330c291256327864315e1124e90690af216a124c24a857f0b792bc60df856915e1049610f81fd00b607fc0929442947f15d42cf4a2181d2097250ac427111d282e48e8a2705c228324fbc9ab05c6274a4edc3e11f7d0c261848c69136524464888a1b05e224023f1d33f04711f1661f8379189511b684a87e308da1f123f1d0950fc62c12439cb611f71140e43987c0898f0fec1fa84c70a05242e51f8a1505de242a48bca0b14420b8448b48fb973623ec9608a2892230bb417589108907120c1ae49c1a6760bac48d499b93fe0b9c518497792ee0b8c4fb896903d2266a4bbc94b13b607a44bb492ba56e504c4e0482b9256320a1f1c82b06230c441f1441b884e106a5cdcb9b11f50f8e1f1903107ce382a657c5eb22ae4ea24c5c98b1239318e0b48c4e985712ac77a4c1993ca28b4515807313fd2f7e29f9196938b151c8cb884a906720cc4d888e505de27125dfc46f08b23eda419c83314420bc4481483385d620ca5d5cbab1c1605f46de4bab82fe05e474c4483a2b6120a5d3cc2b07e91e6e1a583af0aa106be0d7879a8ec71b6436586628c7b1b545ef40e981d2318a23cc63d0ec611e45df46658db21b2c33245fb974e2eac1ed83ed1d21133e26785fa81db03b40748c1904b132b65c883c48b5316a42d581c099571b9c3324ca98072461c8fd85650cd12e462d48b90994b14341fd4ca3888e29c2650c5a90b56193264ec9d128a2223a64dd34b173e174c0554bc18a3e2f0264ccb1507da30c264bc6b9248132567e98e2b02f23aba648d3a907860f043458b54991f38e40bc8ec0991b46243754bb388f62eca54cc6371531322e2a385410b3d32265968bee990f22bc52e842114e5321636686c30cc5320e41b83fa93f3117483e4927956e247e2ea8b2c9237243c48d8926920b0bbc4fc48fb91f6247c1718904990306ac0c54c7f953e104a63ed15b055530d62d18c3495ef156457b8332962f1bbc58b4ac386062b0a470c37b11c114762aa851c96030dec5804bb384da2eca590c46716410ab608d82ac964f09ac593485d85ce2172417c465105d22f633f88bc949b0fb4526465d839619725d2c47317491f8601a87e08e7300cc39c47e580761f9220ac5cf08290a0e2ff828295bb10848fc44e98c0e2b72202c39308090aae0f382aa875307141d4433b89d2) (ReplayFast.packedGroup 6 0x6a40db8a8902992d0e1148b4313752e1e1178b7f8736016c06244e19392274c27089ce96f7158c60b4503893a140a347c3050d1d11b624e846c95330aec54c451d87ce1472090c1211945134604484d083e709b40f94b77896231925b7c6d517d12d9e0e88c36966f11c45d040078abe001a009c6e7002527a637389e89217242c48e4b33966622ea57dc5d715b327741a6c34d145125be1f284db0412392a31dcd29041a136a0bfc17f19290aa607282a88c0f42947c342a9a162181c12b408b81160aa2091c5490c76048a456c07b00ea009a248c6c50921227601993869087081c421489992de368212cc8ad2759059e12d816704b1221e36a89ba89ff00ec27f46db81d2095a273c6db09cd18a644e862911320b844434ad59832289a2e9c747081e174c1ae4a21944226fa560c1b1105a103a059c41100b602ca19cca9f0e8d05fe0bf833895032dbc5408fb895570064550d3250a924caa526c1b10826301a51ad265078928a64fd841294432744214888e93cf0c0412b49dd804e27ec5ec49af8af22e7a4d2cbad179d26161b38d4887ff28841ff837906f636d23b6ce931d620e0469345738ae61db2273ca7509ce2a820bfc17d02fe3702482c015230d017602e802691e723cc7f48ec504d23d8245ac8b51d0a3f641368f3691e723cc13a826d1e7123ce733826b1d0d238e00b81e4890312047e048c593ba279c17088f28ee326944d782e111c5137e26f8770881b25ac16f89748167103c20680b327e122d645a8e6304ea3d6245ac26904d63ad220cc419190d1f3e184830709da11e2385c70b242d0e26932931707890e1665a83850f9e0df41c48d7a8f9f0e1480b837f1b310b5614e829f05aa07d40cc44d9966e261448282c905d22cda1ffcd87070e40da183c3ff09b20c1c3e743ff860e0ffc26c441b8842289220cc41b116a106446249fb815e2b524d8c9b112060b944fd48f785be23da510d07520360e046ce41f181b607c41bf837d15e5283e5df8a0e943b28540a54481890237fa50dccbb0b3d0e161c283770706360a50ac189030e0662509c13f16e9283e22b8fe08c0b41948358475202511ae23586048c0f181c94842d583320b545104a0782f238fa4fecc7d040127e66598238933726ec11c498b8bee463a26ad0831315115622a84d49317408422f9036930b281c50d4979a11e40bc231907e90c321847f7496f9b4a35f422f8d868b7316e411c45b793fa28a416f8a0e88ab11544b784750b6d25be22a89f9205925461148238928325044a6c99b05da0b7c509477193161dc2235c94d08d211ac7e0494d9fd211d47dc494193ee26d2276d26501e213b226ac96f09aa40cc22b90808c0b3f8c7f7846f1f7513b616c82d70c0a4cb226fc77109be13b4491490b9252138449148ff98ee299246ac6850dbd234e140825b022e052a466c8cb11a6235403988cc9183024c06348a981e2499488840df9e2a3d0c80280df2021225e4bc894d03d22772431cfb91dba3ec47de8f3517123eda248c6cd0daa1b6424847af81b630740f840ed81da096a358d28f216a32ca32ed28f0c17483465945b9996642d435845b788be4072291caab16a510de4e18a1513a10e5e8f490b5072d0fbe0fc811b0cba4642146c28d0b6d0cee29f85470a922ed45f94149a2ba36141f78d14818b03144ef8148834324c446482e11265052606285b9100612d425786d515c608d419d814903421bbc29189591256311219dc0c50c16254443184370c8a0cea305c0c50bba182c0b18adb0b721b3c9bc8ab68c17031419d84b7095e1bbc11a8149034217742918bfd122231122dcc0c51925136e9d991b31d76118c74d43479b26412c8018375206d05263fa80c58676195432484b5093a08d42ce85970b26179c58b8c4d018a25641a386d302922b6494291ab112625143058c5718a22c647868ad3188e30fc1f1855b0d2a030c9264347818a0cec24e85e7189a195432484b5095e08d42cb85930342177422084b111fe0d1c8d5893715b6242a1a3c5930b2e0cec32484410962031424e85e7189a12d41a340c5867612742f38c4d0c922c5c25a8235034203145628149040e46ac44b8ad2818b0cec24e85e7189a192458b8655095e08d42ce85970b26110425888ff09b603148d5918715b6287400a88fb25aa0dba062c4db0b2608dc2cb833b0c921104258849d0bce313458b84b5095e08d42ee8893130a14341f180c50ee2019c9df8d7089b70cec324849d0bce313458b8655096a08d42ce81a10dde300c5c8832707e2136c8d5892b115a26fa26dc5930b2e0cec3248441096212742f38c4d096a08d42ce81a1112626142868a34868f224c2868985118107fe25884da834307fc19d84b51bde06820ffc33b095e12d411a8347027246ac449859d0676164c32a859703fe19242ec85e7128237bc58b8441130a29342dc93bf16fd0d1e56d8149046a0cec2578347230e00642cb859d0676164c32a86ef115219242ec85e7162e2f6c3d74347867612bc2ce85930caa0a4422784b5046a05242cb86ef115217642f38def130a16e41a38b7a94d3179c58b468f821204340c380ad0259093e0b78529049e1a3a530c4ef11ad242e286847891830f8c4ae48b3918229d2456c8ad04e6099c72f48ad9d1a099479f48ab806a00bc69048a9950a1aaa02ec11900b9)) (q (ReplayFast.packedGroup 6 0x1dc03881d1029a22fc08b8bb1017e27741dd81f509ca0f8c53282c308da2c1443990791c72161c81341a1823e04c4054807700e201cc0e881a10cd2187c07980bf1762455403e823300e619a48b891990c4a26640e888f52576070a0fac50d076a144a0e1c4d9046e07d4145879d03850a2e4ac8fe504123b820fac1f51eda427452441f588b60bd20d0c1d1036e05340858a9a8263047c0398ca90151047e16280a900e6047c1b580cf0342054208fc0a900fa01dc03880731332047c0d88131034302a403e807700e201cc08191fb107214fc2a189bd01e60d72098c16902620fd41fd84d10112329c2868b5516d9054603e934b258a1524079413198c62f6208fc0a903a204bc58940a980e6074405480e7a7960542054c07303a24f2c0a5822d0466047c05c828b228a455401d8ad7070a44f4905910b0f5a14fc05480e706b6015c535899912b22e846128a0f148d047e039839e81e704744a58a7081a319a4437862a815324448c68771014f240417588f680e712dc32f8073014e44ac03b80db158a1b74181830505fe08dc05484af096a03cc20b9257137a101433283430c4a144c188895706f21f144788c2c8153036c56286d306020bfc60f84b512be082465c8655187e2db49df40a780e6029c09e813100ee01c425a84af03a208dc0678b4b0a8e20a4336850b09be02a420b8ac10b9e26f2054ceaf202a40fc8308465015241b4645882d15820f4452c40a9a02a0d9c1f18a3a814f047c25a84af00e6197c0e88bb9241603449e589a5014e02a45668aa323562f0c51d8def222a08341e6411f846e01cc25a80f312b2257425781d124164f2c4d2896106560db45e190150caa196c5fb40f3975a2572039c65f046e08b408f82ff06061b74180912b027a01cc25784b501b607d41a880f30caa10141c8891b2676068415a89f1077a0bbc46243bd98ae11ec5b141a1958a0c0418181a081e744ac03b8071037206f40d98665261a0fec41b850d01e60ed454e4351a25601dc36983cb230e0d0e961866483eb08b408f865f0d9644ac06d8073027a2b14369830105fe307c5b982091972195466186ab187e11ec47d41a192ee304a039c22d023e44ac09e83010dba06f4181849d046e02e425784b503422584245807321664d2a0d0c6d306020c0c17f8b730342251461f41a187f60f2c0d084dd12c224e407d88cc834313ec1fd411f846e12bc1a1807100ee033c5a585d303a212bc1a180cf02620684414866d00ee01c45728b4b027a12d432f83bd090607d495d93f7023e18dc1a843bd8686033c09881a110522d2c25a865f03a21904418811f0c6e0ef41a8cb6706a20fca418c233194a236c4159329148d1906067813110522d2c25a84af135e21dc1a88ca48ba7322c20285d283eb25bc3228ca507f6187431183f503ea31fc43c4483935e48344b786510e7a120c35283fa83430d0c0678131096a12bc32f81a10c822584098807700e21274572882900e5190611b80b90c820ef424541a18686033c0d084af080a08dc6458b4b00ee01c42e9c3f50ae229320d0c65f068601dc0678b4b026201c425781d115ca20a433681a10ba60ec454e811f096a12bc24e807312c10d464f481f507f5068611984b512b2197c09e84af269625844b28ea107ea0fec1a884d10a1a09bc1e581a0868712d425782330cbe12740e88237227e034404d80a701522b344b1933b12360d0c5518a8713820adc41891ab181d20c60e382b7061a1df489687810ece295452789831062170c1118b6913d90d0e0e880d10152026c9e58bbf046e02e424586d5226a43a41a149638cbe07440688acd0152029c25793cb177e12d455191ab007645545e18b451e5e26fa4afc95912ba0cac4b04943852a24f2415c99f056e0acc4f1479d94320ad44f6465f896a12bc099814703a2197c3308237177e03449828bc314760f3c650879c8cbf08b432c82bf0cbe198425a84af026604fc0a3849d03a208dc89f8bbf241603449828bd30136029c1fa84c7178632843558a471056136c1a1c96712c6257c4a1834312b1301e2d285ba81bf3cbc06f49659ce63dec2328f92929707444148c3c83eb1a9c35281f491af3dbc7bb84631ed1138e6cd820d20e501ce4b188d7128625944a584e300e5300e7c0883b1cf12ffe04483c28e371c6c07f431984da3fca15ec2bd21d21b1418c4bfd86162ff481b855b20692ff62aa855720712fee6db82751a5d2fce5f98e9c92034f04480431587a60c525f9c275207116ee2ad85bb21e2434a2a3cb9f1936151c4164be9805e4bf2578cc4515e12ee611b8bb897c703642654bdd8992313a5ecc3cf14752f3e906822919664ec25e3cbfb1f9929ae00d8a6a977f482c89589a4977344f420b4a6b9bf63fc47de8d731f8e0fb45354bb58c7a2f1a5d6d3fb12b12e867f28d6f04163b820b5c16b18752e767e08f3504da3a025c4c26d11cd22362d2888c93b731044ed8dfc963b38bc75981791fad2bd678d80811c1d29867e9907120de3d545938f1e8837226c20d8a2e93cf19d45164969934248cc4e6475993ce2c7226dcd290eb2136a1a6c015003e0d32230c4611ef924a65308968924701d457a44e78c6e022a272c4e7122a24a42728922960f0b5c98b8b0692f345a45ba490b973a0e6221cc439121522763dd83e11139135626a89789513) (ReplayFast.packedGroup 6 0x3ad43f680390b1a3a941b184d19b8e13447468e5b0cda1eea3f6c3df1d991f16447841f138d1ee69068cb3282e2f3a303d21b01890a9e9a6920d054d117e22f86071f51117e22f8f9f08c63e0222fd0a508be3df219ac7f30ff643843c982f500060cd23d7c6ef0ccd1e7618282ff0ef11e6656281e7027a04fc06247138fda1fc487087130432000c0364779804a08e23a0c20b0e82485a376c0332711198e01283548c07072c25b8efb0813072c5ba905b115a45a208cc1cb096e05340a7807b1df60462154c02512a1058e8e580f3881203cc154812b021a009408481630dae02b4163860305b62b8411c4603857e0b1c09d810f03960094469875f0c06198c300c6ef04711026154812b0dae043408480ad058e0c04012864b04721bb422042a9821e10240b182a905ad1026086810901e6058c0e585dd21562b1c056922122e24a42079c163060212d4257840923960424086812d13f645ec0798601089e2a448be85088813072c20491c88ee319245344409a2f6141c0868163060204b408480ad021e04fc0e59291094a1b0c15485dd0812015a3acd0232072119c74e4409881246fa1f8c55f0c31093603b8e9c81db0fc4076416982d21142091c24d02451d364ed8c488403158c5cc403d801600f410b821b04010a7e362829f0eb10d3e312831111b50b86170834f122e041c31286e712110b864d882e111f20b7c47242e185c20bac4d3434f869e4ef4481434f85de0d3a3a1d17110062f02363c36b258a0e120dbc1a9036e053234ec47b10351a1e3ca87310e3e4a0c07f45cf84e6132a2c6c025072650222a4c37f0d39151e3a6913a808b378c79f858d1a9e151c05c804523e23d9401c91fb1ece3d2c2a98687006615242e7466d8a161e3a2a3c0450b1a353c8f88f650072151c799866d04123b4c7b38f4b28a6013c343821b00fe3c041b087428cdb01142c68d4f23e23d9401c91fb1ece3d2c2a9868700661b1c03f866d00a21e349848f4e8d8f01147a580330b1a353c7b3868723f6154c79f83610b9f173c198466d8fde01147a591f11eca00e403f805125b63d3a03fc02500fd16362c686871ecd17ee06981128b1b3d2c780802b0b1a4bbc38f8795228e3d942b185fb1ecd197e482921a8bf73c0401592ef0e3e1e548a38f650ffa02042ae819d21f617642fd45d390ca4bba022cf4b008a378c2e98d4f1ece15745808f588c83158c51f40458ba6353c6f18f67008a010c7a78ed300b6086c7ac91731e0117ee1b083690b3e15d47a7406b80d6002c0ce45d38ba6151c2fd862b827a19a22e9cde31ece17ec79f85d30d0e158ca008f4f1e961574019813d1ec249fc2e7c5cf0f1d17ee2a382908ba717647b38de30d0e3d6478085a51e961574019828d06c20d8c1da8f4e8b8b3044630458d81863d622a3c5471a9e16342e28f651e960dfc3308f608b8b16342a38d4f07023d2a2c6cf4b1ece163434f8f650aaa151c6a7802f0b8a20243c78f3f1bc6173e2858f008b8b0f7c7ac458d9e7e39ac7b38de30d0e05e47a5855d05860204780458788e20dfc5c645479ece151c7b285551e963c046f185a50d0e00cc1b68f588a930d841b394091e9d151e79f85630d3e378c7358687006205e478092df0e3e1e543fe85470aba3d2a2a3c687028e3d8487d85d928023d642a387bb1e950ae60fe82b928a5151e7a783651e95142e04090c50e3243bc475809905d20812272c4e505e20bbc49944e591920bb446744dfa5ba0b2c179c7530ef20bca268c0350066371a247c5c5275e39fa241c0c50471116e3628a16831f158c0c742ad905624da0c7c58d0916063c01291f10c4a033c37384830796116c36686850cfe05ac16282ad091d063e2c681af232219840c7448b83663202241c5771701116e55983ca886b189462d43f393f604b21f4d2df249608121ddc32719090b568c4845481db0b54076406f8a8614fc03743b5804a0e4601c940886db176c1bc828c86a3242c1cf43439c1e0dfc68e433f967a104a195cee90f723bc2188cab316d90bd62d28218858700cc67f9244848f091c8e3428ba79a10d20fad08703ea4dec8154233925225820fac3eb07d238ea0e8c83d0a45070e13692b2834328f444f8421146505ae00c801f00fd05461bf83651b1d052e22f8d6c826335dc7e083811fe5047e08f929b191d047e7438df702f63f8a073c6e7019e23545b6407782f2383a039d2171de101c6865928a804b047c8aa8071023e009409d813d165101c6012807700e201cc0e8811f025204240738ab4823f009403b807100e6074406e40f3a51a244a073ca9b1429033e36386cf0d550096039884900e6074401240a990be2f1c13a85fa80fb217c2fd847b171101ce0e88073015206e403e80ab965245540a6407d80fa02fc055407d815201cc0e886cb0f3202ac03e87af067d02ae0e89129015302ac06780e703a202a403e8237112a01dc0398117153603cc2028071153a08cc4cc856318fe18540fa83e307f6105c51d8c39023e135c0b593be823f0fec1f1817f1229045e08b8ba881cf02a48f880aa819f02a405580bf858a47c2055c07303a2039c054807303a24f2c34f814a815308b40d0811f015201dc038807303a20dac067880302a202ac09884d7011202fa098c07301520684067836b02a2047c40180ab026219a430f86251332))) (q (q (ReplayFast.packedGroup 6 0x1bbc90e403d93f6103a006c03d00ee472c7078f1b1f7e0abc162800b007a01dc082808f1e92444405480c3059a40e481185ef1d3a03643ac817303ba40d40408031217e0034394872b0e5e43243e18719102610fc04a8b97013e40ac0a38d8500c203040398297125d030e3ac89a8811f04147df8f1b059601dc0b9803d1d3a035c7078081006203f439490e10eba1eac10c4077807a3a7478d8fbf058a023c08280c31e920b2c03b88de8187023c082803d1d3a002c16280a920722ff406140a9858a02a2082c03d1d3a3efc162826917e63d24054c61100324e02047c03d058a023c81c92c30c22006415f82830cb221da047c2c9007a3a747df800b206a0b14306855704ea023c0548f490187030c082407385260a6c039410588920afc5e840c3807a3a740188e0e8153070c9a3875d005a203c6c292e7028e40aa047c4ed0eb100f600582c52286455429f8541011e00f405482d90d9a1b0c96440a99f7e04fc6428013013313e4183408f81320b148a1935b0a7e455478d8fbf01b6002c81a808f1e92129416589310152061c0c48a13027604ac50e8d85032e2192054cfbf20621abc34c89ac811f0b148a18543001640d403782811de20a4c7078af5011e04ec6c24099858a450c9ad85431f7e09ac7a482bf0501023e0b9802b242e1d1438e8892807b0b14072803b0225002e32b800b058a1a7c7df8bf32072383c04c80c3230e00a400c801523e23c6c57a803d1e9204142398661205500f678d81dd1f7e2fcc6c28aa11de2010c454800da0461d6419180d91661002e04c80c3058a461c0148019002e1a7c2b191f100162be468e8d411aea02040068db10cae36dc5fd855f08f604143768d4d0792315414f86390b521104881861323aa368a006c08107d611dc34d86ed0e2e14c42af90e1043236dc16482cb27023532005c661007a0b1404c80c3230e00a40068657211a4cdc005400d813211ec2af803d001a0b1434f91f1088a0c7406191870052005c0478efd1e4e3f9c0ed8043010209d43768b31079207d453380d90b52440c83d408f88f6157c306837f0b0e1b543f682751fbe0f24054826d1bf100f604c80c31c7637f432b8e450abe09d42c3400d8132030c1629187002a47c49a1800d1c760d0c6f087e10cae3912006c2c5230e005490d869f23e2111404c80c30052005c2b1824d079200f400581f514ce18e442281c080170dfc238808f00d2002c006871b0129023e388870f0e5a1c6467e80fe807b0b148f885630d3e461c00a80290186026412683eb07aa0f249a18577088a0c7400b808f037e049c238829d0fa603fc29885350abe1ca437c90e1007a195c794429d81ae03647b18f531eb609b62d49102849b06fc09384710d0e1e22093d3431ebe1f8409341bf9b22125430941278cae423204cc2c50d3e371474e80c3230e00a400c91f1037e134472c80811d16049c298826d1c421d5438e824d013109b616482cb270239a20dfc2c523e21a7c74e855f1cb2049e6e28d2f10523a72061c2c50d3e47c40938d2f1b8a06fc0618eb2837f1a7c0938e590d3e049c1628dc51d163a748f88d2f171605cc8c38029037e393c02186611d8609341bf85d2849b0f8475941bf858a461c00a85630aee0a8c90d822d0456089c0df8880824f1984162918700521a7c8f8889f024e08ec14e860d049a21cc229424d84da05e4126834310f1114e8e78d74824f049c14ec6571fea05e47224127913e0b148c38019002a1a7c2b191f108e622cc0bc824d04ea217c68e8343220a157c550878b234e4fcc870800f1c6a06548888609053a0b246ec92650432114c2d08beb024d22ce1629187003200548f8885f1aea3efc6fe884915423b940218b011fad227e71d81791fcd224e80c80c3012921e623d855f2621184e1b0859f0aea19846c843db8e0a184a041c3db010521de8b482d690e73efc1bf8bf8862b157418a486f819e215a041c5a301064534925835290cb082c77847738702082c3b9485f9e7a05e46f0417d90be05f40bd8dfa90bf281c7f548498ab6157c7df474b9c0a05e47da44cd8f822e942818477211112ce34b855b16f9057e0af84cd096642a230cc6190a7616ea082c1790062035c2f882cb22960412109c74b042520f647f8a6090630d84a048a808c5325140338628905302044708eb28edb1db469f876d070e20a230cc55b0c32470c40f482d818600ac38a871f00d2002c86e47618d2e156c2d282050fe61c16870875d0e091cee1bd88088e0b17c43b043478f1e43bc28e8e54863f0c7c38242fd85fa1cec88b427d80b6486c1cd427b80360d1c13a8b928447170c111419d84fa09ec157927281772a14356404181021574470831d0b4a05dc0ba802b21e60a34404819d0dc21e2c05d90e12276170c2f1880b03460354020828884ff09fc88846d586fe20ba1c4c1b3071115260178548857b074c15e429f8daa0a7a0cbc053032d0ae602782b8876b0e4c1da428d8aba0a32267c30114fd0e260d284ce81c303841c442518aea2fc2127c251049d0aee15d821e9057017c44944e589ca255449d82eb11b120a669683791a45206e45988fe8ffb152c11c47ed80620cc43ca87310fda0b0a3f8c03106a605e43f6c00f01fd13467668e9f1d6a0f7c2ae87ed09a101ae1c0855900d51fb61bd83791a623b2c74f8ecd0aba) (ReplayFast.packedGroup 6 0x10220a8c10d025207da07cc3d701f20df40a840f981f20dcc1b88d8281f333047ff40c18426009444581bb058e25ec0e482c512d624b415785f7130203040b188dd05d60c343c287251496262407c85bf0b96264c21493e881f306ec162896b058e25ec060816311ba0bac2fb8981004a03e41aa8c271b2d03e62fb8981004a222c0dd82c712f624b40e482af058a25ac060816311ba0bac18687850e4a292c4c482bf02de03e436286cd099d05be16387fd00d503e60dd82c512d60b1c4bd80c102c62374175813b000a04bc012860102de263c0d8816311ba06ec162896b01f2009444582c712f6072415782eb061a1dfc40887810ece0b2415f8971035a0e243428a71132a263418d9347250103062fb8981004a222c0dd892d00ce0b1c4bd81c9058a25ac15f8971055e25d4206823d061a1e043c287670e4a4a04525898d1312125c31a84af018235141aa854b0dde172c1c4806a837706ec109c4b5132106ee27c897b037626543718025111607242fb8981125a019c1238585048a084a30ac8950c621eba122c97b125a0ad4122897124421772123c0251006091c3629306848f00949a482388377009437381bb10064c1a0ddc6e7004a222c4bd81c90bee2604496818f11ba18544b582b705d60c343c28725149626241238667155206ec5578238848f1b9c36686430d55091615a82b712e225ac31b91db215625fc122823b11ba25d412389948bef00942fb861389f208e2303c59d148620fa2fbd2151321174e2b480cc8b7b1b8491343cd82b20b42195c1471bde0cac1e682090b7a0f841f68ef88b7b37441ef8dcc8b5306c45ee8b0f0a9a31fa195c32b04120f32035c06b16a1161e03585bc8ad301ac591455780d61d0a073c06b01cd03b603580ec89ff01ac27f454780d61b6a02bc06b00ad14ee035898a8a6b01ac50a452180d62f6a284c06b17ad135e0358cac81d301ac074448b80d62e42229c06b1921112e0358c2e825b01ac096444580d62d52220c06b0c9910760358b5c882f01ac556403f80d600fa207c06b0ea10fce035873c877b01ac36f43a380d61b421a3c06b0d910d0e03585f6867b01ac2b4433980d61482197c06b09ad0c86035844a860b01ac220430380d60e8a180c06b065d0bfe0358320838301ac0e041bb80d606ea09bc06b026d06b603581ac833301ac0cc42cd844e4fda15dd187002a181a155c0f5024d041623b81048547005c86f429f821e1e7a14ec5b31b610a5e2e88c888507286c1c2426d84d209ac268426780d60424086818707e5094e09f838484a312d4284424d867a105a0fbc06b03962d220f8c429083a229a0e1c01904a62a0a0dfc79b067106f620383f4837311bc23884d08367154c07e41ab806a2bda0c5c1cb01b9062613a83ed0d2e1862001c003043101be162806f03c9049e162829081fb0b148fd40db8a9a2ce2055c5cb251e32da002ce811d1600147448e85015636ea002c02501fa348400280db06c2513a06dce8b1d0a03f469080052442086c72a8dbb009315742a3400581fa3484745855d063a391c51b8189076a36ec74180331caa01242d2812706620a343c5879500c60a2438f834501b60012093c0fd1a4206241da81271d0506267448e851b763a2c055c3470155049e1b18e8481fb03f4745855d1b760fb440487950e3e3a148a78e54820b11d426840fd86f63a1206dc4211d09034e2e582511231030e2b68740817314ec12140ab8ab229e2035c0ab01b60c7456281db018604140358c4b19f62bcc2ae802f00864c345a0888317c2301404092e30a1605cc0bc86ff170a034c01d828f022501ae08280c301b61594986806b228a2e8a035c127158a062c0d58189159e03f405c806a83132b145bc8ac915a6062456541ab958a2be45bc8c30831732641f68c51037a2f92082c0c30156036c0d581b322aa4c34081818b037232644418127020a0fb462881bd981606261658188837306e45f08b41189633ec5c28c050066346a0dcc1ab0366062c2ac8127006604140dc8c510b4a0db461f41b9958a0c0417f81b916b6302c5f6817904120fa4349894483730b2c0c48c311a362d7a0c4cac506020c0c1048942824f2b14180830316322c445868b15052a0b2c104893c820b2b141818bcb178a2d5c5e4829502f2082446540c381862c0c36586d30d562b141808303060a2c645888b47169a2c3434b82cb112d030e05580c30cca051c3b140c381b600cc055830b0d961b4c355831d158a076c89580c307da04145798ac915fa26e42b685a5180e43cc87f8abf03e22b7c2f685ef25b22b9a082c3ed00660c0417f80fd17c24bdc6808c4b0d2e0fa487981730c5103f61f68033158a079c36e81bd05fe1dcc2ec895081870c2c36586d30d562b1418082ff19f6341c57c8c5117ca0e041058081128a05cc24582c3250a302c0fb8bbb193101ae105806a815702ac07e80c301b62b140f386d3060206ac0d9830505fe009411c85d9018a1e648f8818b0796195425a93bf18a20ef44468bca815703f40dc81ab015503f60dc81ab01f9030e06d81b903562c645818b11018603f634f82c525a5030e58682cb158a0c0418186d9162a0a54131893d133a081c0f08ab90b1a1e745718b2516560d8c4eb40c1a2220aec5a940958d4a1a9c155408f8aee31a203bc487260501ce13392c680c3)) (q (ReplayFast.packedGroup 6 0x4fc09e853f22aa46ac07981cb02e604ac122892b08be00840c38267007e07c2095c8d71bca3dd47b487391e0503be086810f22aa46ac084802509f203bc05687e281df043c8d591550cd204ac09d82af01e61f948ed84f9021a07942a181370a6a05940778455092e09146cb839f0d6913361358760898b2a4c53d9363144d126e51389f1056a2582172c2e5093506ee08781ba891f00bc3b9431f83b60c7a23cc363091d01de2ce80768387008c0e1445d846e13121e9c46f22c90db62ac836c854f0f4c61a424984920a9a22cc3610d8d11261d680b286b3160c2578358887b10f47638e9b08ba3aea21ed41108ee25ca20ac5b309d6325c406440f887a45821d9c09108910d6e0c983aa8683064c1ad433d8b6616f217fc1d708e20de216acabb18f223fa14fcb8f0f7e3a74239903880ef036c3248025096a43641828077053e131c529429f804a165c46382d480ef1bbc012816b01b612bc2cb88c70a42164c5cf807721b20a7c16ac039281d0a7e2c985970c920c14258840f095e12d432a8b3b098e0f3c1288b6508f2296481f40db8b2e03f406d425f8a960d0206dc077004a1e7c0d2816b0b2e164c37791f1076a0ee401c8b3901b610d442d92430bba0ce42e3825f03aa0a44266918903fe14341fa85190a9205fa03bc02521b205ac2cb86ef006e04ec09e8135025201fca04830128420ecc03b8a41012e1ebc30a829f021e462421a828505b205c420a863317ba0b54295833d10790a7e2cb914280ef00dc03f8135060204f409d85970b261bbc32180770a9a122c17f8c5d157a0a7c27940778b261bbc2f38076876700940b590d9027600dc03f813506020fd409e91f122aa0a140878b3914820ecc606443f8bde116423f843e883f27ec013841f0e8d15a62b48c428bef17342e485cb18de4ea22bdd2af083f02240cc435b82fe0eaa0f8d3a306b506860d081f114be107c45845498856246452944c58b9a172c9aa42e78cee08f417382d089370564943449980b615ec209408b8c7a022a243c54922090ee6012944e823b00e401d814e819b0474066849886af24d44a7893f0936251a096c285235501562439351098a4b5c02a812c849f121c0ca934f27262d4c1ab83b9049d15263ca87150a91169e2ba85a68bbf1c2c40e4227844e023a2dbc1931a1a0eaa21ec07500f62c2a1c1c5df22ea23021b9c1d726ce306c1c18f8286c709c413784d082f305e444e41d786e6357438080391f2a0d8c7d28fa71bd607947848f710aaa176c1f3808121f61fcc3fd90e10e3a4b741a981d686c73dfc8768f9506c6176421e44cfa216133a21ecdeb00663e9c1b98d5d1e1216941da93c305190d8e7d3855d21da0dcc6ae8f950e0250047c683631bd63dc478487bb006619b21b9cfa71bd600ac02f8f7f087a0dcc3ca882d1f2910f61b08d5d1efe0da42db843d1f1916de380836907023e3451f8fa488c3300c41d84608b4f0e3c3e4453b965a0b1462186690726053a077c0ef2705149e018802d1a25149616291868a3712bc8c4451987ea0f3c1d5415182a2062a28bc0250ac600e403f8b992736012c27ac4f912a107660ec90fa86f339cc7378db900660de468f837b09e90de61bc8e7b00660ed4738836309e90de61bc803309e9140e9c9863e89eb39f47368db91ca6157427a83ed0cd913d62ae83311cde0f7c73944d38aea29f2266c643091601da0d6c6a50d4e06b2205caaf074501660e9811d058e102c38680588757041c48a41a5834a0eaa252c2c5053d12462279251032905360e9811b154d0336012811d224a45b40a6805121b20332225c93512b60bb44a741f983f22a6221ec495018910960d684b109ad10263e289be86ab188c30e8a9717990c862b083210b3d08fe11f862522aa4b0c56d423f804a191c30e86230dce08fc1aa8a8d035a1a948a28192847f191c373861d0c462a5c0d686a522aa064a000c001047d0bf600082fc80830004020440380021faa1f5c0010df90be600082f887ab00043f441a38002068a1d3c0010e110d2600087e6854347a415041058a061f0426681051d810cf65238a65084a22ea075c92b094a244203bc561067a1542000c077000245541ea40779406288c019851714020fb403b8a0908ee0fac4ec4077944628042ae83d5087a27cc2fe8a030a36145c0758a110812278403b89b708e20df41d389f50bea4bcc26091310692291203bca0101d6284420489e107aa10f44f98a0314460fb42ae85fd0a3201dc24380ef25e6100c4fa83f514b629b41b085250a4e112a204ca03144600cc1b3840881d70f5451180eb08e219544db40eb87aa158421e89f31406288c50083ed0aba17f428d8517074e27d42fa92f3098203ac8988a63075e12442a886550aea126221eca031446119421e87c70f22207c50044cf806e01fa253c37d0ab20cca1eaca0313d628042538a090d2a0f5451144a793d6280425389f30ab6146c438869721ae27d435d8a2310ea0fb4135876110f5129e511803307da2d3a204c40906e510361a1853b0b4e122426181ac87d71e440bd84f487ab145c26983eb08ea1f721d3c3d5074e1ea467844098fee2bfa1ebc4a70de22c221c4c03306e7157498e423f847e19c43604247a80a43d2122c5b7136626a417189ca842732cc3bc41f7802a007449141bb858a04620b7cb7502c2) (ReplayFast.packedGroup 6 0x13e417980c3018202440518a7b031e2a2c51381c902c624744e482eb23fe1e043b3876503da27c415892a103ce32ca048ca2703920bcc0b1891d13920bac8ff87850f6e1c943c087670eca1b9406480cb012207b44f882b10d62131453d848d16e2155419b90b710b6082c9508a8a83db017c4e482eb096e476c15f823b029e258407a82b704ed030e0b1891d06c20b2451388bb0392170c16d89c905d648ac8ff828b0f0a1df42aa8725225a07b43ec80c3103107b60e4828b0aaa02842e186e5056208842828bd50b4a082c0f781ed0e26164216dc4b7037f0b141a7840f248610b4577866922e206fc16d4211948e0bcc27c8a270dca22ec0e4896114a216243358067018229ec65981e704220adc15a89c90a5e27c2179c10715250aae11d82aa815f02bc62181b6832700fc0c942d5807e4642160c6b30d72178a156c23924364fc442b41cf857e1ac433141b9837222820e6c9e50c5e28aa0c7c63524e900463ae8ab10be2004439f40f181ce1b9c0678b6d0d5e1a14078818384020fd46598229010e131a078c1cd0456060c94785f904024a3c01e80f1031d060e3058182839b0f5c5fb418f879e0b840d08c011ed903c61b783cf05c1039e156818f01e2073c11f8b6d190a2dac16281cd047212bc01f82bf0f72039c0cc88b5137d0ab60c7823f10dd03c60e7823f055a0b0428380f08583073c12685cb047e316c42b42ada8ae10aa14dc10716650a662d982f305e9099e210913684cb041c5324259807e31ea0a8c07500f60542123c03f034d07f68c086ef02462a3428f405383fa014c24c4243850e22a2104c0b50dad07c60f889851a9507c61b483811e9906fe2b2828726d9042607e82bf17bd00f6083803d079e0f8c08480250726101464590d92206125a084c03d004a0f3c0848c8b21b206fc1e14109872a00f41f1856323e203f4252834f0a2500f6012803d08560e4c0f840ed862e03b201ec03d0cae47c401e80390412009431281090756144c8aa817e821306ec01f90d9166900f601e83610a2d00f601e8075147500f601288af021247c401c858d021615a401e805f0b0a29cc52e91e709f2287a084c0bf23e2082401281b7048608e42528bef068208a40848512848747c401c8209068231cc160851284130e5428b41f1883206fe94786128317062c1de41b3820e259a0cccbc306d60d84012814709f200e41dc807f0096066496187f5047225442e8891e835f2adc4a8419997860d841dc803906d600940a3816b09f22adc649899a83230f8c5ee83ce8317095c22e8546830f016c0554179807e180a0b7c03f099d05a60ac86770805036e1f687f0817302e41dc8eff02d2424406d81471f5e082401c807f00a241340b68367207105b6083895882d300e405c83b901b614948f88563027a01fc2ee81430602231c14884e9074503760cc830302d1036e05c80dd01b6145a06ec0b9007201fc028904d211a42441b8866901fa06cc9ad813b09a205b483b40b9a072037405c816f027619a20b7c13d01b902e606e8e4500720d8429291f11f5e41dc13082851fea3ca402282cb01720a4c14a91e91dfd02e6040816f0f761e2c870875d017208620b7c5310a660864863824282db3ca47fa8e45010205e206ed03909a20d8406e8395211a39141ee8f291fea02043c4926f06a503760b68faf09a201d401c8361061605bc022826501ae4fcc8d39085053e050c7d784d1008a09941488f2909da3fd406e8e4505960e920b7c30b02da3ebc268836102de12b4227908527e609bc7fa416f86163ebc26887bf1fea39141378b6082db134401a800b028e424484687bf094e1e54398871f1fea39141ee87f0822712ac33440e581ca00fc08941618be209ac34b83f082bf0b1403780151555052e2788aec829306fc63f4137841a082c14c413188f20962095c2d5103504660e280930679043e8e3931f097d043601f8ada82130d3c10040f1847e43d4557824680fb041c03e89b5058a00fc5ba879f020e01f44da849d01e205940c984dd0396472445f8ad5050e476a078c107144e00fc0d792b900fa26d44a98b7502ca072c8e4812701e204243cf91910072062c03a804f0bba25bc2c384e9112a179c1d14109820e01f416289b480fb042411f803f16ea072c8e48107144e04240c98507143e04340c7826120b60d8c136807d0dd60f940a3810f04ae0a6c26d8952821f05b4473407d84c2057c633807c821b064c2838005047e0434233847b04e62e747db827f1ed10436240815f234504260838a27007e2dd40b2819309ba072c82d91c9129a04243cf916902061f7a084c107144e28c4307894d04c228b424e84af15aa28ac22691db08664e047f040f3829234644928db08137026c11440ef807e05ba06fc03f0231015e02b8f3b04ea011202bc269063100fe0879155235600fc22d8057027e2baa02bd155021e00fc22d91ab195500fe077813f027a043408781e50a86455407987e52356042427c91db0a3612dc01f82ad00ae226426a820d01be0d5c430814b0261037e0e580ef09f2015c0c881610212043408781e50a86146c8aa80f30fca476c01f82ad2356135409e8899027e2dac67c84b70a8224ac1c3919b0702037a02bc13f027a043408781e50a7e072c01281870d1e015c241403f81de12dc084810d021e07942a1851b09f2)))) (q (q (q (ReplayFast.packedGroup 6 0x6047a18f152032381406d8287202e4b0c6bd81710c22057c05480191dd20b24856856d041623ac149807082e306047a18287258635ec06d90170bfe15940378e930e9638140188f151f6a40640bd8f7b02e208340d9818d05924afc12e418d81020a6435b418180de3a4c3a58e0500623c547da901904d24b743aa872f261d01be80c8f150b4a3ed401d91552036054c34b806f230e0984142818c80df455480d803b20323c547da8e05202e06047bd82c5228a150c0cd8f4300de0a043f28ee905260b24475874f219e485c09d8d7a83371a5c13582cb0be2137c9a081730bf5060680c8fb522aa406c34b81531e2a16940b88181031b3d0c0c4c5f107b506068aa82af00760a143f28b6b25221eb20bdc5d91c0a40647da8f150b4a02040bd8f7b02e2060480d85b50fe61fec87087050e3a23ac7a182c90fca3a4c91d808306a640440c2d0050d760f8a0c0c17b1e2a406470285d901b6455480b8e930aaa1d2c01881d907920f3c64987f50bee4b0c062417b9f6a08d4162817b2036040c2b286570cb2324ca028385073e17242e38a8d0026459c495417ba0323c542d28fb51c0a17642da87f321c24b744758f4305921f9413f8e93247640420b8c27104de406c8aa8e9282bb11ec0c4400d801a41cc759907716f6057477c815f10d23d5a0aec69d0f1a1fbc10588d082ab07ec1258b3e82033e1c06d8f8281ef05ac19c90d902e101165ce826d008a09d473040f189160fd206dc6570caa1584012811d22aa07940a781b7050e01dc27c861f23b6145c11c8aef23d2212a063c46106f103060e481c7110902be05185c12246484204ec4c10bea008c1e0409b9112354c04d83611ac602743c7855d22aa35446888d371736142a04ec3891a21026e32a8d631ab2158432786431aa6026c04e8d57015e362c153878b0bb2018c2cf8b990aea34cc9c58d54815f354c0eb846905fe115c6af8d5b176e130c1828320813b02744448d5303ae099423482ff08ae357c98a8d5a8143031439982d4813b354c6ac809b079234440198d630aba0cc43ca87310e3e45541bc86551aa20bfc06d409b86ee19540eb40918c6e4602045c22d01e101e690d8187003a131a004c00900f2039c04581bb1391022e0488a0d01362a3c0ae867d05e613e451388bb03920b7c8ff877d0ede0b44944808a813701e4080800880f3027427c8a27117602445068a95104e1df43b787850e4a1e043b389a300120bcc37281c905ee0b140e5803f037601e445f8a4713e22a2c21481150c5e0be42df85c3018202840d1809b03ce126c95040a1904e1e1439281c9033620ac065409d89f2289c45d8091141a2a54413877f10221df43b787850e4a268c00481c905e627240e5803f00f227c4173928902aa2a3c0c684dd09fa108c132407985e6476c08d82bf04760b5406f881700be291c0cd8429019500260488a0d09f2289c179891d0a2a1df43b780791392002404e8a9480130bcc45d84f9144e0244506891d141614543c087650efa1dbc03c89c90012024c13280a113e2143c48e88bb05e613e40488a0d141601e4004809304ca1b9c51385150f021d943c2877d0ede1e0c40389c9014227c404687b702b221ac43682d1221e19bc35c86790cf62a3c28f86a915520d545998a7b10fe48a41608555080102860ac82b105ce08f49448a95151e1b9c354809f8c1a09e2004c9c9144e14543be876f0f0a1cd40ac88bb0392061426e809d152a002404f89f0801314543be876f13921e1439a81590392060404e8a9501ee1c94435886d1586476c523823b08520b44167867b0011027e37382e50cde1ab204ec15924120b9c045c23b015d01e627c8a2705e6024450688bb123a14543be876f0f0a1c9439a815914160724435886d01422a5433b850105a64824132823b011610ec2218185030229ec54784dd01ea035c1d681270c1a189c30f8079153e16bc004842924f61c1c523834b0961022e48e8091141a13e451382f3117614543be876f01422a54904823b0f0a1cd428082650efe2044505808b0d46123421c817b14f60b1400283ad0076139c2dc408b923a024450684f9144e0bcc45d85150efa1dbc0508a95241208ec16987850e6a1404132867704c21dfc40887b7141616c42d782c503c6078411c821b22761d4c3ff92c706362a3c0df83ad011616e2004c6e5256a48b4063809d013e085c004926c837f0bcc37282f7117621ac4368b3314f6170421d80a323ee0d2404085f3080102be8ed89f0814313e451382f30122283448e85150efa1dbc3c28735141618940ac86af0796137433791b905560b42048c211117613e451381c905e6058c25b891d01220a6c213818f04ca2a2c05789c90142030494784110bae480c1a583a1075e2a3c0878a951586105c2cd8bbd196502860e48163123a0bac8ff877d225a1e043b387850dca0bdc2e180a11032079c2ee89f105620454317928103460d24064c23b163502be0b1891d096e0b142978b3d13e20d3406480c1014206fc0578746837f063c5458115075a2a3c0ad82fd12c1032625b82c5167a0d34947841106960ec41d7853a8123084425b81bf0121030e344917081230bcc27c88bb0422030c0608163123a289c0e489c905d647fc3c287250122028c53d80c91182099490186b108222a3c56183a1021e2a52064c2111176) (ReplayFast.packedGroup 6 0x1ca02ac28d0a6e16942c58f20801b00a400f800d045e17640018031018a00cc1f6805b03320a342d28f2100de2d6478e401f801a00a411790731f3208d47eb801f09c6366c3fa803116fe0e044ef844a803f00a40068c11003e4b0c630401f801a00a43fa400d803e01540149073000600c4019822f0bb2003415c813b028e3be4834829f0ada0df457b400d8006007c0148f2301023f5ca0280551de608d48398031031a0b142ec8d9b07020034161848f02e63be4183815f05b10036014801f20e600c46cd83811fae501402a8ef3046a0b141e483cf00e207942a0800d00da00fc1834071803e3f5c02a90770062063401d8eb3163a11ec13a8b8c80ab00a400f90730062063400191550c22040c58e80171b363c8c1c0808105860f241e78653195d007e0148031031a000c019822f046e17641f6801f22aa18440818235002a015404090fb0b4a1fec146871d0eda0d4c9f3405580620b147908d3b1a7a3c3c2478ed102be09f415680ea803f000c01883ed0052063401985d9003e04ec02a8d3b1e4a3c3c19890f121f101561f680330b4a094c146401f800600c41f680330052176400f85a50f2e0a340dc8147033500a606d856300ee08bc01482bb018a00d40c3857703fa10d41428a41184201e425883cf04a20d0201ac0c523021bbc486402981b61764001800b00620fb429280290d3e007c3cb86610371007e72b8f2502ba3c3a003c02502d5000e02a8e2f1bae16946fa80251bd2381400f8085000e37048aa8e31164e1a5c138857f1bba203c40987e521c21e4c16480030461001e0128085003e37d46eb8e2f1bd238140038e2d0ab200d4137833327e6469c5c6878b0f22389c00790e10ffe01c417a8e3105d215fa042c00706c248f4039c391033101c66fa8de922aa37041378dd7004a38140038e2d0ab213b41218ddd0596035c4d48949234e078403883612812066200fcdf51bae38bc6f48e0500e613b405491551b8211dc2388e2b1c52007c1218ddc803f19446fa91551b8209bc2fe8e2f0b4a0b2c06b809d21c21d7410a80850482086c70d8293052a13042f28dcd003e27f404a8202813b37d41658e05006a38bc39487f3261e05cc04e8693020e20da04ec5fd0aca38140038e2d0ab20c541028e1b079213049798511013a122454f81ac815316946f48e05000e38b42ac8e3108f61a5c1388dc10fca06246ee40559c0a01540548e3108f611bc6e0813f1c5102a670291550cb237042388e2880e73814713885508ca088202ac2c5000e38b47028dd71bea0154164926500e6386c05480e100da057c2a0854d0b56373407e900b1a2e0a4c2ef40a980aa0b2471785a51c0a001c7168559079202a47188335229902a670283c91c5e001c7168559020645543088d17247a370400c8545104a389c9f982f1105d01ce71780071c5a381418a80850d2e1d5471887930206207468b406da4ca009416280e102be05ec1e2861b19663bac98d91570d9e03b411c40559c0a001c716855900aa38c40819155015248f46e08ddd01ae09a48d340559c5e16940ee82c51c0a001c7168559063a2c9c6ee815f22221f946e68e271b8215b42f7853d21c5001e7028007058a1a7c29286570016370400b80191c6211ec02a8df51bae2c9c34b85a51bba16ec12d825707920f3c2a68a3480ab0afc003c06d0aee001c039921e800f345c06d8e3100aa389c6f480071b8209cc702847b0abe01b42bb8563032e01cc8c0865f00b6048c70a855118fe0da42d08e2f1bea2e3434b85bb02fe0f241e784c118e101ce6f480071b82036c718827300da38141178e2f1bea080434b8361238901b607285dd1bd2001c6e08dcd0ac601cc68b8039076a37d40a185ef1c4e38146f48dcd00da07446ee41439c2a00941398e0508f6157c01a81611c520e540a18e2f06721a5c38183f11c56203c409831f0f26168c8698e1b079216a20b0c36507a501ce7028de9000e37040368ddd0ac6081c24380551c52389c0398e150aea0e3c127407388f6157c1b48be90a7101b613992cc80ab37a40038dc11c0a157c59040079bd238140038d1700e638a432a8e3100da215423a8e2b00aa38540b08dcd10863774142849082c346ac142806d1c0a37a40398e290caa38c423a8e2b10aa196c3248227081901b66f480731c5219547188e05000e345c017806d235637d41428ddd02c2204c3c9823106c20da410084951c29058670281611c5d01b67028de9000e345c0178dcd018a081c02182450f2a1c54116806c848b37a40038e05018a01cc71486551c62345c0178231045b0d841b486411c2901ce03991551c6101ce0038d171c0a157c882846f0f221ffc8d58073050a3772003ce0522aa47c41da813d1c6209841428e151c5237741b2846f000e2ebc14991e91b9908868aa8dc0842f05ac01c80ad12a10846906835d0afa43a20f7c84f20920e04490407180e238b20f6c7f914ad0766012800880a74a3c02941c78396107428441bf8046005c4dd41bb88f6118c755419b87fe11ec3b6418d82a615742ac80db20e5061612291c906110606183800482f70efc1e0854111c505c61bf84a12235039606d8e3081070a1407240719bd2083468b406f9e0e3c841068d3c8063381480c8fb51e2a01bc74980310e9606047a180712036054c91d8697010640440c283e880e3)) (q (ReplayFast.packedGroup 6 0x1bbc0c5819301aa137401f8235055e041c073804f019a02f401284fd05da01b40088675061e1834307804506f6291a073c6ef007e152c2e59157082619848b481c681cb10a40234053a16a014a070c5d5052d02e654b8778807b47c415d402f81be00241f7400f81b602fc070800d007a0f24018800906c20e540dc8153065a1e443c787ff21de003c7cd8f9909663db2007c03100120d84006803d07920e540dc8153065a1e2c87080e1005e134483580b909f22cdc3bc800f043644bc792402f806200241b0800d007a0f241ca81b902a60cb43c887ff01c2185c0048395005d038613091f0805f18342f68aef0b360abc5208bef001a00f48fd8039036e00bc11485ad138a0edc0fc406380c601bc5c340638b3212b4117812500c6031403a839313aa4e842e98b6e80c712b4117821f0b32053c0d2839313aa4e842b9806324862d4c14891fa81b3005c2924025804a07b2060c0250181035e012829a81ab009407340cd804a102205ec02517cd02de012841a81530094510409d804a10da04ac0250b1d02460128c9c811b009486c4085804a0ca2041c02510f901fe01293a680db00946714055804a02da026c025111d012e01288a4809300944574047804a226a009c027041a0042004c005028e011c01c83b9004a05ac00992c303ca150c02482bd0dee096c004813112710026009803903ca150c012816b0772012415e825b008e00140a386f7046a4b0c036832b0262288400489c2809300e400992c300fe012c012806d000a051c1dc8055035d004e01c807f009601b400281470772009402a84f9047225444258926800b041c01c807f0096020c035804903ca150429f91f1004a43641dc8005058e27e46048459032228ea002c03900fe020c0a0804903ca150c2a0853f258647c4026802502d60e4402383b90bb208d42ee9421190a004c12d8c8d030a462400280271062218c2b581aa810732a4024c4f9009201b603b851680930b14012803900fe012c1dc88030fea2542023c16f027a04ec27c802500720ee403f804b008e254428b8802808f01dc09d828f0c5500d601d8082802335d403680491ad6036c6bb8d130ab60f9c69c90fb0ff61e4c00891ab000a434c6b3401180da344c0238d391ad60f9c02480db1aee156c87d87f321c244ec10d85a51a8a077c13082c51aa200d40d9808f1a6a0a540f58010806b0b140368d13008e34e46b583e70092036c6bb855b21f61fcc870913b043600d2036cd75004e359c0428d6a809335ac0468563009200142ec80471a8a01b469a80db1aee344c2938d67013a35d44248d39063a1a742d2808103e61e2a036c563009217645cc836101b600140238d451aee21a46b340498bb2011c6b580950d3e158c6ba8d131a7201b469a8b9906c2023c10d80491acd023e048808e80db176404a8d751a72169468980db1aee00ec8c38261008e35142f8855b0ac6077c6b38033013a0f4c0368d6f0ade134c6b4409d86c20a0c269836e812b35ac046c0270bb635d2023c047050a00ec6b591871aea359c013808587be344c019836d0b4a34e2023cd6b008e009c6ba8d6727ce22ac8a9878f21de344c28e8d38808f036c6b388ab000a08ec6898d751ad6359c1ef8d7721a61e5438f878b21c211ec18e8ad11a721ce43cb9163180e44ec977817702ea482405e87770eea068c3ad80d50446011c144407987be0db2036c31d235e0e22034c0f30b6d018e06d8c1080b707c47a38f4106ea351a02bc10714a9010e0e984af0c6a0332020c2dd05ae0a1c5b5402d81020fb42ae80410585009e7f88fbd1faa15741ef802d1bf6009c2ec805b0f761e3c87790fb1e25009e7de8fd507be00b46fd80390aba009c012804307220ee486c816b1f8e066477188c30f763f2c3c58063068a0ff40d08cd107f613dc37b8ca71335010e7de8fd51bf60d84017821b00923c4a017c0250c2500b67de8f130aba3f541ef8d730e761e5438f914f1bf5009e6fd8fd5004e45147de85531e2602044708078804f3fc47ea80271fe6040c6b9802f1f79009e7de80051bf6009c7ee8ff107da2ecc79d847b005a03d41fd817d06b500b60368264804f00b46b98fd51f7a3fc41ef80431ee603f429f90d30f161f0c40a847d0072119c06c860d17c6015c0a3812f02823f9421f82651f8e0fd4028835f0af6009c20380e880873ef406c85ce805b37ec0168fbd07c23f52016c0d91f7a173c7b990d30f161e5438a8731005a017c23383230c1a132c07f805702be3b8c0ed80430df202149f38068810b02346fd402f86f600bc8a987950e3e453c7894079827635ca039c4b700e3167465f406f80ee01562e287f52585013e126800c805300348ab824c801301bc0278025095e00a455b800902d600c400680550a421bcc10b823880df013c012800d036e2fbc27a404f80de00940b5800d006e01fc027807109f208e44dd86cf05b101c601b807f0096009409a8339281204ec09e803f21b203dc9e7800d0cd2322c604406f804a05ac86c806f027a04ec01b8b45009e01c4012800d09f208e45f789ba80e300343af82bd21d2221c11c406fa4d600940b58031001206e402a86090a3501b635d83f480ab06ec4484009804a003408380088053003428b401f845e07f2006c5d9000600a400f800d006200cc1f6805b00aa00c202dc23706c2) (ReplayFast.packedGroup 6 0xeb44e7810f00710196083802311d202e48e380398116274a011c10700aa01ac01184110071008e083806b004600e601280de8047041c00f805500c60eb44e7808b13a619d427083a100fa02e40359427139a10cc25d87db0f0e213415780de803f041c02640098012005e00b926b09f2476c00f84b7072d007e25b80170072040c8aa81b700ca00f40708072802f12dc00b801f004606dc25b866917de0e4c007841300ed008e07e8543058a00e42928017096e050401180250212321441c88f502ce2d0a011c02301fa14fc01c814100ea04bc2a180dd032e12dc29282c7004a022405684472631008e07e854309da12dc077854108a2008c163808b020e14348cd8096803f005c25b86eb0fbe13b400f82c501de02560458098803f005c25b801f0dd6148c0938ca8803f12dc0778075002e00e40db86eb09da1f7c08d884723420b3400f81e311520254918401f829a00f4375884703f6069408281e50522497c0aa86bb003e144a00bc13b096e32a409d8075006a12dc0f18569176a13e401e8a8917de005ca1e8072812f0fe41e882e108d6099204ac6c508b61d5c183409189f200f2047c10714ad015e10d803c801b003402b4089801a084a043c00d018101fe00681ce80fb00340ec4077801a035a039c00d055101c6006820080df003405b406b801a02a2031c00d01390186006889480ab00340484053801a15c2027c00d13a1012e0068a2e807b00343bc4029896e053a012c00d0cc5007e542868c802f0b14334400d801a00a400f86e910ae18841fd84fb174e005c032886e801b003490a801f001a0fec1fa8029004a29dc28684c910b217240258071073e4c64090803c809712dc006404983fe2ddc2a68502805316740064025805200140124029803e003401283f514ee0fec27e8029073e0e6c0e58247026615ec3d883c7002a150416281e48053007c006802507ea29dc0e5807502a204bc2bd8054804b003453b806f018a00941cd80630161009603780a0801b08d40248c93001a01241628c32801b17342df80490052041c0068095017a033415b800901160094176802727ce0044105804a8093179c024804f00ee06d2027c0290382007c06c84c6809301dc33080c50b26165c1d184b10c922c5c330840b00921a44117808e8093192437780f1003d00a62e580290092152c20940498b961bbc00f915707ea0ebc19383430052125c96a80150a4900a6377801f22ae01dc2cb85930b9600a420583a30ee212c41fa80c5075e02ac02986910b4e0872014c6ef003e455c06d85971612025c1d780d2803f007c1e781070dde013c014804900d608d405d82c513860afc4f784b712ba013c03582af1926018430385bf130e29d40f482ed17a901b60458832809f041c035801f0b3a097c027406b80e6007c03580b3020e013a035c0090189007e00f8a77001201ac062849500da02ac00f406d993e007a035c2c5003e29dc0358c590012172c42b823500da31ac9f3874d147501ae00f85cb0dde164c325859701b2109201ec06b1159007e00f82c5045e00f4043807f270a0f0a01ec01f058a05ec04493a907861a2c220852d009e0d8400f82c501120f0c2a0817b0d1608d403e809b04b2114c162914321ea04ac3e7803c8137013c00f82c501120f0c2a081e5002a05ec03e84c1092e0d42044c01f058a01f400b8089230e0d1c1cf852d009d01f607e854107862ffc035401f80de007c06285f7092a0e6c03e804e807b176423585e91e223eec5ca8fec803f01dc117803d0ac608bc06285771842007a040c2ff00b1012e0258bd5130501f637a85ea80f301f4483405980663c140188f850b4a379c6f78f69010201e402c85db1f0647c406d8f87099a453479687fb050a1c741a9837880f3156c2aa810080b33da478285a5010243ec3f987fb21c21c7410c92dd06a60b2479687e506f100ce6b18d111aa600cc69b85a500b2359404d8d6100f2356202ccd371112033c02c8378819f34446a9815d0021016601a8d43099a0042021c059008501465148051083d031e9218b2c80d7021c03540bb820e287a05cc1071369007600a801d03aa2a92045c06901160c4422d84b715d5022e03480cf018e02e405d806916da031c27c877901162dac15f8133028a13e43bc83f50af61ac4263408b80d2198404540c7817601a45b686810cfe033c5208c850776060c33140bb80d21b9c08380d5121102e6205885680d3036c311862503ca1b9c05c86230c3a005c00c803b01d6191405d85670cb20344074823f0d5a1a0c22880c7087a03b403484d7041a0f4435f83ab175612e2076c0b907f503ae05c80e9047e1b9c35688bd08da07d408f83fb0755034606884b70011034606d81030c46187405c8625249e034205cc4f90c3a188c0758a8d017103ae31286a5088a0fcc31180ec81d3188c07480eb0c4a0fcc22280ed823a0792075c61d0c462a3408381d881d303ac07481d881d71a9429540e9955e5012069ca7701a5010e16380428137195c04d40bf896e0d62000c62d0001001600281cb007e0afc2ce84b70cc607dc15080bf034e32cc1a840058cc20012046c361011a001601f800512f1039e2eb85d508b102361b0806d0cc212bc0cc87b90cc50156117805480db1bbc083803f00da01dc0468b75005205945d3406d801a0afc0b182c50396))) (q (q (ReplayFast.packedGroup 6 0x27fc239846f106a48641c54007820e0144000801f009628642c4804700ce02140458a310dc219ac512941f12fa01f40178007008602ec02781730c0a480c286402f9432013ca19849d008e022c518808500960e343d087a70f4a1f343938805019643440cf86bd090a12bc5154007800e01440838047000228640458a3100fa13bc00f808500961b843358a25283e25f42eb80670b12013c0b9860d005e12741f986590c8a19bc0188337071a1e8c408916f277e32cc12490b4806301440838047000228640458a31003e021402586e1009900be3068051020e011c0008a19011628c400f804b010a1b84a0f897d0cd62894947802380a2041c02380011432022c518807d09de007c02580850dc2507c4be866b144a019c2c4804f02e60cdc00b89ff277e056433b87370d4220843d2838b08e20e3200bccb309da124a003c10700fa007c0288085008e000450c804b011628c4370866b144a507c4be858900ce010c05d8173000631b430780fb132e32cc2248a2c8003041c02a8107005e01440008003058a012c370806f008e289425b85c100fa001c01b90d1066e202c400885b00621dec51581cd23da0be4516926513fd001e1628693008e12dc042804b0b0a19a430f8007066e10bc02f87bd1145001e2c284b7002e0e72000c4b7005e0144083801f000e008c4f282b30001008e003805900a20bc4083802f144a01bc0428047003e18dc01190e9023602c40188585041a19a489b860d0e461d940ce80fb00f900c631b90e903ce48c411d804b0dc217040428047015e43441d0880b10021c94896876f04ce30a4904805f12fa27fc1ce80c304aa00c2011c6371456012c3708a250b8201bc023801703ae43a40149161023602c41ce85850b361654057803721a20e8423f880b00921dec25e8a2c800f016402882f1020e00bc512806f010a012c023801f000e30ac8758337047600dc5b8842f0b0a08343da81130eca027a003c47d00b2041c023804b00a20bc4003802f144a01bc1b0801f13ca0acc011801703ae128c3ea885b0f220cdc85a8037228e308a02cc261020e012c370802f144a01440428047003e0abc15f8001092e216c2188195066e2dc43d987d7097a28b4294807d10ba27fa000c9e505f6011c02582f1000e1b8451280a30b8201bc042885310a228ac0e6811502d200044ff805900c61dac3b487670f6e068c40383d502b6055c2f085e30ce616c42004063822a0bec02586e1144a17040379281026e08ec1f5852913cd016608a82fb008e2894051804b0b8201bc89b87230e421d9c1d3834901924a02017c107005e01560458a30805f041c02a802f0006016402840078dc2109c2d984f1000d016602586e1031e021403e885d0c1e03ec4ff8997145a0fdc34981730a262ba202ac05102e6041c0258047011628c402a805f096e0b140148b3d00fa042c08884ef15b202ec28980930b66390202ac10700a2022c518807d09de05cc02584b7058a2cf402a80290216044456c80bb0a260a7202ac4b7058a01ec02a81a9022e27ea02ac075096e0b1459e818f011628c40258047067e1d1c51c84050ad222dc33481a50c3e031c0a489ff023202ea021c427008501460838078809f2864072804a809b19ac512941f251e25f2021c5b3070500de2e08b7122424342018c59b15de2a5c2d6401f820e254a007c131024e000a003c14b1016208c8fe4003820e13e4017808b017201340e4804f0006270c00f89d3082a2722001c04d09f202e40e4804f0dca000c00f8939056a26842ee81e7000e25b401783130f0a1c94007820d0b1200dc89b89bf138e480c03481790061003e27c80b9009a072402786e5005e0c4c3c18807003e003c2f1403780060abc02785850b1219a425b89be8063274c47480b9009a072402786e506261dfc40887850ef6273c58f815b0cea0c6c25e8443220e0ecc1d4402f811631ac0b18940801f13e449c800f0ede0134027801f000602e415a89a10bba079c003896d23b608ec31b82af0d7217044e3802f0062070c12a8037008602d457d814900f6166c1cf4043800613e405c8939009a0ad44d085dd03ce00bc47489bf00ce022c4e991c70f021d241074037896e12bc32e403191d226ac47e83cc805f0134027801f000613e405c82b5134217740f3800712da0abc017400f809a013c00f800301720ad44d085dd03ce001c4b6811b03921b943be880123fe178c2e0808b138e31ac10489f6800f1b942e188671032083437d4003809e0134003801f0062000c16380b90dca21343c287830f6e201c01b83ed13860fd41d08add001d00de027804d000e1784007c07f138d001e00380370066013449c8067005226fa003c9c9000e00dc1bc400780be016400b89bf009e007c07a847b010212bc49c80070b12003c7d69303117100de02a803f009e01344df80430172213401b87810fa2014424e84af027a442c0108211066e25a2028c373137d010e4df8043139a01440eb849f00f901464df804d027a018a01bc04d009e007c2c2803f11d2071442089c7014a170c4b680b50b7e0194094832f026a00dc071805080cb26fc02680638066019c49c4055a35600e600b8a6e8047005c019401f89f2008c032877d225a041c00f8055082225b42e1881903ce17744d081e91271008e083802311d202e402a80630742) (ReplayFast.packedGroup 5 0xfc2578e0280230024019800100ae0bdc1768de51eea3c0c00b8f690b0a00ec0168378801700240038005021a002c007808b09f2000415b8043001a05b2007c0db00c201c4254803b0bba003c00c8b2e801700440138009000e043400284f901160004001801f0026002c4ac4013811e0ad400988ef007a1362008c107000a002427c80070006007c00680010116043400a82b50036007493284ed0872004200ec8c505de0b8c476401b800a002427c80070006007c006808b021a476c01e8029005623ec01a84af006d00560028009001a022c003810d128a08cc93284ed0023143424b803f03dd00366cb801b095e00fa005c1d5096a1bc45528803003a155c02340078012003400286610d3e488c00f40058072008c27c800900721a7c01c80050072001c2548019002a002c32b83110cc20afc911916923b200bc044804b004a012400887df11e601142ae817108fa0d4201bc037089e18ea00fc01f0121012e1308094800702445c1800280830104001404984c20602023c1bf0121010e13084e4807f1ee4048403d8a5e000a01dc261235500de1488002806b228c001403184c2020a015c287000500a61428002804f0784001402584c2095a00bcde50056379478180271eea2fd47b4913b0aaa4be2006c009058e005c01c800704c20abc0468107001a035415f81630002023c495935d0f02291c3b2860f04f2281411e89ec802f001c1308025002e0e1401440258072001c0148025057e00c425786590f7209ea018d22301f2039c01840298072001c13082af020e0004045891100521e043b2808f148e183c1ec890e806342d4039402f85ba1b3c0394029861a4d7404340238012008c25b83988047008c09680db071e2fbc27c8023001246ac850803d216a153a011c0090051007e02980710451005e25a84b7004600bc01f910b003e005c2bc85810aea06f405f4023805e06c4011803f22160a8c00f8031095a0c9420392eb06bd00c6017803f0546007c018840725d61f2a018c02f036200fc1928022805f04e401f84fe804700fc88584b707f60f8c01f81071476007c09e84af09f201b496a93e6803f04f400f91ab0735007e00f8139027e00fc885803b006a13fc5838225032e0cec8e6401f827a04fc001801f004646ac010805b04c6006a011c01f0046066200fc035003d008e03085dd2161007e04891ab027a04fc11582a5007e00ec00f82d7262e06c4071805c803f000c053835715e2009a00bc1bd2749001e16280028003041c02380011432007c0258051010a022c51886e1283e25f43358a2500ce1624027807d09de00bc003849f1456216c19b80170046)) (q (ReplayFast.packedGroup 1 0xc00f801709b201048b084b527bd000627c800101160024003810d001600cc0028013001e003402180670061004e0058009000e0014001801f0042) (ReplayFast.packedGroup 0 0x24003810d001600cc002808b09f2015c000808f0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27912 : (runProg 6 (evenMask 217) (s27912,get4 s27912 0) p27912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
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
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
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
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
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
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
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
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h48 h76 h82 h84 h86 h88 h98 h104 h106 h124
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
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
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s27912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R (R Z7739 u98 98) u118 118),(R u1 Z3 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z5662,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2001,Z6430,Z2001,Z2001⟩,⟨(R u113 Z2952 113),(R (R Z6992 u70 70) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4757,Z7839,(R u1 Z200 1)⟩,⟨Z1317,Z5827,Z1317,Z1317⟩,⟨Z2193,(R Z6566 u98 98),Z2193,Z2193⟩,⟨(R u127 Z3152 127),(R (R Z7118 u94 94) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z482 u12 12),Z5138,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6028,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2388,Z6706,Z2388,Z2388⟩,⟨Z3322,(R Z7422 u85 85),Z3322,Z3322⟩⟩,⟨⟨Z692,(R Z5466 u106 106),Z692,Z692⟩,⟨Z1834,Z6155,Z1834,Z1834⟩,⟨(R u113 Z2636 113),(R Z6844 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3616,(R Z7648 u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3876,(R Z7756 u98 98),(R u65 Z27 65)⟩,⟨(R Z1153 u24 24),Z5724,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2040,(R Z6468 u104 104),Z2040,Z2040⟩,⟨Z2998,(R Z7012 u70 70),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z308 15),(R Z4861 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1375,(R Z5865 u48 48),Z1375,Z1375⟩,⟨(R (R Z2264 u12 12) u48 48),Z6600,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3200,(R Z7138 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z551 79),(R Z5179 u48 48),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6063 u70 70) u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6737 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3392,(R (R Z7471 u85 85) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z739 15),(R Z5517 u48 48),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1871,(R Z6252 u94 94),Z1871,Z1871⟩,⟨Z2700,Z6870,Z2700,Z2700⟩,⟨Z3652,Z7675,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4332,(R Z7779 u104 104),(R u1 Z90 1)⟩,⟨Z1256,(R Z5764 u48 48),Z1256,Z1256⟩,⟨Z2108,(R (R Z6507 u94 94) u104 104),Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z364,(R Z4894 u48 48),Z364,Z364⟩,⟨(R u76 Z1432 76),Z5959,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2326,(R (R Z6648 u104 104) u118 118),Z2326,Z2326⟩,⟨(R u63 Z3247 63),Z7163,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z5240 u84 84) u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1786,(R Z6090 u70 70),Z1786,Z1786⟩,⟨(R u113 Z2526 113),(R (R Z6791 u85 85) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3498,(R Z7588 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z757 79),Z5550,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1919,Z6290,Z1919,Z1919⟩,⟨(R u63 Z2814 63),(R (R Z6894 u70 70) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3696,(R (R Z7696 u94 94) u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z147,(R Z4596 u106 106),(R Z7819 u104 104),Z147⟩,⟨Z1288,(R Z5796 u106 106),Z1288,Z1288⟩,⟨Z2143,(R Z6536 u98 98),Z2143,Z2143⟩,⟨(R u124 Z3117 124),(R Z7097 u98 98),(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u65 Z434 65),Z5104,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1503,Z5995,Z1503,Z1503⟩,⟨Z2354,Z6679,Z2354,Z2354⟩,⟨(R u63 Z3266 63),(R Z7348 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5294 u48 48) u84 84) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1818,Z6124,Z1818,Z1818⟩,⟨(R u113 Z2569 113),Z6826,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3559,Z7626,Z3559,Z3559⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z5599,(R u86 (R u82 Z907 82) 86),(R u86 (R u82 Z907 82) 86)⟩,⟨Z1937,(R Z6338 u85 85),Z1937,Z1937⟩,⟨(R Z2883 u24 24),(R (R Z6969 u70 70) u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3756,(R Z7722 u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R Z7743 u98 98),(R u1 Z7 1)⟩,⟨Z979,(R Z5676 u48 48),Z979,Z979⟩,⟨Z2019,Z6440,Z2019,Z2019⟩,⟨(R u113 Z2958 113),(R (R Z6996 u70 70) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4780 u48 48) u84 84),Z7845,(R u65 Z238 65)⟩,⟨Z1324,(R Z5838 u106 106),Z1324,Z1324⟩,⟨Z2218,(R Z6576 u104 104),Z2218,Z2218⟩,⟨(R u127 Z3163 127),(R Z7125 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z486 76),Z5147,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1618,(R Z6038 u70 70),Z1618,Z1618⟩,⟨(R Z2395 u106 106),(R Z6711 u118 118),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3327,(R Z7429 u85 85),Z3327,Z3327⟩⟩,⟨⟨Z710,(R Z5481 u106 106),Z710,Z710⟩,⟨Z1838,Z6160,Z1838,Z1838⟩,⟨Z2666,(R Z6849 u104 104),Z2666,Z2666⟩,⟨Z3620,(R Z7653 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R Z7760 u98 98),Z35⟩,⟨(R Z1181 u85 85),(R Z5737 u106 106),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2049,Z6476,Z2049,Z2049⟩,⟨Z3009,(R (R Z7017 u70 70) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z331 79),(R Z4869 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1390,(R Z5895 u85 85),Z1390,Z1390⟩,⟨(R u76 Z2275 76),(R Z6623 u118 118),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3224 u118 118),(R Z7150 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u76 Z593 76),(R Z5189 u48 48),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6068 u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2501 u104 104),Z6742,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3412,(R (R Z7488 u85 85) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z744 79),(R Z5525 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1894,Z6260,Z1894,Z1894⟩,⟨(R u113 Z2738 113),Z6875,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,Z7684,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4432,Z7791,(R u1 Z104 1)⟩,⟨Z1262,(R Z5771 u106 106),Z1262,Z1262⟩,⟨Z2128,(R Z6519 u94 94),Z2128,Z2128⟩,⟨(R u124 Z3105 124),(R Z7058 u98 98),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R Z377 u24 24),(R Z5059 u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1447,(R Z5970 u85 85),Z1447,Z1447⟩,⟨Z2330,Z6654,Z2330,Z2330⟩,⟨(R u127 Z3251 127),Z7169,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z5251 u84 84) u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1796,(R (R Z6095 u70 70) u118 118),Z1796,Z1796⟩,⟨(R u113 Z2531 113),Z6809,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3510,(R (R Z7595 u98 98) u118 118),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5568 u48 48) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1924,(R Z6302 u85 85),Z1924,Z1924⟩,⟨(R u127 Z2837 127),(R Z6920 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3704,(R Z7707 u94 94),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4636 u48 48),(R (R Z7825 u104 104) u118 118),(R Z163 u12 12)⟩,⟨Z1294,(R Z5801 u106 106),Z1294,Z1294⟩,⟨Z2147,(R Z6546 u98 98),Z2147,Z2147⟩,⟨(R u124 Z3121 124),(R Z7105 u118 118),(R u124 Z3121 124),(R u124 Z3121 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5111 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,Z6007,Z1510,Z1510⟩,⟨Z2358,(R Z6684 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3292 127),(R (R Z7355 u98 98) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5309 u48 48) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1822,(R Z6130 u98 98),Z1822,Z1822⟩,⟨(R u49 Z2596 49),(R Z6830 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3577,(R (R Z7633 u94 94) u98 98),Z3577,Z3577⟩⟩,⟨⟨Z922,Z5608,Z922,Z922⟩,⟨Z1941,(R Z6347 u85 85),Z1941,Z1941⟩,⟨(R u88 Z2903 88),(R (R Z6975 u70 70) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3771,(R Z7726 u94 94),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3847,(R (R Z7748 u98 98) u104 104),(R u1 Z16 1)⟩,⟨(R Z995 u24 24),(R Z5694 u48 48),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2027 u104 104),Z6448,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2986 u60 60),(R (R Z7000 u70 70) u98 98),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z258,Z4825,(R Z7852 u118 118),Z258⟩,⟨(R Z1337 u94 94),(R Z5844 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2230,Z6584,Z2230,Z2230⟩,⟨Z3175,(R Z7129 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z499 76),Z5156,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1629,(R Z6050 u70 70),Z1629,Z1629⟩,⟨(R Z2399 u106 106),(R Z6719 u70 70),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3355,(R (R Z7440 u85 85) u94 94),Z3355,Z3355⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z5490 u48 48) u106 106),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1853,Z6167,Z1853,Z1853⟩,⟨(R Z2671 u60 60),(R Z6854 u118 118),(R Z2671 u60 60),(R Z2671 u60 60)⟩,⟨Z3637,Z7662,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3938,(R (R Z7764 u98 98) u118 118),(R u1 Z40 1)⟩,⟨(R u88 Z1218 88),(R Z5749 u48 48),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2083,(R Z6486 u118 118),Z2083,Z2083⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R Z7021 u70 70) u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4873,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1395,Z5918,Z1395,Z1395⟩,⟨(R u124 Z2285 124),(R Z6635 u104 104),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7155 u104 104),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u76 Z600 76),(R Z5223 u84 84),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1735,(R Z6078 u70 70),Z1735,Z1735⟩,⟨(R u49 Z2510 49),Z6747,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3420,Z7573,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z748 79),Z5533,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1901,Z6276,Z1901,Z1901⟩,⟨Z2764,(R Z6879 u118 118),Z2764,Z2764⟩,⟨Z3680,(R (R Z7688 u94 94) u98 98),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4537 u48 48),(R (R Z7801 u104 104) u118 118),(R u65 Z118 65)⟩,⟨Z1268,(R Z5779 u48 48),Z1268,Z1268⟩,⟨(R Z2134 u106 106),(R (R Z6526 u94 94) u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z3109 124),Z7067,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z5066 u84 84) u106 106),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1470,(R Z5985 u94 94),Z1470,Z1470⟩,⟨Z2341,Z6660,Z2341,Z2341⟩,⟨(R u127 Z3255 127),(R (R Z7300 u85 85) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z616 76),(R (R Z5261 u84 84) u106 106),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1800,(R Z6100 u70 70),Z1800,Z1800⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6818 u94 94),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3521,Z7607,Z3521,Z3521⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5581 u48 48),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1929,(R (R Z6311 u85 85) u98 98),Z1929,Z1929⟩,⟨(R u127 Z2847 127),(R (R Z6930 u70 70) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3719,(R (R Z7713 u94 94) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4664 u106 106),(R Z7829 u104 104),(R u76 Z172 76)⟩,⟨Z1301,Z5808,Z1301,Z1301⟩,⟨Z2151,(R Z6552 u98 98),Z2151,Z2151⟩,⟨(R u63 Z3125 63),Z7109,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z452 65),Z5118,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1519,Z6016,Z1519,Z1519⟩,⟨Z2368,Z6692,Z2368,Z2368⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7360 u98 98) u118 118),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z669,(R Z5436 u106 106),Z669,Z669⟩,⟨Z1826,Z6140,Z1826,Z1826⟩,⟨(R u113 Z2621 113),(R Z6835 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3591,(R Z7638 u94 94),Z3591,Z3591⟩⟩,⟨⟨Z936,(R (R Z5634 u48 48) u106 106),Z936,Z936⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z6407 u94 94),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u49 Z2921 49),(R (R (R Z6982 u70 70) u94 94) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3799,(R (R Z7730 u94 94) u118 118),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R (R (R Z7752 u98 98) u104 104) u118 118),(R u65 Z21 65)⟩,⟨(R Z1048 u22 22),(R Z5713 u48 48),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2033,(R Z6455 u98 98),Z2033,Z2033⟩,⟨Z2990,(R (R Z7007 u70 70) u118 118),Z2990,Z2990⟩⟩,⟨⟨(R Z272 u22 22),Z4848,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1366,Z5854,Z1366,Z1366⟩,⟨Z2240,Z6592,Z2240,Z2240⟩,⟨Z3196,(R Z7133 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5166,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1655 u94 94),(R (R Z6058 u70 70) u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6727 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3375,(R (R Z7450 u85 85) u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z730 15),(R Z5499 u48 48),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1866 u98 98) u104 104),Z6244,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2685,(R Z6866 u104 104),Z2685,Z2685⟩,⟨Z3644,(R (R Z7671 u104 104) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4036 u48 48),(R (R Z7768 u98 98) u118 118),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5756,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2096,(R (R Z6495 u94 94) u98 98),Z2096,Z2096⟩,⟨(R u127 Z3056 127),(R Z7027 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z353,(R Z4884 u106 106),Z353,Z353⟩,⟨(R u76 Z1423 76),(R Z5954 u70 70),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2300,(R Z6642 u104 104),Z2300,Z2300⟩,⟨(R u63 Z3238 63),Z7159,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z5231 u48 48) u84 84),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1770,(R Z6083 u70 70),Z1770,Z1770⟩,⟨(R u49 Z2515 49),(R (R Z6782 u85 85) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,(R Z7583 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z752 79),(R Z5544 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1911,Z6283,Z1911,Z1911⟩,⟨(R Z2777 u22 22),(R Z6889 u70 70),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3689,(R (R Z7692 u94 94) u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4568,Z7811,(R u65 Z129 65)⟩,⟨(R Z1283 u81 81),(R Z5789 u106 106),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2139,(R Z6531 u94 94),Z2139,Z2139⟩,⟨(R u124 Z3113 124),(R (R Z7080 u85 85) u118 118),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5072 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5990 u98 98),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2345,(R Z6668 u118 118),Z2345,Z2345⟩,⟨(R u127 Z3259 127),(R Z7336 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5273 u48 48) u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1813,(R Z6112 u85 85),Z1813,Z1813⟩,⟨(R u49 Z2544 49),(R Z6822 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3539,(R Z7617 u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z794 79),Z5589,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1933,(R (R Z6324 u85 85) u104 104),Z1933,Z1933⟩,⟨Z2859,(R (R (R Z6944 u70 70) u85 85) u118 118),Z2859,Z2859⟩,⟨Z3739,(R (R Z7717 u94 94) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z180,Z4700,Z7833,Z180⟩,⟨(R Z1310 u18 18),(R Z5818 u106 106),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2155,(R Z6560 u98 98),Z2155,Z2155⟩,⟨(R u63 Z3137 63),Z7114,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z476,Z5129,Z476,Z476⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6022 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2377,Z6700,Z2377,Z2377⟩,⟨Z3317,(R (R Z7381 u104 104) u118 118),Z3317,Z3317⟩⟩,⟨⟨Z688,Z5453,Z688,Z688⟩,⟨Z1830,Z6147,Z1830,Z1830⟩,⟨(R u113 Z2632 113),(R Z6839 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3602,(R Z7643 u98 98),Z3602,Z3602⟩⟩,⟨⟨Z960,Z5653,Z960,Z960⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),Z6416,(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,⟨(R u113 Z2940 113),(R (R Z6988 u70 70) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3814,(R (R Z7734 u98 98) u104 104),Z3814,Z3814⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R Z7740 u98 98),(R u1 Z4 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5665 u106 106),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2002,Z6432,Z2002,Z2002⟩,⟨(R u113 Z2953 113),(R (R Z6993 u70 70) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4764 u48 48),Z7841,(R u1 Z201 1)⟩,⟨Z1318,(R Z5828 u48 48),Z1318,Z1318⟩,⟨Z2212,(R Z6567 u98 98),Z2212,Z2212⟩,⟨(R u127 Z3153 127),(R Z7119 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z483 u12 12),Z5139,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6030 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2389,Z6707,Z2389,Z2389⟩,⟨Z3324,(R (R Z7423 u85 85) u94 94),Z3324,Z3324⟩⟩,⟨⟨Z694,(R Z5469 u48 48),Z694,Z694⟩,⟨Z1835,Z6156,Z1835,Z1835⟩,⟨Z2645,(R Z6845 u98 98),Z2645,Z2645⟩,⟨Z3617,(R Z7649 u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3878,(R (R Z7757 u98 98) u118 118),(R u65 Z28 65)⟩,⟨(R Z1154 u24 24),Z5726,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2042,Z6472,Z2042,Z2042⟩,⟨(R u124 Z3002 124),(R (R Z7014 u70 70) u118 118),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4863,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1376,(R Z5870 u48 48),Z1376,Z1376⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),(R Z6603 u104 104),(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,⟨Z3201,Z7142,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z555 79),(R Z5183 u48 48),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6064 u70 70) u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6738 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3394,(R (R (R Z7472 u85 85) u104 104) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z741 15),Z5521,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1886,(R Z6254 u98 98),Z1886,Z1886⟩,⟨(R u49 Z2706 49),(R Z6872 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3653,Z7677,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4356 u48 48),Z7782,(R u1 Z91 1)⟩,⟨Z1257,(R Z5768 u106 106),Z1257,Z1257⟩,⟨Z2109,(R Z6512 u94 94),Z2109,Z2109⟩,⟨(R u124 Z3099 124),(R (R Z7034 u70 70) u118 118),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z366,Z4895,Z366,Z366⟩,⟨(R u124 Z1433 124),Z5960,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2327,(R Z6650 u104 104),Z2327,Z2327⟩,⟨(R u127 Z3248 127),(R Z7165 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z5243 u48 48) u84 84),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1787,(R Z6091 u70 70),Z1787,Z1787⟩,⟨(R u113 Z2527 113),Z6806,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3500,(R (R Z7590 u98 98) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z758,(R Z5555 u48 48),Z758,Z758⟩,⟨Z1920,Z6292,Z1920,Z1920⟩,⟨(R u63 Z2815 63),(R Z6896 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3697,(R (R Z7698 u94 94) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z153,Z4600,(R Z7822 u104 104),Z153⟩,⟨Z1289,(R Z5797 u106 106),Z1289,Z1289⟩,⟨Z2144,(R Z6539 u98 98),Z2144,Z2144⟩,⟨(R u124 Z3118 124),(R Z7100 u104 104),(R u124 Z3118 124),(R u124 Z3118 124)⟩⟩,⟨⟨(R u65 Z437 65),Z5105,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1504,Z5996,Z1504,Z1504⟩,⟨Z2355,Z6680,Z2355,Z2355⟩,⟨(R u63 Z3268 63),(R Z7350 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5299 u48 48) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1819,(R Z6126 u94 94),Z1819,Z1819⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6827 u118 118),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3560,(R Z7628 u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R Z5601 u106 106),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨Z1938,(R Z6340 u85 85),Z1938,Z1938⟩,⟨(R Z2884 u24 24),(R Z6970 u70 70),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3763,(R Z7723 u94 94),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3831,(R Z7744 u98 98),(R u1 Z8 1)⟩,⟨Z980,Z5679,Z980,Z980⟩,⟨Z2022,(R Z6442 u118 118),Z2022,Z2022⟩,⟨Z2961,(R (R Z6997 u70 70) u98 98),Z2961,Z2961⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),(R Z4806 u106 106),(R Z7846 u118 118),(R (R Z244 u70 70) u85 85)⟩,⟨(R u82 Z1328 82),(R (R Z5839 u48 48) u106 106),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2223,Z6579,Z2223,Z2223⟩,⟨(R u127 Z3164 127),(R (R Z7126 u94 94) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z488 76),Z5148,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1619,(R Z6040 u70 70),Z1619,Z1619⟩,⟨(R Z2396 u106 106),(R Z6712 u118 118),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3328,(R Z7431 u85 85),Z3328,Z3328⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5484 u48 48),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1841,(R Z6162 u118 118),Z1841,Z1841⟩,⟨(R Z2668 u60 60),Z6851,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3632,Z7654,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R (R Z7761 u98 98) u118 118),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5739 u48 48),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2051 u48 48),Z6479,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R Z3016 u106 106),(R (R Z7018 u70 70) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4870,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1392,Z5903,Z1392,Z1392⟩,⟨(R u124 Z2276 124),Z6628,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7152 u104 104),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u76 Z594 76),(R Z5210 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1723,(R (R Z6074 u70 70) u104 104),Z1723,Z1723⟩,⟨(R Z2504 u104 104),Z6744,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3415,(R Z7567 u94 94),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z745 79),(R Z5528 u48 48),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1896,(R Z6268 u104 104),Z1896,Z1896⟩,⟨(R u113 Z2743 113),(R Z6876 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3665,(R Z7685 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4456 u48 48),Z7795,(R u65 Z115 65)⟩,⟨Z1264,(R Z5773 u106 106),Z1264,Z1264⟩,⟨(R Z2130 u106 106),(R Z6522 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 Z3106 124),Z7062,(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R Z378 u24 24),(R Z5060 u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1452,Z5978,Z1452,Z1452⟩,⟨Z2338,Z6655,Z2338,Z2338⟩,⟨(R u127 Z3252 127),Z7171,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z5254 u48 48) u84 84),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1797,(R (R Z6096 u70 70) u118 118),Z1797,Z1797⟩,⟨(R u113 Z2532 113),Z6815,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3512,(R Z7596 u98 98),Z3512,Z3512⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5571 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1925,(R (R Z6306 u85 85) u94 94),Z1925,Z1925⟩,⟨(R u127 Z2840 127),(R (R Z6922 u70 70) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3706,(R Z7709 u94 94),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4657 u48 48) u106 106),(R Z7826 u104 104),Z164⟩,⟨Z1295,Z5802,Z1295,Z1295⟩,⟨Z2148,(R Z6547 u98 98),Z2148,Z2148⟩,⟨(R u124 Z3122 124),Z7106,(R u124 Z3122 124),(R u124 Z3122 124)⟩⟩,⟨⟨(R u65 Z447 65),Z5114,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1512,Z6008,Z1512,Z1512⟩,⟨Z2365,Z6686,Z2365,Z2365⟩,⟨(R u127 Z3293 127),(R Z7356 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5424 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1823,(R Z6131 u98 98),Z1823,Z1823⟩,⟨(R u49 Z2597 49),(R (R Z6832 u94 94) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,(R Z7634 u94 94),Z3578,Z3578⟩⟩,⟨⟨Z924,(R Z5610 u106 106),Z924,Z924⟩,⟨Z1942,(R Z6348 u85 85),Z1942,Z1942⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6977 u70 70),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3773,(R Z7727 u94 94),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3848,(R (R Z7749 u98 98) u104 104),(R u1 Z18 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5704 u48 48),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z2028 u104 104),(R Z6450 u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2987 u60 60),(R Z7001 u70 70),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z262,Z4829,Z262,Z262⟩,⟨Z1341,(R (R Z5847 u48 48) u106 106),Z1341,Z1341⟩,⟨Z2236,Z6587,Z2236,Z2236⟩,⟨Z3177,(R (R Z7130 u98 98) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R Z510 u106 106),(R Z5158 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1630 u24 24),(R Z6052 u70 70),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2400 u106 106),(R (R Z6720 u70 70) u94 94),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3357,(R (R Z7441 u85 85) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z5491 u106 106),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1854,Z6168,Z1854,Z1854⟩,⟨(R u124 Z2678 124),Z6855,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3639,(R Z7667 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4012,(R Z7765 u98 98),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5753,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2084,(R Z6488 u118 118),Z2084,Z2084⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7022 u70 70),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4875,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1396,Z5931,Z1396,Z1396⟩,⟨(R u76 Z2286 76),(R Z6636 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3232 63),(R (R Z7156 u104 104) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z601 76),(R Z5224 u84 84),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1736,(R Z6079 u70 70),Z1736,Z1736⟩,⟨(R u49 Z2511 49),Z6767,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3451,Z7577,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z749 79),(R Z5535 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1905,Z6279,Z1905,Z1905⟩,⟨Z2767,Z6880,Z2767,Z2767⟩,⟨Z3682,(R (R Z7689 u94 94) u98 98),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4539 u48 48),Z7803,(R u65 Z126 65)⟩,⟨Z1273,Z5780,Z1273,Z1273⟩,⟨Z2135,(R (R Z6527 u94 94) u118 118),Z2135,Z2135⟩,⟨(R u124 Z3110 124),(R Z7070 u85 85),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨Z406,(R Z5067 u84 84),Z406,Z406⟩,⟨Z1471,(R Z5986 u94 94),Z1471,Z1471⟩,⟨Z2342,Z6663,Z2342,Z2342⟩,⟨(R u127 Z3256 127),Z7331,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z617 76),(R (R Z5264 u48 48) u84 84),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1808,Z6106,Z1808,Z1808⟩,⟨Z2541,(R Z6819 u98 98),Z2541,Z2541⟩,⟨Z3522,(R Z7610 u118 118),Z3522,Z3522⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5583 u48 48),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1930,(R (R Z6312 u85 85) u98 98),Z1930,Z1930⟩,⟨(R u127 Z2849 127),(R (R Z6934 u70 70) u85 85),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3726,(R (R Z7714 u94 94) u104 104),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z174,(R Z4680 u48 48),(R (R Z7830 u104 104) u118 118),Z174⟩,⟨Z1304,(R Z5811 u48 48),Z1304,Z1304⟩,⟨Z2152,(R Z6555 u98 98),Z2152,Z2152⟩,⟨(R u63 Z3126 63),(R Z7111 u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z455,Z5126,Z455,Z455⟩,⟨(R Z1525 u22 22),Z6018,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2369 u48 48),(R Z6695 u118 118),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7361 u98 98),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z671,Z5443,Z671,Z671⟩,⟨Z1827,(R Z6142 u104 104),Z1827,Z1827⟩,⟨(R u113 Z2622 113),(R Z6836 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3593,(R Z7640 u94 94),Z3593,Z3593⟩⟩,⟨⟨Z937,(R Z5639 u48 48),Z937,Z937⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),(R Z6408 u94 94),(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R u49 Z2927 49),(R (R Z6984 u70 70) u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3810,(R Z7731 u94 94),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R (R Z7753 u98 98) u104 104),(R u65 Z23 65)⟩,⟨Z1129,Z5716,Z1129,Z1129⟩,⟨Z2034,(R Z6456 u98 98),Z2034,Z2034⟩,⟨(R Z2991 u60 60),(R (R Z7009 u70 70) u104 104),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨Z300,(R Z4855 u48 48),Z300,Z300⟩,⟨Z1369,(R Z5857 u48 48),Z1369,Z1369⟩,⟨Z2241,(R Z6595 u118 118),Z2241,Z2241⟩,⟨Z3197,(R Z7134 u98 98),Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5168 u48 48),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1659,(R (R Z6059 u70 70) u94 94),Z1659,Z1659⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6728 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3376,(R (R (R Z7451 u85 85) u98 98) u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z732 15),(R Z5505 u48 48),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6246,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u124 Z2687 124),(R (R Z6867 u104 104) u118 118),(R u124 Z2687 124),(R u124 Z2687 124)⟩,⟨Z3645,(R Z7672 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4216 u84 84),(R Z7774 u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1235,(R Z5757 u48 48),Z1235,Z1235⟩,⟨Z2104,(R (R Z6496 u94 94) u98 98),Z2104,Z2104⟩,⟨(R u127 Z3057 127),(R (R Z7029 u70 70) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z354,(R (R Z4885 u48 48) u106 106),Z354,Z354⟩,⟨(R u124 Z1424 124),(R Z5955 u70 70),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2316,(R Z6643 u104 104),Z2316,Z2316⟩,⟨(R u63 Z3239 63),Z7160,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u76 Z605 76),(R Z5234 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1774,(R Z6084 u70 70),Z1774,Z1774⟩,⟨(R u49 Z2518 49),(R (R Z6783 u85 85) u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3463,(R Z7585 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z753 79),Z5545,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1912,Z6284,Z1912,Z1912⟩,⟨(R Z2778 u22 22),(R (R Z6890 u70 70) u94 94),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3690,(R (R Z7693 u94 94) u98 98),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4576 u48 48),(R Z7813 u118 118),(R u65 Z130 65)⟩,⟨(R Z1285 u81 81),Z5790,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2140,(R Z6532 u94 94),Z2140,Z2140⟩,⟨(R u124 Z3114 124),(R Z7081 u85 85),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u1 Z420 1),Z5090,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1496 u94 94),(R Z5991 u98 98),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2347,Z6671,Z2347,Z2347⟩,⟨(R u127 Z3260 127),(R Z7341 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z5276 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1814,Z6118,Z1814,Z1814⟩,⟨(R u49 Z2546 49),Z6823,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3540,(R Z7621 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5594 u48 48),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1934,(R Z6328 u85 85),Z1934,Z1934⟩,⟨Z2871,(R (R Z6961 u70 70) u98 98),Z2871,Z2871⟩,⟨Z3741,(R Z7719 u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4712 u48 48),(R Z7835 u118 118),(R u76 Z182 76)⟩,⟨(R Z1313 u18 18),(R (R Z5819 u48 48) u106 106),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2156,(R (R Z6562 u98 98) u118 118),Z2156,Z2156⟩,⟨(R u63 Z3139 63),Z7115,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z478,(R Z5131 u106 106),Z478,Z478⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6024 u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2382,(R Z6702 u118 118),Z2382,Z2382⟩,⟨Z3318,Z7387,Z3318,Z3318⟩⟩,⟨⟨Z689,(R Z5457 u106 106),Z689,Z689⟩,⟨Z1831,Z6148,Z1831,Z1831⟩,⟨(R u113 Z2633 113),(R (R Z6841 u98 98) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3613,(R (R Z7645 u98 98) u104 104),Z3613,Z3613⟩⟩,⟨⟨Z961,Z5654,Z961,Z961⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R Z6423 u104 104),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2943 113),(R (R Z6989 u70 70) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3816,(R Z7736 u98 98),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R (R Z7741 u98 98) u104 104),(R u1 Z5 1)⟩,⟨(R Z969 u81 81),(R Z5668 u48 48),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2015,Z6438,Z2015,Z2015⟩,⟨(R u113 Z2955 113),(R (R (R Z6994 u70 70) u98 98) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4765,(R Z7842 u118 118),(R u1 Z213 1)⟩,⟨(R u82 Z1322 82),(R Z5832 u48 48),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2214,(R Z6568 u98 98),Z2214,Z2214⟩,⟨(R u127 Z3154 127),(R (R Z7121 u94 94) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z484,(R Z5141 u106 106),Z484,Z484⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6031 u70 70),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2390,Z6708,Z2390,Z2390⟩,⟨Z3325,(R (R Z7424 u85 85) u98 98),Z3325,Z3325⟩⟩,⟨⟨Z695,(R Z5474 u106 106),Z695,Z695⟩,⟨Z1836,Z6158,Z1836,Z1836⟩,⟨Z2647,(R (R Z6846 u98 98) u118 118),Z2647,Z2647⟩,⟨Z3618,(R (R Z7650 u98 98) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R Z7758 u98 98),(R u65 Z32 65)⟩,⟨(R u88 Z1161 88),(R Z5728 u48 48),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2043,Z6474,Z2043,Z2043⟩,⟨(R u124 Z3004 124),(R Z7015 u70 70),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4864 u48 48),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1388,Z5875,Z1388,Z1388⟩,⟨Z2273,Z6619,Z2273,Z2273⟩,⟨Z3209,Z7144,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z556 79),Z5186,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6066 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2492,Z6739,Z2492,Z2492⟩,⟨Z3397,(R (R Z7473 u85 85) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),Z5522,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1892,(R Z6255 u98 98),Z1892,Z1892⟩,⟨(R u49 Z2707 49),Z6873,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3654,Z7679,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4360,Z7788,(R u1 Z92 1)⟩,⟨Z1259,(R Z5769 u106 106),Z1259,Z1259⟩,⟨Z2121,(R Z6514 u94 94),Z2121,Z2121⟩,⟨(R u124 Z3100 124),(R (R Z7036 u70 70) u118 118),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4898 u48 48),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u124 (R u76 Z1436 76) 124),Z5966,(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩,⟨Z2328,(R Z6651 u104 104),Z2328,Z2328⟩,⟨(R u127 Z3249 127),Z7166,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z610 76),(R Z5247 u84 84),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1788,(R Z6092 u70 70),Z1788,Z1788⟩,⟨(R u113 Z2528 113),(R Z6807 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3505,(R Z7592 u98 98),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z760 15),Z5558,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1922,(R Z6298 u85 85),Z1922,Z1922⟩,⟨(R u63 Z2826 63),(R (R Z6899 u70 70) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3701,(R Z7700 u94 94),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z154,(R Z4608 u48 48),(R Z7823 u104 104),Z154⟩,⟨Z1291,(R (R Z5798 u48 48) u106 106),Z1291,Z1291⟩,⟨Z2145,(R (R Z6543 u98 98) u104 104),Z2145,Z2145⟩,⟨(R u124 Z3119 124),Z7101,(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u65 Z440 65),Z5106,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1506,(R Z6004 u104 104),Z1506,Z1506⟩,⟨Z2356,(R Z6682 u118 118),Z2356,Z2356⟩,⟨(R u63 Z3273 63),(R (R Z7351 u94 94) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5303 u48 48) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1820,(R Z6127 u94 94),Z1820,Z1820⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6828,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3566,Z7631,Z3566,Z3566⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5604 u48 48),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1939,(R (R Z6342 u85 85) u118 118),Z1939,Z1939⟩,⟨(R Z2885 u24 24),(R (R Z6971 u70 70) u94 94),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3765,(R Z7724 u94 94),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3832,(R (R Z7746 u98 98) u118 118),(R u1 Z9 1)⟩,⟨Z990,(R (R Z5689 u48 48) u106 106),Z990,Z990⟩,⟨(R Z2024 u104 104),(R Z6444 u118 118),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,(R (R Z6998 u70 70) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z249,Z4815,(R Z7848 u118 118),Z249⟩,⟨(R u82 Z1329 82),(R Z5840 u106 106),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2224,Z6580,Z2224,Z2224⟩,⟨(R u127 Z3165 127),(R Z7127 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z5150 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1627 u24 24),(R (R Z6042 u70 70) u85 85),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2397 u106 106),(R Z6713 u70 70),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3352,(R (R (R Z7434 u85 85) u94 94) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R Z719 u70 70),(R Z5488 u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1843,(R Z6163 u118 118),Z1843,Z1843⟩,⟨(R Z2669 u60 60),Z6852,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3633,Z7655,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R Z7762 u98 98),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5743 u48 48),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2052 u48 48),Z6482,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u63 Z3031 63),(R (R Z7019 u70 70) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4871,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1393,(R Z5911 u94 94),Z1393,Z1393⟩,⟨(R u76 Z2277 76),(R Z6631 u104 104),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z7153 u104 104),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5215 u84 84) u106 106),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1733,(R (R Z6075 u70 70) u104 104),Z1733,Z1733⟩,⟨(R Z2505 u104 104),Z6745,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3417,(R Z7568 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z746 79),Z5531,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1899,Z6272,Z1899,Z1899⟩,⟨(R (R Z2750 u85 85) u118 118),Z6877,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3668,Z7686,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4460,(R Z7796 u118 118),(R u65 Z116 65)⟩,⟨Z1265,Z5774,Z1265,Z1265⟩,⟨(R Z2131 u106 106),(R Z6523 u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 Z3107 124),Z7063,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R Z379 u24 24),(R Z5061 u84 84),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1455,Z5980,Z1455,Z1455⟩,⟨Z2339,Z6656,Z2339,Z2339⟩,⟨(R u127 Z3253 127),(R Z7172 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z614 76),(R Z5257 u84 84),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1798,(R Z6098 u70 70),Z1798,Z1798⟩,⟨(R u113 Z2534 113),(R Z6816 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,Z7602,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z787 79),(R Z5573 u48 48),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1927,(R (R Z6308 u85 85) u94 94),Z1927,Z1927⟩,⟨(R u127 Z2841 127),(R (R Z6925 u70 70) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3716,(R (R Z7710 u94 94) u118 118),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4659 u48 48) u106 106),(R Z7827 u104 104),(R Z165 u12 12)⟩,⟨Z1298,(R Z5803 u48 48),Z1298,Z1298⟩,⟨Z2149,(R Z6548 u98 98),Z2149,Z2149⟩,⟨(R u124 Z3123 124),(R Z7107 u94 94),(R u124 Z3123 124),(R u124 Z3123 124)⟩⟩,⟨⟨(R u65 Z449 65),Z5115,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1513,Z6011,Z1513,Z1513⟩,⟨Z2366,Z6687,Z2366,Z2366⟩,⟨(R u127 Z3294 127),(R Z7357 u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z5427 u48 48),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1824,(R Z6132 u98 98),Z1824,Z1824⟩,⟨(R u49 Z2598 49),(R Z6833 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3579,(R (R Z7636 u94 94) u104 104),Z3579,Z3579⟩⟩,⟨⟨Z934,(R Z5613 u48 48),Z934,Z934⟩,⟨Z1943,Z6402,Z1943,Z1943⟩,⟨Z2912,(R Z6979 u70 70),Z2912,Z2912⟩,⟨Z3793,(R (R Z7728 u94 94) u118 118),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R (R Z7750 u98 98) u104 104),(R u65 Z19 65)⟩,⟨(R Z1045 u22 22),Z5708,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2029,(R Z6452 u94 94),Z2029,Z2029⟩,⟨(R Z2988 u60 60),(R (R Z7002 u70 70) u104 104),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R Z268 u22 22),Z4838,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1343,(R (R Z5849 u48 48) u106 106),Z1343,Z1343⟩,⟨Z2237,Z6588,Z2237,Z2237⟩,⟨Z3194,(R Z7131 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z531 15),(R Z5161 u48 48),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1631 u24 24),(R Z6054 u70 70),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2401,(R (R Z6721 u70 70) u98 98),Z2401,Z2401⟩,⟨Z3359,(R (R (R Z7446 u85 85) u98 98) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5493 u106 106),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1864,(R Z6234 u85 85),Z1864,Z1864⟩,⟨(R u124 Z2681 124),(R Z6861 u118 118),(R u124 Z2681 124),(R u124 Z2681 124)⟩,⟨Z3641,(R Z7668 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4016,(R (R Z7766 u98 98) u118 118),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5754 u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2087,Z6492,Z2087,Z2087⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7025 u70 70) u118 118),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4879 u48 48),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1399,Z5939,Z1399,Z1399⟩,⟨(R u124 (R u76 Z2287 76) 124),(R Z6639 u104 104),(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨(R u63 Z3234 63),(R Z7157 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z602 76),(R Z5225 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1737,(R Z6080 u70 70),Z1737,Z1737⟩,⟨(R u49 Z2513 49),(R Z6768 u94 94),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3456,(R (R Z7578 u94 94) u98 98),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z750 79),(R Z5538 u48 48),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1906,Z6280,Z1906,Z1906⟩,⟨(R Z2775 u22 22),Z6882,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3683,(R (R (R Z7690 u94 94) u98 98) u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4556,(R Z7806 u118 118),(R u65 Z127 65)⟩,⟨Z1274,(R Z5783 u48 48),Z1274,Z1274⟩,⟨Z2137,(R (R Z6528 u94 94) u118 118),Z2137,Z2137⟩,⟨(R u124 Z3111 124),(R (R Z7071 u85 85) u94 94),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z5068 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1492,(R Z5987 u94 94),Z1492,Z1492⟩,⟨Z2343,Z6664,Z2343,Z2343⟩,⟨(R u127 Z3257 127),(R Z7332 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,(R Z5267 u84 84),Z618,Z618⟩,⟨Z1809,Z6108,Z1809,Z1809⟩,⟨(R u49 Z2542 49),Z6820,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3524,(R Z7614 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5587,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1931,(R Z6316 u85 85),Z1931,Z1931⟩,⟨(R u127 Z2850 127),(R (R (R Z6936 u70 70) u85 85) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3729,(R (R Z7715 u94 94) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4684,(R Z7831 u104 104),(R u76 Z176 76)⟩,⟨Z1307,(R Z5813 u48 48),Z1307,Z1307⟩,⟨Z2153,(R Z6556 u98 98),Z2153,Z2153⟩,⟨(R u63 Z3127 63),Z7112,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,Z5127,Z459,Z459⟩,⟨Z1553,Z6019,Z1553,Z1553⟩,⟨(R Z2370 u48 48),(R Z6696 u118 118),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3298 127),Z7367,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z676,(R Z5447 u106 106),Z676,Z676⟩,⟨Z1828,(R Z6143 u104 104),Z1828,Z1828⟩,⟨(R u113 Z2623 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3594,(R (R Z7641 u94 94) u118 118),Z3594,Z3594⟩⟩,⟨⟨Z940,(R Z5643 u48 48),Z940,Z940⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R Z6410 u98 98),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,⟨(R u49 Z2930 49),(R (R (R Z6985 u70 70) u94 94) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3811,(R (R Z7732 u94 94) u118 118),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R Z7754 u98 98),(R u65 Z24 65)⟩,⟨Z1141,(R Z5718 u106 106),Z1141,Z1141⟩,⟨Z2036,Z6460,Z2036,Z2036⟩,⟨(R u124 Z2992 124),(R Z7010 u70 70),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u15 Z302 15),Z4858,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1370,(R Z5859 u48 48),Z1370,Z1370⟩,⟨Z2242,(R Z6596 u118 118),Z2242,Z2242⟩,⟨Z3198,(R (R Z7135 u98 98) u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5174 u48 48) u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6060 u70 70) u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6729 u70 70) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3378,(R (R Z7454 u85 85) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z734 15),Z5509,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1868 u98 98),Z6248,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u124 Z2690 124),(R Z6868 u104 104),(R u124 Z2690 124),(R u124 Z2690 124)⟩,⟨Z3647,Z7673,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4240 u48 48) u84 84),(R Z7777 u104 104),Z88⟩,⟨Z1236,Z5758,Z1236,Z1236⟩,⟨Z2105,(R Z6500 u94 94),Z2105,Z2105⟩,⟨(R u127 Z3061 127),(R Z7030 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z357,Z4889,Z357,Z357⟩,⟨(R u76 Z1426 76),(R Z5956 u70 70),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2318,(R Z6644 u104 104),Z2318,Z2318⟩,⟨(R u63 Z3241 63),(R Z7161 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 Z606 76),(R Z5235 u84 84),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1782,(R Z6087 u70 70),Z1782,Z1782⟩,⟨(R u49 Z2524 49),(R (R Z6786 u85 85) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,(R (R Z7586 u94 94) u118 118),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z754 79),Z5546,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1917,(R Z6286 u118 118),Z1917,Z1917⟩,⟨(R Z2779 u22 22),(R (R Z6891 u70 70) u98 98),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3691,(R (R Z7694 u94 94) u98 98),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z139,Z4580,(R Z7817 u118 118),Z139⟩,⟨(R Z1286 u81 81),(R Z5792 u48 48),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2141,(R Z6534 u98 98),Z2141,Z2141⟩,⟨(R u124 Z3115 124),Z7095,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u1 Z423 1),(R Z5095 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5992 u98 98),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨Z2348,Z6672,Z2348,Z2348⟩,⟨(R u127 Z3261 127),(R (R Z7343 u94 94) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5281 u48 48) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1815,Z6120,Z1815,Z1815⟩,⟨(R u49 Z2547 49),Z6824,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3553,Z7622,Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5597,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1935,(R Z6330 u85 85),Z1935,Z1935⟩,⟨(R Z2881 u24 24),(R (R Z6964 u70 70) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3745,(R Z7720 u94 94),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4754,Z7836,(R u76 Z185 76)⟩,⟨(R Z1314 u18 18),Z5823,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2189,(R (R Z6563 u98 98) u118 118),Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R Z7116 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z480 u12 12),(R Z5134 u48 48),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6026,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2383,(R Z6703 u118 118),Z2383,Z2383⟩,⟨Z3320,(R Z7390 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z690,(R Z5460 u48 48),Z690,Z690⟩,⟨Z1832,Z6150,Z1832,Z1832⟩,⟨(R u113 Z2634 113),(R Z6842 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3614,(R Z7646 u98 98),Z3614,Z3614⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5656 u106 106),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1977,(R Z6424 u104 104),Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3817,(R Z7737 u98 98),Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R Z7742 u98 98),(R u1 Z6 1)⟩,⟨Z978,Z5671,Z978,Z978⟩,⟨Z2016,Z6439,Z2016,Z2016⟩,⟨(R u113 Z2956 113),(R (R Z6995 u70 70) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4767,(R Z7844 u118 118),(R u65 Z233 65)⟩,⟨(R u82 Z1323 82),(R Z5834 u48 48),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2217,(R Z6575 u104 104),Z2217,Z2217⟩,⟨(R u127 Z3162 127),(R Z7123 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z485 u12 12),(R Z5144 u48 48),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1606,(R Z6032 u70 70),Z1606,Z1606⟩,⟨Z2394,(R Z6710 u118 118),Z2394,Z2394⟩,⟨Z3326,(R (R Z7427 u85 85) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z704,(R Z5477 u48 48),Z704,Z704⟩,⟨Z1837,Z6159,Z1837,Z1837⟩,⟨Z2654,(R Z6847 u98 98),Z2654,Z2654⟩,⟨Z3619,(R Z7651 u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3880,(R Z7759 u98 98),(R (R u65 Z34 65) u81 81)⟩,⟨(R u88 Z1162 88),(R (R Z5734 u48 48) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2046,Z6475,Z2046,Z2046⟩,⟨(R u124 Z3006 124),(R (R Z7016 u70 70) u104 104),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u79 Z328 79),Z4868,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1389,Z5890,Z1389,Z1389⟩,⟨(R u124 Z2274 124),Z6620,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3215,Z7147,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z557 79),(R Z5187 u48 48),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6067 u70 70),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2493,(R Z6741 u104 104),Z2493,Z2493⟩,⟨Z3399,(R (R Z7481 u85 85) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z743 79),Z5523,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1893,(R Z6256 u98 98),Z1893,Z1893⟩,⟨(R u49 Z2719 49),Z6874,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3660,(R Z7680 u118 118),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4408 u48 48),(R Z7789 u118 118),(R u1 Z102 1)⟩,⟨Z1260,(R (R Z5770 u48 48) u106 106),Z1260,Z1260⟩,⟨Z2122,(R Z6518 u94 94),Z2122,Z2122⟩,⟨(R u124 Z3101 124),(R Z7057 u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4900 u48 48),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u124 (R u76 Z1439 76) 124),Z5968,(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨Z2329,(R Z6652 u104 104),Z2329,Z2329⟩,⟨(R u127 Z3250 127),Z7167,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z611 76),(R Z5248 u84 84),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1789,(R (R Z6094 u70 70) u118 118),Z1789,Z1789⟩,⟨(R u113 Z2530 113),(R Z6808 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3506,(R Z7594 u98 98),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z761 15),(R Z5562 u48 48),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,(R Z6300 u85 85),Z1923,Z1923⟩,⟨(R u127 Z2834 127),(R Z6900 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3703,(R Z7702 u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z160,Z4612,(R Z7824 u104 104),Z160⟩,⟨Z1292,(R Z5799 u106 106),Z1292,Z1292⟩,⟨Z2146,(R (R Z6544 u98 98) u104 104),Z2146,Z2146⟩,⟨(R u124 Z3120 124),Z7102,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5108 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1507,Z6006,Z1507,Z1507⟩,⟨Z2357,(R Z6683 u118 118),Z2357,Z2357⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7353 u98 98),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5307 u48 48) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1821,(R Z6128 u94 94),Z1821,Z1821⟩,⟨Z2594,(R (R Z6829 u94 94) u98 98),Z2594,Z2594⟩,⟨Z3575,(R Z7632 u118 118),Z3575,Z3575⟩⟩,⟨⟨Z917,Z5607,Z917,Z917⟩,⟨Z1940,(R (R Z6344 u85 85) u118 118),Z1940,Z1940⟩,⟨(R u88 Z2892 88),(R (R Z6972 u70 70) u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3769,(R (R Z7725 u94 94) u118 118),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3842,(R Z7747 u98 98),(R u1 Z12 1)⟩,⟨(R (R Z993 u18 18) u24 24),(R Z5692 u106 106),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R Z2025 u104 104),Z6447,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2984,(R (R (R Z6999 u70 70) u98 98) u118 118),Z2984,Z2984⟩⟩,⟨⟨Z251,(R Z4822 u48 48),Z7850,Z251⟩,⟨(R u82 Z1334 82),(R (R Z5843 u48 48) u106 106),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2229,Z6583,Z2229,Z2229⟩,⟨(R u127 Z3166 127),(R Z7128 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z497 76),(R Z5153 u48 48),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R Z1628 u24 24),(R (R Z6044 u70 70) u85 85),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2398,(R Z6715 u70 70),Z2398,Z2398⟩,⟨Z3353,(R (R (R Z7437 u85 85) u94 94) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z720 u94 94),(R Z5489 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1852,(R Z6164 u118 118),Z1852,Z1852⟩,⟨Z2670,Z6853,Z2670,Z2670⟩,⟨Z3635,Z7657,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R Z7763 u98 98),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5747 u48 48),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2054 u48 48),Z6483,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u63 Z3037 63),(R (R (R Z7020 u70 70) u104 104) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4872 u48 48),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1394,(R Z5915 u98 98),Z1394,Z1394⟩,⟨(R u124 (R u76 Z2278 76) 124),(R Z6632 u104 104),(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z7154 u104 104),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u76 Z599 76),(R Z5222 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1734,(R (R Z6076 u70 70) u104 104),Z1734,Z1734⟩,⟨(R u49 Z2509 49),(R Z6746 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R Z7571 u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z747 79),Z5532,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1900,Z6275,Z1900,Z1900⟩,⟨Z2755,Z6878,Z2755,Z2755⟩,⟨Z3670,(R Z7687 u118 118),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4520,(R Z7798 u104 104),(R u65 Z117 65)⟩,⟨Z1267,(R Z5775 u48 48),Z1267,Z1267⟩,⟨(R Z2133 u106 106),(R Z6524 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3108 124),(R Z7066 u118 118),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u88 Z385 88),(R Z5062 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1468,Z5982,Z1468,Z1468⟩,⟨Z2340,Z6659,Z2340,Z2340⟩,⟨(R u127 Z3254 127),(R Z7295 u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z615 76),(R Z5258 u84 84),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1799,(R Z6099 u70 70),Z1799,Z1799⟩,⟨(R u113 Z2537 113),Z6817,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3519,Z7604,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z788 79),(R Z5577 u48 48),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1928,(R (R Z6310 u85 85) u98 98),Z1928,Z1928⟩,⟨(R u127 Z2846 127),(R Z6929 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3718,(R Z7711 u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4660 u48 48) u106 106),(R (R Z7828 u104 104) u118 118),(R Z167 u12 12)⟩,⟨Z1300,(R Z5807 u48 48),Z1300,Z1300⟩,⟨Z2150,(R Z6551 u98 98),Z2150,Z2150⟩,⟨Z3124,(R Z7108 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),Z5117,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1516,Z6015,Z1516,Z1516⟩,⟨Z2367,Z6691,Z2367,Z2367⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7359 u98 98),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z660 79),Z5431,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1825,Z6136,Z1825,Z1825⟩,⟨(R u49 Z2610 49),(R Z6834 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,(R Z7637 u94 94),Z3589,Z3589⟩⟩,⟨⟨Z935,(R Z5621 u48 48),Z935,Z935⟩,⟨Z1944,Z6404,Z1944,Z1944⟩,⟨(R u49 Z2920 49),(R (R Z6980 u70 70) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3794,(R Z7729 u94 94),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R (R Z7751 u98 98) u104 104),(R u65 Z20 65)⟩,⟨(R Z1046 u22 22),(R Z5710 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2031,(R Z6454 u98 98),Z2031,Z2031⟩,⟨(R Z2989 u60 60),(R Z7004 u70 70),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R Z270 u22 22),Z4840,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1364,(R Z5853 u48 48),Z1364,Z1364⟩,⟨Z2238,Z6591,Z2238,Z2238⟩,⟨Z3195,(R Z7132 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5164,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u88 Z1649 88),(R Z6056 u70 70),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6724 u70 70) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3372,(R (R Z7448 u85 85) u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z728 15),(R Z5495 u48 48),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1865 u98 98) u104 104),Z6242,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u124 Z2684 124),(R Z6864 u104 104),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3642,(R Z7670 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4024 u106 106),(R Z7767 u98 98),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5755,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2095,(R (R Z6494 u94 94) u98 98),Z2095,Z2095⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7026 u70 70),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z349,(R Z4883 u106 106),Z349,Z349⟩,⟨Z1405,Z5943,Z1405,Z1405⟩,⟨(R u124 (R u76 Z2288 76) 124),(R Z6640 u104 104),(R u124 (R u76 Z2288 76) 124),(R u124 (R u76 Z2288 76) 124)⟩,⟨(R u63 Z3235 63),Z7158,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z5228 u84 84) u106 106),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1765,(R Z6082 u70 70),Z1765,Z1765⟩,⟨(R u49 Z2514 49),(R Z6781 u85 85),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3458,(R (R Z7581 u94 94) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z751 79),Z5541,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1907,Z6282,Z1907,Z1907⟩,⟨(R Z2776 u22 22),(R Z6883 u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3686,(R (R Z7691 u94 94) u98 98),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4560,(R Z7810 u118 118),(R u65 Z128 65)⟩,⟨(R Z1282 u81 81),(R Z5785 u48 48),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2138,(R Z6530 u94 94),Z2138,Z2138⟩,⟨(R u124 Z3112 124),(R (R Z7075 u85 85) u104 104),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5069 u48 48) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5988 u94 94),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2344,(R Z6667 u118 118),Z2344,Z2344⟩,⟨(R u127 Z3258 127),(R Z7333 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z5268 u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1812,(R Z6110 u85 85),Z1812,Z1812⟩,⟨(R u49 Z2543 49),Z6821,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3536,(R (R Z7616 u104 104) u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z793 79),Z5588,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1932,(R (R Z6323 u85 85) u104 104),Z1932,Z1932⟩,⟨(R u127 Z2852 127),(R (R (R Z6939 u70 70) u85 85) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3735,(R (R (R Z7716 u94 94) u104 104) u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4696 u48 48),(R (R Z7832 u104 104) u118 118),(R u76 Z178 76)⟩,⟨(R Z1309 u18 18),(R Z5817 u106 106),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2154,(R Z6559 u98 98),Z2154,Z2154⟩,⟨(R u63 Z3128 63),Z7113,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z465,Z5128,Z465,Z465⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6020,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2376,Z6699,Z2376,Z2376⟩,⟨(R u127 Z3300 127),Z7372,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z682,(R Z5450 u48 48),Z682,Z682⟩,⟨Z1829,(R Z6144 u104 104),Z1829,Z1829⟩,⟨(R u113 Z2624 113),(R Z6838 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3595,(R Z7642 u94 94),Z3595,Z3595⟩⟩,⟨⟨Z941,(R Z5649 u48 48),Z941,Z941⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6412 u98 98),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u49 Z2932 49),(R (R Z6987 u70 70) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3813,(R Z7733 u98 98),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R Z7755 u98 98),(R u65 Z25 65)⟩,⟨Z1142,(R Z5721 u48 48),Z1142,Z1142⟩,⟨Z2037,(R Z6466 u104 104),Z2037,Z2037⟩,⟨(R u124 Z2995 124),(R Z7011 u70 70),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u15 Z305 15),Z4859,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1371,(R Z5863 u48 48),Z1371,Z1371⟩,⟨Z2244,Z6599,Z2244,Z2244⟩,⟨Z3199,(R Z7136 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z550 79),(R Z5177 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6062 u70 70) u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6736,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3380,(R (R Z7470 u85 85) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z735 15),(R Z5514 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z6250 u94 94),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R Z2696 u84 84),Z6869,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3651,Z7674,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4244 u84 84),(R Z7778 u104 104),(R u1 Z89 1)⟩,⟨Z1239,Z5760,Z1239,Z1239⟩,⟨Z2107,(R (R Z6506 u94 94) u104 104),Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R Z7031 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z360,(R Z4890 u48 48),Z360,Z360⟩,⟨(R u124 (R u76 Z1430 76) 124),Z5958,(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨Z2319,(R (R Z6647 u104 104) u118 118),Z2319,Z2319⟩,⟨(R u63 Z3244 63),Z7162,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u76 Z607 76),(R Z5237 u84 84),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1783,(R Z6088 u70 70),Z1783,Z1783⟩,⟨(R u113 Z2525 113),(R Z6790 u85 85),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,(R Z7587 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z755 79),(R Z5547 u48 48),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1918,(R Z6288 u118 118),Z1918,Z1918⟩,⟨Z2806,(R Z6893 u70 70),Z2806,Z2806⟩,⟨Z3694,(R (R (R Z7695 u94 94) u98 98) u118 118),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z141,Z4592,(R Z7818 u104 104),Z141⟩,⟨(R Z1287 u81 81),Z5793,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2142,(R Z6535 u98 98),Z2142,Z2142⟩,⟨(R u124 Z3116 124),(R Z7096 u94 94),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u1 Z426 1),Z5103,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1501,Z5994,Z1501,Z1501⟩,⟨Z2353,Z6675,Z2353,Z2353⟩,⟨(R u127 Z3263 127),(R Z7344 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5288 u48 48) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1817,Z6122,Z1817,Z1817⟩,⟨(R u49 Z2549 49),Z6825,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3557,(R Z7625 u118 118),Z3557,Z3557⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5598,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1936,(R Z6336 u85 85),Z1936,Z1936⟩,⟨(R Z2882 u24 24),(R Z6966 u70 70),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3746,(R (R Z7721 u94 94) u118 118),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4756,Z7837,(R Z190 u84 84)⟩,⟨(R u82 Z1316 82),(R Z5824 u48 48),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2191,(R (R Z6564 u98 98) u118 118),Z2191,Z2191⟩,⟨(R u127 Z3151 127),Z7117,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z481 u12 12),Z5137,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6027,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2384,(R Z6704 u118 118),Z2384,Z2384⟩,⟨Z3321,(R Z7397 u118 118),Z3321,Z3321⟩⟩,⟨⟨Z691,Z5464,Z691,Z691⟩,⟨Z1833,Z6152,Z1833,Z1833⟩,⟨(R u113 Z2635 113),(R Z6843 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3615,(R Z7647 u98 98),Z3615,Z3615⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5659 u48 48),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1978,Z6428,Z1978,Z1978⟩,⟨(R u113 Z2947 113),(R (R Z6991 u70 70) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3823,(R Z7738 u98 98),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27912 ok27912)
