import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s28475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 57349) (lf 57349)) (node (lf 10330573028832560988180) (lf 7527091316375616405520) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825639465) (lf 117659958689846) (lf 3825639465) (lf 3825639465)) (node (lf 1827019) (lf 11140726822) (lf 1827019) (lf 1827019))) (node (node (lf 7305658333200028598407) (lf 3473723) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517145063557) (lf 7526983236581629083676) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115943859833552900) (lf 10403102742) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 9076626836764408348708) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093893) (lf 3309943) (lf 112710479093893) (lf 112710479093893)) (node (lf 11611234443) (lf 95668115193886) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 118756383326216) (lf 15772262603) (lf 15772262603)) (lf 1941613)) (node (node (lf 46732801155093) (lf 1080971125167358006) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 8264925065921484406828) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 1153040261258608652) (lf 65426915254295) (lf 65426915254295)) (lf 2023543))) (node (node (node (lf 1204363) (lf 3391773) (lf 1204363) (lf 1204363)) (node (lf 972878684850651272) (lf 8855446040869469945872) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 499763) (lf 1008918473160163404) (lf 499763) (lf 499763)) (node (lf 1810637) (lf 127556503011396) (lf 1810637) (lf 1810637))) (node (node (lf 110512261111943) (lf 3457353) (lf 110512261111943) (lf 110512261111943)) (node (lf 100617059377319) (lf 7527055294175667142684) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490512007) (lf 15570526312) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 9002983975657512042532) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448974183116652550) (lf 9663963152) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11611234445) (lf 112160789856286) (lf 11611234445) (lf 11611234445)) (node (lf 130306960629957) (lf 8707691939896383438856) (lf 130306960629957) (lf 130306960629957)) (lf 16175177901)) (node (node (lf 810731505810817156) (lf 14362001475) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 99517816152213) (lf 963864884029325356) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068487) (lf 7305649321597894688782) (lf 135804653068487) (lf 135804653068487)) (lf 7986815033))) (node (node (node (lf 4630814725) (lf 3326245) (lf 4630814725) (lf 4630814725)) (node (lf 120956816408724) (lf 774702704428941336) (lf 120956816408724) (lf 120956816408724)) (node (lf 4094009373) (lf 131955757547606) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 127557845188696) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3359067) (lf 1006739467) (lf 1006739467)) (node (lf 57727112241161) (lf 918820091528314908) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852101) (lf 140748495216676) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 1044936275599687736) (lf 16577847527) (lf 16577847527))) (node (node (lf 6420178585566483398790) (lf 10469531676) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819226791) (lf 95668786282536) (lf 12819226791) (lf 12819226791)) (node (lf 130856783495310) (lf 6789068428839538032652) (lf 130856783495310) (lf 130856783495310)) (lf 1080995317913796782)) (node (node (lf 84023517546404981246148614) (lf 83572547584016) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508519) (lf 8855355985369596788782) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288981) (lf 972858889278717972) (lf 6510288981) (lf 6510288981)) (lf 17181802716))) (node (node (node (lf 1543626759) (lf 3408175) (lf 1543626759) (lf 1543626759)) (node (lf 303139) (lf 7896125281440327368728) (lf 303139) (lf 303139)) (node (lf 565315) (lf 140747891343368) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 6789149506826970382372) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217707533) (lf 3309929) (lf 42334217707533) (lf 42334217707533)) (node (lf 128104447402121) (lf 7379454321087469649950) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147913) (lf 1098997066737025112) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388457) (lf 1099005860212703312) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1543675923) (lf 1008913530189774888) (lf 1543675923) (lf 1543675923)) (node (lf 1417385) (lf 7896125290236420390952) (lf 1417385) (lf 1417385)) (node (lf 7718215763) (lf 6125057699778824273932) (lf 7718215763) (lf 7718215763)) (lf 17248952557)) (node (node (lf 6715326495144419672198) (lf 7379454313390888255504) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 918833285667848244) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159866572952) (lf 8781388851895389683734) (lf 123159866572952) (lf 123159866572952)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3178773) (lf 155659) (lf 155659)) (node (lf 101715094462613) (lf 900799095949033488) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639157) (lf 918844280784126024) (lf 12416639157) (lf 12416639157)) (node (lf 1663131) (lf 17181229094) (lf 1663131) (lf 1663131))) (node (node (lf 22541666230281) (lf 3178821) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526040113757855906) (lf 8855148809891132719132) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 918844288368394372) (lf 1107970730551590934) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693605) (lf 8560172045895129923620) (lf 7315693605) (lf 7315693605))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15771984011) (lf 7896017198347805163550) (lf 15771984011) (lf 15771984011)) (node (lf 1679437) (lf 17180983304) (lf 1679437) (lf 1679437)) (lf 62129722662957)) (node (node (lf 83418980840614172431630340) (lf 13423370312) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339638579237) (lf 8855247897879028072492) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 91268994875406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986667575))) (node (node (node (lf 1597587) (lf 3522845) (lf 1597587) (lf 1597587)) (node (lf 1286299) (lf 8264843990133075312664) (lf 1286299) (lf 1286299)) (node (lf 516139) (lf 8855401037858544992332) (lf 516139) (lf 516139)) (node (lf 6510338135) (lf 13288210502) (lf 6510338135) (lf 6510338135))) (node (node (lf 110512261111941) (lf 3490125) (lf 110512261111941) (lf 110512261111941)) (node (lf 127005875364007) (lf 95667980976156) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 16509747227) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 9076843009546522525732) (lf 7047274567) (lf 7047274567))) (node (node (lf 96216999387271) (lf 900803493190197272) (lf 96216999387271) (lf 96216999387271)) (node (lf 15906218149) (lf 8855401012569777553438) (lf 15906218149) (lf 15906218149)) (node (lf 990904631520952460) (lf 7969876220142187741192) (lf 990904631520952460) (lf 990904631520952460)) (lf 8855504637150434525356)) (node (node (lf 17044108140563) (lf 15033172035) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702591025317) (lf 8265105209906579554348) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 90169885884436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7852466233))) (node (node (node (lf 13221568645) (lf 3260711) (lf 13221568645) (lf 13221568645)) (node (lf 34636696838159) (lf 783709903683698712) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 698139315229851656) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401323098192) (lf 135254426697816) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11476787339) (lf 3375457) (lf 11476787339) (lf 11476787339)) (node (lf 57728185999369) (lf 112160655638556) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166948361) (lf 1044936279022436408) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 9003056044246666379320) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361898505) (lf 900806791725080606) (lf 44531361898505) (lf 44531361898505)) (node (lf 96218744414351) (lf 98967321215016) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388905489) (lf 90169349013516) (lf 44535388905489) (lf 44535388905489)) (lf 62129856913489)) (node (node (lf 118207768879251) (lf 7379400270195359711248) (lf 118207768879251) (lf 118207768879251)) (node (lf 93694038668630720082395158) (lf 1080959575597416494) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288969) (lf 101165136543766) (lf 6510288969) (lf 6510288969)) (lf 2105569))) (node (node (node (lf 4764917767) (lf 3391797) (lf 4764917767) (lf 4764917767)) (node (lf 1400995) (lf 1008889885857841176) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 1107970729880502284) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 8560036937906308562980) (lf 1876163) (lf 1876163))) (node (node (lf 81000833945388945089052676) (lf 3244397) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716168319113) (lf 8264898036627138740254) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906121) (lf 5460866824533992112136) (lf 128107668906121) (lf 128107668906121)) (lf 8855486620552901755048)) (node (node (lf 14161191059) (lf 13087604776) (lf 14161191059) (lf 14161191059)) (node (lf 16174653585) (lf 963862685006069800) (lf 16174653585) (lf 16174653585)) (node (lf 64327403610181) (lf 7969732107153134878732) (lf 64327403610181) (lf 64327403610181)) (lf 111830139851395719213236274)) (node (node (lf 7896026205551489900678) (lf 6420241635954756255760) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651925142) (lf 1008905279020630068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007709) (lf 107763145932836) (lf 1007709) (lf 1007709)) (lf 3260681)))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 1138821) (lf 1138821)) (node (lf 101715094446217) (lf 109960827043856) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 1008916274136907848) (lf 12416639129) (lf 12416639129)) (node (lf 6510321741) (lf 127555697705016) (lf 6510321741) (lf 6510321741))) (node (node (lf 79791760533807327459983364) (lf 3293509) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 8855193845887406506012) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 12349300792) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 8707755005684329529380) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 59927477723173) (lf 8264961087021922041886) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928551661581) (lf 8560027915313891016712) (lf 59928551661581) (lf 59928551661581)) (lf 13429734148749316948012)) (node (node (lf 99516339626131) (lf 13691805772) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864341) (lf 8855256905078282829868) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748119) (lf 118756785979406) (lf 119311441748119) (lf 119311441748119)) (lf 135805928259798))) (node (node (node (lf 1409359877) (lf 3473695) (lf 1409359877) (lf 1409359877)) (node (lf 1286173) (lf 8264852997332330070040) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 1008923970718318676) (lf 1564851) (lf 1564851)) (node (lf 1843423) (lf 17181491270) (lf 1843423) (lf 1843423))) (node (node (lf 110512261243017) (lf 3391829) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322021408760414342) (lf 8855247889082935050268) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259987013) (lf 2097275) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 1153056755543883812) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745239183) (lf 10201096216) (lf 11745239183) (lf 11745239183)) (node (lf 1433647) (lf 6715389554328785485864) (lf 1433647) (lf 1433647)) (node (lf 1062970472097415308) (lf 972852292208951304) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1648379043718709350)) (node (node (lf 30238650343447) (lf 5756068777307456864272) (lf 30238650343447) (lf 30238650343447)) (node (lf 1098979476296319140) (lf 131952938975276) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777753) (lf 129752305074196) (lf 1777753) (lf 1777753)) (lf 1693418338057388088))) (node (node (node (lf 11074183301) (lf 3424553) (lf 11074183301) (lf 11074183301)) (node (lf 10551960982613777399822) (lf 7896017195049270280216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819292335) (lf 738675560167014408) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668572) (lf 135255500439656) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 15944059559947) (lf 3490145) (lf 15944059559947) (lf 15944059559947)) (node (lf 11342766245) (lf 10469670940) (lf 11342766245) (lf 11342766245)) (node (lf 57729796874249) (lf 1098986071620747332) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274537) (lf 7969885260326791331908) (lf 7047274537) (lf 7047274537))) (node (node (lf 1225023080250851336) (lf 10603487262) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 131403384938639) (lf 8855256902879259574312) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192777) (lf 108861046964236) (lf 62128917192777) (lf 62128917192777)) (lf 1657386792527921232)) (node (node (lf 100615582834823) (lf 85771570872336) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957927) (lf 8855446057362144362542) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509769) (lf 127553416003606) (lf 123709622509769) (lf 123709622509769)) (lf 3195139))) (node (node (node (lf 11208302727) (lf 3408183) (lf 11208302727) (lf 11208302727)) (node (lf 55528894308389) (lf 117657945423896) (lf 55528894308389) (lf 55528894308389)) (node (lf 1613893) (lf 882790748645785614) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1153012775078117412) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049483) (lf 3285391) (lf 95118293049483) (lf 95118293049483)) (node (lf 15637881001) (lf 774706002963824670) (lf 15637881001) (lf 15637881001)) (node (lf 8560262138234951729288) (lf 5534662808028219293704) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1925227)) (node (node (lf 7748434236364146507923) (lf 918829992434565166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080959579624636560) (lf 8265105207707556298792) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 102762089264516544363790356) (lf 9002749775282748817420) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880243)) (node (node (lf 31337759301653) (lf 783705505637187600) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 117659824472116) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 127554355527716) (lf 680011) (lf 680011)) (lf 3244301)))) (node (node (node (node (lf 1138823) (lf 3408153) (lf 1138823) (lf 1138823)) (node (lf 828746454143238280) (lf 1008885487811330064) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101716973658265) (lf 8855401035659521736776) (lf 101716973658265) (lf 101716973658265)) (node (lf 6241755165) (lf 135252279214136) (lf 6241755165) (lf 6241755165))) (node (node (lf 79791760605869320014209028) (lf 3227975) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 88858040197222780681601030) (lf 7895981168451274506268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 13288562758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 1153030367264423972) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603766799) (lf 684626312694005776) (lf 25840603766799) (lf 25840603766799)) (node (lf 11068532857727317475340) (lf 8855337962174994251806) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947084) (lf 8707610875103090622472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906726093)) (node (node (lf 99516339626117) (lf 688195) (lf 99516339626117) (lf 99516339626117)) (node (lf 93091568025198314593337364) (lf 7896125292435443646508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 17181032462) (lf 119311441649815) (lf 119311441649815)) (lf 135805122822326))) (node (node (node (lf 2483134469) (lf 3195173) (lf 2483134469) (lf 2483134469)) (node (lf 10478164998020038606860) (lf 7895963151853741735960) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 15033172052) (lf 1466523) (lf 1466523)) (node (lf 1826975) (lf 15972810832) (lf 1826975) (lf 1826975))) (node (node (lf 7379454317793297612932) (lf 3539285) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 22542605918217) (lf 100066027552796) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 891802896575283236) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 1153022670817132582) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 918823944650850332) (lf 96217938911367) (lf 96217938911367)) (node (lf 11142328850567594852366) (lf 7527055300772736909352) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130856783528134) (lf 1153049057083326472) (lf 130856783528134) (lf 130856783528134)) (lf 16175194343)) (node (node (lf 47830836371475) (lf 684626313834856464) (lf 47830836371475) (lf 47830836371475)) (node (lf 1499191) (lf 7527172397661583638574) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 6789140490831622602772) (lf 6510288983) (lf 6510288983)) (lf 17248985325))) (node (node (node (lf 1006706695) (lf 3440941) (lf 1006706695) (lf 1006706695)) (node (lf 999886538786652302) (lf 100065759117336) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17248542905) (lf 972862740790706184) (lf 17248542905) (lf 17248542905)) (node (lf 876645) (lf 135255903092846) (lf 876645) (lf 876645))) (node (node (lf 15944059559941) (lf 3309923) (lf 15944059559941) (lf 15944059559941)) (node (lf 11342766217) (lf 123155772080156) (lf 11342766217) (lf 11342766217)) (node (lf 128106595147973) (lf 135247849717787) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047028777) (lf 8560262135479863541828) (lf 7047028777) (lf 7047028777))) (node (node (lf 9731956873) (lf 774711505823563816) (lf 9731956873) (lf 9731956873)) (node (lf 1433769) (lf 7896107275837910876200) (lf 1433769) (lf 1433769)) (node (lf 12396716465226405969936) (lf 129751768203276) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 141303419363561)) (node (node (lf 118208171532435) (lf 7526983229984559317008) (lf 118208171532435) (lf 118208171532435)) (node (lf 135802102669463) (lf 100067638165556) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159866687688) (lf 7231862349700968775702) (lf 123159866687688) (lf 123159866687688)) (lf 3293443))) (node (node (node (lf 13355835527) (lf 3178809) (lf 13355835527) (lf 13355835527)) (node (lf 88255274378863047984037892) (lf 6346391615862070296604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943860034904130) (lf 10403086356) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 8560118002699601379364) (lf 1925283) (lf 1925283))) (node (node (lf 95118293082253) (lf 3506545) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 94568603549726) (lf 1400875) (lf 1400875)) (node (lf 7181279307) (lf 101164197019656) (lf 7181279307) (lf 7181279307)) (lf 15906726059)) (node (node (lf 46731190509587) (lf 12080021539) (lf 46731190509587) (lf 46731190509587)) (node (lf 7717969971) (lf 123156577386536) (lf 7717969971) (lf 7717969971)) (node (lf 1761367) (lf 882782498147827724) (lf 1761367) (lf 1761367)) (lf 7852433461)) (node (node (lf 31337759285257) (lf 810727103401459728) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772715033) (lf 8855355989767643299894) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810643) (lf 135250937036836) (lf 1810643) (lf 1810643)) (lf 3244303))))) (node (node (node (node (node (lf 90117) (lf 3522833) (lf 90117) (lf 90117)) (node (lf 10330573028832560988168) (lf 8264961079325340647440) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 3825639449) (lf 8855446061760190873654) (lf 3825639449) (lf 3825639449)) (node (lf 1826971) (lf 118758396592166) (lf 1826971) (lf 1826971))) (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (node (lf 99517413499013) (lf 711654508668895260) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840344261) (lf 738675561106538518) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1153022670682914852) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835717) (lf 3342711) (lf 112711552835717) (lf 112711552835717)) (node (lf 15772000427) (lf 7379508364282998194206) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 127552476479496) (lf 13758980235) (lf 13758980235)) (lf 62129722712141)) (node (node (lf 46731190509573) (lf 12214362166) (lf 46731190509573) (lf 46731190509573)) (node (lf 16308953267) (lf 95669054717996) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 6789077437138304417806) (lf 65426780905495) (lf 65426780905495)) (lf 7986896983))) (node (node (node (lf 1335435) (lf 3440925) (lf 1335435) (lf 1335435)) (node (lf 237595) (lf 123154966773776) (lf 237595) (lf 237595)) (node (lf 499755) (lf 1080976068271833164) (lf 499755) (lf 499755)) (node (lf 14832738461) (lf 129755526299716) (lf 14832738461) (lf 14832738461))) (node (node (lf 84122371432581) (lf 3293515) (lf 84122371432581) (lf 84122371432581)) (node (lf 100616656707719) (lf 783712102706954268) (lf 100616656707719) (lf 100616656707719)) (node (lf 118210990497927) (lf 15838961772) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 9076770951952484466724) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961448981879765196806) (lf 10939924496) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 15906218155) (lf 963857187447930910) (lf 15906218155) (lf 15906218155)) (node (lf 130305886822541) (lf 1153022668803866632) (lf 130305886822541) (lf 130305886822541)) (lf 15906676941)) (node (node (lf 810733704834072708) (lf 14362894422) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702322573477) (lf 1008900880974118956) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 7969732108252646506510) (lf 135804116066455) (lf 135804116066455)) (lf 7986683961))) (node (node (node (lf 9463472261) (lf 3162407) (lf 9463472261) (lf 9463472261)) (node (lf 120956816408716) (lf 7895981166252251250712) (lf 120956816408716) (lf 120956816408716)) (node (lf 1564735) (lf 131956428636256) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 129756868477016) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9597722763) (lf 3391835) (lf 9597722763) (lf 9597722763)) (node (lf 31338833158153) (lf 7896125283639350624284) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 828753601303609382) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 1098979471933440056) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 13087506460) (lf 1187857) (lf 1187857)) (node (lf 11745419407) (lf 7379508369780556333096) (lf 11745419407) (lf 11745419407)) (node (lf 1071978770662473870) (lf 7969660049559096819724) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1974385)) (node (node (lf 84023517546408279781031942) (lf 5829873768000938803216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 65424767508503) (lf 112161863598126) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332377) (lf 9002983966861419020308) (lf 53332287332377) (lf 53332287332377)) (lf 16376496348))) (node (node (node (lf 2617368583) (lf 3457327) (lf 2617368583) (lf 2617368583)) (node (lf 319523) (lf 8855355973274968883224) (lf 319523) (lf 319523)) (node (lf 581699) (lf 10403020812) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 7231871364596804927524) (lf 1892581) (lf 1892581))) (node (node (lf 24740957888517) (lf 3342697) (lf 24740957888517) (lf 24740957888517)) (node (lf 12416524453) (lf 7527028273677414498334) (lf 12416524453) (lf 12416524453)) (node (lf 128107668906181) (lf 1108013062084804712) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 1153055660864077932) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 82814444134824463330082835) (lf 1080971124227833896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16174653609) (lf 8265060171711282511912) (lf 16174653609) (lf 16174653609)) (node (lf 5704933395) (lf 6789140486433576091660) (lf 5704933395) (lf 5704933395)) (lf 17248952553)) (node (node (lf 7895918115861830975622) (lf 7527028265980833103888) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 8265060178308352278580) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 9076536757075279380502) (lf 778333) (lf 778333)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3277077) (lf 548883) (lf 548883)) (node (lf 119307280507029) (lf 7896107262643771342864) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107974313) (lf 8855355999663247949896) (lf 101717107974313) (lf 101717107974313)) (node (lf 999920077649821850) (lf 108863999754296) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 40133852274697) (lf 3195205) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412490009117514285188) (lf 86871887822876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 11007123492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 9076680879959936892964) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046280383705464964) (lf 3506553) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8633859947400709554314) (lf 8264952079822667284510) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162629) (lf 6125057697579801018376) (lf 59928820162629) (lf 59928820162629)) (lf 62129722466349)) (node (node (lf 83418980840616371656237060) (lf 1080976073842098252) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 29140480991253) (lf 98967589650476) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215052822) (lf 101164599672846) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 13798700558169410289718))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1302683) (lf 85772107743256) (lf 1302683) (lf 1302683)) (node (lf 1007679) (lf 117661435084876) (lf 1007679) (lf 1007679)) (node (lf 6510338079) (lf 118760544075846) (lf 6510338079) (lf 6510338079))) (node (node (lf 92919001391241) (lf 3178833) (lf 92919001391241) (lf 92919001391241)) (node (lf 6715398561535624495238) (lf 7379508363183486566428) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1646665) (lf 16510050422) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 1153049058962374692) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956871) (lf 83568521404440) (lf 9731956871) (lf 9731956871)) (node (lf 15906218125) (lf 117658348077086) (lf 15906218125) (lf 15906218125)) (node (lf 1062962225558880396) (lf 8560172030501967134728) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1957999)) (node (node (lf 30238247673875) (lf 15033983072) (lf 30238247673875) (lf 30238247673875)) (node (lf 134702591025301) (lf 117659287601196) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 101165002326036) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 7047159865))) (node (node (node (lf 10000375941) (lf 3309863) (lf 10000375941) (lf 10000375941)) (node (lf 10551816850382935736334) (lf 7895990173451506008088) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564855) (lf 698140414741495816) (lf 1564855) (lf 1564855)) (node (lf 1153045214564942040) (lf 17181638744) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13624270987) (lf 3408225) (lf 13624270987) (lf 13624270987)) (node (lf 10920940896786378440740) (lf 963856087936303132) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729259970569) (lf 1071957876786708536) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1153049060304551992) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 918823944785068062) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384971431) (lf 7379517376979811090472) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192781) (lf 91268860657676) (lf 62128917192781) (lf 62128917192781)) (lf 62129722695761)) (node (node (lf 87421443301511) (lf 7526974222785304559632) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407855638) (lf 11677630510) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287234073) (lf 108861718052886) (lf 53332287234073) (lf 53332287234073)) (lf 17248952545))) (node (node (node (lf 4765048839) (lf 3424565) (lf 4765048839) (lf 4765048839)) (node (lf 1466531) (lf 10201235480) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 698139315632504846) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 8781397866791225835556) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017446539126980612) (lf 3309933) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128105521160357) (lf 8855193846986918133790) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044953874296258756) (lf 76974940848136) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1049465172316979368)) (node (node (lf 12013723795) (lf 918828892922937388) (lf 12013723795) (lf 12013723795)) (node (lf 1384593) (lf 1008898681950863400) (lf 1384593) (lf 1384593)) (node (lf 48933972254741) (lf 8560027917512914272268) (lf 48933972254741) (lf 48933972254741)) (lf 16577896691)) (node (node (lf 7896026205551422750854) (lf 6715389541134645952528) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 1080962874132299828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 108862657576996) (lf 778323) (lf 778323)) (lf 3293449)))) (node (node (node (node (lf 1204357) (lf 3293463) (lf 1204357) (lf 1204357)) (node (lf 119307280490633) (lf 8265060158517142978576) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107875993) (lf 1080973869248577608) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321693) (lf 129754720993336) (lf 6510321693) (lf 6510321693))) (node (node (lf 79791760605864921497911300) (lf 3342661) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 92369446043676) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736550504451858498) (lf 12349038648) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443580645) (lf 8781541981979301953572) (lf 16443580645) (lf 16443580645))) (node (node (lf 17043571204107) (lf 3416479) (lf 17043571204107) (lf 17043571204107)) (node (lf 59926403915789) (lf 100066161770526) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 1153011673687425032) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13429720636300764741676)) (node (node (lf 86321931657349) (lf 117653516222499) (lf 86321931657349) (lf 86321931657349)) (node (lf 64324987297813) (lf 100067101294636) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 127552879132686) (lf 122610110881991) (lf 122610110881991)) (lf 135805928259766))) (node (node (node (lf 2483101701) (lf 3490079) (lf 2483101701) (lf 2483101701)) (node (lf 10478020865789331144716) (lf 86871619387416) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564843) (lf 1080981565829988436) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 14496235600) (lf 15101321375) (lf 15101321375))) (node (node (lf 6198790635083801870468) (lf 3424597) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 98966515908636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 747687708499165220) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 8560118003799113007142) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911371) (lf 13087473688) (lf 96217938911371) (lf 96217938911371)) (node (lf 61027123585063) (lf 7895981175048344272936) (lf 61027123585063) (lf 61027123585063)) (node (lf 13624729743) (lf 1044909887320621064) (lf 13624729743) (lf 13624729743)) (lf 13503521126143666995246)) (node (node (lf 47830836387863) (lf 6641512492847125954576) (lf 47830836387863) (lf 47830836387863)) (node (lf 1098979476296319124) (lf 98967723868206) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287348821) (lf 135249863294996) (lf 53332287348821) (lf 53332287348821)) (lf 1693417238545760312))) (node (node (node (lf 13221666949) (lf 3457321) (lf 13221666949) (lf 13221666949)) (node (lf 86441664369572064459407374) (lf 8264952076524132401176) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 747682759421771784) (lf 12819292319) (lf 12819292319)) (node (lf 140752589668568) (lf 17181769832) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 24740152582155) (lf 3514795) (lf 24740152582155) (lf 24740152582155)) (node (lf 101716168335525) (lf 8855401011470265925660) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745161) (lf 1107993270875504708) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161893) (lf 8560181070686570725444) (lf 7584161893) (lf 7584161893))) (node (node (lf 1225023080250834952) (lf 10940039198) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8781505959233624260750) (lf 100066832859176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750363153) (lf 9395896332) (lf 53331750363153) (lf 53331750363153)) (lf 132507192107241)) (node (node (lf 118207768879239) (lf 6346391609265000529936) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015777091751) (lf 123156980039726) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509721) (lf 135249997512726) (lf 123709622509721) (lf 123709622509721)) (lf 3219847))) (node (node (node (lf 13355786375) (lf 3424567) (lf 13355786375) (lf 13355786375)) (node (lf 29140078338053) (lf 123155503644696) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734412161093) (lf 972862741193359374) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 7231952429390097743908) (lf 1892515) (lf 1892515))) (node (node (lf 112710479093899) (lf 3342703) (lf 112710479093899) (lf 112710479093899)) (node (lf 15637749897) (lf 7895981169550786134046) (lf 15637749897) (lf 15637749897)) (node (lf 1044953874296258696) (lf 78074452492296) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7449976939)) (node (node (lf 1220629) (lf 1080971124630487086) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 8855401018067335692328) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 9076536751577721241612) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16309182643)) (node (node (lf 48929945346069) (lf 95667175669776) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772813353) (lf 8855446060660679245876) (lf 31339772813353) (lf 31339772813353)) (node (lf 1007699) (lf 129753378816036) (lf 1007699) (lf 1007699)) (lf 3293453)))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 1204359) (lf 1204359)) (node (lf 972861642219094152) (lf 1080943082922999824) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12416524441) (lf 123158724870216) (lf 12416524441) (lf 12416524441)) (node (lf 15101305037) (lf 17181376568) (lf 15101305037) (lf 15101305037))) (node (node (lf 84122371432583) (lf 3260743) (lf 84122371432583) (lf 84122371432583)) (node (lf 88859811084653856798556166) (lf 8264916049926136627228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 1269840) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676933) (lf 8560262117887677497380) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603750411) (lf 918823943845543952) (lf 25840603750411) (lf 25840603750411)) (node (lf 11068532865973856059404) (lf 109961766567966) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114897932) (lf 1153012773199069192) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15906726061)) (node (node (lf 6641530511650192507012) (lf 1597524) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593222676) (lf 8265060173910305767468) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415255) (lf 6125057700878335901710) (lf 135804250415255) (lf 135804250415255)) (lf 7986913369))) (node (node (node (lf 4630618117) (lf 3227941) (lf 4630618117) (lf 4630618117)) (node (lf 85837127663780156267462668) (lf 8264898033328603856920) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 104465551409306) (lf 16107044948) (lf 104465551409306) (lf 104465551409306)) (node (lf 1843297) (lf 16375513168) (lf 1843297) (lf 1843297))) (node (node (lf 7379454317793767399558) (lf 3359063) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727112241189) (lf 7527172387765978988572) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745223) (lf 972867689868099620) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 8707908129171172032550) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480967) (lf 918841536836894748) (lf 10671480967) (lf 10671480967)) (node (lf 11745452199) (lf 783718699776720936) (lf 11745452199) (lf 11745452199)) (node (lf 122059348295822) (lf 78074720927756) (lf 122059348295822) (lf 122059348295822)) (lf 16175194287)) (node (node (lf 30238650327047) (lf 7895891089861657165840) (lf 30238650327047) (lf 30238650327047)) (node (lf 31339772796967) (lf 7896107279136445759534) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348761) (lf 7231862348601457147924) (lf 53332287348761) (lf 53332287348761)) (lf 17248985309))) (node (node (node (lf 1543577607) (lf 3457325) (lf 1543577607) (lf 1543577607)) (node (lf 999903581552459926) (lf 7896107267041817853976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2105535) (lf 1044920334828765192) (lf 2105535) (lf 2105535)) (node (lf 827427) (lf 17181818990) (lf 827427) (lf 827427))) (node (node (lf 24740152582149) (lf 3342691) (lf 24740152582149) (lf 24740152582149)) (node (lf 15637749927) (lf 131951865233436) (lf 15637749927) (lf 15637749927)) (node (lf 110514274869385) (lf 135248185573456) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 972886377069412422) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731940489) (lf 783718705078321192) (lf 9731940489) (lf 9731940489)) (node (lf 1433745) (lf 8265042157312772997160) (lf 1433745) (lf 1433745)) (node (lf 12396716473473078722576) (lf 130851279847436) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16175194345)) (node (node (lf 100615985488007) (lf 711647911599128592) (lf 100615985488007) (lf 100615985488007)) (node (lf 100617327796375) (lf 900818887158333492) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687640) (lf 7305649325995941199894) (lf 123159866687640) (lf 123159866687640)) (lf 3326211))) (node (node (node (lf 11208417415) (lf 3359035) (lf 11208417415) (lf 11208417415)) (node (lf 88255274414891845003001860) (lf 6641539521041959993372) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926090784102505085681668) (lf 972862741596012564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 8707691955289546227748) (lf 1990851) (lf 1990851))) (node (node (lf 112710479126669) (lf 3506547) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154485291) (lf 783713202218582046) (lf 3154485291) (lf 3154485291)) (node (lf 5167996939) (lf 107761266884616) (lf 5167996939) (lf 5167996939)) (lf 16040943819)) (node (node (lf 46732801122323) (lf 12080144436) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282405043) (lf 131952670539816) (lf 12282405043) (lf 12282405043)) (node (lf 48934106587207) (lf 1153029266142167052) (lf 48934106587207) (lf 48934106587207)) (lf 16443662517)) (node (node (lf 48929945329673) (lf 8264952072126085890064) (lf 48929945329673) (lf 48929945329673)) (node (lf 3825655849) (lf 112162400469046) (lf 3825655849) (lf 3825655849)) (node (lf 1810635) (lf 17181212708) (lf 1810635) (lf 1810635)) (lf 3375377))))) (node (node (node (node (node (lf 155653) (lf 3391763) (lf 155653) (lf 155653)) (node (lf 10330573028832560971784) (lf 100065222246416) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825541145) (lf 123157516910646) (lf 3825541145) (lf 3825541145)) (node (lf 1728715) (lf 127554489745446) (lf 1728715) (lf 1728715))) (node (node (lf 13745036271623) (lf 3350935) (lf 13745036271623) (lf 13745036271623)) (node (lf 125906229502117) (lf 7895918118056491204636) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 972862741730230294) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 7305793448880598712356) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552966797) (lf 3408249) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452171) (lf 7527082316872943042590) (lf 11745452171) (lf 11745452171)) (node (lf 1925323) (lf 129751499767816) (lf 1925323) (lf 1925323)) (lf 62129722712109)) (node (node (lf 46732801187861) (lf 13087719478) (lf 46732801187861) (lf 46732801187861)) (node (lf 8929043885775664726162) (lf 7527082324569524437036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151174) (lf 8559964868217642598414) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986896951))) (node (node (node (lf 1597579) (lf 3473693) (lf 1597579) (lf 1597579)) (node (lf 253979) (lf 131951059927056) (lf 253979) (lf 253979)) (node (lf 1007677) (lf 13690896460) (lf 1007677) (lf 1007677)) (node (lf 1810589) (lf 135253084520516) (lf 1810589) (lf 1810589))) (node (node (lf 92919001325701) (lf 3391821) (lf 92919001325701) (lf 92919001325701)) (node (lf 127005875314855) (lf 8264925057125391384604) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503909063) (lf 15973179502) (lf 15503909063) (lf 15503909063)) (node (lf 7449944167) (lf 8781695104366632828964) (lf 7449944167) (lf 7449944167))) (node (node (lf 96216999387275) (lf 9664225296) (lf 96216999387275) (lf 96216999387275)) (node (lf 130303739125901) (lf 1080950779504394270) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629901) (lf 7305793433487435923464) (lf 130306960629901) (lf 130306960629901)) (lf 15906676909)) (node (node (lf 810733705035423876) (lf 15033172003) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 134702322573461) (lf 1080958476085788716) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 8560027918612425900046) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7852597337))) (node (node (node (lf 10000343173) (lf 3211559) (lf 10000343173) (lf 10000343173)) (node (lf 990878240020267148) (lf 8264916047727113371672) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309039) (lf 698134917183275016) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 130856380121176) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 11476770955) (lf 3440987) (lf 11476770955) (lf 11476770955)) (node (lf 57728185999397) (lf 8265060165114212745244) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 1044926383417786406) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1153040264211398712) (lf 16040911015) (lf 16040911015))) (node (node (lf 9346855575561) (lf 756694358199435294) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040452263) (lf 7896017203845363302440) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 8559955859918876213260) (lf 53331750395977) (lf 53331750395977)) (lf 62129856946281)) (node (node (lf 87421443301523) (lf 6420169578360718196752) (lf 87421443301523) (lf 87421443301523)) (node (lf 30239992635415) (lf 963865983540953134) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385289) (lf 1153051256911921172) (lf 5973385289) (lf 5973385289)) (lf 17248952545))) (node (node (node (lf 4764852231) (lf 3506479) (lf 4764852231) (lf 4764852231)) (node (lf 1351843) (lf 112160387203096) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 972862741059141644) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 7305658340891777351716) (lf 1925349) (lf 1925349))) (node (node (lf 42333143932933) (lf 3359083) (lf 42333143932933) (lf 42333143932933)) (node (lf 11342749833) (lf 756691604454309918) (lf 11342749833) (lf 11342749833)) (node (lf 119310502109321) (lf 1099009161364930670) (lf 119310502109321) (lf 119310502109321)) (lf 1080992019110461640)) (node (node (lf 10134659219) (lf 11274616867) (lf 10134659219) (lf 10134659219)) (node (lf 1417361) (lf 8855355982071061905448) (lf 1417361) (lf 1417361)) (node (lf 14430134419) (lf 7231862344203410636812) (lf 14430134419) (lf 14430134419)) (lf 1990771)) (node (node (lf 7896026205551489900690) (lf 8264898028930557345808) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 7010591510958326464662) (lf 112162266251316) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 91270471270436) (lf 761939) (lf 761939)) (lf 3178761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101715094462601) (lf 8265042144118633463824) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107974297) (lf 112163608428616) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 12348686392) (lf 1810525) (lf 1810525))) (node (node (lf 40134926016521) (lf 3227973) (lf 40134926016521) (lf 40134926016521)) (node (lf 8412526037914533249156) (lf 6715371533333206204444) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 11141341222) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564517) (lf 7969885242734605287460) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046286980976582794) (lf 3539321) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1417261) (lf 8855247890182446678046) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 6789140484234552836104) (lf 44535388872717) (lf 44535388872717)) (lf 13429734148749317144652)) (node (node (lf 86321931657363) (lf 13690830883) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638464533) (lf 7527091331768779194412) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 108861181181966) (lf 119311441748167) (lf 119311441748167)) (lf 135805995245751))) (node (node (node (lf 1089541) (lf 3408159) (lf 1089541) (lf 1089541)) (node (lf 1269907) (lf 711652309645639704) (lf 1269907) (lf 1269907)) (node (lf 417835) (lf 123158993305676) (lf 417835) (lf 417835)) (node (lf 6376054815) (lf 127556637229126) (lf 6376054815) (lf 6376054815))) (node (node (lf 110511187435657) (lf 3211601) (lf 110511187435657) (lf 110511187435657)) (node (lf 8486322024707362447522) (lf 810733700471226396) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453701) (lf 16509788278) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986864231) (lf 9076861023945032040484) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938927759) (lf 963877532842246168) (lf 96217938927759) (lf 96217938927759)) (node (lf 130303739076749) (lf 123155906297886) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 891787498379329544) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 62129856929839)) (node (node (lf 47830433718291) (lf 16107044931) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702322458773) (lf 8855446056262632734764) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 9932767252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1693418338862825560))) (node (node (node (lf 11074117765) (lf 3326247) (lf 11074117765) (lf 11074117765)) (node (lf 10551960965571011592206) (lf 8264925054926368129048) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564847) (lf 10402988040) (lf 1564847) (lf 1564847)) (node (lf 123709958095064) (lf 129757942218856) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10920940896786378440712) (lf 1008892084881096732) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57730333810761) (lf 972885282054144068) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 1153051259327840312) (lf 1908841) (lf 1908841))) (node (node (lf 1224988445433233416) (lf 1008913529518686238) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131403384971407) (lf 7896026211044618059816) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395921) (lf 101164465455116) (lf 53331750395921) (lf 53331750395921)) (lf 1657386792662171728)) (node (node (lf 100615985504407) (lf 702640712344371216) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104703966975552176150) (lf 8855401021365870575662) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288921) (lf 10066984982) (lf 6510288921) (lf 6510288921)) (lf 3162371))) (node (node (node (lf 9597689991) (lf 3522869) (lf 9597689991) (lf 9597689991)) (node (lf 1351717) (lf 8265105198911463276568) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 10403037198) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 9002758795676143108132) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720907) (lf 3162479) (lf 86321394720907) (lf 86321394720907)) (node (lf 128104447385737) (lf 92369580261406) (lf 128104447385737) (lf 128104447385737)) (node (lf 972888033719779464) (lf 6051162634893771505672) (lf 972888033719779464) (lf 972888033719779464)) (lf 1080992019110232232)) (node (node (lf 14161207443) (lf 11543085091) (lf 14161207443) (lf 14161207443)) (node (lf 1974441) (lf 1080956277062533160) (lf 1974441) (lf 1974441)) (node (lf 64327135043605) (lf 8707601870102859120652) (lf 64327135043605) (lf 64327135043605)) (lf 16443662547)) (node (node (lf 1253401) (lf 8264916043329066860560) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 12080283700) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 11006509092) (lf 778315) (lf 778315)) (lf 3326217)))) (node (node (node (node (lf 1335429) (lf 3326231) (lf 1335429) (lf 1335429)) (node (lf 119309428007061) (lf 8855355968876922372112) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416622761) (lf 13422461000) (lf 12416622761) (lf 12416622761)) (node (lf 6241820749) (lf 130854232637496) (lf 6241820749) (lf 6241820749))) (node (node (lf 79791760605869319544422404) (lf 3162439) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 30239724199943) (lf 6420241642551826022428) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027664485213765386246) (lf 13154607172) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241477) (lf 9002902910864219226148) (lf 15638241477) (lf 15638241477))) (node (node (lf 25839664226315) (lf 3383707) (lf 25839664226315) (lf 25839664226315)) (node (lf 11068316684945203691532) (lf 7527172388865490616350) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344237589254090412032012) (lf 6789149491433807593480) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13429734148748914294828)) (node (node (lf 99516339658901) (lf 117653516222531) (lf 99516339658901) (lf 99516339658901)) (node (lf 93089501971846011145191444) (lf 900814489111822380) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881943) (lf 134149948997646) (lf 122610110881943) (lf 122610110881943)) (lf 135805928128694))) (node (node (node (lf 4630585349) (lf 3522847) (lf 4630585349) (lf 4630585349)) (node (lf 10478164980977407000588) (lf 6715371531134182948888) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564827) (lf 14362001492) (lf 1564827) (lf 1564827)) (node (lf 1827031) (lf 15570108496) (lf 1827031) (lf 1827031))) (node (node (lf 7379382255801213173892) (lf 3473749) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 7527091322972686172188) (lf 1384489) (lf 1384489)) (node (lf 48933703852103) (lf 828752501791981604) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798631) (lf 8707691956389057855526) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671480971) (lf 756694358065217564) (lf 10671480971) (lf 10671480971)) (node (lf 61026049777679) (lf 8264916056523206393896) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966907023) (lf 8560262102494514708488) (lf 14966907023) (lf 14966907023)) (lf 1648378493627318318)) (node (node (lf 47832447000599) (lf 7379382255796850196496) (lf 47832447000599) (lf 47832447000599)) (node (lf 1098977826827436180) (lf 8264961095818015064110) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973401685) (lf 17181081620) (lf 5973401685) (lf 5973401685)) (lf 1007731))) (node (node (node (lf 13221798021) (lf 3375405) (lf 13221798021) (lf 13221798021)) (node (lf 105014031999119) (lf 98966247473176) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 828747552714588168) (lf 12819226783) (lf 12819226783)) (node (lf 140752589652184) (lf 135255768875116) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 42332338626571) (lf 3539297) (lf 42332338626571) (lf 42332338626571)) (node (lf 128104447402149) (lf 117658213859356) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877768) (lf 1044943975603830854) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7584161865) (lf 972885277557784644) (lf 7584161865) (lf 7584161865))) (node (node (lf 79724190736521) (lf 10603749406) (lf 79724190736521) (lf 79724190736521)) (node (lf 1433773) (lf 7527172394363048755240) (lf 1433773) (lf 1433773)) (node (lf 62127843385361) (lf 118756651761676) (lf 62127843385361) (lf 62127843385361)) (lf 141303419363565)) (node (node (lf 118209782161559) (lf 6641539514444890226704) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107859607) (lf 131953073193006) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441666201) (lf 6125057705276382412822) (lf 119311441666201) (lf 119311441666201)) (lf 3227907))) (node (node (node (lf 10134610055) (lf 3506487) (lf 10134610055) (lf 10134610055)) (node (lf 55528894341157) (lf 131951596797976) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 1044920335231418382) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 7305739405685070168100) (lf 1990891) (lf 1990891))) (node (node (lf 86321394720901) (lf 3457393) (lf 86321394720901) (lf 86321394720901)) (node (lf 128105521160329) (lf 8264916051025648255006) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044953874296242312) (lf 90169080578056) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 109412288176133265261412394)) (node (node (lf 29138736029715) (lf 11678277678) (lf 29138736029715) (lf 29138736029715)) (node (lf 3691421747) (lf 117659019165736) (lf 3691421747) (lf 3691421747)) (node (lf 102762974708232082422267924) (lf 1153011673955860492) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2007157)) (node (node (lf 31337759301641) (lf 7379508356586416799760) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813337) (lf 123157382692916) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608356753915930) (lf 130852890460196) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3522841) (lf 1335431) (lf 1335431)) (node (lf 972878684850667668) (lf 9664364560) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 833265998702641304) (lf 131954818023496) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1843421) (lf 108864805060676) (lf 1843421) (lf 1843421))) (node (node (lf 92919001325703) (lf 3293511) (lf 92919001325703) (lf 92919001325703)) (node (lf 88859811120682653817520134) (lf 94568469331996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430052551) (lf 14496784472) (lf 14430052551) (lf 14430052551)) (node (lf 15906676901) (lf 8707836070477622345764) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603750407) (lf 918841536031588368) (lf 25840603750407) (lf 25840603750407)) (node (lf 11068532865973856010252) (lf 918821191039942686) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886871749) (lf 7969822176946659196936) (lf 130305886871749) (lf 130305886871749)) (lf 16175177957)) (node (node (lf 702645114753925252) (lf 1008923977362178134) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101716973740197) (lf 8855355984270085161004) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164807) (lf 6789140487533087719438) (lf 135804116164807) (lf 135804116164807)) (lf 7986913337))) (node (node (node (lf 2483200005) (lf 3260709) (lf 2483200005) (lf 2483200005)) (node (lf 121506572181645) (lf 8855193843688383250456) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074925) (lf 8855446079352376918102) (lf 4094074925) (lf 4094074925)) (node (lf 53332555800657) (lf 16509747280) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 7379454317793767399556) (lf 3424599) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 31338833174537) (lf 900805693018800156) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964745) (lf 1044925283906158628) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 1153049059096592422) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222791) (lf 107212853379100) (lf 11745222791) (lf 11745222791)) (node (lf 11745452175) (lf 8264925063722461151272) (lf 11745452175) (lf 11745452175)) (node (lf 130855441318030) (lf 81373255860236) (lf 130855441318030) (lf 130855441318030)) (lf 16040943791)) (node (node (lf 47832447049751) (lf 8264825971336519286800) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930791) (lf 8855337970971087274030) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973401625) (lf 7969732111551181389844) (lf 5973401625) (lf 5973401625)) (lf 17181868268))) (node (node (node (lf 2617319431) (lf 3506477) (lf 2617319431) (lf 2617319431)) (node (lf 999903581552459918) (lf 8265042148516679974936) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2105529) (lf 1098963530357309448) (lf 2105529) (lf 2105529)) (node (lf 843843) (lf 135256305746036) (lf 843843) (lf 843843))) (node (node (lf 24740957921293) (lf 3178857) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716168335497) (lf 6346436652957855711262) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906183) (lf 1044953871208480856) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404873) (lf 1044953867785797712) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 79724123619464) (lf 878297596123529256) (lf 79724123619464) (lf 79724123619464)) (node (lf 1974447) (lf 8855337967672552390696) (lf 1974447) (lf 1974447)) (node (lf 1728595) (lf 135249326424076) (lf 1728595) (lf 1728595)) (lf 17248952559)) (node (node (lf 118209782210711) (lf 8264852992934283558928) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418983) (lf 8855337974269622157364) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311374549144) (lf 7969732112650693017622) (lf 119311374549144) (lf 119311374549144)) (lf 3350935))) (node (node (node (lf 13355901063) (lf 3391803) (lf 13355901063) (lf 13355901063)) (node (lf 88255274414894044026257412) (lf 6715326497336932417564) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 1044920335634071572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 8781478931584518651940) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 7181033515) (lf 7895990176750040891422) (lf 7181033515) (lf 7181033515)) (node (lf 12175328511995280900106) (lf 108860778528776) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 16040943787)) (node (node (lf 29139004497941) (lf 13087703092) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 6715398563727063498796) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 972854491232206860) (lf 65426915254343) (lf 65426915254343)) (lf 16443547829)) (node (node (lf 48932092846101) (lf 98965710602256) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825655833) (lf 12214501430) (lf 3825655833) (lf 3825655833)) (node (lf 1810587) (lf 101166210285606) (lf 1810587) (lf 1810587)) (lf 3408145))))) (node (node (node (node (node (lf 548871) (lf 3490067) (lf 548871) (lf 548871)) (node (lf 84122774184073) (lf 7527172381168909221904) (lf 84122774184073) (lf 84122774184073)) (node (lf 11511025036863824265240) (lf 131953610063926) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1728667) (lf 135251071254566) (lf 1728667) (lf 1728667))) (node (node (lf 13745036271621) (lf 3547567) (lf 13745036271621) (lf 13745036271621)) (node (lf 6641602578041397330052) (lf 8264852999531353325596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026932878649893058) (lf 1044920335768289302) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315693637) (lf 7969876235535350530084) (lf 7315693637) (lf 7315693637))) (node (node (lf 6346382602072256233604) (lf 3424633) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15772016811) (lf 810734799982854174) (lf 15772016811) (lf 15772016811)) (node (lf 1663115) (lf 135249057988616) (lf 1663115) (lf 1663115)) (lf 62129722662989)) (node (node (lf 83418980840616371656237074) (lf 963880277192015939) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1482805) (lf 8264952087519248678956) (lf 1482805) (lf 1482805)) (node (lf 103366625961301253300994070) (lf 90169483231246) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 7986798647))) (node (node (node (lf 1335443) (lf 3490077) (lf 1335443) (lf 1335443)) (node (lf 221203) (lf 702645110390882328) (lf 221203) (lf 221203)) (node (lf 516147) (lf 8265105227498765598796) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 17181474884) (lf 1826911) (lf 1826911))) (node (node (lf 110511187370117) (lf 3440973) (lf 110511187370117) (lf 110511187370117)) (node (lf 100617059360903) (lf 8855220867485170778140) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430036103) (lf 16375832692) (lf 14430036103) (lf 14430036103)) (node (lf 7986815079) (lf 9003056033251550101540) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731956875) (lf 13087408144) (lf 9731956875) (lf 9731956875)) (node (lf 11611185293) (lf 10603888670) (lf 11611185293) (lf 11611185293)) (node (lf 1062970472097464516) (lf 882780299124572168) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 15906480301)) (node (node (lf 1237015) (lf 15033720928) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 11543412780) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 9002749776382260445198) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 7852597305))) (node (node (node (lf 11074084997) (lf 3227943) (lf 11074084997) (lf 11074084997)) (node (lf 1302559) (lf 94568200896536) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 698136016694919176) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457315920) (lf 134154915053656) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 13624254603) (lf 3318163) (lf 13624254603) (lf 13624254603)) (node (lf 57727112224777) (lf 8855355975473992138780) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745221) (lf 1071947981182058534) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 8707908139066776682552) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898509) (lf 900806791724818462) (lf 44531361898509) (lf 44531361898509)) (node (lf 16040452239) (lf 8264952085320225423400) (lf 16040452239) (lf 16040452239)) (node (lf 62127843418185) (lf 6051207673089068548108) (lf 62127843418185) (lf 62127843418185)) (lf 62129856946257)) (node (node (lf 100615582834835) (lf 6641530507245635469328) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633159703) (lf 1008901980485746734) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385241) (lf 90170020102166) (lf 5973385241) (lf 5973385241)) (lf 2105585))) (node (node (node (lf 2617434119) (lf 3375413) (lf 2617434119) (lf 2617434119)) (node (lf 1368227) (lf 963853888913047576) (lf 1368227) (lf 1368227)) (node (lf 680003) (lf 1044920335097200652) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 7969741127546529169444) (lf 1990885) (lf 1990885))) (node (node (lf 42334217805837) (lf 3195245) (lf 42334217805837) (lf 42334217805837)) (node (lf 15637749925) (lf 7895963155152276619294) (lf 15637749925) (lf 15637749925)) (node (lf 128106595131529) (lf 1108016360619688046) (lf 128106595131529) (lf 128106595131529)) (lf 1080992019110461608)) (node (node (lf 12013707411) (lf 11275624488) (lf 12013707411) (lf 12013707411)) (node (lf 1974445) (lf 112161460944936) (lf 1974445) (lf 1974445)) (node (lf 1089988771729391762) (lf 7305649320498383061004) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7852679219)) (node (node (lf 7896026202252887867526) (lf 92368640737296) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925158) (lf 963869282075836468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 101166076067876) (lf 761931) (lf 761931)) (lf 3211529)))) (node (node (node (node (lf 1106053) (lf 3211543) (lf 1106053) (lf 1106053)) (node (lf 119307280507017) (lf 8855337954478412857360) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639145) (lf 963880277192114248) (lf 12416639145) (lf 12416639145)) (node (lf 6510321749) (lf 118759604551736) (lf 6510321749) (lf 6510321749))) (node (node (lf 79790579942186610048679940) (lf 3260741) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 8264898035527627112476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 11141079078) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6778560549) (lf 8560181053094384680996) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582788) (lf 3187075) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 59926403964965) (lf 98966650126366) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162573) (lf 7969732104954111623176) (lf 59928820162573) (lf 59928820162573)) (lf 110016382146554406048989228)) (node (node (lf 99516071190675) (lf 13690830915) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 8264961094718503436332) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415315) (lf 9530114062) (lf 135804250415315) (lf 135804250415315)) (lf 135805189939383))) (node (node (node (lf 872488965) (lf 3440927) (lf 872488965) (lf 872488965)) (node (lf 1269899) (lf 7895918115857467949080) (lf 1269899) (lf 1269899)) (node (lf 94905178124558540946620442) (lf 131955086458956) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321431) (lf 135253218738246) (lf 15101321431) (lf 15101321431))) (node (node (lf 110512261177481) (lf 3244369) (lf 110512261177481) (lf 110512261177481)) (node (lf 8486285992611741450374) (lf 8264952078723155656732) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964805) (lf 2097307) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 9076897052742051069988) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671497359) (lf 1008913529116033048) (lf 10671497359) (lf 10671497359)) (node (lf 1062944631225090188) (lf 131951999451166) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 7969885227341442498568) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856897071)) (node (node (lf 17044108140551) (lf 16107724912) (lf 17044108140551) (lf 17044108140551)) (node (lf 828761849185206420) (lf 123156845821996) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798001593970114710) (lf 118757188632596) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1693418338862694456))) (node (node (node (lf 13221601413) (lf 3375401) (lf 13221601413) (lf 13221601413)) (node (lf 10551960982613777399830) (lf 95667712540696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564831) (lf 9127813128) (lf 1564831) (lf 1564831)) (node (lf 1153045214564942040) (lf 134155988795496) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 1155085) (lf 3473761) (lf 1155085) (lf 1155085)) (node (lf 10920940896786378424328) (lf 1080949679992766492) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 48933703852041) (lf 1044942876092203076) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584161895) (lf 891820483728162884) (lf 7584161895) (lf 7584161895))) (node (node (lf 1225023080250851340) (lf 1080971123556745246) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 131404458746023) (lf 8264961092519480180776) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843418129) (lf 107761535320076) (lf 62127843418129) (lf 62127843418129)) (lf 1657386792662138960)) (node (node (lf 118208171548823) (lf 8264843985735028801552) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407757334) (lf 117659421818926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 118757322850326) (lf 5973286937) (lf 5973286937)) (lf 3187075))) (node (node (node (lf 10134560903) (lf 3359031) (lf 10134560903) (lf 10134560903)) (node (lf 29140078370853) (lf 8855401009271242670104) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 738675560569667598) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 9076545771971115532324) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787531) (lf 3244399) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416524425) (lf 6715389548831227346974) (lf 12416524425) (lf 12416524425)) (node (lf 1044945627757707400) (lf 630578719991365640) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1080992018976014504)) (node (node (lf 14161436819) (lf 13087637548) (lf 14161436819) (lf 14161436819)) (node (lf 1974417) (lf 11274977320) (lf 1974417) (lf 1974417)) (node (lf 102762974726248130400632900) (lf 8781388846397831544844) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443662515)) (node (node (lf 13745439023113) (lf 94567664025616) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 8265105214304626065460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007711) (lf 118758262374436) (lf 1007711) (lf 1007711)) (lf 3195149)))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 1597573) (lf 1597573)) (node (lf 119309428007049) (lf 112159850332176) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416622745) (lf 8265105225299742343240) (lf 12416622745) (lf 12416622745)) (node (lf 6241820701) (lf 134152767569976) (lf 6241820701) (lf 6241820701))) (node (node (lf 79791760605869320014209030) (lf 3211591) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 56628540203047) (lf 774704903452196892) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736542807803314182) (lf 13154345028) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241445) (lf 9076689887159191650340) (lf 15638241445) (lf 15638241445))) (node (node (lf 25839664226311) (lf 684626310546522128) (lf 25839664226311) (lf 25839664226311)) (node (lf 11068532865973856059428) (lf 7896107270340352737310) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827885064449117683724) (lf 8560036922513145774088) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16175177963)) (node (node (lf 99516071190661) (lf 688163) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 109962706092076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 135249460641806) (lf 135804250415303) (lf 135804250415303)) (lf 1112522164304265398))) (node (node (node (lf 1409392645) (lf 3178789) (lf 1409392645) (lf 1409392645)) (node (lf 10478164998020038606868) (lf 7379454317788934766616) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 1080987063388209236) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 15838576720) (lf 14967038111) (lf 14967038111))) (node (node (lf 7379454313395251101828) (lf 3490133) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833174565) (lf 819740899725983772) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 882795697320525860) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 9076626837863919976486) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222795) (lf 774708756574732316) (lf 11745222795) (lf 11745222795)) (node (lf 11142112669538808283150) (lf 94569274638376) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040648847) (lf 8707908112678497615880) (lf 16040648847) (lf 16040648847)) (lf 16175194347)) (node (node (lf 30238650327059) (lf 7526956208386795044880) (lf 30238650327059) (lf 30238650327059)) (node (lf 1098979476296204436) (lf 100067235512366) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 48934106603545) (lf 6125057704176870785044) (lf 48934106603545) (lf 48934106603545)) (lf 1007723))) (node (node (node (lf 1105927) (lf 3391789) (lf 1105927) (lf 1105927)) (node (lf 855771350710796430) (lf 8264961083723387158552) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564857) (lf 882790748243132424) (lf 1564857) (lf 1564857)) (node (lf 843877) (lf 17181802604) (lf 843877) (lf 843877))) (node (node (lf 24740957888523) (lf 3162467) (lf 24740957888523) (lf 24740957888523)) (node (lf 12416524455) (lf 8855446047466539712540) (lf 12416524455) (lf 12416524455)) (node (lf 119310502125765) (lf 127553751547984) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584161833) (lf 1044942872669454404) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731956877) (lf 13087522846) (lf 9731956877) (lf 9731956877)) (node (lf 11745468561) (lf 900812290088566824) (lf 11745468561) (lf 11745468561)) (node (lf 62128917192721) (lf 127552744914956) (lf 62128917192721) (lf 62128917192721)) (lf 16175194349)) (node (node (lf 100615985488019) (lf 7379409277394614468624) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669479) (lf 8264961099116549947444) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622395033) (lf 6789140491931134230550) (lf 123709622395033) (lf 123709622395033)) (lf 3260675))) (node (node (node (lf 11208351879) (lf 3522871) (lf 11208351879) (lf 11208351879)) (node (lf 88253503491431971867082756) (lf 6198817663272125448220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 46734412128261) (lf 1098963530759962638) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 7969822192339821985828) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787525) (lf 3482023) (lf 112709673787525) (lf 112709673787525)) (node (lf 8560118005452542083208) (lf 8855211861385427648542) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663051) (lf 91268592222216) (lf 1663051) (lf 1663051)) (lf 16040960235)) (node (node (lf 29139004465171) (lf 13087653934) (lf 29139004465171) (lf 29139004465171)) (node (lf 3691405331) (lf 8855446054063609479208) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400518164) (lf 8560117989505461846028) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7852679253)) (node (node (lf 48929945346057) (lf 7527082309176361648144) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825655861) (lf 131953475846196) (lf 3825655861) (lf 3825655861)) (node (lf 1827037) (lf 134151425392676) (lf 1827037) (lf 1827037)) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 1597575) (lf 1597575)) (node (lf 972878684850667656) (lf 117657408552976) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516157) (lf 963882476215369804) (lf 516157) (lf 516157)) (node (lf 15101304989) (lf 13153992772) (lf 15101304989) (lf 15101304989))) (node (node (lf 110511187370119) (lf 3342663) (lf 110511187370119) (lf 110511187370119)) (node (lf 88859811120685952352403462) (lf 7379481341585722294300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503794375) (lf 14496522328) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 8781623046772594769956) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961376916589078724614) (lf 1080971122617221136) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11611234469) (lf 8855355976573503766558) (lf 11611234469) (lf 11611234469)) (node (lf 112713566560397) (lf 8560117987306438590472) (lf 112713566560397) (lf 112713566560397)) (lf 16175177933)) (node (node (lf 810733705035423890) (lf 14362001443) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101716973740181) (lf 112161729380396) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 7231862345302922264590) (lf 118211661586583) (lf 118211661586583)) (lf 7986815065))) (node (node (node (lf 4630683653) (lf 3309861) (lf 4630683653) (lf 4630683653)) (node (lf 86321998758028) (lf 92369177608216) (lf 86321998758028) (lf 86321998758028)) (node (lf 4094074909) (lf 123159664394326) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 2097232) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1138699) (lf 3490135) (lf 1138699) (lf 1138699)) (node (lf 57728185999399) (lf 109961632350236) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259986953) (lf 1071946881670430756) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 972878680488017976) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745353871) (lf 10469269532) (lf 11745353871) (lf 11745353871)) (node (lf 16040452267) (lf 8855220874082240544808) (lf 16040452267) (lf 16040452267)) (node (lf 130856783528078) (lf 6051198665889813790732) (lf 130856783528078) (lf 130856783528078)) (lf 16040911023)) (node (node (lf 84022336846697872777953286) (lf 8855121781696298680336) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772698647) (lf 109962840309806) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287332425) (lf 8560027921910960783380) (lf 53332287332425) (lf 53332287332425)) (lf 17181868252))) (node (node (node (lf 4764803079) (lf 3359023) (lf 4764803079) (lf 4764803079)) (node (lf 8191210140077751713934) (lf 109961363914776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17181425848) (lf 1107970729612066824) (lf 17181425848) (lf 17181425848)) (node (lf 942147) (lf 17181884534) (lf 942147) (lf 942147))) (node (node (lf 42333143965709) (lf 3211625) (lf 42333143965709) (lf 42333143965709)) (node (lf 128105521160359) (lf 6641584558137745408030) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502125705) (lf 1071975468972752984) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108608430249) (lf 1098997064119550032) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1204243) (lf 1008898686447255592) (lf 1204243) (lf 1204243)) (node (lf 16174669969) (lf 109962437656616) (lf 16174669969) (lf 16174669969)) (node (lf 5839167571) (lf 17181016076) (lf 5839167571) (lf 5839167571)) (lf 16175177961)) (node (node (lf 118209782145159) (lf 86871082516496) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015642742935) (lf 109963242962996) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008925627905540248) (lf 8560027923010472411158) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 3440955) (lf 13356032135) (lf 13356032135)) (node (lf 99517413531813) (lf 7379409283991684235292) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 1107970730417373204) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 9002839860469435924516) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049477) (lf 3277175) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745468587) (lf 8264925058224903012382) (lf 11745468587) (lf 11745468587)) (node (lf 1679563) (lf 9127460872) (lf 1679563) (lf 1679563)) (lf 1071986469458493610)) (node (node (lf 46731190542357) (lf 1008913531129298998) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308936883) (lf 7527055302971760164908) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 140746884251660) (lf 48934106488855) (lf 48934106488855)) (lf 134706416615604)) (node (node (lf 48932092846089) (lf 7379517363785671557136) (lf 48932092846089) (lf 48932092846089)) (node (lf 31339638497305) (lf 8265105215404137693238) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827027) (lf 108862791794726) (lf 1827027) (lf 1827027)) (lf 3440913))))))
set_option maxRecDepth 524288 in
private def p28475 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26212dc25b1f113eae35e846b09ba3eaa7fec3431e953fee338867300553ed623183c71f6a3f5c7dfcfbf11393fe60108013020d122e291848a9fcf1a547f3459d8b3a182a7fbc6af092d3fd619e832301920c2a7f9c61d0c993fc602f8fcc9fdf0b6c3af86e687c30f741f0843a9fdb13643744903910a240a7f5c26705613fa67b680909fa30eac3bf4f81912e3df235acfd10121026635a8f80812f025c00080989fcf13643724fe587ae0ac27f1c461006a11fa7eac4691fa93f863ad86ec9fbf20844164fdd860e10ea7b6cf6d11153f6e01a8f629fab014c7ea4fd98d7e0b6c3b186e69faf098c35b829c9bff1afc6ff4fd589c6123247ac6b704c6118c47a87950cea15e43a0849906623f4e44e8fbf05353f463f68fcf910a227c7be4fcd88c61acc2be84989f970d147a54fc9842e0bbc05d4fc7864210ea7e2cf2b112d3f0e007801b1f830eac0d04fbf918e212a3e7c7cf11113ef636088f51f7719d43a045958656148c08545918b2a16443054fb99ebe23727b1c4610d1615a423f45ad88d6136c7b145ab8b5617fc2d64fb78ad611fa2c1c46100d212c42c18fb51f6e07027b2c69f1ec93bd62348ef49f6f204444d4fb58d66160c24c439f80960084062839f08753ece04a87eb918e1faa7d8c20f00de02e21f6c6c700e612a21f5c3eb08620fb27d7c04302aa1e627d6c6930dd521e613088788ff323f43fc4fab8b3212a27d4c013001e07827d3c00f03c53e9613182bd05363dcc04a484984c605840f883bf053a0704424881191e220427d1c2f51f4313a405d4f9f8c6a12742d24f2980fe3ca27cec6310ca107a602180b30032042a0f2c1e9003607927cdcf9b1f3a37c41618e109f3b0b1c1648de69f37340c67c82c519e93e66132804d050d3e5e27f853a848703cc121485b91ee216a065c5410a72032c0a04f9585f60ce27c9c0c3020d04d609a802a8567114c22a82b29f2311441f24f8f82ca078a7c6c6631dc319943a04ec381c22b12471c88511c53b063e788dc9d7f3afc7708edd0f523b0213cc26100720c4c13c4ebf9d863b7c3d38ebe9d871eac3d28ec29f1705940d04f89818605023ccc0c302151e563ca866f0f313c1e1158f070c1519562fb85fb0a71096e31c825a8ca719542fb865290e724244394f878f12296212ec45504b93e160618108873f0e7c0cd430184d20c040154f8398ba1e6c62c4f6980be3da27c0c3c1053922563f287cf8f9e225424b4f7f803a19f27bec6b7092f118c24b448788d2121a7bdc46300d612627bcc37b08753dde029819c9eeb099c362867c9ee73bcc3f24f7185ba1b1403882ae9edf01b47ab483990723db648887e69ed73bcc46e4f6988c6125c0498f67912a243c3f248b3921222ca7b2c46909ca3d8e024848c9ec31ae437349079196190a3efc7df120d11f6230847c8927118c2494f5f921e22527aec26104f13d6e6558c9d0f3e32827acc4610d06130c23e464d8c6219323b6c76d0c1521e61c68685007a09ea421c843121e21e27abc2ff01920502087c165033904360868011021d3d562a6814e9def114c77b45e7844a111c0d8824e8a3708ac12d45178a2e179c28d4f538c1e16fc31f48bf8b120ba645f882e834b18843e0419f833e004c0d240bd84ca011c35083a905d20a3205dc0bd001e02ea7a7c06f01753d3602984888fa71f9c3e8c00d0fa61f42705c8cd1037242440d4dff84ce0f5416f82b09b1b016c02e805f00b2015c7a78d8d1b9637fc1a182671e9638b47a686c91c5e1e8470582d707aa0aaa7a6cf4b1c5a099c7a682b31c160f8c3d08e2e9ea31a1413c4f4f8296016c6e6814b00ba016402b8d8f1c020d0c3658f4b1e623d3471a83e31c1a1e8471e4f4d84ce0b5c1ea82b09e97099c35f82db055d0d26064834902813d261c1843a9e8f0dec1f34f458f3e364a476c90f11d93d0e35180550915224646388909e83244441c4f3f8ed61e5a420c16708751f763ee8840819b08bc0664f3d86820cec21d4f338a222d5241ac4ff0a511f8e41a86450fc62352415cf3310553cee36482b09e73099c159416b82d6078279bc16503c13cd630f82429e672454464425d8c7208ac09f825c9e4708a47914f3184ce1b2c15947f191fa1fc2797c22904853cb6447880b91e2202a474c8fd11d121b63f1886c9e5724444454f298d960ac2793c8e911fa223245dc91511753c9641088ca90af244c42b48bf8fbe22f243ac8bf11a621d278dc2291e353c8e31182429e432244463883e9e3f18842974eeb8c463baa78ec86b1212208a78dc62504853c66445891111bd3c5e3d983c10f593c5635d86e48ddf1bbc3d287a71c1d1bbe70887a91c811bb637686630ddd385e70b8e470f56393a789c40104de379a47ac6c10f251f863f088f49e2310dc1a94f0f8202090a786c26904d610ea785c7270f853c263f08801029d208648988209e0f05b412d4869922621a2782c46d08de182a781c5b50abe15ca780c55f0b113bfe1bd8efd85fe10ea77dc19504813be61ba83ca9def08ac0e6825a9deb1a7c2464ef3921e210a46bc7cf11ae1982431c8f710c5217e48a885e9de305940154eef84560972776c915105520ce46988329dd708a408282429dd3088c06e82391dcf053c772c82112261ff2324c6750cca189412087c3032a1dfa120c2290481191e32485e30c8d) (q (ReplayFast.packedGroup 6 0xfc434a86931bd20edc6fb856b07222f6a48ac2f3122941c68028f7c922b2454037905d041e02d4838806f05b2056c6c38fa51bd637946a4806502be059423182631efa03046d48897006e1f42838c5a320cf37c43d08df8a0cb1e8c3d58ea8a0bb37bc3d58df0a08f05947d24915922a083c2ee50458bfe181429d4915922a37b2821cdef096a37aa48ac2b505e60b6478785a3122a13346f8503581da00aa80bc1651f1e079c229900d8c663bba787cf0f1d1a12dc74d5005913e213414d50038a7a3fbe1a28fd38d8a0aba7e0cfc11d1a12b47434fc1898212d47424fb79cce0afc48a4fb59016003248acda31d36399c7518063122a02627d2c1e303ce114c7a8c6391ddd245635580631096227448a8e8d096e125a787c4cd096a3a3a77fc6cb09513ba635e84a89c2f046c3e8464d8c9a18c477f49158b461e8475148f58d8223d20f9c1f32009244e7829046873f08bc1cf491185ae410a39ac0630e69243e02e8fa49213110477448ff8d82411247ec6af1fa523ee035900c8ddf1bbc70b48f780ee419a478c04320c92396036905c91b708547e048d98d7240d2469c067200523463488fee918f01ac7da48c380d6405a460c2611ea108de1118236849708941254251844a094245bc6231e1d09f6130827c84ef098413b427b84c209ea11cc223047108ee111823a8467088c1194235844608d223cc46108f111ee230847a890311842404253844a094a127c225049d0936112824c853f098c14f429984c60a6224cc46309310a6e131829a8937118c24d4887898e3eda43bc88710ed20a64438828903b221c40e4803910e200a0b1c8d302c522be46988d09153234c45b488591a622a23edc8850fb51fb644287ec89fb231c27e47d9918e1f6244ec8c71139204e46388128fe7231c3f948a191ee2282429c8f710a5200647b880090d7242443548519212214243fc91310fd201648988048faf244c3eb48a59226229237ac9150de917d648a85f490df245443748a391e223fa441c8fd115d1fbe48887ee8f9b243c3e6476991f61da237ac8e50de9198646d86609103236433045f5918217d243fc8c30be913f645184fc885f220c217487d90fe10ba403c881085d201643e842e82c7201c0b147d7900a058a006c7d700191f563ea800c8f9b1f3400647d98fb200323edc7db00193fde0328ff69f8708547e14fa3842e3e8a7ebc06b1fad0fb623583ec9fe312f47f842b384ce0aca7b8c2671ee109e634482789efb01ac7be4879858a21e27a6c4691e990d2603b83489e6b08a479a4171845a05c2185c26906150abe13382ae855b099c156423f845208fa122c22904890a3e132828e851b0994146428984ca0a22145c26505150aae13382aa891311a4244448f88d2123a254c46b09510e1613583848acf11bc2b3428784ca0a1a12cc22b04b1097e115825e84af08ac12b43e380f60f8a2d1c6c70b4537fe03d8dfe9feb09a47fa4ffd80ee3ff2798c07f1e613d0e2348f429e171884785506f80ca01ac6cd506d886e10cc1f3506b805619c41574f4f85b205647a75069838a00aa833c2d902b202da832c2ef20c7056c059506185ba40e282fc07104ce0b641a182aea0bb0bbc0ac80b2a0b705647e44fb7807e3eda0cdc19b0042041a82cc5f71dff17ec29d448b8d36122a413c6330bbd0d3e2288efe8697209c21788d311050ac616e807104ce3dc4362834b069e0ac282bc3870341415603882dd1fc92136442884ca0030afc80050538182047a158c2b107a30f4421d505189fe14b27b5c6c10f213cee7b586da92071aa47604815920620521f1c26707c63cea7dccfb90db5160e1e18582a09f18142d743d784ce0f5c36482aca09b18e427f8538a087099c82182b08487188c1214fe584ce3f92825c56f2093232c458c91311613ede23086831f6d231623188c4a08f1db4305816d0acd41167dd87909e53099c03f86cb05ae3ca4821c2af07a23cf223fc46108fd0a76131829ca003098c35590009feb1be47fa4fd384c63fdc19a8fd2912b1aa444a50418d52125a81fc6590db540e61339038a07b00c40fd8094a07704dc01548c58afe126245ec5f5117a2424462503987aa3ca27f2c6c91fc9238e3f688e30db540b67b680948b430844816459d8b4216727d5c07d1f5540de29a860a8b4711ac03e85a3095121260338848a06b0bcc81a4fe185e63f82479c00902411cd613186b1066a1bcc14e88f30e6940d63ad86e891cf244447345418eb614f629e86010a8140ce12381e28feb243c3fa48ef91fa23ba818c4ff0b2140be109902d808a02e2479c84d110a23ca7eac6951fa91236234804f091940ae05f812090f7245443d842ea05307b42ee4fe78d7a3f9a813c16103e615ac01f8188a04b19b4373464b8c62192a811c76b0f2140868048ff6a03f4064048500d8afe403280ec6910dee1d4c394501b8cae125a80cc7ed110a227c24ac4630929403623182bd0d6e403480bc3bf1fad3f3e0358fcf1fad40561338f28a027081c05c4fcd80d63f327e7cfcf109940462b589b8a01f11a4246500d9f7e1262805c497201304843fc8898a00f1aec3734f818c0a18042d2488b911624440358f80a00b00fc2b5816108fe0704444880d921e2032801c65b0cae40061df829c891711a4027848a9f9b3f347df80989fff13fc29f409984c6) (ReplayFast.packedGroup 6 0x79c01085951d3a193633f874b0db514960fe82ef0012028405880af01520ad425584df09b614947308063208e39e43558e771ce636e483d88870d8e22243d28ef31cfe0a743b583b90f2d149615a8ded0a4a37c46f280630f563a1c1fe85dc8a4b0ad46f68df10a4a177e3d58e668a4b098c03186ab0f563a1c23086830bba0ee40f381e50042057c0b2816d0c7236f401f85df08fa22244468ef30f9a220c29281150535149665d89b709fe182c29285590e963a722efc5090a16042c1958e9c8bbb1e8475186ab053a1e9c7798ea111ba1dac8428f6b0e923a7a0fec2ef0012028405882b5095637b40fe864d11de245c48c85dd1cca3f0473145dd84c6177c2ee84611d0924666b38d611aca01943548f7d11fa3f3c7af8d6f0f420ee446e8d7311eb42143a188f48bbb03040318b550bbe3a1401d85dc922f12ac15a80b10c9a13943d5889a91df39d473085df1ac5226e7468e670bbe35a2326ce8f1cd235ac2efc0630182051c7be8fcf11320ee43fc81e5048e047a0fec2ef0012028405880af1bda137c26d81fc8bbb156c4448ef30f9a0a740af83b903cd07f62ee90471b52379c0fe8dee8bbb41cc7d289171232057c0b28de90bba36dc69f8dbf00c6030401d8de28bbb37a448b8919007e17747338d691d36018c5ac45dda02237a22d1c6db210a1a043d58d9f1b4e3d946d14009801201c42d18eff2005168e16c80088ab700ec83a43ed9d2a070e3b58f6a82471a2c23f40098012423c60b40099b0e37946f685a30c9a27fc1f689290176050c4a388ef02b637ac2ad80611efa226444d87f91022177c08f81230012030414981c30bba351a2efc9ff1bda3df444c88831be206cc6a4853d0dae156460c850f0eae37ca2adca5b0afe37c46f28def1efa22642ef88830dae18ec2ad49478b46371a494c3ed13fe168c17782b51b8e37ac6f290791bcd0fb64ff864d0b4637b4039908307da02ec05c8143005a01240218045125123be477908115c124a67db8dc700c224a44c38b17129206b44a380c11a91261e0308df11bca06a40d98d491bd2098c4c38b598182378a494c061125237946a48df5213e030419a87f702412b8651b8b5903662b82477ca3716b206d45a543ed85de0fb483348479bbe37546f08063066a1d2414d88471de623bc46e903f0e651f563ea812093ff19342ee89fe96ab1aac35b8e8e94171aec37549ff9bda410c0398ee920f919363268f0f16aa27fc2d18a0b182f3f8429e4a0b8086282c0ad8bbb80e20b6405b4a0b842e426a326cd871e1e2d544ff85a302b637b429e864d1f6e282c83f8119213a2eec60b873b0aae3062844c7ab1b4542062298256a0ff427458b5079877e3f3a787c07307da3ba4787821720cf419c6f34f7186fa05c2787c0731dd20fb483f4b559bda2d547b84c0f85c201c405b4c098d76408a5aacc0916aa27fc02184891f2e18c42ec4c0996aa27fc0218ded21163c3a5aac9ff008641e24ffcd491bda168c8408c0f042e3dc483989ff1bd22d542868ded042637a4839853d20b21ae441a8a0701563eb46d48df70ada30225aacd491bda420460790730b46085c7b889ff1bd214345aa4de3a11241d25aacded20e614f482c8835140e02ac04d8de71be22d547f782bf1bc927fe03983ed1dd23bfc1f58de31bce37c44ff8de4928f047c4a387d49ee33dc46f584ad1bd13dc60398ee91bd2130c6f847d58ff21f52607cc0f1b0d3a267e28498981f37b47b8908f21023a242d190a10d2637bc6f58de91bee425c2b48c0e8f9f00ec83a86a90f9d417616c80711fdd3f06354806500761f3c83a4f719ee208446f6907320ba420474485a30a7a282c6f380ab01363fbc84c8de49ee3168c840905d043a168c29e8fc1068a3dc2851c8831119417684085a300e60fb477f905c93ff0efc15f8b4b015627fa6f1cddf1bae1e846f1505d9f82084482e4fc19b8e37bc0308df11b5237a46a48de5110e058401b84610182098c8444e899f8201cc7748e891d0e130c74d50a1a11e23626a3cd470afe35a284fc06304c636a46a48dc702c200dc06087d09417282c84ecdeb212f37bc2bf8dc6a103420484b509b9bca379c84cd099077e371a84cd099057e37c284ccfcf1bd5425e0249059201e122434d9050a12b37c43d58de6a12739dc74d82bf1ccd4206024907980e64202832d06520f142463b186eca11f01cc774508d8d7214f2845c695201d236646c853ca037140c0664fb78c720962506c3bf0782378a48ac50d08f9209e80d847c8b473edc413806f0b463ba448a8043141a37b2413c06f0b463ba448a8049002637b47e0820f03c6079c22988271ddd42263e688888b47168c7dbc06f122a004c7d245a38b4637b448a80130092010c7db8a0d841e028c50690739b0e051c6a44a0d941619345068a090b6637ba2d1c915002601bc7d285a3041a083c82ed05d20f53ede0378e8920e6168c77f8fa5041a083c73b8fb71d35421e78c9084a0e741cc74784c31d093a2626684c11d11421634186daa1071b0c25450818952198c8074915922a01bc84080b9041a379a840c2ef1bcd41fe6f88def0f3e37e283ecdf1099a37ba83dce7720f33a043cf8e78a0ef3efc7eb50758a1a3d62839c4b7095a3a2248ac06f1bda245405c8fb1040e4174774853d20861ae483986e90eb237ea839cda91bde))) (q (q (ReplayFast.packedGroup 6 0x3d74790847e941b1afc34b834f9fd60abc146834f051527fe351828a936f417429e498780de08340594949808e0a1a4a3c03f08c205847da9026923318d47ff48fd9e820fdc13d48ef80e20b6405948c78c6a1692462c6390a3520f6405883c915b012427380b69157065431182409147010434286db11be3cac7a0847d1eba14241868fae9137010482b827a91071aac160829a8a6321c41e5452b8a5617ec298487f807e24621a8c3510d8a3ce2423c3511fa5209e843855a837f05840f881be8f9f01a446247a39146223a001c0031b0d1d4e21d8325864a1ace37c85a28ab300ec28685588bbf190c43f88ca8ab3156445688ab1e563d7c413452586f60eba0afc6c9055d0026183867c8007000c0048ded02be177c82a8df90a4a13a46f7879b1bee37ec3498fd88a4b019425590551bf21acc24b88971e560b740388df10a4a37bc27282171bd2156c2ee8d488bbf057c24880030012379c2ef84e91bde1ea43d188468bbf379c6f887a10f4e37e43a98df68a83180c304853a85633f147fb415f800600242a085df02be32e43e782b10a791f3e73a87a10f4e3a5c74a87538d92408a2d1c0c5061515062a085a31bd5177e2ef8e8f09d23a322efc4df09c23a6a0afc15f001114962928df08b4700242708df08a83000c3668525a12a1e7c82a8df8878317342dc8a6e82bf137c6f740998d721a443a986e68007361c004800309d237bc2ef80090006138404c854102be379c3d4884682bf1e8c3cd8e7f0a7a1a4c7b040038006057c6f28df1001212ac7be889f109a01946e3900106c7177c6f341c38a163d620afc00902be137c6f5415f86c637ba050d0a30ab1000e1b18099001212ac6f6806f0142177483981c300ca0f040018e690f9e3582001c009092211c427580651bda118c03785dd20e612ac13186b71efa225c44c889f1e561fe442688c702be1a0c2d1811f00063d6423f850b1ada176c80b8d3f0ada35d43dc8d7087830f0473384e51cc50f06032849108c601bc2ee84ab04c61adc7be88971132227c3fc884d118e0f042728d6502be414a1e0c89b1106424a0e1c1c31cca137c73341c383860284037826300c60f0426f88ef1d1d0f0603182631d36168c6b441c38386137c29241c39d1a136c74340a18956083c1068e9b1cce424c73b87a70d56018c3d08ea11d46070c74f88fd066a1d24746829b09b63bcc0508e8686c7251c1e080090b6211c42758df10f4a1e7c6fc83631bed251e2488df10f3e1e94423c8470a790f066f4800909b63a3c3cf87a507823a5a494c75b1ec124662b5847a922f0cac0f448f586620dc20afcf2b00c6098c12381e303ca3e3c0af83b9053e046c3e888f51aca00fc69f48f58ab600dc6dd48ef8b46359a441c06f041a23c46b480c1023e091c0f18f8f02be220c6de48c780de17746b580c1023e091c0f18f8f02be36fc441c0370fb5192e82c864a908f37e40e18df68c9b019c80045df88ba37ea2d1c4610182156c01d85a31111177602190628b471fd43e6811f02be40ca04cc2f3013114962728e8487833a540e1853c86c71b1c81140a191ba421204cc009056a12ac1778099014239a473c90791d1e137c74d90650f521b1c8118ea68143026417782b5001212ac1b18d9b1b3a0efc7e780a11b410d8e04c82ef001237b41b18e6107821aa473284df0bbd0f061778e610782398c3418061056a12ac3d587a10f4e399c7378e6d09be1dac7328f6b1cd60fb624b87491f710f0627285de86c70bbc15a84ab06c60f041f68e75118e3f3c74083b90f290fb626f8e7720ca1e9436390231cfd0f063558061056a12ac80083bf10963bcc44e88dd1efa1eac1e084df1d0a42143d087491d2e1e9c1f68e9287831774743436380c20bbc15a84ab09b613941b18e751cee231c47e8fcf1d0239f41dc86c10f4a3cfc73f436380c24004425889d1efa1eac746409985de002415a84ab0132366c6d28d9d0d5602846d0906f0f423f3c1dc8ec10b461e9c48b41fd91ba02a67af8f7c8143137c844409985de0ad400484ab1bda02646ef8dd51bae018c35580a91bb63df47e788471ebe0ee450688dd014223d46ec40a189ca0282054cddf05de375c26f80a18f56377204cc2ef0012028405880af01520ad425581fd0a4a193404c8cbd1d1e39a473c80651efa23f45aa8fcf113e3a941dc83c1109a079c0f28ea9053600840b686c106c5026615a8ded013239947308e6300ca1aa424b8f5f11ba42143a487a10f4e39ac73781c31cd9026615a8ded16aa026473a8e731efa1a0c7e788971ebe0ee479588dd03ce421401081650e9636e473d803f0656246204cc063056a37b4441829d01320ee4477491988fa142408548ef8f4e23bc7be8f5f11ba245c84287951d15245e6f6874b0f2a3ac475687b91d5d23be3ca8e969107212c779889d11ba3df474290850e961e9c74c8e910f723a52326c52503fa0bbc00480a1016202bc05482b5095613943268cbd1d1e39a473c8e9b00ca3f347be88fd16aa3f3c754889f1d4a0ee4360884d03ce079414d802102da0d8e19890590c723e5c305810b0df60d8c3a0464d85de028405880af01520ad42558ded110639d473086a91efa3f3c7af83b911ba079c01085950c9a39ea441c4e50bbe139405080b1015e02a415a84ab1bda2d543d58e8d1efa3f3c7af83b911ba) (ReplayFast.packedGroup 6 0x44e6779829aa26f20e443c51358966125a899c04b020d44c67f7853ea25f182411485fd045e0434083804f0a4d025e16481f5012d448e1a180771fde448a896c2b9012544ae358874909860aec4135129872615b45f05127991a0b0465051258cfe0b0436d51238c12180c6cf85388ec31d8465751218996134c6664d9f80fe367a6fbc4d10d0a0b1c6fb4dc78972371a5bec3c716f91ba634886e891f712f447d511f83ee15fc778511d8cd219ac015511b88d614e288cc22d045e11a4024802aa22f0ad43048603222b026429c51138d7e1b9a23dcf2b0fa205e423d4a0b941616a216fc6bf05bd44460918fdb18f50b7e16f86e6a1eb014487a510f856a1b9a886c0e713d1402e032900a8933017c24c510b845a08a4028819ca2130eb40d151078dee3dd2882c2bd03fe02527fdc22d045e3fea65bc05b03de023a62bcc5700aa01246284c5798ae011c65b44238c56108a881c6bf055d44062cb83e8a1ff1aa47b4424d836609321a7c6cb00fe0d3a87ec3a9051143ee07382388df71bec30550f98c26400a87bcf1b0096434287ac3ad219d43ce3bd877d0cf943c63c287770f5d43be0448152a1db114c31b81dd0a3519be33786630efd096622981cd04ad073e31b81cf04b143ae31b81cf0a3543a622981db04ad439e30990d8a1cb184c86c90e39e4a190a870c61321b23c9432248d58c8e053c401c80311a9437e0468152a1bb1a7c6f1900f02020912211c251063b20ac3214319863a108c18c50db8222150a827c635209e150a86cc44101ba08e286bc2a307d543562af85b70ae5434e31287c0a1a3189412050cf8d420a3a866c6251df5432e31a84a70a85432638f8526a18f074c10f50c58c3e3bea80bc61d202d429630e90a4a1871b2415641718aca05c2860c44d06e142fe13784010dae117473c50bd894e3e5a85dc7c91e3142e620b845ea16f01dc15550b58c3a3e72859d07d0f6542c621e826f08020e6a857c507019942b613680cf062942ae0ca823ea1531a7414550a78f921efc3e08e878d323a1c39450a58f921f027ddc66f1f75428e30e87c91f39219634e8288906720cc43250a18c3e3e7284fc5190bda18fa84ec42d072d426e3608740a133183c2e0863ea12f0a2484ac6a10d3a1f0a849c0fb1e45423e2e08572a1170bec18d508989fe149a843c1730ae141fe2af85b50b1141f6436890ca0df141c837507b854e3e4283cc7d9110141d61f283e703aa23fa837c1270199419e34d900ea0cb1b5c3d84253888e18b40de878904a60f2c831c873105d242e36282ac915315cc454890aa0ab20a445c4abd8b822af2829c6d70ea1411e20d809d043d410e78d862506561f0281fc27f076121ae435839a81f303e478d503788021de436b8ec8a067187c80b502d8e421f0280bc7cb1f3940462dc8646a00b1db43bf500382fa08da800c5ed0a313fb630f82409fc306d41e54fd3887a1854073823b830a08ea7e0c6bf05593ee635082889f6b1f7c3d94f7381f23cba7acc82110313d5602882869e7f2bdc0738a889e731a5c1444f2185120a1c331800f055d3c66225841108bd3c3e070811904a23d5477ac80110613bc602e84bd0d6e02547b384989d83081c7c74eb18d2e3abe023828a9d5b3aa427081d501713aa6270908e9d4f1a547f64ea583f235cc41c80969d470594105804b03413a860208dd51e423d8a74fc0751de13a7635b829a9d373de43bf4e9982ce0e1274bce6b08750d4603b835091071a1401987e70fca3d0477988c104f6220c21e82fb100d363604a8d8d012d201e355805d1106201c14e486190c20ce2403c375088a0ce443188069d2b3da4740c54f1d013a4e8168f629d23138c80741238ada048a747c1431ed1211e03b88469d1b1a5c4944e8b8096068c78690349d0f19d43bf4e1790f6215418d43bf806213245aa4299809a0a2a0dfc7e5101a3bcc3f382631ae20efc0b0865d0532385c0df4e8588b610ea740c88b08f921d643a85889bbb01446ee489b8d1e226a73ec6371ddd39ee007828c9ceb1dbc1c2434f8d4601541a74e7380a21a841d6828c9cdf1a8c02a848e9cdb0c2c21d4e6b8dfa0c2a733c0350129399633a86650efd398e2cc84d71dfd37de01786a502961d24471c8e3012537d63518055201d37ce2c9858d0c1506260c4827a9bd707fc04b43ed8d4a0fb26f4c0551419378e0298ef49bc300d47b44ddf89b2403a506c2d5141914ce29990369bbb0bac34b8ddb874e0a326eac38f1ba9376634986e49baf1a3c23e4dd58d1a09ea48ac68f1229371e357802f02963da26dfc5010dfd36f635e86e8907b0dec1f44189907a06226ddc1650a3536e6358829a9b6f02a43f24da98d2a138c3754b4b87d60efc5a54da78d6201740a4833501263dcc14d4da58d7a13743754da380f628326d0c9110cc60a34145839d063e3cf421d83d30555367e36582ae9b3b0c7c21d4d9b80b23fdc7b38090946b01c405c4843877e28d2203c843080d35d623e8f190db535ce01f838d04f535c603383bf053935be350828c9adb0dec22883e89ad7198c1454d698d2e13846b3c6bd0dd535960e481709ac301bc10680b89a8f0bb40238071141934fe34b828a99771a542d64cb980821a3c5aa838d182f224c3ee827a96b32c5c13b4b558ad611fa58bc0a9106d07f60fe86da95c3401424c4a5b8d1e)) (q (ReplayFast.packedGroup 6 0x1da23ebc2270fad13f623284fc99af110464442e38d420b8a66ac0411bad1ba616d86e899a701ac74e4cd18d4243f2667c6bd1d4d33362648fda824700fc0914ccb80de3b02663c07d1cc53316227900c916f08a445b413f8c7204fa196c69d065931661d28c5898af1a7c62b49ff80aa27fa65fc6250f7d32f61768eb0996b01fc77f4cb3889e43aa653c6110a96191264dd09d0629322630c90fa990f3cbc87b810a990b0a847c84c83890e188c86e4c7f8c2e436262ec61918b904fe22a813f04bd31f631486130c8507760ee9080917f22fc1274c7b84a23bd40a84c798c5a06cc1274c7789fe188463ac7270a5931ce31c8c71825e3bba637c5b31e0131ae0e6845307c931a62a7814e98cf1a5c1974c65829e1fec3fe8eed114a40041284c5b98b614fa630c7270349317e3f1825098bb037c11c4c5b9f1201e429c45218c22191228ec04705ca44ea196c04d065a0a3a213c51d0a42182a1e7c0350d061aa41e780950fce1f947958f5f08fe16d424c43cf8d5200d434185c70b7a3a2423f43cd879e109c1e64c5982ce39d244dcf411135315e029848e98ab0104347847e98a701bc0b2820703cd31463e78fbf1ae1312e631814518d9312603583ec85c70b8c87e4c479e760a6a60bc68f0082305a4a3c06b128d305e0918393182d3116020868f1eb926c616a8602933f007c7bf49938f3e07e47d9883e928f1adc838480d8d1e3a923cfc68f1ae51e6e3cd89b302fe271a3cdc185030226c2291c69b009e148c24747618d0611f2301c04d0ec10f66651879f0f36180c40686bd07b21cac3048538901b1d7c348910e8f371d7c34882b5200d0f6615a8099101a0f643488c51056a331c65f8cdf19ce0af41948ccb21fa1e6c672480d856a1a443af91129013014489d43d990120f643dc8c6090130f64628875f0d220ad48038f8318bd1e7e6518c5107b20ad4629880d0d3a0ca487e879f224e316c62c87a518b91e7e651880d0d3a0ad41948289070e314c87e8c5122760154028802d001e013413683d90c06181c65391231fca16a4404879f128e31d46398c6b18ee31c489089931fb51e7e6438c850f3e32224a3c059128e33746668c6518f63384890814503de3fa48884947928e16046718cd318fe1a0c1df89939e5a409a4a3c99f132631fc4a38c689327264c3cf8c7c9327251c3cf8c66928f01640608947199e1e9466848098c06181c2d4802d18ae31646248c451896311c62f8461204e15ac0b080c100c2160440489930f992036406911691e701dc64d480d87b2331462a880d001e01dc63788f30286051463c8c6691e70ad46288c5307b233146538c8318aa3374406807f19aa15fc25e8cbd006607dc02d901e901b0ad46288c5307b233146538c8318aa32f40198cdd03ee016c30186071fca338c2d48cb3101a1f9404884ab097a3bfc66a480d8b0207dc02d82b51ebe1fd44068ff119aa367c80a833106860ee463788f3038132ce1ec8cc518aa050c64d8c6f0292335a653c22d0c06181c115807b07c60f5481c85a503d531561638c8a98a70f646298c55194e44a262acc551eb6316a629c3d9056a44ec62982b5001e4462628c3d9056a18242fe911518a21a7489d8329009a0154294902518a6448c6594c53996a316c62982bf18a932ce3048c51056a44ec00786032261314688a83d9056a18243018c512246447462a8f5b1966316a88ec2b507b2445462891230c12180c88e8cb32251447615a83d9222a314489186090c06329c659c6e909ba14ea628ccb318a2314c15b8c54a22b0f6415a86090c06450488e86912229450615a85fd0d3a450263cc229045e31e265fccc7057232fa8a0c32921fa44f622e87bea04b1d7c8128ffaa22b369488a51199fde180c30491230a7d3316662911918b5447689e8c4c98df31d41638c6e9907321c1638c82a22f0f646264cc399220b246504cb5a22e4472659ccb505860af46594cb599860ae465a513d99160b1c650512999920b1c65a4ca78592329a662d129198a0ae465e512985820b1c659511d99920b04661511998a60aec628511785920af46624f5b858a0b246284ca798b60b0c65e46e98ebe1afc3744c9b845e08ac1a18140992b081c0594c8181320d4a63cc32b020d1d8634e832d05150f663b083d9191a234635f88d087b30f6464882b5056e31e2505ca0b058a0afc6594a0b996a0aec661476187b20ad46488ca1058a31e21ecc2b507b2085c3b08a0b1fca3d6c10b8603041a181c7f285a90c123aa488a4a0b87b2083410b82b50c06181c64a8c810d2213845058ea8992b445c6404761856a01b403880730ec2320615a913f18f3325464547618c06182404c854287b30ad464a8761045a08ac640806f03c607841ec83d5191644fc3af8c78992b011c89d4c798dda180c30384e109d216923b0c7610086011402380490c1217f4294843918c6322c64a8c791936143465787b9076a44a46534ffb8ebe1a443944dbd8ebe1a446de4761834e0ad430485fd227a23948a080b90bba02cc7fd91430ec24464294911d0e520d5c37382b51ff60abc89f8c8aa23b08b4117911ca233180c30384e709ca446426d85a704ce44fc0015143845a08bc33b86790055450603988e50a8144fe64682bb194144f615a913b865242a289ccf6d20791a3644483312271062634683930311) (ReplayFast.packedGroup 6 0xb1468b415fa2fe057c1f4511da2ba33e46fe82c11c2143f65268bc70b8e081287dc3ab21a1436e45288010a32053c27b90daa13b14642f88572a11f1e242af88bf8c5a22fa7c2c0df1aa53c267ac82049897185c6254d939f12003c7c24cf183963eda626c6251e360cac3e14c4b82fe08da5e8c2bb1bf91c960e8907a850b0d841aa8b79050a102422b836708ba1c945e890b70556444c03d8bd304ae312c19490fb1f7d312e142840917a242dc22e890b1e62364a5e8c28508ae10245e84bb582fe4352142c35505090c061fe8b4e850b2de41808143050a08ac2278bb5189631341bd8cf1087645846fe831f22ca33e2626caff19f202245394c4b918a4504037843722e602cc141804522392ed6780828495ff0fec2028a56850b0d9c180814315fe116c5da837b050a453c8a88f9b063e0c9c21d912318963132142c37b02860f9c8bf9141050a32448a68cf91f8e05146a64285a2be0a148ae4bb5a2c60a4415690c3216e0aac76086bf00f62ed257fc45f06020d9c218844b15fe3cc448590b71d8245bc7cd83291b2745c43e04c6b8d8a1d02180c1430602113c22f836716f2364c602837b19e231aa6c9cbd318863c246c990758dae0fec7084f0984563c34334877d2139364e1498fd922911c963be87250f790c061b3908f230a116c6028b7906022cb2479d0fd0e810c061bd814317a626ac62181190dae0c048a888f31e12364a180c37b22fe41d40e881c722da0c028a8d1511fb146168478f19180945be35f916ea11f2cb41dc8b7917a6046414983fb211d456e35d915b0f25180606f8234819b180407880cca307127c29e518189fe389a8bfc37b07c945f628d80751ddd45ee0cc80ff047d45e6059917322ef011411f51758456096c12b5173808602ca8b8c5f70bf6150a8b7d1510dcd401e27f8542850b0a148034e27893a18d429c4c0380da050400888e497a31174657845d06ce382477f8dfb05760ae47298d090dda139c2708e3f1c4e38c434780411b1a2f441498c02a2a30a1434983b09987330c6264cf186f633c48a84d9d8d9201dc1574cf184560dec0e681db22823d2c6ce8f9a976b33c45268bb501120fe467c4cf1980a43ec678908f0786365a8b6c22f191a32940a0833518d92bfe0a18aff176a2c4452b8119011210146c58cf922b301b48ac80b295ff050c1fd8aff1bfa0a4c5268089036233e46e4806f02d645028b5c06d016e4566008814095ff456457f5163980a050c8b18a4d15fe02241fc81b11b9233e48b4cfa900de02ca8b1d1631bfa0fe453951678ace182a8b2c2b91bcd458e1498c04a2c336748afd15f05860af46f2515f99ee0adc67a515da2ba0afc15e8d02a2bb38141648cf6a2b7199c373509da13a44c26c2c089080a33e26c1c55502a133c66788d83059236128acc2932291450603791410165455e1bd81cd22a231aa8aaceb91a360b0c73851318c72146c8988eeea2a70b146f2515187d21b24157807704ad453e477914185064502479c8f318d93c261a4843a860310ec7848197060145366488d8b08763d5e03a8f56a29701c47f5514987f637f2780c44f08bd16de2db8f00a28f022c2e78204a28b01ec8275143a08a169a8a0c045075d1c561be8165075d1c4609a8eee8cb31c5432c8710a26b18d465a46ff8c121bfa39cc739075d44c60e28134a25f1c0418d4c278a9e309a801c307200531962a7861518c917be24e84ec878b3bb408c83c50bde0942894c31b0e021c2c0d28c2ca24f0a041d7512585020eda890c7010f720c5c13683b0a23b0cbc3dc83b6a23718848285119832e0eba38fc71f0349445e63f8c38859b0a4c1665115967a04645745111860a10ea0c5c49d0a79061e29e901506a500160c58005030d443e13683b69fe309ac7f851058222095a87ec30308750f161128eed10be0f1443d50fb82322cb2834c1cb20d143ae3ba83b69e1310ec1d78283060104ee7848830826b04ec09a50dd8892094281dc13d207504e62ea821e826704e4099509d8506065c1db508187f24202752c11908923a92847cd8b216e37f2840c2931bf941c642d8824a0733e240078798a04f01ec1575025832206640154133826600aa810c3b107664036028828aa007141437f4ff186fa00aa1e2c337078a092a7f4c191005514062808503061514b62fe8609225e14b26c4cd891b0e0aec6c940099e1a002421d4fe5809a34fa7edcf2f0482012c3cc4fbf9b0e364c16382bb19e63b046c44fb386fe10ea7c1c46908d613aa7bfc1bd04953d6e5668c5d18410ed61bf83b49e7723a441d4f2d88da446a787c0b309dd1cc647687309dff0e746ce4ec180e20aaa758c0c906153a9e1ce843a9d4b18b41284e9d82223bba744c1190362092a740c453087539d60de862d049d398e36b8e529baf128429e4739886e0cba39bc7370e7219f26d1c6350a7d06fe07090ee80cf019c0df4da188923c3a6c6c5551d01240e25689028ab312b42ac4d7385a636821e7c4b1079d314635b8c50989312dc6244ce78d564492672c05d2209338e307908e99c3019481043ed896e0fb216ac2d51b45209e261882699071a7c6414c6f8c5231ba66fc05f22690936316824c996f00c465b4cdd887e400a5aac02f1b19245601c891494b7010452d4595807e2d52113c04f0b29058e11381628deb1edc37a47698f6a)))) (q (q (q (ReplayFast.packedGroup 6 0x61c0f48cf9146205ac52b41879b16050c3918e0d030e05246018cf9003e45ca0b5c299050a050c88a816b1b9206c45395143967a324478681df050a050c08690fd224e3e4c310843706fe1f0c3918c03030d45060ef844d05320d6451d8c911e1a117c1ae87b91886384c8a090d1074a10ec19f9142a2830a6451d8c430ef645048a1ce1520631d1c7064299980a0a1420b81df06b20a648669031215f34546a6503187f62de214cd0cd03be0a140a1841706b240c41178439053140c60ef844d082e0d640a190cd050a0434310912706fa450c857800f032e010c1108219206207aa8a1c143050a077c866844d082e0d64893837f1e1a043431090fd22821f0c3918c02a2830a140a190fd03be1df460150af82860a140ef90cd089a105c1ac912706fe10dc786810700323e4c1a98feb0cc642ba893d111053128c6518808915d14466007819c92c340843e1492f925e10144b0499d821e1a824bfc01721e625361d9805107610a66899829884a7044481d894d12fe094c4ce51158032003c08550fd804a005c083449b8936041c117843a85030a0488c50fb80862eea857cf93020e061c0128c028dbb1b7424f84eea0c7081c7adc6a1008e0eba7acc70b1c2530460ca82992155297652e85cf0b8e304252eca690b8a29726a8c143021a23146a6499d933a18d47824d1b857e346a69ec6970d260eda67bc49d19eb18d48a1487790ee24323cbc6c90f2d30c618290ae94772bfc5a783fd14750f2683183c88d430ebc350828a98071cf439f867c96d7076c0eb802a967b012c02683b6893710dc18281070096449a0efc1df0812126a588cd0319ee0aec67a4aa58a0e321a24dc1df08ba126a4c3cc0516f20a4c5e9449b83be105420b828507e2050c7f08aa521f6126c6188f5901ba0dc438f8f5b0e021ef41d58d3d14e605fc0448b6a893743ec0a1845706e21c7c24d88c5967a2a6c06f8b9a89370fc4552814319d602ec76084ab1a962c4453988c5034e01bc4c38013008a011c02481e71a7a35246a785790c6e1a3c7778111093a05346a887ff0d6e01ac24d881b112e080c795859496233b046a58143180634ec08c8b11222943ee0a1810d0e3e0dc27f0d0fb197d39ae0a58e3e819303247354f59945202245474ec388ba357a632d173008600640834c31948a022459a4a5794ae02245a74bc780de45ca5c0c5c718612cf606e8ec2954b2a945c08a4d167a2f1c044817f18fe3d6487e49a790424362388cad914e605fc61c45fb8f123f82180c5650c1506660cc912683bf077c2fd86250452113c86890f71e1a0644121c6391e0a1c420efcb2d06021f1c5e98285175e46142fd90d1032205cc87b86251df6345c5398229028604644d389ab1872171c6328c2d048600ac8a0837b089610ec1b8830b054619d433683e722fe077c3c85141980a45041fe81b1102e08028c2c3010f8e310a8a8c635200d0a46776885f04960cdc0d3829107c931963858c64a283345c7769141165920be4179039903608027f4c2290c4622dc1218fe898cb03846324fe99fd209027dfc0e118d11f5e1bb87d685331a8414c83ae8d430ebc35083b29e2f114c1f34e8180fa079a37cc8a5116214542f8856e8d670dec74043019e022cb41428bd3060217ec65f877b0eea434c34c86251df63c041148143175e3efc78683711e2e0dec74d86b30df20c2c1228019004a19f4152917f07ce1e3c7c74f179a2e0bec539811922823014418882f03620ff4400886310361f7c19c8337188630e42e3820102e60914067814f0e923c5a7dfca730232050c2258c0503620ff478d8d8b1b9201d47c443018bf63c045e986251df60a1438f845f165a112c8698cbf02860464539836d0ebe434478d90f520723efc1808d8a85f305cc868426d876210ec13682f9062d40861d8869d20411406280843aa2833a246024b1185262c42887c6b308753bd677a814c8bf72b6411185fb230a2f4c8a0844101ba0bec887915106e60dec8a6887b0bd2310c86c882510b6422c380870b0f8618846165187823231928c2c5fb0f8e1ef438f870117a645047adc44101ba0bec7ad9125a0e20c6a83cc19722490a5614b829520f1078603a81e0a21f110440f88550466443c18a515188820ec41d9826d02e645428b6c405011208128a8d1230465443e0b9910ea22f01b40594891809e3e4a2fdc5fb15b117f63e3845e8bf717ec2fe8775050a0e1c5e99151175e29cc88b80dd08820bec41288231002216c459814f029a0c6c18a80330112022c344827b107e22448b78c390c2e45b28b7c50b19a945b60bf85c70aed45962278eeea2c715540a951618daa1d428a8c44f1ea1453e6cf853c8bfb0a142fd844f08be1f1c5d78bd31ea245248a685fd15b145362228c04a29318e477b4f5182223d422fdd14117a61df43bd8d170bf62cb456c81190bfb0bec22080dd188630e430b8c7f1212207c412885f10b60ce43a3831a8bf71f1c38f914906da2b6438f8d1705f6110406e8f5b103e209442f880110b60c6c18a87010f8217dc2fd85fd1e1a45344a68ae9229e0cdc15c814ca29f044439b853ea29b046419b814d05722de28a4cad90896345c17d84411eb6207c59683c5878a30127adc44118fe3d6a3e9c7d3012945061428baea24741c418a4d1788922cb268acad901ba2eba685cd151a16) (ReplayFast.packedGroup 6 0x65c81d4a6780ea01dc8bf4a098b8217245044a2d8b9a170451649db8b82276a518c449084524be358884890f718142a1486b8b82299a3d8c5cd0f61213e3148584839f04bc0e748058a8e45823bfc67b0cd21dfa24dc45318e50b2e073870b125d077e6f38f391c21066e5fa819b150e2de462180d314460d6c5e99093185a126c1b28baf04de10f417d870b062e32fc86888590eea05cc435419b97ea201463d8c7103362a1c1b2835b03be310c5bc8ad9175e2f4c602843f04de0bec1f9837505261edc36b82cb109e330443d480597ea2a1c402840116f120164028a309a2b3d8435c8ee0850b1de41424cf18b7a06cc4178c7898e318e42278c7098f7034c5114a8781a60dac5114a5783a20a9c1f5499f9f323d5411f499387ba3cf242ac035132508ee642823b0cf9078628981e090a300841c08e968fff03fc0c9823e8b9f011c05945138042006c0a0434d813214aa138c14b1abd091615b8dec8477267c0128140835f1dc41c241a9887e185c11d419b844608945434175838e0d3206ac1d300da087a069ca57165a310c069819b10aa434c6308701185a03541aa8f1b1e3230e45e980cf02ea461a06acc61185a434c380862506aa05ac5fa8b7914e60ffc044854f165a26944d48bd31a2e046463d81510bda178c3fd87fd0ffe3bb4452881b10a2092c2898519035e06a401d80cf01aa1f34122888902e608141ff86d70b8e173c167827108fd2156069816b0f6e2fd45bc8855175d066e52b8b2d188605ac5fa8ad9087e066c6308c2d0a9e317406f88251002053c08c835517a5066e0b58bf503362eba52bccf12086113c6788c4302d62fd456c843f18c2295c6164cf181a6050c12e83709463067c5188db4959b046463d4a3190ce28c4514486782fa2b32431cb7704de2eb242ac26f1bf520c6860845e900b104470d419b81a6066c0b5826f1bf61ede7dc88650f7917a60678f1a81a70ad406943c58222368a1ccc13519e200aa19bc7810f5d0a560c090d482eb111c60240db85f610f440240d39aa2066c1b083591a2a434c3808cbf0eea05ac0ef8c0501a6106c78d80cf175e2fd45e98b2d0bd210f417d8375044a324c70b40d3980a077c0b58baf17ea26944d48bd3165a29cc2f4843d05f60dd411281191d120f14416883110aa219c402886321160c5c1cc87b50f6e0cdc06d80d304ea05d414a4d519aa2066a6add0d121ee06826a8d0d3197e08a42278f011e3643442078c5906b20d848874d158896103c22f4c898c7208a47868623116e13fc7838242850b10fc1428406990b008c00e814097a31cbc367874e978f1e242da87ae967b0fd41e5439582e60e521cbc375072d2b360c08acc94af037c62e854f104a20047a8814e83372de41b0819a850b06141424a4d82fe36aa51dc38107d1243e0d9820090c312f435b890e8bd30fdc602438b8ed61e4a0cdc19b06b22de20cdcbaf07162b640b58bf503362f4a18ac7790731066e17d80dd0336345c18a87fd105a2cb462181191d4a3efc2f4814f187e30b4395855509fe389c60d45e985f6218418ac0dd10420c542f490d8946305f40c28a68925f422c8388c888337066c5d7439f8ed619bc3c9419b83360e2e1b68b7883372b645bc838b033508ce3138e9c83bf45345e9419b81ba113c0a181df0336106c22e8233149a05f46af839f1b6908ce06e82fb0465066e06e816b0286066c6598795180a094c1fb8e188717103c06e816b02862fd48a4819b94e605f4201819a846711046218a7302fa08cc412885b22510c5622082231042215c402823307160c52462d03910450e7e1cf9132833735346d5804b03350d361c08c8481930d340644389885a0e2418a47118d2e0a3224dc40117e90a462248290880f10fc30b8185046d0e963809052867f111c73a429f904208da142cf1d0731077e0b58bf4830f01346b7416b82d610240ef835902860a1414f81df030e05aa14ccbd11c21061e868837b0c4a258487a8451045210ec1828c8703223f7478690f71e36433414c8f3d22fe0cfc0c38de71bfa0ae45e38cf8867f45fc1bd83e7125e43cc01586bb00de45745bc429f82d610240ef8359053e050c14281df02d60dec228849b08be0cfc31089610f720e9411686090a5e27fc7bb83ae874b0dec2288f0d1fba10ec79e833d07ce45fc4ce8013001e25fc3c78fa4867f077c0b5845108be0a7c0a1828506f6126c1d288c51aa2318c4978f0d1fba10ec79e833f07ce45fc6218d5b080e0ecc087c3b100a2043a203c7b921e6356435d87451aad0a7e0ef835902860a140ef816b06f6114424d8f19053e18844b087b922350a7e0b58143050a077c1bd8451093607b41dc8331070e23146a88c6308763cf419f833d22fe352c6ad8d3b20c6018c3588ceb053e0af4203449b8e22041c24d822f224d1c46026804b075d0e961ae81de86e704346af42999fc2117a0b5c1df04ba05aa129c789187d061e2848331074a43d43dc8f3d0876379c7098dfd067a0cfc3448d8b1c2a018c37986b10536211447390310e1905ae0b58187050a3c6c68a8ec2830f05ac78d81df05320a141ac8a3b215d05ae0b5818708ba3f820c3c28502d6050c0868621227a0a640b583ab08ba1c446da416b850a45040ef844d06b20a6451d91430c4a25841bf843706e61f0c8688191167a3244786814304a6)) (q (ReplayFast.packedGroup 6 0x19c4334846b08d213ac05886e6923b152c48e4a0fa38e11ac2348e1f23a638a249ec6130c1e24f2503ca0f0a96281a2c1c46b08d238a46e68e0d1c6a387c71e8dad02c207c42c151d98bb212d268fcd1f1195475e2ed8e4a87eb06041fa482b9056190249dc6130c2224ea566c4491599475677690ae8eff3bec3bf492d8b9a16e449651d18f8e434c39091870c4a00941b78c86a39f185c8ccc7791e051c7e31290d30e3e4662694c6211a5146663908c86a2bf101c82a8572a19311b4234862301f614a27c1c7c720593ade3c48eb69a0712cc6814edb815a088276ac2290c4a3c12769c37b08120eca768c37b0812112c1f24ecf99ae39f67928646923b155c48e4dcb9a120ae47044bf3a2be2fca6e1c17f233134be465863e9a5311b423490c88eb334bc69487590ca534be697863108d6007c23680250a763cb46e183470281370e33b8f2d0ce209743a04d2f9a5219c4334846b08d21b9437380af09d9260614989809a5312d47c18988929f253c08c897292ef255c08c89769a4b12d44c448c78ef2370a25dc44f1cf912d64638d25096a372c8e884ba9a4b11a46e5846b1c3912ee235846909763b4c2668ece897712ec25a8ed6918f231c2348d291a5e0bcc6924e2b8bee0902697c46b1c5534a62358e2b095619c433486eb08d234966928ed509623b72692c4b7095a3b62463cd251a5111be235846f118d34a623584691da234a469784ad1a613b4623584691db612e42628ed09db711ac2348ed509663b6a8e5c6690ce211ac23491ca8eb31d64796c6311e59372e23591cf23a2372a8e9c4b11c69474671f84ab0ce219a43b186e4a39f13042568e2aa38f11ac23491c71c3a12dc71051c7895a130c7164d2d8ce219a43724d25a38e11ac2348d2d1a4a12d46934d2d898212bc69651c78992471a8e6c8cb0c8d472e27691c909d5388e2878e22a39302bc37351c788d611a426784bd1d9d1206826823a87a715b424043d187a60f428e2c6630cda1ca28e1c0710b41470602c814909a2024a8dec05b237946fe34286daa37b00cc0fa82c30129467e343919e9b9746f47208e33096e38aa2c0c6d90daa2baa2bec57d1b961604717457d8afe15f46e951bda37a38d425d8e28a37b133425a8e2c911712b4445916e88ff010423f51918c3a46428ddc4e31be946e610b80b8992b01bc64a51b78582017462351b580ca051c2ac51b3868e14ea8d8c0652081467e01d919e98a70ee42bc8c52a35f017c01881f90129376e0288dda8e1f1bcc3a2870ea20340548808cb4a35b016c0fa8e66a35700d40e148e791ce1c328d4d0190129469e36487909fc71a0c2658fe2835706ac3e8503d9b6e40f283bd0771815469602683272347055c3cc510980aa44228d0c02f0296024a8cfc51108f9399e2658e66800312b42858687092e000423e519d8d2e0b9c1948288a3371d1c37983130e1d311e3558c469bcb2c4416382c11bc923160bf88c51895455630d8f9c8c6718cc227851a87eb06c42f383f5105d061e1d4818698a30adc628501380de011480948399072375221ac439086a0f92689d155057a0adc6894f7b85ce3dea896c03322593f9619389fe9ef70c9c7f24c0b8d6e3dea176c2ed0c052fce6f38dfd057233e2431c86317e5283e6058a0f0a8a2852605c5530a9a302a503c5510aae281a88cc01b2231466611a8f250c81465e2e68646a32b183c31490d5209219028c9c1b1088e0c728c8c7c90f7d463e7ef824ea31b1b5c1fd87b2a3171d348c4c7e1119d461e3e3871ea30b09bc6f64dbf8e3236fa8bfc6d71c21459e31485b90c85458603b9102a1f70a1c144800f0cc63faa300c6190c010f3e02f83ce9eff111c7bf4175882605d287cc15b21f541e620c9078a0071a4c16f4c31887e43e209bc13718611cf639e9002a2bb00cc6f648078582201a441c2c1110511ee230847aa14f18748534c9b887a326a0f9c46103e534d669484c31a6945362208238a28713fc1bf51418c562bb289ec0fd18ed41ae133906aa26717045414d65831e3592894c62b0c522caa893c1191461443e31589dea1bb01ec7c750c18c6a150a857c11921b941c631a85a690f717fc43d4a5f8b9a172452f43e387c61692831c441046d40e60108013021540c62888d529fbb18943e14abb8a9a154c55d4fdb8b9217344da4fbf89963b52359c22b0d653e966fa83270a553dde81282409acb15946b24f439e86121c7a6869f076d3d463128fda9e0f1a4c34b83b09dc32b442e18a2a9d87170c5e54eb38c2618443078ac0964716e42e08b229d3b16e42e08c349d2f43cc3e14e898c26183c4e6437f8c42149a1bec37d06fe459a73ac6230a4d39a60d3831c9cc3112418e49d393a6270c66b89d894f3037c53c40f781ee00aa6b2c37d1ac90a6614c8de69c2f36b46f68e1f1972383270ac011001e05026e4c82104712af62e48abc9aa3390470182bf1c1d347e4108cd699e733cc68f8d511aa521ae2e6886a9aa3051467f4d1f828e05246754d1180e6011c05b4cf39b1e34ec0a58cf2863b18ac18e824e9a1b038406e8a8090d716e44354d0b93b2039c4e14cc19982344468682bb058e342a688ccc105920afc6854d0d9a1a0b047304cc19982344415b82c31a15344675982b91a3d330673c8e69057a344263dc5cd0b9228da639ce351c1a1e9c71d4a87831e) (ReplayFast.packedGroup 6 0x45ba47ec6ab00ba0b0c0198933053a23f41fe809491fb1a1447e87e69267017434282c3006621144258f410fd609ec2018094925b0cac8d1488389963cca334c05d110619a2493c1491ed1247e0288a0c869f0b441a7491da2720efa481c6b700d6363448191be914f01a41f6486180e20b64817485582ca081c022889a8ebb1aac424467b83fe2182170c07105c240ba33bc9151eda4682257c4af18a119c616c8a348cd301748964063866a018c623454382b63f22236c2dd237111ae35d879087cf05fc11a423b886e0eba0e6c0c119c103de137831881df005c07780f681f7005c07a9034815f004c7d34029974e170c52340259166229a00fc2c310a9005e0578365124e005c00f86391da9007e1f380fb0cee19c4334846b0cf608ec29e4017803e005c05786770ce219a433d8355047625dc4b98d96803f03ec235846d0c7214e200bc6710cee0f9c33d8669004a08ec3c0801701f611ac014801f08da24cc0e685430c6a26140f186ef889624ea012c0171266005c3ae89ab07ce00944b78781089e08ac2e681cd0902261431b8f050c42247432388cb104224b2240c4091e8d07363ae89ab039a155c4be894308df173473a43e786aa02ba00bc0af06aa005a0e6c96f135d005e4a7895d0ce2007c15781cd12de19a4373878112d20f9c4c2801708ba398c240401792d219c4334801f055e1b9c3c08017223a02dc2ea846e87cf112c20883eb07ce41b488e820f0872247c37741cd8f0232cc0e6898492bb0d84057494f929e02bc1aa8025815e00a400f8017004a0d84835494f929e2574338867b19661e424aec0af06aa253c33886770cf619a411d80fb08d611b44ae497381f619c4235846d0cf625768608790929f25bc05786710cd20d841aa86e7129e25744b986d71ca1258e7038e59066a365a4a7c96f0ce219a405783610dce253c72886d712d1253e057836112de258c4a781cd1302381a4a7c0af12de0d5433b86710cd219ec11d894f1b2d25be1b380ae92af20844659196927b1104625493b881220f248fc6690cf6112c74d47c59b9637ea3bfc7011e3d1d664d388ca839b10440e683ea8b0703746af44818ce219dc33d86690476253c6cc44698b724392126c62b21c902be2c1918712ae02bc12680ad08d211ac33886691345093605789570b0603ec33b86710cd211ac33d84690efe3e1431182410eb2084c27784810dcd02be2c180af230e26ba057c5830eba26ac0578557049a4324493424d8b061d0c49d89571f0a03ec2358469049a1f14276424d88da1d744d580fb08d616c429c8e27209a14f43138111127a0932057c5830e86255c07d86770ce219a4235867b015e247c240c359090214f2057c1430b061d0c49d89570956142407d866908d6005c2348e1f1c5238e4357896f1bda0a2c15a80af1bc233fa4b7ccd511123d7c7fb81571b1d255e4c4877f1a5a283a49dc46d08d214a4570852a8f8b055429e477fa30e160a32ac5cd0c85160e3ae858308da03ec23585390c6a47644c445838b0611a4235865509de19dc33487290efe005c01287c502b6042a32ac655002e009408586770cd2160c394877f0f8b264423484b48cab160c33886691a49160e1b7877f0ce211ac00f80170cf611a43e3865509d613bc1b680b31e32085c109820f0f26160a32ac6771ff61f1c07d846b0caa1f023bfc46b01f6195449d895708da389c3e291d10eba1dfa49dc95708d603ec29e811108da14e431c86271c4e1f142d8875d135619c43348469127625bc12680ad13473494277424d8c862324776824c92df0dbc4ab424d849a24ca4abc46b01f614f423685390c721d744d586770ce219a433d89568f8b11ac3ae89ab01f619dc338866908da19ec29c853d0c721f144abc91d06ba08ea3e2c0fb08d614f4234815909d91d7607d8f2c849b255c12689a281f71d744d580fb0f8a1d7485a89aa8ebb03ec6948991002e00943ae836f06ce249c4b7810b0a9a03846bf4e759cfa30c26e1c5c31b8534a669480fa9b9314342858d589a4b0dac3734ae18cee19a44c5c6210e51247e338866908d6007c00b8469131512d670f90311c6d03ee4d786710cee1d04235846d01f618c48d940fb81f6050c48f84b50b621cac23684691356155c87e8e7513371c04098d18b0c8d03ee48f86710cee1d0425a85b108d611b423489270262416429d85290c6a18c406780fb01fa26ac4d1896f128631f422086131b92232a4c2c9850f12268a4c5c6e71e1d247e33b8671123e0d6c3a0477f8cee19a407c87290f861dfc2ed491f8ce219dc3a0898b0bee18c44d58025123e0d54643498b8ce219dc3a0846b08da46ca496c9271322250c4cd893302fe1802165c44105951d66235846915c115fe09d8250896b19dc338874104ba12d4692857f0eb226ac4d789910a9619dc33887411a4a0cc4496457f88d611b4234862309da14a407d8ed521a218d466589270eb226ac23589af1346155c7148e330afe373225ac4b513162624338866908d611a427684eb239243f623684691f0a1c9c1bf4f8588da11a487e86210a51262e3ac89ab1a4a472c48fc91d004a005c084894313223e14493491d923a247c2a6898a95c3471c276494f929e247a496ce3308d638a43ac89ab096a19c4334846909da13ac8e386e7125a0ad417085791c021adc0358ae0a38f))) (q (q (ReplayFast.packedGroup 6 0x39441138d0703ce0bc470c8255057200cc02e80950fce1f947a08dd51cba109c6d98de309b202a2213c0b51ca2079c1788e19044e341c019805d0572095404a87e50fce3d041c6827b0d1239543af8fe7015302a47174311844e341c01982b900ba095404a87e71e82375472e87e51ebe3bcc34a8cab0af2302c71784d91bc614dc29a8db31cb20e34358848704f635c43448dd31caa167c213425583fe07e47248fd51b65079e05a8e51044e341c15c80330d2a0c4424684d909c638bc724911f1ba619a46d9805302ca079c2bc90771de20ee40f68f3704aa123c644819c83cf02d472882271a0e0ae4019848d09b238bc2718e49223e374c18886691b66059402e8cab100e1f948d080951aba07b45058f8f03ce114c7864807816a39441138d07091a13647178311015119a605a8e51044e341c15c8e4900ba40f2246c0b51ca2089c68382b906221a544f0814b091a3572188c6950972133c7178da51c91089e036815905e622b205ac6691aba013c0618157044e39543a583111a0e01b405a84ab099a02dc72482ef1eca3a4c70c40b580da055c02782bb0d561a1436d88df11ba3d0477980a91c5e136c05b80b505de386443c8d711bc90c463348d5d02ae030c1138e550e960aec3558685022232a46558cad00ba00cc26888fd19ce46dc70c88df11ba23841988f411de61fac460827b053a0254188830f06ea111443e880710e6312459e8e2f034e01e422b825a8cd304446548cad1e76341c02e84d1029637dc3344f3b80da056479d84e51c923e163d58f779c323dd622e8e5e9e77012405b8f2d85de38643d58e491e4f3d94749c7a71cb937966d982071ba5368629b8d968917122c72a4d25899e38f2652c4c51c7932867128c53895a38f2422c6b700d621544228897053a314c60548e78b323922398c6a50e920ad4261908511be3cac3418b1119aa00d46fc82e51a0d1c3e1648d068003142c37987490d4a1a0c387800111ce225a387c6f30e6222221d1d05d1cb2386416c82c51bf2011c28e8e55192a13947128e3d0a161e9c72e8e731ade0e8c6d98f5b007e0c340e18f270e1d32563d58e48991b01c40238d729917392465587ab0f4a386472e80bd1bf20aec7038f290d9a13aa642c2ef0f563862636c677003e3574631cc031b65283e03a80790af9282e0fd81f71b66300c6e94981806a1324749450f82c20f0c0f881c084f3143c34482791e76466a4bfcb4915262de45ba8a3f12eb30c47928cc492cf260409f495f8c46283a4adc4471bc90f9e30b83e692b306148e743d3807e0f4a4a9c2c923591c3e33f870e928b18ac6d0426b84d6349249bc04519291206225848085c313a417042dd85ba470a49ac4b72361090e115824288f700fc23d4851845a21421bec43906f9248e1948fa48bf70ff42fd491b802a25fa1c4c42107112036161880c8503106414046798aa6155c5ae46738c1e2dba2ebc381038e3e4219ac5d70ca509a633c845b0ce619e43358335056a1b9c133826904d6099421d845d1416328233cc26904d619e4657843a8cf3099c13283351c1237ec15b84571c350cd6013836b12cd009e0138922821318ac73185570fc5009e8518143002a09a41358023004e0cd48c3835d190a19e41b38109126e0db46318d3b0876246c22b895912be256c79689448cf31f1c38f43358cf23dd422683348cf30cd41aa8359028600540118107089a3c34339866b04ce09946458c63126a1b9c89f4335804e254c013833512ea050c642811908b6366219ac0270286321433c867304ce3c343a08975191a31b419a8ca49e5b153409d4c47887e31724a5c49d188d24de4a58936804f08ac013413b9cc6046409d4971841a085c2d4496b88ba38224a5c0dd01be25aa48dc9711296046448d44d581161352150c40b05413c5e31585e69bcb06f479648c58b8e231251ac5c314692c462618d74804f113c786401d84ce0074013826b03c63c5c0f349399bca2c4470282b91be124de49b80e112713dd61148f0c92b3099c1328d491a960adc6a641a38346086249ac95901ba24d259ec37516790a861508f469edb038406f8a9c9ed3006400781089e6718d424e8f969df306f41fb8789088e3be2796c5b5211d3c3e28a85f10ae13c161838dbe9dcb06cc2dd831c9dab04bc7db45218a9a1482760c553232d3a7e2e08a349d2f1784725415190060542319c5bb0c85187e30f8f350c660902745c629146939d63bc8572998b16ec63e46338c66300c6624e638c5642ba71cc0dd224a439a6f5c44f1911378624e90709b9716cc2af8641209215ca417c82f049d363630b818522bd34b626286769a530f547604d258d761dc433e4ce1814e027c0154c47a08a3e7a601c0c30096005a5b5c4c91bd511fe347856b08fd1b0e37b86c30cf92b8671e8d970292341a543c14d1dca08e251ac60f0c85283e24281010a512836362834507a20ab24d7c6830d4a1d142888d749357013c291848f0d3e1f0a00bc0171d3d269e00b8f769347005c74b4991802e3fc24c4c017150d261600b90249303005c5b54399802e0e624bec01720d125de00b8c0292e7005c7f44737802e1cda4b7c017226125a600b903a826b005c09a4133802e04ca004c0170011257600b9106929f005c8794943802e3a2a49dc0171ee919f600b867c8057005c0154933898a) (ReplayFast.packedGroup 6 0x229a0d5c1630066341c0478e3d09ca3924255803d1c5e1aa401887cf126a374c6cb8159126d058e0198f2d1a0d025e04780331a0e00c404b8e5d18ae43d41d68e731dd602c40cf4097811e00cc68384e50d0100f60198d071976136c0478e50806700f472880331bf2025c1888e2e812f00c401e8e51006637e46ee8e191956014c04b8dd305aa381c15e805d04c63f5472481ff04ca05cc6548cad08c612f40d58d971806005c6ae80bf005e2d543e9867b1de21f9c3f2857b0fde3bcc7eb83bd0776058c73785091c7a052c07480eb08820bec21741ab806637e401e8e51195600c402980971ba60b5470386b71bba386415e8f7b1aba38f401784b8812f00c401e8e511faa39240198df91bba38640ff80831956069c10f80971c5e23ec703891f00ee109a04bc031007a39447ea80331bf237747248e1909b2378c03ac7a91cb900ce018803d1ca21a5402980331bbe38ba019c033006200f47288fd51c92020c25e807505720b0c7038e191ffa37fc6cb8dd315c207dc29a866880eb00c401e8e511faa392425e805f092200cc03a8dd30afa07dc8d4407580ea381c018803d1ca23f5472484bd0066020c6ff807b1c3207fc7fe8d9715c219a203ace3d006600c401e8e511faa392488f86b71ba612e46cb807508a500f601e8e3d05a639bc6fc403d8566381c0d58e2f011e12ac0418031090638f41698df9007a095403b807b1c32365c5708dd3126a3d9c04b42d38566381c0d58e2f0d520b1c01984b91b2e01dc01e42b39eea0b0404784ab0062386447e8df905a60acc6ae832721ea3a4a169c0310fca3bcc32687a71ba639740b28c5721ea3bac88442b380ba12ac43e41ab80fe06aa12ac2d31bb500f60188053195600f416482c71c3235cc6fc403d835638bc3548267011e12ac0188cab007a396436283451fde0b446fc80331c7a12e46cb82550286052c6ae8c0304b60acc7c44255806643fa01ec1ab1c5e017c71e83ed1b8e19fc01e41ab84ce023c25580311956135c7248e3d035639643528749069e37e41638033237e23843f591c11b2e0d0c6cf82d71c3207fc8de8b551ba6300c6ae41ab8356195c70c41ab811e135c64a408f8062378c72e87a7124e386404781ab05ae381a0d5ce19011e0bbc0d5803100a6419c1c68e548357023c17788d8811f06ac683808f096e381c13382550062378c72e80530d4621247a6900f20ce2d5c33186650bc2186c3bc89a3168521260188de30d023972351c2150d031e9472444b78356341c047803100a6419c72a81ab071b341c02e86ab006609540188de31cba1a0471e80b50e962b8447141ab84c20954018805305ba35842d082111c0e374c02b806d00e602ec6cb8e2f08c6056c71e8d5d096e24d40608039146e225c0d58fce84ab00c415a88491c3209546fc82c70576341c16e8e0684ab1a8c6ed4031806239447ba8e19071a0954424c2c5124d09567ba8e1900623944749838d109238bc7ba8e1904aa00c47288db31eca341c6fa84bf235e44dc6fc438d909238bc7ba8e1904aa00c47288db30956139468382c900be0e32424c25509ae2124493cdf51bf1212612a8f751c3200c472888491e4e341a473ce3d0e923962424cf751c3200c472888e71c0e212447e48e79eea38646d980311ca221e441f87eb04aa331c6e9808f23791ad635486b51c5d23660478d06915b395444ac7b91cbd21f68d08e3c90e7201c72a48498062023c72848078e9638f235ac6ab0d4a381c72c807f0caf0b5c7f7438d912a46ba12ace4900623e14728421b9c7a24d46cb41e79efa381a047c4d11c7900f60f38d5c806300f434a821b09c600c46838cbb11b100c66d9803d043638f46cb8031011e42346d4408f8d2a3692018c1490062016415a82f105ce0b6c70c8df91c0e09541c6808f0fce019c7a08dd304f63eac32b8e2f097312e4493421b807a086c683848b99761a5427388d88437392401e8d971b66020c02c803103f6086c35a82b505e20b9c70c82211bf20e3471e8ae1099e024433487e71c5e3d0426c827b136a1a24245815c8d6b365c0418e3d15c2133c3348e2f199e1d8c72f466980b202443f28f5f1efa366c7038fcb1cb1086e6d98e4903f600c401e8d9700b2020c10d8dd300fa01ec7178e07097a2b8435a421b9b6639240fd8031007a365c02c8083034e086c33482b505e20b6c70c8e0700ce2b840474669810639242138df90a6a381c04082b909b2349451b45359b2e0164041807f1c5e15f457084bd203d109e0418e491b2e3dec6ae8145062216ac2be815d137500f66d9803d00ea01b403c80771ba6341c7178e0703de00c42138df90cd2392450784bd0a6a3d9c605466985ce138c13cd0911cbd00f601e8df904f246ec7244279995600f46fc83111c5e37a47038db304f2341c01881fb097a36dc29acf7b1aba0174246c091029638f2188c4d91be909e62738df4807b36cc01e8ffd1c0d079e2918e54807b089c68382b9007a38bc26c8ee90a6e15e472c8e3d0d62079c0ab8d5d04f239546de82f11c320c4442484cf11ce374a01ec03d1c7a114e35b82271a0e0ae40f384b91d1d109e1138d07057200cc34a800f00ea01e46e98e2f223e3a4472441e7816a39441138d070572079c1788e19084e12ac25c84cf1c5e392477485371faa16642bc8e591b6624bc6e94427816a)) (q (ReplayFast.packedGroup 6 0x19e44688e90e19016e72480151c3200cc703803d1bf238f417880311c4a02643ad8e550dda24cc26e80a9111100f600a8e191c921a5c1758da51c5e005470c8ddd1b660bac34b80331c0e01740188e251ef6357471e814b125239647be8559112e1d1c7958e551cbe048c00fc7b91cb900560198e0700ba00c47128035057a016c00a884b0fd6227467280951c9207d46e98fab016900560198e07057a01740188e25006a005444488930fda339404a8e4903ea374c7d580a8802b00546fc80331c0e0af402e80311c4a00d4041803d1b2e38f45708093003e374c469806708fa36cc28582e71012395200fc0331c0e017415e80311c4a00f400f8e2f014200546fc8fab1c92333472e80bf1b66247443f86870a123954194901c817f0b9c739403d803e38bc00a8df90066381c15e80311c4a14dc71e8e590d6235c46e982e71ef63eac6ae8e490a1a467c43f8e55101236ca00fc0151bf209940198e07057a01740188e25006a230c6698fd71ba60cc41dc801f113e1fb401e8095012636cc0f6814300a2059405f813503c102fe0418ae0803f00cc0f340158066381c15e805d0062389402d801f1b6600543f38f2b1e82311418680971c7902d67be8e2e8143381c72c89631b71025e0188e2519aa14240198e0700ba00d433b89331aba3954025901d125a39646d38d96802b00cc703805d0062389402d801f1b660af41f88035010633948de8095012639246e981ed02ca3eac7178e3d15c231b400a801d113615e444b8c0a80b700c46528e2480670b6c019403d896646ba019c0331b6600c471280971a0e38f4262805b007a38644068df9014200fc7fe8f7b1b2e357402c80c10a1a02443f38f2b0fde11f4074865b08f5016e7fe8ae0807b025c6838dff1ba6016c0188e25098a02840198db3007e02443f38f2b0246397480180b51aba061c6fc8933007902d60188e25122a467c6fc8e550e423342050c0971a0e00cc6d981f903de38646ff8dd2812f00c471280331b6600fc6558d4700e237e48818331012e35747fe8d97018238f4286814720ba396405080eb0626395437484ab09c2073471740a18a1a1a3c3f987f111d622348cd89151caa12ac37440979ffa365c0218e3d012e028471784e121f102866e98061006238946558d471bf21a3c35f914b077201c40198db3092212b405a8e4909d211b405080b8816b15f40f940a1806636cc35f821d014213a47d68e5c812f010c0188e251956351c6fc868f0d7e452c03880331b663ab471784ad0bba083c72480970b2902860188e25095a048c04bc8891ebe3fdc047d05d1cb100ce35f8267195600cc2bc808f1a0e0b84038914b008a3aa4724910308a215f40b283db222200aa047ce3d006238946558083006a13140478dd300b6025c6fc8ddd123e39cc70c80771cba07d4570868b01221f9c795847d0a16143472a89b11ab9025e0478dd31c7a3ddc0188e25098a00d405091bd017e3972047ce3d0d7e099c65581651bfe01ec8138e19123e0cc405a8df9011e38bc7d58e4903fe025c0188e25098a00d402c81491a5a02546ae87e500961fd4815802a811f32ac03d891f1bf237fc70c86bf204e02d40b280311c4a38f426280350106099c248805f1a5a31b46ae8d9715c2012c047809309da1f9c105889a814346f41618838806700c471280331bba37e471e80a12206367c02b80711c5e341c2598495112e3cac4998e550d221d7c16f40a1806238940198ddd1bf201046ff8dd30142341c17082dd1c9212ac2708e2f00d2125444b8f2b1ec639741ae9002814300cc6ee8df9012e38f40a480311c4a13141a28e59007a142c8b787470141023e71e814900623894262816280671afc0188e251c3200cc683808f1ffa365c71e8ae1098a047c05a816393c20d7c374834516ba39543a38e58823f00c471284c500b200d46cf90271c5e374c0fa901e811f00cc6838e19195612ac0478e2f09ba01fc6cf8e49123e02d46fc8ffd006238947508e5d1a0e38f45708b6b017f1f9c79589331159023e25580311c4a00cc68380351c321afc02f808f22c2409c6e981f515c2407a047cffd1c3200cc68380b50956023a05accab058637e40288d3f0e220d041d08efc811f341c02f80311c4a00d45709019012500ce1338071008a440c19880332026059449b84ab09c200ac0a181251c5e02fc6cb806520121252019c07122061afc8a584511956351c6fc8dd31ada0fa401984ab09c238f47178069011d025e7fe8d96811f00c47128495112e3cac8b7803d91a23952019c04504ce01c435f914b070200ac21b910308a232ac607894320dd00c60188e510066341c113848a806300f471780331a0e00c404784ab012e37e40b181ab11321fe405a8d9700ca0acc0378207126e17740a18d5d0182047c1238ccb1e6e15e41dc82551c0e0aec83b4255807a38bc354808f095602d46cb80331a0e058c01882b3126e050c71e806f012e37e410385dd1aba0304805833100ca1a1482e8d2904a90ace0198d07007a02d415989b71c0d0ace01e80331a0e023c2728e490afa374c0d5889f109a058c04b8df9095638bc01882bb0c9a41dc3d28e190772397410883ab0839095672c83a307d902d604b8df9007a38bc0198d07011e38f40b186850062014c03680b502b2381c059893720ba08446e98e590746) (ReplayFast.packedGroup 6 0x389444388891ebe1f3c7fb8dd31b2e08347a740a180b638bc00a8e07012f011c0028e510062389482e90f911ee39646ae80939b2e38f43a491b480b700547038cb50af21b2c89a807104ce00c471280051ca21a0c16c90f920be40546cf8d97077204dc02d8e49012636cc44388930fba025c0238df910f238648308dd300c207ca04bc07104ce19c401581d5070205c2049c045202600ac0b485a880b743e416c8d9f026e0d04198901507721b2c82f8d97196a15e40388267000a394443085991b66374c0b0806100b6386488081f107020704015880f008e3d0443c8df880b743e46ae80c10062389401d8461195632347e48df9028609843ea4015800a394400a8df9008e016c15a82bf1c3202f472e80931c5e01cc05c82170d01024e0188e25002a37e40028e5100b6147472a80931aba467c4448f5f056a011c15f8e191ac2374c35587cf1c92416c10d4093802a37e40028e5100b60afc70c80bd1cba150c340405b80b6395400a806b8a3a37e202dc0151bf2001472886ab00623894341805b0db6237c795919f1aba01ac71782e502b63442035c0311c4a001472886ab0d0607f402dc005100e394200ac0051ca21aac0188e250576016c46f908510e6001472882bb002a38bc039806b00eb225472e406b806238940028e510f4a305c3d38e491b663864177902e80b7005471780730062389402080051ca20aec6558f2b1e821d844608509061a01ac02d8e55238a12a471e855b1aba010c0ad810b021a02dc06390d1047a32146f98e4880b7001472880311c4a0104795805a80d7001472880311c4a0104795806b0e86001472882bb0d5600c471286830eae396471e912b00c635744518d9680d7395402dc1c31c7900f60188e250082001472882bb0d561a0c44b889d1e563d04470876118aa230413d90850a120c3438583870ef21d0c72a8e871cb900ce33a8728802b00c47128041000a394415d8683002a0bbc70c8033112e227c7a0884d04f60fdc7eb4033800a39440359040802b38f40188e250082001472882bb0d06240c4f0815b02b235746cb855b1f8a24d2002c0311c4a00cc70380051a0e00f400a80751bf2016c6d980930422025c2d080bb00e6056c71e8e2f1aba3df47e28914812f00cc70380751bf20014683805b1b66024c1088015007a00c471284e11c7a38bc7be889711163cac72a8cd5122a14246ae815b122d024e02d8db300ea37e400a80051a0e00cc70380311c4a386415b80971c92024c2708e2f18a221146e9409380ea37e40198e071c320adc02d8db3002a00f40028d072026024a04bc0751bf200cc7038e19056e0014683805b1b66011400a803d09d23ec4049cb4b1ba5016e0198e0700ea37e400a803d000a341c0188e250126386415b879f197220dc7248f5f09d2016c05a40938066381c03a8df9002a001468380311c4a024c724847f11123d7c04b84e10169025e01e8278812700cc00a803d000a341c0188e2509d23e8c2a1905b0dda38f43ad835f0ebe37244b1852b177102461588e5880eb001468380751c9213a465e803d06ce1bb203ac0911b66377403a40919c7a0014683803d1ad238bc00a80331c0e00c47128f7d112e3cac43f850b0a1a39541768d5c80eb386401e8e7300e9005601e80311c4a005472484c11c7900f600282f31a0d005625580151bf21a5c01e8d671c5d00f60188ca0802b00f470c84ab0062389400a805b8062389402080331c0e0adc0028d0700e61af47d5902f1f5a374c6d98e5d03e205842b68188807b12ac0028d07006600c471282f51f461bb401e8df90eb6150c82d835f0ebe0da471e852b12c6357472a850d06262dfa01ec0051a0e0bd40188e250d2e369400acc531c5d00160188e25194a005470c80331c0e00c4712803d000a016c6d980911bf21a5c17589288123017434782b91239016e002803d002a38640198e071bba37e4178809100b6026472a409185e21a4c494405b857200c4712868f00ba00d472e8569199a260452d889303da07dc18987dd1ba6357413d81650096415a002c03d002a38640198e0700ba00c471280051caa016c0488ddd0cd61a4c6fc8e5d057215a4666898114b622240fb83131de6374c6ae8c030141024672c80051caa1bcc0188e250d0e00cc70386b1007a005470c805d006a098c2308ca9195a016c6ee8df90572024472e8569199a260452d8889112607dc77988d70fba0a6c14e876704f60ccc06d8871167902460198e07002a386402d8ddd1bf239640028e550de600c471286870d62098c2308fd10eca235c44489331c79016e0198e07007a00c471280051caa1a1c6d983bf00ba247415c8df91ef6357401a81fb11261fb42464005807a005470c80331c0e01740188e25006a016c15a82b91bf23774301919d065236cc6ae8387075215ac0fd8e5d0246223c449880b0fda001404880dd082e290202dc03d002a38640198e0700ba00c4712805b1bf237746d9891d0d1639741d4919c80b7396471e803d0066381c02e80311c4a1a3c48e8db30ebe005470c82f10d6200d433b8da71aba365c1958157012e1a341b8403d802a38640198e0700ba00c471280351c9200f46fc82b905e238f433b8d5d00b639646d38d9702ae024c6d28e2f128e222c1988e550ebe0cac1b840938062389434786911caa24cc28587470de6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70e5b08b330e162dca047cf25188d018e38c808e807f00fc03141ab831a03ea0c4c7e110a6200436b808921de1014829818786260b3a0b8c62b164d05a632386450c56170459341639d3a191a0b0c1611a3a0ae473b4161856e0af4687415988623c420abc55721c105560aa9172804f009c4b3414b804e300a0a4c02719c104d601386c28267009c30f40fb804e03ea077c02701dd005e01380168247009c4d3411f804e268a075c027131103a601389848183009c1cc40bf804e25f205ec02712ed02e60138972816f009c39b40b5804e25ba054c027048502860138968812f009c09a4093804e04ca048c027129d023e013867c8057009c015407f84de326a03ac1191a7501ae3c4800080d31d8c3af90d280cf262c3df40639b92353a02ec5c10845016e3108834804f009c134403f896a3724711403d9a263ae474182b91a4500ee72982bb1c1100d615b8ebc80633b2c75c82bb1d05009e1b78026803f40541f1401d8c421f0a00ac3df07b610ea008c7b50f15001603080c10fa900060188e25000a394400084c31c7900060188e25000a39440088d071c7a3dd470c80010fce3cac8d58e551cbe1ee474940019eea38640028031002200542778e3d1c4a341c01a80011ca21a0c8e089531b2e374c00e805d1c0e099c3658343204e007c1688e591bf21a9439887490a1a1b6c6ae88df18063d0443c8db2803b001400a8031002213bc27a8d071eea38647128e5112a6374c2cc8035000238f48e08d97012a46840f681f91aba007463140239c56146a00fc0591b41004600080311c4a001472886830022395471e874b0a16007c36d8b11104e237c46e802d007e01046ae8f2b1de636cc6fc815b064e11e487a82e51292397449b83a70ad2374c70c8e490c9a084c4778e06803f001472886ab0d4a023c70340118a3a37e40088e5920ba381c01e80051ca2005444a8e5d0f4a392426f80b4802300c4712851d1bf201040008015000a394434186a5002235d436d850911be23747958f411ebe23b4622830d1c7a209c6ae804302b6228c88a810b1b2e008c7fb80631c5e381c26f86cb05b2452c4778e49055e11443d28595066239746d987330d32084442a86f10cfa1dbc1f44011800a01d47284001802a001472880011caa007c72c80111a0e01d402d40118076381c15a80051ca232ac16482c71c3200446fc405b8002395401d8e07002a0ad40028e5100623894038805b1bf20b1470c8c8b09be085c7178e3d11e2357448a91b51112365c7af8343208234a40348dd280b7000428e8e548077001401d8e50803f0014728801f1c0e00ee16082bb00d6341a00fc2b5000a3944655803b002241746fc82c71a0d000615a8015006238940028e510d06000470382c105760afc6838df91c32322c02380bd042e137c4728e5d1c5e38f46cb874b0a1624d48da88971aba3cac1938f9907a60e9c6d94001802a00c471280051ca2007c6fc82c71a0e322c82e84df1cb238bc0008e3c803f005401d82b5006238940028e510d0632ac00f8fef1cb21d143798d73009a35748cf851100cd00ee0028e511c320e8c387401f856a001472880311c4a32ac00c800f00ee01c403f8d971a0e38bc1648e19003e0c9c18f8d5d141a02448cf401f850e0a2c1ce86630cca3cf4156830b07a1004634e832922760a24008800f073a244479e866d06160f4415540159cbe005468380311c4a0014728803500763cac3b08e3d0a1a35740e18e55012602842848fe30d06016c72c86a50db623843f591c11b2e007c8d28df8803f3d040188e25000a3944341827b0ef2007a049c0051ca20ad4049405b8062389400a8d07006a00ec79580051ca238f40e18e550142025c7178fe30d0632ac29b87550f72365c5708e5d00b21e9c09187791c3236cc5ee805b074e238c79489388143001472880311c4a0054683803500763cac3b085091fc63d0434187430dae38f428687490386357472c8e551cbe0cac37b87b90e52397434e877904f637e204bc0051ca200c471280151a0e1a0c35480971c0e0b041e78e490142421471e80351d290286354805f11ba23847af87eb0932399c2bc9028812f001472880311c4a0054683803b1e56025c70c87a71cba397c3dc8e55235638f204bc0151a0e017c0028e510062389401a803b1e561d8434182d70142396471e83ed0a1a070c04b40a185ae0054683805f000a39440188e25006a00ec7958761108e365c820889f0fda38f40188e25006a0014728850d0386470404bcd5d1caa024e16386031bf100ee00a8d07000a39440188e25112e00ec16482c10da23864703809319563ca2049ccdf1c5d016e00286b51ca100ee46f87e7006238940028e510d0600ec36d86a90d4a38bc02d8e5880771f9c0028e510d9e00ec717805b11cd01d63a48e3c80b700c471280151a0e00d40028e510a6e365c8e08e3c8077225c0188e25002a337c68340158126001472880151c0e00c4712905d21f239646ae803b135e395402d8e490f4a01d202dc0311c4a001472880151c0e417472c809321f2357401d89af1caa016c71780971bf20b64038902f1b66305c03a409380b638bc00a8e07000a39440188e25014237e41628e1920ba43e472c8d5d0152392482d80928153005470380051ca202846fc82c51c320b746d9905d1cb2016c71786a90062) (ReplayFast.packedGroup 6 0x7c41d58b2a820b43dc86886251e5e08a450f847f020a1f0465f8699024620c47f0841d0896058406986531d46236c7e88fc30cde059c3b5891107dd05860828a1f0c76176c72582750781048e31281050f821c0479780cf084e287c09180d306b22cac5e7844922aa0b6a091c3590915041623f90d1143e1f2424c810514da2dc45d4840502d63d541588bee820b287c16b8427143e43443128f2f019e1f2424c847f04ce041415c80f302463d540b08a511472290c232c401056309bc1584161819e11f45ba4123a1a21894091837b08120a9c2ed83df12c241ec7018e73199605845ba42b9943e109c23f84992252189479780cf0f92099c082844d0452321c15c80c51196233c7bc88571002054c23c846514de294451c8a610e1603da232d0ef16e9099e16a9129165631042ab846504ce29c2082c0cf020a30fc2ab8b2914de2f345b9808908f512661ac87c90c4a3cbc0678427143e123661f848b96562f3c62085570275120e09d8bce88ff410c1b08eeb0c4a3cbc2138a1f0f92001c1aa8105820a30fa16dcb2b179e310461581190a9e15fc2f182da8037006c00781a088f7398c08c8ef488cb23244678eed1002054c53885e701122d32082c0cf16ea11ec08284650276292c23ec5cd03cd11ee89482b91656233c09d880121de292a23cca4301122cca236d051000d119e5b08b3316d2038484e4465945e2ca45798ae7232e062446744638aae154c60c40218042059c73641f79c1607da15cc3b30c89001e00382b9187911863238453919210c67768e63179d109e31283ed889e0fa612090f701510f8e867832d1fb90f7e4358b8114d902a631c8dbb01510f4e3bd8091016e1b748c1849f1f5e01b429c823f0a0e03a21e7c5c50ef21eca1e3c0cf05bd0f0e067912e877f21ac8eb43bd81fe00aa1ddce9f186509d62ab8e3e84e709cc13a83688767183c3088c1e875704645e740c1a1a2064c0608f1a838317045d0400d8382204400643a999aa1e8c3c5416d82da3a021d3c95721cd0e8e3bc818119c50b3e070870b06350a163098611158509e620180890dae07dc16783930f65040e0818c76819b1b4c3838750817f0dd41fb828481270f843b887968047115417f87ff004609e404980bf019a3bba011c1c5031a008a166c6d705990e7621f82388733398c77688c90c5614821c6ca1f062304341888d5e86d30b94175435f8dae10043d9434f8892046421185c118650d066fe8fc11c210cce8578fdf21cd0c4e1648d1a86230c4407080df15310c465cc80dd15850bd631587e31cc5001e2ab8c26800b001c00242f1800e1f4a006c00700190bbe00387da85db001c3e642eb800e2202174c0070cc10b9e00388d685cb001c3ec42e1800e1f42045c08b1b0500fe01f84b485bf022c8b142dd88e215ba16dc119029e1fec3fe8eed114a400485742d78aae310216acbff0f2a094e12980008573155c2a68c288567170c5e242b188ba379a157c5cd23250a1e85b82ab00f63eda12cc6d72162100485942558b4610ea113c6ef21ba1202106d0d102963c6a060c0f1018107fe3128f8283f71c9c8284011889e18e46f58f511ddd002e68f8ca6800f002c00389551966268416b822b041a0954309822308ce118c23285b903fe177c77b8259193217fc2fb853280170ac4003820d04aa184c4aa8931133205fc15788b9116220a44658c71046a191c49280df0aae07ec4c74007841a09543098011000e10940054011841a0954309842b00170acc14340078566089c12a862b041a184c851846108c60a1c3218423063a232c4108239046e327c64b8c990b26165c26b858d0bc215e465680111926118c64c800b000e07b44b88c4f028a0ae40e083b9078e323c20d90148573118c64c865f0cba204c40889010fd21e2c65b83b9078e0ad480a8c8e8023001c32e83c30a1e205400842b185620952159c2b904a9089e12a862b041a184c159828708560c740d38643119222ec23384631342089c42787811332260c16a86ef12f50b5e12a862913410b5610684670415083610682548517113c31b828b09750b4e35d82ad85761b9a14ec2ad19060a7411f42c783a60b0a04fc09f05873c6c080c0f3020200aa15dc6930d223f72158c5cd056108364cc85c104190ae62e08998856716e42e089948563170449542af88c2119c3078570855b014c6f190671fb90a762918fdc841b428c4d4820d0c1e2662106c20d1282119c232829b12aa089431585df0c4a08a423084631e36434464f8c97193237cc28f84d71e990a6e31b84bb089e3c6c868828b8296146a106c20d13410a268bd8096850f119c23282250c56177a0c8c56503b206447b840b5889e02d2113c46708c6089a13cc4550126095a134c7751e150836106899884cf155c8cb42658c4a26ac11f805318ae123c34d8fdc84c7113c011420d92821184233862504aa18a4307820d1162241a12ad0a3135107ce0c081f2848f05cc76940258a2a00942b842438f92194211ec62f0c3a1f2432741ff83fe26820f9c77903e5089e0de833f05d2161a10dc7010eea3f72060c18d01810836843824084171de46c641ff930607f63ca806a83f7461c4d6415d815a05720fbc08907fe08120f9c5750bca15da0f8cd911e8a00020f7c7750f65079e323880321dd07867658d39057a3af20e6c37b0765)) (q (ReplayFast.packedGroup 6 0x211c03b80ca841f45ac65980ba812b1884393832720a101661b083670dda116c22e8059022202548b58e15041e383471a8cff0f5623540678c7707dd083e1b386ed041d0fbe3768e351c1a0b242448e1f110638dc195c7b918e5083e25b8a06812b18d43768cb322fa146c87680bb0556447433c8c7b1c1a38d4719859b0f42000202cc63506c20d9c376845d0af2459402c80bb0656025410782131b9a36b41f7905d229d0fbe71a8e0d1c0212d43ae40959c6a0254706432b8c6a0d9c37685570aa6281c33c8b19177a3e5c08c89231b3e362204ac7ab1c6501661b386ed08ba0c34679832706563e6c33c8d8f1c6a38dc67f8ded0cfe01648ae8f5d107e1fac1f781ed012a160433984c687df18ec63d83ee898f0bd436a8b3e89871e3c1f544bf8b96135225ec2b10a7a26ac24986b909dd0b1631a82b10a7a41142d7878f09250ae631a853d208a3ef42d742b1893a416214cc6350a7a14ec7c08505213507662ab82b0812f18d428d81d9012d00d614c8035057e454a01acdf1056e3812018c031006a0afc1628e7083c3078415c8d2305823ae201ac0351d5512e66848e6b1abd12de33c89231f3512d671a8e0d057e3802259c55716f512c67078d01057a380a257ce0d19fe0af470044ad9c820afc70144a995da0bd45a044a3845a210224fcf31216e242c15590c322891266315882b1cc5124e37d8740891b144c70a81a0891744747cd8d9f063e00542d744838aae15345e0447f863e3a1223ec5570a9a2d9223dc5d51bc107de0c085c303ee190223cc4d3098e349a1e2c72b078911be18080a088db0b54725446b94120d02233c5cd14c9118e2f58e9e88c3155c61d44538b923032218cc2502fe29921a3d181068e3cca1fcc63b07df178471943e38aae1534563411f8c42047a1d5c19f075636d21e0c54d05e90d462a68b1480cb12547be849300ca38243578d9906a2396a1deca071c7d0ece1d983bd0962340a1dece2d099633f21d9ce1d1c4212fc67d4301845a0c021d5c79b139a26e40be89f88683281c71942f18c56317a130cded04c201648ae82f085af074c0e482d686271c6c16dce651fb90b5e1338f1a85ab170450e42cd8b8217344dc42b9862607820a8c1510c8d0ac62a68c2e854f191c4018152851314cc2d742858b82309213ac87b20e1059e0e9816684cf03c41de42338b82173453541918c1e0642108c381087503fe2fc85651e5e090407f81a083e3183c3088b1c832318446124167839200aa0b1c4a309d9058646684010dae3ed2091c5d500560524863410583220a22003c367013e03646308a1f020a0d54142863b000e44a40b34105889e287c31d80d918c2001c04f8ad51856041485c812302c5041650f809f0c760364630810515aa113c11581610bb60f7c6c0836103e20dec7e341f1820a2dd461a8a71180205fc2e1808907ce0fe478440d98f9230fc06c809f143e1f1c56a81f118820974894855721c22eaa0f8c6131756436440f84311656113c6208557121208cc87040d986aa1f2450f809f187e1f1c06c8211089610441b08c4116ea155c0f88bf1080238320f8d15703e22caa108cc41179e1174600836116ea070e1fd82930dae0d0206cc7c70f920844225816108120d8406c416182c22b5206ccad506f603640e18b2b0c421c9c2ed83df03e232747e3846c81b30dec1c3830d04561acc7e38323063e0ec42ed83df0f76390c6f78e0f1aaa11b434480d901be058c13e88cf10761f8447486590e261bcc3a782c516e9084656a8c41179e155c6008a71232e233c429821104ce058420a8b7484cf0ff404482cc8423155c5388c0107fa3832103c449023201720f8ce9d08c1070e61f9129000e0a140b3cb2b08a619120b0cc410aae2fc42378a708247232c4108c4717e1041656a80df1855027e50f8625084e041404f8f1902460d748c38f831f3a0b545958bab179e25146154123813e32fc31287c1020a3bec2138a1f024605848aa8e8682c3027c8214123997e18943e086991df619bc8688f2f0a46034c091844d06b2117c3738211042a13d42318e3e8247033c246409f943e04143128efb1e5e1f243e38123013e112c208816106b243dc1f190d1031a033c31282290386040401580c5018e3d242b3860b0c4e059c5f78b711e262ea20e1c1d120f6295c153843707063dac1a9806d17e62dd20b3d0d102e6001c1d986451196233c45288b11002054c041816717e63e6c15482ac82cf0ecc5a28b69038617043bc846682c3041404f84110896189479790f71df6048c1f187c70f9243440c680cf084e287c1b88167020205820b3c09d03a20a8c1f283eb05ee0e0c2354161987e2cac0038482813f048c3e387c90c4a041479780cf1df6109c50f848d089a05843e386251df63cbc06787c9091a43dc1f182d51882155c22e87c70f2a000462090d1031a1894797810106b23bec11481670cde316479e8b750dae2fcc1098207013e01cc14e8dd91c5a0a647028df11c4239042578dd082cf38343ce8e3a82c343443128229190e031421d803398b23a647ee86670065048e3128f2f0f8e1f240678427143e0d5424641058c4a08a479790d1020a1f1c38f87c1197e031438e812308963d247e8845e824718940828f830f8e109c8c387c11ea20d7450f81610c76176c3af812282c33e7416a41238f2a) (ReplayFast.packedGroup 6 0x30342a88c2e808b062c02286c11295041686987170e3a18948168cbf0c6a09941e940ff81221efa065c31d0846069c08882b8813311dc23a8368808310f42018779030207cc3d787b307360814858804108ea11cc35388e2812f12742a082c4812b1c2c4024065819e0f9a02fc70b0e99014646590db119d01361478051009a08fa02cc04322ed013e31a900480933e3409a402d86aa00b201cd193140900b61b383610072012401689e7009e1754236404f8dda394c36b8a24809300e41b080590baa012424f844b009d012602c802d00920d8401c89e70baa117416a8d5080b30d8401686ed13ce017c032805902062eea032c02d06c2279c376845d012a00d202fca0714221b6471a404f83aa127c6cf81651b3a16aa024c0390baa127431a83611a2a012423d85a503aa456a024c6051c4d011e4ef8049089227ca01cc04706c200b401c849f0896117c027840901fe0eaa01cc04706c200b463089e70072011c71f802d144a011c1b0803d23023454729803b0e9637ec1948e56809f127c31a8d9f07ae0f542d7404786c2011c6cf849f21da013c82e91590a79013e016845d06c2011c4f3804f00b23ff435f804480b3127c876863508b611747cd8329063e330c23f83e11ef209142458e150bf235bc3e1404f8c761bb42f0846b012a3e6a023c02d06c2279c166863b08ba011c2f0805909d2013c01a405997e612bc04a803c808f383c7018047057a3402027c5cf00da01bc15c4047817612747078e0305320adc88b80471bdd011624e85410089012617889de808b127431a818b05624114249403d944a152c50b40398c763f6c2f08340805b0d54016402fa3021274024402d805e31841b0803d0c6a013c016820f00da127401c8cb3019500e61b0804f005a083c24e806d007a00bc05985cf1c2a011422790ed08be107401c84e91c4e3e0435d80588073013c016806d06c202cc70a844f005e173c22f90ed083a0e1c0aa8367007101663c9838b076900e67298dfb0d0a00e2016c02d00b2013c7fe8cb31c2a00bc02f4059805a32cc027802f06ce0d8413e8059082242dc7298d090582382202cc63507de0782016c04f005e01647fe802d1c2a017e1b38361195e3424704827d057a1f1470d831f0e22115c753402d86ce0d8402c86ed093a12ac0278ffd005e0c3422790ed012e117c20e802d070e0a0c7048e310f8a2d646fd4059809e00bc1b0805900ca364c6578d0904e2017a032c04f005e0d9c1b0830d089e43b404b845f216e00b420e828312720ef4729896b1bf612ac24e88c1162e38c202fcd091ca6017c16082c91c12386c85b834907a101660178361009e016431a836707de0ef4146849d09de39bc49c40599e0243b4082841c809f0d9c01e802f0a7a12741de403d80ca14dc1b0803d19663854027820f00da3dbc7c480591252026463340598baa0d9c2758f8d091d013e1b3836100ca14dc01e83030093175402c403d86c20d9c68a81d900ca0d8442383670a6e0444017804f010602ec03680b30b9e012427585b1007a11f40a8404f80ca0d9c29b8f8d009d0766032836106ce14dc0888d151f1a013c04180bb11ca012427585b103b20542027c02f064213bc247804f09710c861b38303805e0ef2146c47d1c7d051e2258f4880cb0d9c1b08f8d12520c8403283271ed23fbc181406586c20d9c7c6892900ca113c2258457093e0d840178e1b1b32394c7048d5f057e051c02f406586ce3e341b0802f00ca117c6578d991abe3bfc1468145008e3422032c36106ce3e344948fbb00ca0cbc4ae830389760c0a190c02f20850c0e1b38361005e37ec01d827d88fa017a122c49f1b3e0f741ed824480cb0c7c191832106060d9c1b0802f18d60cac1c38f8d0e8224a436084811cae00e433f8e5280730c342bc8d5f1bf60ef401c84ab093a09f471888371ebe0192195c32306060d9c01787410cde1ef201ec03d1f4200c2017c355005d09de15484c2848b127c827883d1fde3e3473d41658c6a16ac2d3827507ba1b2430388f280bf19cc254405d8c26370a02cc4f309da1a547b0402f86ce0cac017806d06c2017c02c849d0c6a117402e824519663e24065816518ee15342ab8483163e18ac7318eed11923a7c6114165896a3a340b2424580da017c0aa80b30b9e3854024803521da0594122834d230109162a6855714c6120c8408bf882cb38041228e0c80bb1174195802f00da020c1b0805f0222016424e8635095615e40b28cb3019609dc2ab8b3f15d619cc224805d16d909de7148e0102a2383483b8fcd07723ef4000416580da020c08884ab22f202cc2e78e150092011487681650aae28f45488b5107fa29345b641659c2e05420a5c557185d00be1b0832b00be016422e814b005e2fcc25785570a9a02546c28a628297127431a8cb30baa13cc2f780d50d2a24a4065405f8c6a42dc87683ee805f116c22e832b00b20d84259849d0c6a12ac2bc8e2919fe383402f8495112e227c7a0884d0fda46bc6d6802f0a3637341f788c31c0100be186814b02ca08346a9802f033e06741c3828304ee37b2195c3670976016424e853d1e660d8414c85d5097a13a415c806f0b3645a48b985cf08ba41748368035065e11f419542b9893a150415c44bd891233ca25bd12716410ae616282b88913127482285411e6618d425e43ef9b3e))) (q (q (ReplayFast.packedGroup 6 0x1e541f6806b0c5216ec32188cd1036464c5ec840305f20c9a0d6c62508960fa404f83670c2216ec31486430a9a080c1b083550359080e466881b011207bc2028203040a06cc59741e795da464c5a941ad96820d0457640858c22010402e809f0c5216ec3218367007a28941b089e7080a0212087c09f010f07f45024085919a1f7c46787e10b761b5c3d98775074a3f7202ec041021e09e4147854d0c220c44163838700ba2b6c56a893f153a18a42dd91670e16079c15381311192232c4678087010a22ec42b88a50fc20c6428c8517019a1d4413d84f909f61a9441b8f5f05ce0bb466f8783035a162a02ec54d06362eac314805d174d0b1e2a6863b061a2b6c56a8ab3153a16ec21e870b03ce0b1c4bf835915510c46147854d06222b542dd81e706da2a4a188c95719ae0f9c5d3430d8c22255c18642798c22043c00385bb0a9a18a432088cd1036233c40088cb10422324437827906220c841b08a928643317420f84210bf60d845a943118112101410181b506222ae213cc3670c22043c00385bb0a9a18a432088cd0fbe206c4658821008209e41908361152618040bf8b6e864302248b6840502e6080c76981a70eea0cdc37742798c22001c2dd854d0c52190446687df1036233c42988010c7609e41b0897e84f302241888adb04f22aca188c0df02a5043e308804113a2287c66288cb1042335c4f789d10082287c66288cd0fbe206c464886f0b76043c50281b50f120ff41e682030f620b041b089e6821f010450f89d1198a232c4108cdd13fa0d9c51288cd0fbe16ec204837b06c2279c20286d70f621ecc3c087750dde043c0e642638c761f1c8eb4205840a080c0b981a704c5041650f80d9000e0c4202fc36f00be31c408242db86160c9416d4105808218441b2836b020a0d6c19043278b76243a190d1290a96184419385bb0c7e233440d88cf0fc243440b9834b15f20c84576434b8b7606cc1a08201080a2d02193c54b22522eac5ba870b194e0c5e19388ce820b31041ad8104825310f41ff826f01ee0c5c067842d02510416597834117a9017e638836f00820d2c30891290b76190c4658821020a0d9402f41058c220d041a6810506b62aa2082c00b06b604121a6c35b17a90d2e8948c4115aa002c1b28baa80d701ac589434188923b92020c1bf00822992194ca1521b22e72020c329068206fc617834b0aae0ca48cb88cf005a06fc0208b9f03120d645b3434b837e285a18ac7590c8d0a361fe843d06ea060418a41bf8082097414681bf14650cbe34d869f0f790a361a0862b037e1844194802d051a191446588cf14ea270452388a510021f841c5432b86d628fa0dfc341037e0cac19741bf86960d04194834d008200b4465854d119e1f8440088a50c2206fc1ac8369071703843858519029e1d3427b83c486d32cdc2e681ef919a1f7c46787e120a61b5c202870103dd06fe2a688cf10022ec40df835916f50d361a5854d065200b4086828f1aa50d2e1948341007a010446787e1005a28944f7870b20a60d644f3434988a23de21a0c35d00810cbe197854b165d0cbe516864682530e5411f4125824a04a401541ef83de3f72195c62b0c221952194c35b00810c9e3f090528647152c190c70b20a50c6e4ab8cd6861b337466b8b8a8607110407382cd8e160b1e2a5829b10ba422a14dc611115e221484f40ffa1a208a422582450946356a05bc635009e1db430580ff016e129443d414b9e4a055204bc22306964362020c041178606440208a65012e010414d85cd0082025c01682c7142e2e7c56490d91042232c0a58646858f0b1c04b80410537285c233829b096d0b1e04b8041005a043450b8b9f15921f1c2c1409780822f0c0c88c7100822c840208a650b9a01041b791931462398408881a7058e2fec04b8134858f01045fd81a706de025c1fc42a19abe038453c42998b9a293a082c3651705018614c8d5e8083010452f80610f8e010431d8e9680c3010452f804100c2032e2a2854b1839018602083f8808f29d42e18c3a808308cc30880cb0a9a0a84163910f0c8623343ef881b119622c44348821008e0b143e3874313be27bc4e089f319ae11244e8831d0846041403089fd00822872163c36f008d0b162bc82b986ca001a150c0cb0a9a31c41668c71053600b42a68611051e27bc4e089f313a20bec66b8441104a208c4108a1d10b622cc465817f146a17ac2b8850b0635032e02387c71c7d017e57c8cd71515011e065804700a3153401e40478466032c016849d0c6a1844323804713e62f545c1870b01c20144098404781960ae432388cf0fc200b424e86350c220b1424c82a1144a27bc023862500be04443958aa51b450b1646787e113be2cbc57c805f0e160384028c72b00a10ae6065802d05360a3c1508647119e200431a814f056f04448b240cb819618947b990f71e36056c8d18488819731c41b282b70466032a15bcbd516022e0c554862b0015032e30880cb05632a2c57c82cb165d032e22480ca854327444f782cd1d9d0a6614c80df01c22a5214cd10d13890a3e7b689d101ce27ba146c54b0a9a26fa13ec553097d078631481e080933eec02442718b663a2a0f9c5c703e50046638801083930724163424588963de2003c02d000d083e22882a083c3183c6e541d98b7646520b2c4411c7105563098640826b) (ReplayFast.packedGroup 6 0x2872032c36910d631f4465882103b2034453a8c3b00ca2ec20ecc9ef13822874032c06518ed034631084ff0c7208ac2ab80d1148e113c63b8f0b019e244c88288d481a318e427f822b0c42182c2ae837d0a12034463b844f1f8d03462ab8c7d119622c441086290c26088c5d3896d02fe0f9c62581d90ae2034421287750bbe1f0c4cd868b0e5e1cb427e877705d50da631c822b005300b427f86130c42182c2ae836917622e9c4f78a470052155c0bf86471196208445883e70ae2033c238883486d308cc1b48a751382155c73e90e686d30bec220862109fe184c13f8a1d127a05fc412882310b622cc2b8857308e21dd43e183c30a5109fe310802d09fe08c413f90e70e02208446586471d82155c60e905106fe224479942b38f2a00045db8789179d073e0e785bb0565073e52485b31495072e2dc85c1159507165d5878917250576615878917f504be0e7812f0c723b540e281cb1f2e03bc7ff815d21050d8e0d68a64869b06b4527430b8b92170460a42dd8c260b6e3078ad0857f422415ec77505b909fe17d816483c309fc1d7903f02e61dd40f040db86ea111406d8530852f3be443b8bc6852306f41e48f7e838f071c51d41fb849607ea007c013001e07aa10ec21d05220afc1648d1885233aec15e8d368497092c23c82108497130426684cf1a5508767638d2105823ad20fdcd351a61077e57a8363161501261b2804883af07b40eb41dd886610dc20983e482c717540b141c3843a086405685d882db18d40b385ae82b741f41e740fd81fa07ea09fc471211102ae10c80ab1eb501261b78048825b067c6d540498092310a07fc40906f63c1c37391130d761202024cc710091026622a812d045618e409f84ff069a05b2024cbaf06b603fc024841706d602645e98b790386301204cc417219a0dec78c831b0132188400e877d02b5076e2208237229a05cc067852513fe14aa0adcb79211241447f2815b17e63f647cd41b18ef206142038f1d216103fe1b581db01fd066e18583250c9103fe5bc8bf504de100436b81de80932ebc596835b009102665e98ad9059630b2024c04914e62f4c60281b107fa02648498ad90882231461c409987fa269461682cb15b2434404c8c3880930d6c07f840906f6112c5398bd305f6345c0cd8ad9059630b43108049103e24f461c404997a63bb41488c79022230fc48c88510091066e204822906d6424c1228f1b16f230b419284051eb103fe1ad80ff15b229cc5e98bf502fa345c1658c2d033613fc310840319e230fc31a83010092049c09580ef0056414429487b9090a014c61c85e114ba231a07fc35b1e3603b478d82db01fd076e22e819a83af16f41ef409982e6171c30a81b1088e20bc10081d70bd6205c40c87850f0e3bb416388b1049615c408d811d0fae02620ebc5c70c2a06c4223882f040217ac40b8819103a3bb443782c71162243412583cb079a15c4878811b023a0ddc14b8098804f04b40ee8639027e13fc29f81db03ae3e5c0779083026e20d4242802686c709bc574432789fe0c9a1a6c60b0b3e3e5a0b6c63902d9094e3ca8253180905b611584ff025e095c305816d20890c9e18080498c6a24647cb8049094e0c9a006c17900190d2e4198f94866f3c141548090864f03bc82843218e46047a026c625212a013209cc0ad02710c7e1378b4e8633103418c431b8f72408200bc017043d06a60d4905512b10c661bd8c108623176410e430d831e065c01542fd8c4a3bec8698e87197d0bb62ea8cf685cf0edc3dc8738858f13e4396870305fa1bd2147c7c92141090e30e824284f711cc6bd42799f76159a131c0e72246335a11dd0a314e5084676b8edd099234ca107c2ff08a20842101c1e70bca464a0d6c041007a06b40fecbfb03fa30aa0d6c44b008200f40d682031642083c0428ac8841f00f402081ad04062c846158613198a232c41088b119ba2f94204837b0d663094218893d21aa2e7c3ba831f0761080e61585bb0c5230bc0d9823b1592080c0c88c2522ce0d042af88c9178622ec2c4835b0f02285c107855703de2d9a101cc2b04762b242dd8c2f17ca100c1018a170aae191c46481ef1dda2d9c75283591785080e5f280f906d63c6c5cf8b671f32080a11dc613198a3b94465841f1042312c61242058aae2762101c26f06c5079e2238789117d06b6020803d185616ec13141a1940203745c6410f8c5218ca082c041013e0412054c63b077d01ae18f823a80bf0c141a4405d9f1628ec0d0403d80be010402e809f0b7600f42a6863b0bb638ca01ec06b13de010402e809f0b7618a430880a9007a289431f870b119e1f8482989e7035a27f4020809f0c5216ec01e863f119222ec0878a1d03ce00444ef41e783660d0463789f30f02083a0d6c0a9144a01ac4f7870b007a010402e809f0c5216ec308863f119e1f8482989e71196215c21e8f1b019e422c1ac89f2815301ac020805d0c2202a404f85bb0c76043c20487c706da176c4f384051d8902a64fe89ef0082027c2dd86290c86232c42b86250f8e3c6c3e0836d019e1c0407b89e6810b18941f4406b80820174308806b010a06b431281e7089e09048bd80a883cf027c2dd836103cd06b6114844b06f63f1c78d408580ba02142a686110082027c31485bb0c86233c40085e921dd01ae020805d013e02143088625035a)) (q (ReplayFast.packedGroup 6 0x461c0204053819201048498b2f0082188431d863509fe060c180812b024e03bc015883500a6121451685e1151628cc5938b1b02fe15446e040c9819200b457c89df00822a2c5198a2d04fd03260168af9008213fc17d8229005a2cbc4ef8a330aae465c46488cf10be20043f082571e66460408880c90e560ce412284451625095e14e8b1b05be1b54067877f0ea100f601e8a70847f06b453042358aa61262102c5c1174d02ae2ea80aa8407170457841fd8c26183c54141e38c8a329c10241e18eee15843c283790ed102ae24e80ad1e6613b409581270155076e309860f159d060e31a8621064d03960728183046900be056802e838b18d485e4165806e2eca07ec17302c902ae242802a802f065c093801680d7175476d403780d6014458080fd219a00dc1b78367038900de05581e1219a18ac20b82b31e320dac1bd836506362aa401b8643119620845c18cd703b62f0a0f0c0ab219a18ac11284171552184c32188c91196233c776882111621f840e28007067e2f2c5ea8bb713e6157c2ab837b03c22d0436b90530e9e1c0439581e3083e10ac11c823718ba17d40678173178613dc7698621057a14ba0f1c24f04a2069c08886ef1da21b246cf80d1a04645c43e1409186120242055d0cd006e034455483650c56190c465882111923bb420b8b830882335c8a682371786033c0b98165088e2edc1bd81d50155059620b824f04a2069c08882190156026c051843720362642068c62b005a059201bc61301a10036220914d01ae08dc01b800c839f06f40f340fd8b822f2a035cbb300a2293c0358b01035a188407e90930c56173455486130c86232c4108b83127a2f2a035c06b06990716315816480d7461c035834c82bf06cc2e6820280d72c0431d81c503c600b42ed81cf05663274225837b081209141b0806b22323e3c0af41e38c560a640b241c59dd6293c14c8b010c56071451a864713e2155c5e441c5838a183c5e541c5919e07144f98b8317aa2d042ab8188838b232c42b88c911763bb458082990c5610540fe809f036631e40e28b83179610a4221841f18de1e04240883d0546078c7c78715215a08fa0fec41511923bb478b88cf1002232c42b822903fa110c20f89f317062f545db837b048a095c12f811f0dfa460488d83c7177d097e3808719012209b212bc78f054a12020feceed1e2e08a4310831d0846069c5db80b98222112c1bd82450dde3b44280878d0b3a45447c686fd1275014602881fd017104c63c4813083fb32cc8a482b281a3183c55140b998e201445d981fd00a20d3452780d1039e02e477589f3039e097c00388cb11622aa43098bcb04d22ed20e2cbcb038a2eda05cc0b901a227a450f8deb138a33144658821127a27c205cc0d10172095c12fc6470aae2a9c6628bcc84af232c4108aa921ce2e0a068c9f3005a03445ea8257170503460688aa884473c9487341fd80a2461c1a64165955227cc8728b82817302e40b282b280a331c4111802d03fa014400391490f2a00043c48bd88447088c02889fc844707f40288cb304460044140841b1e020364314827d00a2097a141c77307090a06111837084fb155c5c484691561097e13e8ab28447014412f91870f8e04341118ab284fb18a48708b8a84bf07f422790d10f8e1c7c78d8f01003208248ba42239abe037c06e8b8483fb014411189fd04be001c0fe8bf714aa2acc2ab81ad232e184c46588b11e161dd45da8bec84bf295477581ac84470144111801113fa2fdc52a8b8b1566095e2ab83a6844701440feca5503b3461c0d6401b9f16006c8ba41c58abe022a098c3fb20c9022e0da87890b1102162ab91cc80cb34fc5f9405198e20194045844f196642e406c8051010a0db41b08a2513de02d431c9149050241e450287950f721eec3c4837d1caa13fc3858a16810b113c85c8cb301b2105c4f39157050e28143ca808480a3113c85c8cb301b2105c0e2813106c2455c74e8c7d119e200405a8639032e0a0c0818eef05ce07f408880cf00a2053a098c44f217232cc06c914902610716227841719660db41b3915702631e5400086290b7243940e2408b8456113c65990b901b218a486689d101160db456d8557016a18e48a490790a361e5455c87bb034e244c3c48ad109ee336c6378cd90c1e157c45e408b882e32cc2279157050e2a4c3ca8ab9010b0fec1498eb680cb31c4032844f01160214515408b835a461c0ec8adb011606b427f86390c4227448c38adb0aae465c46788cb11621734227822b0c762b442ed837d0c1e04c47e38c768263113c11584ff0c4218e41be843b15a21f848c38adb13a22a740c48a93082a04c438087190ea23ac4366825f12263afa098c4ff0456188431c860b0aba00743ba877b122615bc2b3825708e2004c7c98f1e811727442ab9197119622c42e68621045618dc27f860b15a21574307808b0e5604c438082bf0039022e2ab9197119e22844009181157e022c36a811104fa12448a841d99bd606b20d2c0d100810596227840914ce43a2068c62304820a2c797406598e201940d6804113822994538854d0c5243845238367035a2704532804114e218a4309854d0c8a233c40080df0c7229d415b8c6880cb461c1b48065000e287c06c8bab034a0bec380816480cb0da4435861318fa232c41080650882439c11b89c102fe) (ReplayFast.packedGroup 6 0x2dec4f38b370aae02cc54940af86ba002431d845106f61c9402f830d039a149435089ff043207542ec80ff08be0c6c057848120461b1c27740af86f60aa41a28f3d06761bfc48d405f845e017a009cf9b223a01ec0f58feb002635aa051c60f04e2157c825400980120e1c1aa802081172a2c4ef90d915f10026004838706ba0082004c0090082022c1c380210c760d6c1ac80a306f6102443585db193a09140488305015e26740858f1a81470e1c010835b020a06b4051410f814629c2004c009070e0d6c01040f58cc6199419040b981723cca004c63b0012176c4358e4b01ea10241bd83b9001221ac31d85db070e0084226862106b203fc18d8961193a383c39e8e43023e1df43bd8e9b1e7a12b439f833d1c06391439a8d9081eb0024435863b0bb6392c004808b03ca21ac31d85db070e008406c835908ba383c6e780a3036a10145a9400981160e1c010863b068e178452f8e4b08ba00241a385e109fe18d41ac845d193a18843058301021e03d41a18345202a21ea087c6351f52167c0508f9681eb178405d8e0f1a02380c6e784b103ea210a064c06522390026310835906f625843be877b00120d1419b400986f611341f284810b361e3c64e8008817318d427f846e8167088c0aa40a9853e232a051c5790f2a3e1c000407180e202ca04cc4410c2608da048c37b1e7a3b42013c0270131022e1c3825d0043022c01e816500a202a42bc80a3012228cc224862910d60084464827118fa289a010c40906f6112c2bc8eed049e069c76886ef0d92408c3c88ed30762253433a910b033a0d94010409188120dec114836506d618941228f1b21a225842d18091044d028e51980a31dda3a944e040a9811600f42bc805103ca28cc2bc863b0bb621ac6e781bd14b1028e464827114d5025619f81bd1dda232480891670bca18f40f3408b807a059402885bb01160d04051844b012a183c309860d04822b42051c08b0682183c0af8bfc812319b4811408b835a461c0d6808b03fa043c54588cb104222c4593893d176a09a457c408b811606b45938eeb045206b41228271119e232445d90930c522cbc57c89df0aae062457680a3034e16dc3c080910901028e114824501223b42045cb270b7618a4138855f119222ec0458b128123102c1bd82d105460a941d883af012203a204ac173089218a42bc83410366179441788bf07e21e0441e90dd1e8d00f601e8367007a003404a90cd06de1f1c8c3838c812b00f40069187008b06b4538403d857201440068b2b008a00f462090cd0c562b540058baa807b142401e404580a205940068b2b008a30ac5d58095089218ac0518ad30c2602a407a83ba8153184c1a78a1e8147112431580a30c26042450f80f51d3a190a051c09515a901160288165001a01145954095a126027a022c23f175601143098095081229c41578c00812b110422486130c5629c42e68643063a464c46581a718022084225837b07ca1bbc11b86c92046091a022c04521262b52022c0d9015100a61b58a92801b0034014836f00a2059401680450a1206fc86680558c5618441e0861113de0b544e88053a1c6335a022c509037e43341b787c7005a043402288cb10420a844e940458c2205a42a6910f13b6190a014c1650052003402882c50a1206fc8668449082e01140298adb00aa335c5d840558c56184440f88211dda232c12781690c86069c2a285b1043e02b42e08c1280a714240df90cd008a1844224862b082e152c65382f11192233c0888eed0fc2093c0d382ed1e86014c1658ba7172e11cc36a8e2106d61bb2029ca9d012a2afa022c611078228944f782cb13a100a6006816500a200a402283650561011601682b08053003428490cd037d005e564862b142e0ccc5cf400d801a0dbc006802902ca014c8c3802d0c56433400b8b9f142e0a1487240179d66272c1038ac0801b00a40298165017201546178055082e0324759801715920d940064017882e16c4229806b015a005c022400d83da112431584230c860c74088811b023a232c46788af034e2e7c4c68c2505da20843f08c0d026a00348a686d517a206dc0f080e30e9e1d44177872d014503f62e48b9481eb232c41088c91dda11048a68237019e03f2064cd65032a42ac07680f501f6059c04d8218817300a40298165219a02e4759802d142e18ac85782f5021220b41f18821065102e6029802902ca43340f682dd005a18ac05c82511436032456742518212287205cc0b9040e289205cc10913a20b54084802d089218ac2118643063a044408d811d1196233c457892113de3ccc41087e1088228448a68237001a154436a80e302f207845e8875105de02e2064c333174902e638280a38e120ba2014c053005203240b282330082424c01c8111030500e622482dd084500a60b280c9008218d4224863b0466028c3079127084600e40888f330bc2327401489d081471124051403980821884114802d0892449c211831d034e02e401c40a38146287431590af1dda232432385530aae304a051c62b1e6604441288eed1192191c2308a1c807300e44e0405380a2014c12b8b2106de015620b84ff1aca18840c1812b024e03bc015830d0a52028c02a821904420ebc21c859084af2c848c38b21005a22ac59789df15f22a2c2ab861321ce2084465816880a7059402880530193)))) (q (q (q (ReplayFast.packedGroup 6 0x2b4456a8187157106560c7801115160dac5938b2b0ef206144ac88b910da42c4576418f8022003c587862b1566184c32188cb104202640b981950822063a0cac63b06b60594224831d017a069c0568310831f003c5f8809517b1062623986f882f71de42b1817b19c501fe200807e82b71de420086d902b642c20c3c77907ee0a5a0aac43d04de05520bac01115f1058e0128b1a8137434478d81ab013609940b140258c22151423985bf02ea232c31f85ed0bd600920bac8a511623c3a0b3cb0f23322c9a0afc4ff009d05561f98396812f08940de8096815713fc18080aa811f15340474151956609bc5494135801e2e2a098c011026200445458105164d04c60078b0e81b737041c98ede811f023c3224097888a0dd431483f70b721e2406d83cb0be621d2008c011012d047e4589198821741248cc4105880e208446585c108c6082a04bccb3020a025c0858c35174e18a474e90e48217025c6388a1c820b2b4404bcc71020a003c0858821119609c412e80971966036478c4097801e042c41088cb04e2047c3078cb3087e2eac5e780d9143e300417d8cb106ea111404b411f99662fc2085c40713fa31fc5c54105a29232cc31c8ad504e2113c464851b1176069c63780fd8f122ae200fc01f213103d63158ac901d700a4057c70b0a960c5c31f405593de04245d8401fa3121d4200bc55715b5003e1c3800f00a2007c00b8009219a2a2a00fc00f002e0024866805506de0dac16d8387007a00dc224801f0af2072c01c8111063a069c3778ed111fe453a00fc5790396007c18e81bd157101561c3800f007a15e400b8009219a072c01b80551d12046401c4055870e003c01b803d002e002486685790396449c4e8401f8bca183c0e78ab6802f0e1c007803d0af2014400f8b2318fa232c4108613002e02bc8318173229a033c66b8441006e0bec42b88c9117618a4004863b082e01540d38b27164241fc3c48b1306f63c64225852506d644844ff8f1f0c121402057c387001e014457c401f870e003c01e85b9003e0e1c00780370892005c309803d0af2002431d8c7d063a232c0d3882120c605cc02ac4170385007e00b836f070e002400b800f007a15e4057801f006e1124309831d034e108c088805481a322ec314855f0b0a184c2a580e5058e0b841778897019a2f4417484970eee11cc0514055881a0dec78c86ef1da20dac47f86c91b3e0c6c068401f870e003c01e80370892184c18e81bd1725005e3098231070e003c01e857900a2007c1c3800f006e03ac118918700aa005a075c61304620e1c007803d0af2014400f80f501d60e1c0078037089200242068613007a15e42dc9167063a232c0d388211da21bbc83186c902e6408c0e640f5870e003c01b8613007a15e4057912713dd03ae3098231070e003c01e857900a200dc075801f9646007c63e40eb8c2608c431480f5012a03aa07ac4490af202bc893831d037a27aa075cc07140a055c55c40c988320dec0ba805f0e4a066401540bd844208642d88e688167433400440af8b720702007c35b06b2003a050c31d088e2ff2045c0b1043d003e00480a1001e43340458a090b7202bc50f408b8142003c12e89df1d122744004808b0c56190c46687df13de232c410841706ba335c04c8173140a279c50b8a2501ea463475790ea814300248668009001e02cc05e835d01fa359407580fd0b8203242e4862b21c2155c0508c128193028406440fd8c5616e42e081cb1742055c61940eb9aca028455e40bd8166003c041825d00122c8c10191331aca0374873882506ba200407581528167002486680fd0c560414872800906ba042c46787e110a6200405e8d65001e022c041825d023e028456d80b3157e155c36b905307f6061c86f411f8c5643946038a8d0aae1b5c82981510e9e1c0438581110e561cf455a8635200e129408f4105953a03f43158009082e0d7408588cf0fc202f46b2800f0116097408280a10dda2ec483a80b2820b020c5988b910aae1b5c8298151054e1d3c3808111019e037c0d0872b22a213fc07a85ad1e3d03f600480bd1aca003c12e81fd06ba03ac00f864681d7154c2ab80a1163102f6004800f011602f431580eb21ca105c1ae810b089a041407e410b8c8e190c2ab81da820b2324776833f157103ae05e8009001e022c20b844d01d603f606c845e81d703ac4648eed067e2e4a075cc7d04e22a5a05ec00f010609740fe80eb06ba02f407e8a85165203742ab82a681fb18a48b390e5119a29dc5448a7d0fbe04c2075c25d15e62b748b388cd0fbe0d7405e8af702622bba064c5c101f902f6004808b001d02be6b280a1814e052409b80a11e660432045c41706f601947ad401f803e232a007c009082e003a00fc8210115004e2e08bfc801f0974004800f043e08840c78197003e019400981d301923fac33186bf201a3e6a00fc009001e088410f8065001206540cb825d089a0d7405980eb1d3a059c00f822f060a04dc7d98353021a03d405e401f868a18d480a834310f6007a032c37b0e4a017c186401383d6004c03d8064801f097400485b106ba02bc86680b3089a117c007819701d6041469f8bf3068a1bb426e853c820b3e6c88e83ad074240541a2917112c1003e0048219001e17542cc86ed223a0d141a1853c801f003c0098d3d1a7e3f645f940b3a282) (ReplayFast.packedGroup 6 0x14007804d1e3602043e3836d230e0d748698cbf1e3237ec88a871d0cde0aac375803b16bd020678d80cf21a205cc30785c1163618ac8938e9f119621a404087792162449c5af8359177d02065ee81650aae0d6415386ed1686020c7cd86d7042a390202bc60f0c5202f200fc0330aa616fc014860f000a003c02690d11e3605cc0678025013218ac11a863f119e200486f801f06da461c1ae8b38803f154c30785bf0c5618fc4678801119622c411a90d102e63c6c067818d21ee032c3bc8f03013e16fc30785530c5618fc46588b11cea15743bc88cd0fbe08d40678025003e0d645ea8bc30daa03cc0408100803f16fc30785530c5618fc46588b11cea15840bd8779019e233c40090df119a1f7c3f086ed16f602844b286d50202007c46a874f0f5a37c402b870502261ab413940cb8aa6437c0b283591691026601490d102e63c6c06780250022003c04c836d230e2c140ad8ae2813300a4019800521a2063478d801102e6033c012800f161e056c59081010ef218942a98229165e2bb436a841b0196072482380991ea6189c2f584ff19c6182c45a88b10b1e1f84482874f079e1cac1fb90cb162601dc1f540998c1e16fc86881731e36033c0128b210ef2232c46688b10fbe39d42ae80988197154c2df860f013e44a405ec11f1a5d0266868818d1e3643dc0798101165e1b540404033800a00cc50840818f5a1e04029c4a702d900ce01480050022003c8688f1b02e6033c012803306da461c4fb815b13c500ce4ef89fd0066154451240338b8218ac86881730c1e18fc46588cd11621f7c0ad9199143e28943bc90d102e63c6c06780250daa0f3c3d683f107ee1e0450b90d1031a3c6c08081c913ce435c50240298b82183c0028011001e014c0408029230e00cc87283150c560d42019d18714fe0d740194029801e00440148105157d020630789c913ae27d4220809880a7183c002801100a61f1c8c3810d017a02042a983150196154c307862b0c7e232c18a800f15662b243bc80e10311032e686827b150102068c38011001e002c21e8081015a274205ed1870f8e0cbc24340ad8c1e02660c280a88103270c68589d9030a0092029c0530c1e004400780810c5608d404c85530c1e18fc46687df062a2b6c55487790daa1ecc20080ab86b22a4a04cc553062a2aca040c60f0aa601f618a8a8a80a70014008800f00a5002e00589c680a7183c8878643119620844fe840713a100ce54f8abb05e900a65558bdd13ea2c0c31581568017275402989f6800b0dbc00285b1001e002c05e80ad212608a486890f71e36099417e818d01da03ec01484110836082422c80330876066c09284a109e20204017c6bf055900a6868818d1e3603ec13280ad043e01f42764013801e2fb2005c0050156032c07180d701d6004c20d830b0c5630ec005802f0051004e07580e3019600142d880bd015a04e404c81d5088e004a05ec30b00090266309862b017a087c0b981a7231e0262075c0d715a1038e0088b2701af170400240cb9d3a0012055c0050022003c2dc85c10b922ab45838be717d62f6c315800b17c2188405540a98c5602a4321400586de0012014cc2516ce06c45644005826218ac07a800f000a424c8688f1b02e6033c04d802906d602860c880a10196035c61d80251839035e31f88cb114a1c2c057851716de11cc5af40a1984a30340ad8b668053424c5f68be5004a2f7a002c005005201ae56d8105187500a6098862b0052184402980ea805303d40988005001e00a40828c25033a10f4309862b0c86232c410823702ee08e407180d7020a265c0a180a117fa06ec22382e108461fdc0888163024100a60028ad10ef200a455c84111e320dac0a8402995a21de4014815520fa4632002c13101ea003c5fb818f17da183c3158ab317ca110432188cb104208dc0b9800517b210441b5806b16921bb45ef86d70aa238d2002c4410c1e18ac32188cb104208dc0bc823901c625e40a1844708460c74088800502c70cc40c1413181ea004400781312126434478d8b0f02e6033c04d8b2102c62c940b881948333041454540ab8c6a02aa07ac36f01e9063e0298ab281eb063c008800f01ea434478d912902e6033c0cc81a1188243440b9861118761de48cc88b906d621b48588b7a834310f4308870b0a9602bc166863f1196229445885190be2068473a8b6906b22f120d0d19906d62dba0cccbf70c2202bc1b58b48832b10f4308870b0a9602bc166863f1196229445885190be239d40d040f5831e06540298adb00a6184428480f480a718ac3088052832b063c008800f033206545428b290606039c385854b15fa0a6c1ac88f906462b9a0cac611002218a40ca8a83164a0c0c05781a195f60d6457241958022065479f81a91511065631486110a9602bc31f88cb10423f4c0ca41998c2229ec5868b09060618a40b280af06b22b7a0c7c18f21a205cc84981991856424c61290930c1e1de48cc88b910da42c41b58b668333003c8498be4832f100413786d71cfe3ce4764419586d629da0c7c36f001e063c0ca8197020a06640cec41106d630945b78621080209bc84b8de68333184c3158643119221bc0828c351df22ff20cbc195031e065c2088f1906d62b443bc8151801e2b6c56481511526188420086d7212e39e473f8e770dda138c3dc9142832f)) (q (ReplayFast.packedGroup 6 0x2084458804100662c9c5908951119e1f8440085570166039406f8601029e045c08a882100fa03345e880d080832c3c0f88b21188e2a2c17c81668023277c006c011006600ec00680411cc63bb4464827118750106512800d802200cc01d810b006611241c3800d0076287430785b3063a069c0de8a050082003c785877b1da2469c3774041942e00ec3078033089216cc18e81bd140a06e40d384230236047413888cf0fc2232c41088c91242002486689d101421bba008c011021201045ea8bcb0aae05943158113000e001452785c300520fd45a08bb7081e100c706411382ca155c315860f0c8a232c410840715523bac0b28005017a293a023c22f0281004608481130022183c61d4011a24e30ec02380110b66001a089c1091cc63bb446485570c8e40440038005046504264f9804113fa042450f80070c6a13fc00289c10c42287431585c3146a004c46589d1116208a4305855d07450426224810913823b943078a1c8213001477581128083047c084802d02ca18ac5e18bd5179e329c4658821188e2aa43128165048201045e54109873230bc0c88108823f00b450f862b13fa043c089c9d101f62872087c62504822874020c1730081042e73185571dda232480840d1858e16e4410817905ca03443c182ea81f716cc00940c18182001207cceeb00090106307810b1d3d00b6020802d000903d60038004803f007c0ac40f3801226ca076c14b080d03ae35f83ea81cb183c5548a8b159212644a285b3000e2a72071c62914e1035e86c8407174d032e773839c812f0bec04b40c58abe16e410540278c42009a05ec629146a183c3bc9049052902c68c380ac815f424c056c0a3008200c4538836f015a18ac01880a314ca29d430885b9015e0d5c05180b1008b010402240b18162028c1b140b186de02b43158031014618448b388cb104229d42dc80b1015f291c057832a8163028c018802114aa03e4515840714d502b605180311466028c02080310936043a051c365000902863c080d081330dd41f9809880cb1034032409b8b66028a013c12f004d02662238290812f1104131409383da0762040c617176901f630a80e480f716c4125406194be2972006c5790019015e09581c480ab08b4107403d83da0022010c387004100ee1c3803c806f05bc1414033870e00da018c1ed035900a630781f6804b18d4144401f886e024a005c07b1e9500160028ba7004a0044005860f000a003c3e39187003e08a48688f1b06da0d748698cbf1e32316488a8325055610ec221839f0b8227bc8938e0900022df418e402586de00460028bb10b8200a4012800b000a1de4315860f00220d6474f8161166d00960028bb1003e3c6c06790d102e600a48498005173e08142a5802500ae2e5c04d8baa8053001409a401f800a04d408280051539004e21f80ac802301545c1400b82ea00160098031003e002c0028011001e01343e3918706da0d747a88b271bf6366408c816504de2cea009c03100161184005801f0062003c0268f1b0066004c067813b17960d645b7802908ca37ea009c00b002500ce0058011164d007e0058011164e00c400f91870c562b44870854d1849007e008800b164e00c4315801e806300140058a1c80532fb41378b6e803f2b440ab8c3a80170014008800f00661f1c8c3800b0452189402690d11e360db41ae871f21a632fc78c8f5102e6445415580c70e3a1c5c00f80291b32046405b82b2805308a465f8625001e434c38e8717161e1704590854d00ae02dc04f401f84523c6c3e3871f018a32fc8688f1918b210ec1b684570f8e01a401889e6801700cc002801f00521704005843d230e04343e3860f015a449c1ae80611541007e0028033230e04343e38011003e34346af401f800a007c019800b230e04343e380111386342c4ed8d810352175450f400ba30e1f1c3078011001e00ec00585c1224e0d740b2400b8b82002a01dc10d001e27546868b050a9a35fa019c01f0c1e0014008800f006600ec02690d121ee3c6c0b9818d019e01f421e8081165e089431585c10ef23a7c46588af10ae22c48cc8e75013e17cc2ea8e4b1bde391c3dc8e43061e1174707812307ee0e240618c07085e36440ea82491b9d02060078011003e00cc01d804d00fa3c6c06784ab0c1e07b42ab808102d2232c46788b11002054c0a7811302f6461413040818066155c0078011000a007c01d807d087a43440b985c10ef2015c12c809f0baa3c6c0678aed083602c41ac821f160207241668b2080fb2fdc78d80cf21a206343078557161e18ac084816902ca233c1ac88010fc2053c08885c116921b5c057874f17ca1cac6eb8100807700cc008800f007601f40828ada80fb003c00880330076183c2ab807d0c5604240ab8645119a1f7c2e0877906be02ac554407d8066004430785570b8201f201dc03b15622c342e0824c8077155c01d862b02ae2aca01dc60f14f6170418a4033800a28940078005003e00a400889df13fa013401d80330b823c6c868818d083602c421e80cf21ee27cc1668a1701e60404091809f012e281422582a303a20bdc1f581dd07ca0aec13588ff1b7d00ce0078005005243440b989fd0ef21704019403b801e001401489fd0b820d6486881730ef200ce12c89e680530014014810513a100a600789fc803f004400f80330052) (ReplayFast.packedGroup 6 0x1bb43ff85970cde35bc3a0853d00ee33045bc401b80022de2007c005013e3c6c868818d04ce07fc07886250ffe08a431a84a700a6181429c8f8d009e3132002c00504ba000400790c502d6003c8628023000a006c06483188047000400790c5000a0bfc011806b02d6006e1c3801b004d003e002800f1fda06340c9844d0f92464422f88db0ca5003e016800f0af2007e0008252801f43440c68411000a15e4114800f05861c9452b83831ed604f400f400f800a0d641aa800706ba00048688173001e310c5bc87790b6a0962004c0011871001e0008bae800b00140049017000a46448528133218a001c7434009800a43143e48eeb03fe0022002c005219a00b60008bf4805300040b5402780022862010c00117d1006e00d800102d627744ad8a02803700045eb895b16150016213800480230004008401780022f4a009c0011445004618f8b8e800f188c120818d1e4615e41148010800b00147918623048206340808eeb0af208a48c3801100020e1c0268579045230e4003841103a20dc4823809d0546077417b85d907d6051c36f8790802313fc318860b04f2316a004d043214d001600287c706da3c64819800114462cb45e9898716f2301408c8098800b0e1c0028009001f00048538c3880130e1c8688173214e00045118c43185a2f4c5d78615087a0bec167885911664662002c0050002002461c4005800a001c004c7c92085001e0008c05030e2cb2002c00106c2157c86890bb189a05cc6218c2d16f21dd42da861511520d7a000c00100a2003a000c0070002001401380ac800b00145878005000e028c0088013000a00040038357171611040518a550c2602a40bf8bec800f014400b8007000a002400089fd156629545c5803121ce2084465873b198a3b045f8918117bd005e0198006802700140048ab28023173452a4007800a27f45fb855700120b745598bed00ae295401885c30c8e0c544658b8b1162001c78587750101001600882330009004600285b900210016002835b000100362ed8dae800b002400680050022461c00988211196191c00b80410041005e00b89d08027003400280110012461c00d89d115b6004c042401b800e004400482dd1862035c4e04013801200044e88ad114562b6c01c85570bd600a405540058012000401d800514560314535400d801200c402b8012801302bc00d800d01260022006c00d001200f44fe8b0f17ee2fb42ab862b0b8628d403e81ef16910036022802d028600240188623000200342ab855309fe30744af80b9013e01fc004400d8286015404f800d001200040438b2f0c560d645bd80291875021e0a18055013e002400081ed04660d6432388cd0fbe206c46588b1001200c43118229080607bc5b781810ef20e8c8a382010f5e15745af81a70f020094799407f817a30ea02ac0090b7615e40f6863b0bb6100c71f845d1c1d00b60048093015e015400480310c460004512855109fe28444af802d0172287a02ac0af00aa289400389ef001200042e691971196233442b88690fbe0d644f3807f02510156057802d801202f450e400980ae0024519801b84ba0002004c01b00ae00040168355148e0024026805480ff086c1af407d86b2000202ad18714ea155c0048a5500020d648c28a3e805b015c00d8143005a027c53286110c56153432288c91dda0cfc52c88cb10d2215c0048a550002015452380e100fa29d43e38cbf06da1dd403f8a3e80fb002452a80e100021c2c07b8359147d015602a8d5a80d708a41a4400586aa001202bc00500a30d54000401b815e006c07982290002001400882ff004600044fe89df06920254502404586ba000200dc0af13820304008910f021d004600280a3000d003665981a4800300040189187002200040188621001a01441c381ed0286006c115863909fe182c2ae80391196010611986470aae01aa01cc03905ba07b441088b118622b447708e74807725d405e8ad08037113c3118f23048222dc00d4039830205f45684011801a0044638800d00a22744010c105143900060088001004228ac0068051020a29aa010c00d000a040c05a4001801a0144008800100273acc056802d145629944e080e3011d00060568005000e3acc016800d0026452400680ad000a001c01680510f2a459c00088cb01fa208421f8c5d02b9004e8a480868023109c006c013164e003400980a300422c3c00881988027003400980a3149e0594056913d170610f40578aa90c2605f476180a8802700ec008800d002602c40064013814600840208013015a188405184ff00ae18d40c183010222049c077802b007220d42428a5e80272fc461a886b0025010630980a30682295407d8a6a8077004400680a31456112405682dd1dc20d042118ad50222024c0c14011815e003601d80111466024c0064011801a461c008803b801a00ce1b38004802300c45328a4f07322702006c00d165e01040038005007600cc2848011001a2c045938b0f15f228cc2ab85c30c8e23343ef881b119e1f8446588b110d2060421e8779074607cc146840317a2451c1cd856107521eba020c033001a0104593800f0c421c9c7858775027e026a020c033002200343148557164e2c3c13885b30abe232c07688b1151603e41d18a32806700cc07a80448067003400881f1005a44a40f188c91196))) (q (q (ReplayFast.packedGroup 6 0x1d2013d03306de03441b3835d06da1d0c008844b004d01ee80b803c80e7110408c814d150e1fec2f191d480e301bc10b8ff280df012422e80c50e86005a00cc14300310086264802080d3132c0104067811a0082032c5490041018e2aa802080bf1b54010405380a61f0a023c04704b5017680b802880b3151c010405380a618740684055805200b201ac4ef07660082013c0270bf900c601480548043428c01840179e32004200ad0a300710006000809b0146061405740018002008403d400b80b200e400c8411006a017415a805b00b200e41aa8063008a005c02f8d8b1922385428981a31eae0054005911c80c700e402c8013006a0d541b380410822016c01680450076005c065803d0c4213fc02f8d8b00da3e2463a405f80b600b4200805c806b452401a405d86c2006a02dc03901a1016601c90cd001d00d6659801e803300ec0598013005200b405f800880230124020805900b60d9c00d80290032012c0a1810d0f8e0d7401787b71a9200d40088d4a806b0a1c85b8075004500660a1804d00d21f1c1ae871f004e0064155803480230a4c00880b480b7461c020405986da0102025c1430095015e0a1810d1a9a012e7b6804b0129005e0098119002d0096106802480ab00b4200801a80a7187401c404b809602dc07380728097038406e807c804305fc01040498072004a021c72300c500be00b805701ca00bc00d80590086012c029804908020154016404b80861004069404380b20d74062805300920d542268065008602f436b804b00b6434487b805f014642fc169805c80bf0d7407f805e80b71b5c1aa80bd00a601241ae835b18ca119405180ff06f6332479e8cc080973c6c04d80dd1ac635dc13780ff0145010e029805b008645fc024805306ba1bb402580a717e633e46a68343028a362a025c35d0dda1134029804b0092015409b802b029207440d1404b845a175c4c981c68087014c02d835b06aa45fc7fc835d0dda0d6c1aa810d0c42014c024844d00ce010c083822f060a140c02584e70a4e2344640404b80aa068c00a8bf280870434025804304322fcc468833b0a5a0052033c04900a60d0c061814917e5016e029835d06b6001404f81d504ee0ab48bf405986ba014c0248355018a00a402c8401015a11941fd80b480b3379c02c8006805f005c02b80e500a601241aa802f00b6001a032c029018e379a02dc1ed003603040148de700b309bc016402f802e0d7402b80e500a601241ad8355005200bc02c8089046207b42028de719f2031c05d8c650dae353470880dd01be139c02d809480b308c40f680e3010d00be072801700ae00a40f6835d018a014c024835b06aa006c017807b08ca01fa017c05917e600bc7cd4059a1a2016449b803505a60faa02fc05f0a4a0dec11480e901223cf40378cc080af03bc00b405580ca1492029c35b06ba014622e804f818a004a024c35d06b60d54226804908ba0b8c0628053009e0f643de88650d3a3a9c1838066809f1c04038404986ba0d5407688651f323ce47aa89491f7201444cf80a900aa015c049804f17ee037405581850091015e4328fb900aa3ce402b80ad206e023a02bc8651f7201543858056815735146a082c919d1015e00e80ab01621de40cb405580aa0214385801d00ad02a61ae8051018a0d540768f9910ca3d544a480d50152267c79c80f100d603746ac40f19a0a384c1648e4c8153219465189491eaa3ce404280bd043a086487d833b002901461aa80ed1f7221941ae835b00a201c600e807080a303b41ad80a900a60d547dc89491eaa3ce4432821d21f60cec0288ecd1b8a0e4477140519946035400a821900a103be1ad801281db0d6c068400b8e22002c5f940e586b2428c00b40e382fa100c09640478456011a05cc61b21110266224811906963a92038d0a5016e026438580b8806731647328254804f461c3e3836f00e243448c386250f8e1efc62b80330f821c5c1b7804d045243dc78d90390b4607a420e88db07a201a427a8026806718943e387c10e2e1efc34c836f230e08a40028f1b0066027a038c6250f7e3fb479a804b2072356c46d80050c9e18bc04f405980b201c206ac45d01a9035e2da80ae81ab384c68281f91b61032e06f86190a9e032a069c029014503460148012819b3f743a98f1a8003000443340c9800208ea063c00110c5031600080d28183000457f40bd8002291205cc001144102de0008a12816b00045eb40b380023012058c001184102be0008a68815b00045c340ab80022f8a054c00113f5028e0008a5281430004539409b800228a204cc00113d902560008b9a812700045d6408f80022e8a043c001168d02160008b3481030004574407f80022a6a03ec001158901ee0008aae80e700044e7406b80022a3a02bc00116c501560008b7680a700044f24051800226f2027c00115ad01260008c36808b000459640418002310a01ec001185900ee0008ad8807300040244027804e000449c8b5a80671c7c7a880c7016d00c60008c1a804f07ec03d80270422131476c402789a23efa011c00103bd003e1aa8005013e003c2e9823c801f008c00787ff000a027c0ff82d721a23c6c189818d01e200ac013839f1899009e208878f043e03543a0807304e9008e1b38c4d00020c4c78d8005013e003c868818d04ce084c10a85d506c2) (ReplayFast.packedGroup 5 0x362c00f80a0802f08a401940058f921f1c0a18017005e0cc47ee805b0c4a08a40058f2f0c9219bc8688741000a116c01940058f9200140c58008802f1ee462687c9002d007e201802c802f050c213802700270044027845b21a23c6c0178331064a128c11487b9019a016c02686250026005c00f8037035e0092009c05b0c4a3cbc19690f7009e1ee4114844b0026005c3cc820d08ba00bc0188ff50662051c0238043054601e403683eb0d76008a009c4270026009e01781190089005e6c38d9508ba362c1c7802c802b175404540098072004c0048071010632cc0ea844b001600bc008804500620104052809d05b2018c1f5843507ca0e040158507002a00ec8688f1b0c4a04047a882130b3a33d200ac119159a178c48480068013005420881d50022009c10c80091bc6004c0208063002d00260ea80110082009c02d803500121de4016403580be393a013c6ed0826007401380eb0dc900c600a802f002223d2013c6ed003a3c52006c013019e0374791803a8003452401c80d1084e067c00090ed001a075c06b83de8047148c01a4021804600ea00ec6e30d26008401391910d261a4415d8039002600742f0800b021a012c6a940219fe6009c34b86950d221a4c3718053057600e4009801d1bda00c4005810d00960bcc6be8cef004235e2018c19f00c2036c02a40278dc21b8c0188027185e019400a8a24804f1a543708031004e0102018c0150dc601640318a170dc6018c0098695004f1a4405c4017802e33fa011c17d00a9006e47a802e800b001404f40179c6a01a470f401186de000c85180128007461c02b800306ce01ec0138f6d06de04343a1805b0f8e005c00880c90002067c87681d70bb6350a001c36706da006c01187cb006200fc039806700de0174001403f80360d9c03d80271eda0dbc086836d00d600fc4ff8d4880d7006c1b3807b004e0dbc1ae836d1eda04346798e1521523522018c02306ce01ec0138f6d06de04340188ceb06da0d9c035805d80ba2522035c0230062006c1b3807b004e3db41b7810d19da01ac039c7cb06ba0db41b79159066a45aa035c01b06ce009c1b7810d20e637b2011c01b06ce01ec0138f6d06de04341ae836d005e008c0688d491e423ce44a48d4b1aae0b04675402380d6025c042401b80460db480b801a80df174424e864a80cf0db41b3802700f63db404180670f960dbc08680651afd019e017806b010a01cc04040238046015e1b3807b004e3db43e5836706de0dca018c7cb0112019c19a80c880470d9c03d80271eda0dbc086835d06da00bc01180c906ce0db4013806f0062015a011c1ed01120344675802322b2)) (q (ReplayFast.packedGroup 3 0x18c4000c0490006001402a80410076001c00c8001004e032c01e40078076003c00580c50286006400084110036001c06c81d5002a0022003c055087e003c0058041028600bc0138045089218b47528007105a003404c885721161d1c2bf400f819200a40f680050042007c0a180050052067c6d5801100a10016002814300220a3c0274005800a04443e486250286003c3e18c4d0025003e00287c908b63c6c1068143005e0cc4023807700da43dc868845d00b61894114800f009a1e64018801705ee0fac00e815f1811003e00287c9028600bc198842721a2016c007848c800b00143e48427005e016c022811908ba) (ReplayFast.packedGroup 0 0xc12180008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28475 : (runProg 6 (evenMask 217) (s28475,get4 s28475 0) p28475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 58] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h60 h63 h64 h80 h88 h96 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u96 (R u93 Z1530 93) 96) 126)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s28475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z588 u16 16),Z4840,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1428 60),(R (R Z5697 u63 63) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2319 109),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z139,Z3594,Z139,Z139⟩,⟨Z923,Z5064,Z923,Z923⟩,⟨Z1737,(R (R Z6234 u16 16) u80 80),Z1737,Z1737⟩,⟨(R u49 Z2524 49),Z7520,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z291,Z3856,Z291,Z291⟩,⟨(R u93 Z1076 93),(R (R Z5234 u63 63) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),(R (R Z6786 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2734⟩,⟨⟨Z475,Z4500,Z475,Z475⟩,⟨(R u93 Z1292 93),Z5426,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,(R Z7021 u64 64),Z2199,Z2199⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3452,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z617 u80 80),Z4894,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1469 29),(R Z5797 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z7447 u16 16) u80 80),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z177,Z3656,Z177,Z177⟩,⟨Z967,Z5106,Z967,Z967⟩,⟨(R u103 Z1798 103),(R (R Z6326 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2557 113),Z7549,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4045 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1124 88),(R (R Z5284 u63 63) u127 127),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1967,Z6834,Z1967,Z1967⟩,(R u126 Z2775 126)⟩,⟨⟨(R Z509 u106 106),(R (R Z4691 u63 63) u127 127),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1341,(R Z5488 u106 106),Z1341,Z1341⟩,⟨Z2232,Z7086,Z2232,Z2232⟩,(R u60 Z3061 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z720 u80 80) u94 94),(R Z4959 u106 106),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u29 Z1508 29),(R (R Z5859 u63 63) u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2457 u16 16),(R (R Z7468 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u1 Z195 1),Z3733,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z999,(R Z5158 u106 106),Z999,Z999⟩,⟨Z1829,(R Z6399 u64 64),Z1829,Z1829⟩,⟨(R u113 Z2612 113),(R Z7706 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z347,(R (R Z4187 u63 63) u127 127),Z347,Z347⟩,⟨(R u88 Z1179 88),(R (R Z5339 u63 63) u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6906,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R Z2835 u127 127)⟩,⟨⟨Z536,(R (R Z4750 u63 63) u127 127),Z536,Z536⟩,⟨Z1369,Z5555,Z1369,Z1369⟩,⟨(R u60 Z2254 60),(R Z7265 u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3538,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5023,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6026 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),Z7490,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z263,Z3799,Z263,Z263⟩,⟨Z1025,Z5198,Z1025,Z1025⟩,⟨Z1854,Z6642,Z1854,Z1854⟩,⟨Z2667,(R Z7805 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z408 1),Z4296,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u96 (R u88 Z1238 88) 96),Z5384,(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨(R u45 Z2089 45),Z6946,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u88 Z2881 88)⟩,⟨⟨Z559,Z4789,Z559,Z559⟩,⟨Z1404,(R Z5618 u106 106),Z1404,Z1404⟩,⟨(R (R Z2294 u106 106) u124 124),Z7316,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z594,(R Z4861 u106 106),Z594,Z594⟩,⟨(R u96 Z1440 96),(R Z5754 u106 106),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u109 Z2326 109),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z158,Z3632,Z158,Z158⟩,⟨Z931,Z5069,Z931,Z931⟩,⟨(R Z1760 u106 106),Z6286,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2529 49),Z7525,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z295,Z3861,Z295,Z295⟩,⟨(R u93 Z1088 93),Z5241,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1924,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1924,Z1924⟩,Z2747⟩,⟨⟨Z483,(R (R Z4588 u63 63) u127 127),Z483,Z483⟩,⟨Z1309,Z5439,Z1309,Z1309⟩,⟨Z2212,(R (R Z7069 u16 16) u80 80),Z2212,Z2212⟩,(R u60 Z3009 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4916,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1474 29),Z5803,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2383 45),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z183,Z3677,Z183,Z183⟩,⟨Z980,(R (R Z5114 u63 63) u127 127),Z980,Z980⟩,⟨Z1815,(R (R Z6341 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u49 Z2578 49),Z7555,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z332,Z4083,Z332,Z332⟩,⟨(R u88 Z1134 88),Z5299,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1972 u104 104),Z6841,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2783⟩,⟨⟨Z513,(R (R Z4707 u63 63) u127 127),Z513,Z513⟩,⟨Z1348,Z5494,Z1348,Z1348⟩,⟨Z2238,(R (R Z7188 u16 16) u80 80),Z2238,Z2238⟩,(R u60 Z3068 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3503,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z741,(R Z4972 u106 106),Z741,Z741⟩,⟨(R u29 Z1567 29),Z5962,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7472 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1009,(R (R Z5164 u63 63) u127 127),Z1009,Z1009⟩,⟨Z1833,Z6510,Z1833,Z1833⟩,⟨(R u113 Z2616 113),Z7720,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z360,Z4215,Z360,Z360⟩,⟨Z1186,(R (R Z5351 u63 63) u127 127),Z1186,Z1186⟩,⟨Z2043,(R (R Z6932 u16 16) u80 80),Z2043,Z2043⟩,Z2846⟩,⟨⟨Z542,Z4758,Z542,Z542⟩,⟨Z1381,(R Z5568 u106 106),Z1381,Z1381⟩,⟨(R u60 Z2259 60),(R (R Z7296 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5037 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6094,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),Z7495,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z269,Z3813,Z269,Z269⟩,⟨Z1029,Z5203,Z1029,Z1029⟩,⟨Z1864,Z6714,Z1864,Z1864⟩,Z2677⟩,⟨⟨(R u65 Z441 65),(R (R Z4312 u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 Z1243 88),(R Z5397 u106 106),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z2150,Z6952,Z2150,Z2150⟩,Z2916⟩,⟨⟨Z563,Z4799,Z563,Z563⟩,⟨Z1409,(R Z5633 u106 106),Z1409,Z1409⟩,⟨(R u45 Z2300 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z605,(R (R Z4867 u63 63) u127 127),Z605,Z605⟩,⟨(R u96 Z1445 96),(R Z5769 u106 106),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u45 Z2331 45),(R (R Z7438 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z163,Z3639,Z163,Z163⟩,⟨Z936,Z5084,Z936,Z936⟩,⟨Z1765,(R (R Z6306 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z7534,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1113,Z5253,Z1113,Z1113⟩,⟨Z1943,Z6800,Z1943,Z1943⟩,(R Z2758 u62 62)⟩,⟨⟨Z491,(R (R Z4620 u63 63) u127 127),Z491,Z491⟩,⟨Z1323,Z5450,Z1323,Z1323⟩,⟨Z2219,(R (R Z7075 u16 16) u80 80),Z2219,Z2219⟩,(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3464,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z671,Z4932,Z671,Z671⟩,⟨(R u93 Z1489 93),(R Z5838 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z187,Z3708,Z187,Z187⟩,⟨Z986,Z5123,Z986,Z986⟩,⟨Z1821,(R (R (R Z6347 u16 16) u64 64) u80 80),Z1821,Z1821⟩,⟨(R u49 Z2588 49),(R Z7566 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4119 u63 63) u127 127),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1148,Z5315,Z1148,Z1148⟩,⟨(R Z1976 u104 104),(R Z6856 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨Z518,Z4733,Z518,Z518⟩,⟨(R Z1355 u94 94),(R (R Z5505 u63 63) u127 127),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2242,(R (R Z7197 u16 16) u80 80),Z2242,Z2242⟩,(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3510,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z748 u16 16),Z4985,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1590 93),Z5974,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7477 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z249,Z3762,Z249,Z249⟩,⟨(R u88 Z1016 88),(R (R (R Z5177 u63 63) u106 106) u127 127),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1837,Z6558,Z1837,Z1837⟩,⟨(R u60 Z2637 60),Z7734,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4249 u63 63) u127 127),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1193,Z5359,Z1193,Z1193⟩,⟨Z2047,(R (R Z6937 u16 16) u80 80),Z2047,Z2047⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z546,(R (R Z4767 u63 63) u127 127),Z546,Z546⟩,⟨Z1388,Z5577,Z1388,Z1388⟩,⟨Z2273,(R (R Z7301 u16 16) u80 80),Z2273,Z2273⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3574,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z898,(R (R Z5046 u63 63) u127 127),Z898,Z898⟩,⟨Z1712,Z6130,Z1712,Z1712⟩,⟨(R u113 Z2513 113),(R Z7500 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z281,Z3823,Z281,Z281⟩,⟨(R u88 Z1033 88),(R Z5215 u106 106),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1868,Z6732,Z1868,Z1868⟩,Z2681⟩,⟨⟨Z455,Z4386,Z455,Z455⟩,⟨(R u88 Z1250 88),Z5403,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨Z2158,Z6956,Z2158,Z2158⟩,(R u113 Z2934 113)⟩,⟨⟨Z568,(R Z4819 u106 106),Z568,Z568⟩,⟨Z1413,(R (R Z5642 u63 63) u127 127),Z1413,Z1413⟩,⟨(R u45 Z2306 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3433,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z612 u80 80),(R Z4884 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1453,Z5775,Z1453,Z1453⟩,⟨(R u45 Z2338 45),(R (R Z7442 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z167,Z3645,Z167,Z167⟩,⟨Z957,Z5096,Z957,Z957⟩,⟨Z1789,(R (R Z6315 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2553 113),(R Z7538 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z308,Z3975,Z308,Z308⟩,⟨(R Z1118 u24 24),Z5273,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1948,Z6813,Z1948,Z1948⟩,(R u126 Z2768 126)⟩,⟨⟨Z502,(R (R (R Z4671 u63 63) u106 106) u127 127),Z502,Z502⟩,⟨Z1330,Z5475,Z1330,Z1330⟩,⟨Z2224,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2224,Z2224⟩,(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z695 u16 16),Z4946,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),(R (R (R Z5846 u63 63) u106 106) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z191,Z3715,Z191,Z191⟩,⟨Z992,(R (R Z5137 u63 63) u127 127),Z992,Z992⟩,⟨Z1825,Z6366,Z1825,Z1825⟩,⟨(R u113 Z2602 113),(R Z7587 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z4154,Z343,Z343⟩,⟨(R Z1172 u24 24),Z5331,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6873 u64 64),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u103 Z2819 103)⟩,⟨⟨Z525,(R Z4744 u106 106),Z525,Z525⟩,⟨Z1360,Z5542,Z1360,Z1360⟩,⟨(R u60 Z2248 60),Z7204,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u126 Z3195 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3530,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z772 u80 80),(R (R Z5001 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u96 Z1639 96),Z6002,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u49 Z2491 49),(R (R Z7484 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z258,Z3773,Z258,Z258⟩,⟨(R u88 Z1021 88),(R (R Z5186 u63 63) u127 127),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1847,(R Z6621 u104 104),Z1847,Z1847⟩,⟨(R u60 Z2648 60),Z7748,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u88 Z385 88),Z4254,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u96 (R u88 Z1232 88) 96),Z5376,(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,⟨(R Z2053 u39 39),(R (R Z6941 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2871⟩,⟨⟨Z551,Z4775,Z551,Z551⟩,⟨Z1396,(R (R Z5597 u63 63) u127 127),Z1396,Z1396⟩,⟨(R (R Z2289 u106 106) u124 124),Z7310,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3581,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z906,Z5058,Z906,Z906⟩,⟨Z1733,(R (R Z6174 u16 16) u80 80),Z1733,Z1733⟩,⟨(R u113 Z2517 113),Z7516,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z287,Z3831,Z287,Z287⟩,⟨Z1042,(R (R Z5221 u63 63) u127 127),Z1042,Z1042⟩,⟨(R u45 Z1879 45),(R (R Z6782 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u113 Z2714 113)⟩,⟨⟨Z466,(R (R Z4465 u63 63) u127 127),Z466,Z466⟩,⟨(R u29 Z1267 29),(R (R Z5411 u63 63) u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2189,(R Z6993 u104 104),Z2189,Z2189⟩,(R u60 Z2962 60)⟩,⟨⟨Z579,(R Z4831 u106 106),Z579,Z579⟩,⟨Z1421,Z5676,Z1421,Z1421⟩,⟨(R u109 Z2314 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3399,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z590 u16 16),Z4844,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1429 60),Z5698,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2321 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z141,Z3595,Z141,Z141⟩,⟨Z926,(R Z5066 u106 106),Z926,Z926⟩,⟨Z1750,Z6238,Z1750,Z1750⟩,⟨(R u49 Z2525 49),(R Z7521 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z292,Z3857,Z292,Z292⟩,⟨(R u93 Z1077 93),Z5237,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),(R (R Z6787 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2737⟩,⟨⟨Z477,(R (R Z4511 u63 63) u127 127),Z477,Z477⟩,⟨(R u93 Z1293 93),(R (R Z5430 u63 63) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,Z7057,Z2209,Z2209⟩,(R u60 Z3002 60)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3454,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4897 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),(R Z5798 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2364 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z178,Z3668,Z178,Z178⟩,⟨Z970,(R Z5108 u106 106),Z970,Z970⟩,⟨Z1800,(R (R Z6330 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u113 Z2558 113),Z7550,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4046 u63 63) u127 127),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u88 Z1125 88),(R Z5292 u106 106),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1969,(R Z6838 u64 64),Z1969,Z1969⟩,(R u126 Z2777 126)⟩,⟨⟨(R Z510 u106 106),(R (R Z4692 u63 63) u127 127),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1342,(R Z5489 u106 106),Z1342,Z1342⟩,⟨Z2235,Z7088,Z2235,Z2235⟩,(R u60 Z3062 60)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z721 u80 80) u94 94),Z4960,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1553,(R (R Z5865 u63 63) u127 127),Z1553,Z1553⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7469 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1003,Z5159,Z1003,Z1003⟩,⟨Z1830,Z6406,Z1830,Z1830⟩,⟨(R u113 Z2613 113),(R Z7709 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z353,(R (R Z4188 u63 63) u127 127),Z353,Z353⟩,⟨(R u88 Z1180 88),Z5342,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 Z2029 103),Z6910,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2840⟩,⟨⟨Z538,Z4751,Z538,Z538⟩,⟨Z1370,(R (R Z5558 u63 63) u127 127),Z1370,Z1370⟩,⟨Z2255,Z7275,Z2255,Z2255⟩,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5025,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6042 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),Z7491,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z264,Z3800,Z264,Z264⟩,⟨(R u88 Z1026 88),Z5199,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1858,Z6666,Z1858,Z1858⟩,⟨Z2670,(R Z7847 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z429,Z4300,Z429,Z429⟩,⟨(R u88 Z1240 88),Z5385,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u45 Z2090 45),Z6948,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u88 Z2884 88)⟩,⟨⟨Z560,Z4790,Z560,Z560⟩,⟨Z1406,Z5620,Z1406,Z1406⟩,⟨(R u45 Z2297 45),Z7318,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z595,Z4862,Z595,Z595⟩,⟨Z1441,Z5757,Z1441,Z1441⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7435 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z159,Z3633,Z159,Z159⟩,⟨Z932,(R (R Z5072 u63 63) u127 127),Z932,Z932⟩,⟨Z1761,(R (R Z6294 u16 16) u80 80),Z1761,Z1761⟩,⟨(R u49 Z2530 49),Z7529,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z296,Z3863,Z296,Z296⟩,⟨Z1091,Z5242,Z1091,Z1091⟩,⟨Z1936,Z6793,Z1936,Z1936⟩,Z2750⟩,⟨⟨Z485,Z4608,Z485,Z485⟩,⟨Z1315,(R (R Z5442 u63 63) u127 127),Z1315,Z1315⟩,⟨Z2214,(R (R Z7071 u16 16) u80 80),Z2214,Z2214⟩,(R Z3025 u63 63)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4920 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1476 29),(R (R Z5806 u63 63) u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2386 45),(R (R Z7454 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z184,Z3689,Z184,Z184⟩,⟨Z983,Z5117,Z983,Z983⟩,⟨Z1818,(R (R Z6342 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u49 Z2579 49),(R Z7556 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4095 u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u88 Z1137 88),(R (R Z5302 u63 63) u127 127),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1973 u104 104),Z6842,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2787⟩,⟨⟨Z515,(R (R Z4708 u63 63) u127 127),Z515,Z515⟩,⟨Z1349,(R (R Z5498 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2239,(R (R Z7191 u16 16) u80 80),Z2239,Z2239⟩,(R u60 Z3072 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z745 u16 16),Z4973,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5966,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R Z2482 u104 104),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R u65 Z233 65),Z3759,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1011 u24 24),(R Z5172 u106 106),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1834,Z6518,Z1834,Z1834⟩,⟨(R u113 Z2617 113),(R Z7722 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,Z4218,Z366,Z366⟩,⟨Z1187,Z5353,Z1187,Z1187⟩,⟨Z2044,(R (R Z6933 u16 16) u80 80),Z2044,Z2044⟩,Z2852⟩,⟨⟨Z543,Z4759,Z543,Z543⟩,⟨Z1383,(R (R (R Z5571 u63 63) u106 106) u127 127),Z1383,Z1383⟩,⟨Z2260,(R (R Z7298 u16 16) u80 80),Z2260,Z2260⟩,(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5041 u63 63) u106 106) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6102,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),Z7497,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z270,Z3816,Z270,Z270⟩,⟨Z1030,Z5204,Z1030,Z1030⟩,⟨(R Z1865 u104 104),(R (R Z6716 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R Z2678 u124 124)⟩,⟨⟨(R u65 Z446 65),Z4334,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u88 Z1244 88) 96),(R Z5398 u106 106),(R u96 (R u88 Z1244 88) 96),(R u96 (R u88 Z1244 88) 96)⟩,⟨Z2151,Z6953,Z2151,Z2151⟩,(R u113 Z2921 113)⟩,⟨⟨Z564,Z4801,Z564,Z564⟩,⟨Z1410,(R Z5634 u106 106),Z1410,Z1410⟩,⟨(R u45 Z2302 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3428,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z606,Z4871,Z606,Z606⟩,⟨Z1447,(R Z5770 u106 106),Z1447,Z1447⟩,⟨(R u45 Z2333 45),(R (R Z7439 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z164,Z3641,Z164,Z164⟩,⟨Z941,(R (R Z5087 u63 63) u127 127),Z941,Z941⟩,⟨(R Z1786 u39 39),(R (R Z6307 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2550 113),Z7535,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z302,Z3875,Z302,Z302⟩,⟨Z1114,(R (R Z5257 u63 63) u127 127),Z1114,Z1114⟩,⟨Z1945,(R Z6805 u64 64),Z1945,Z1945⟩,(R Z2759 u62 62)⟩,⟨⟨Z496,(R Z4649 u106 106),Z496,Z496⟩,⟨Z1327,(R (R Z5453 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2220,(R (R Z7076 u16 16) u80 80),Z2220,Z2220⟩,(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z692 u16 16),(R (R Z4936 u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5839 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z188,Z3710,Z188,Z188⟩,⟨Z988,(R (R Z5126 u63 63) u127 127),Z988,Z988⟩,⟨Z1822,Z6350,Z1822,Z1822⟩,⟨(R u49 Z2589 49),Z7582,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z340,(R (R Z4120 u63 63) u127 127),Z340,Z340⟩,⟨Z1166,Z5321,Z1166,Z1166⟩,⟨(R u103 Z2016 103),(R Z6857 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2810 u39 39)⟩,⟨⟨Z519,Z4738,Z519,Z519⟩,⟨(R Z1356 u94 94),(R (R Z5520 u63 63) u127 127),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2243,(R (R Z7200 u16 16) u80 80),Z2243,Z2243⟩,(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3512,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z750,Z4986,Z750,Z750⟩,⟨(R u93 Z1591 93),Z5978,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z250,Z3763,Z250,Z250⟩,⟨Z1017,Z5179,Z1017,Z1017⟩,⟨Z1838,Z6562,Z1838,Z1838⟩,⟨(R u60 Z2639 60),Z7735,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4250 u63 63) u127 127),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1200,(R (R Z5362 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2048,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2048,Z2048⟩,Z2867⟩,⟨⟨Z547,Z4769,Z547,Z547⟩,⟨Z1391,(R (R Z5580 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2275,(R (R Z7305 u16 16) u80 80),Z2275,Z2275⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z900,(R (R Z5050 u63 63) u127 127),Z900,Z900⟩,⟨Z1723,Z6142,Z1723,Z1723⟩,⟨(R u113 Z2514 113),Z7512,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z282,Z3825,Z282,Z282⟩,⟨(R u88 Z1034 88),Z5216,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1869 u104 104),(R (R Z6733 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u49 Z2682 49)⟩,⟨⟨Z459,Z4408,Z459,Z459⟩,⟨Z1254,Z5404,Z1254,Z1254⟩,⟨Z2159,Z6957,Z2159,Z2159⟩,(R u113 Z2939 113)⟩,⟨⟨Z569,(R (R Z4825 u63 63) u127 127),Z569,Z569⟩,⟨Z1415,Z5643,Z1415,Z1415⟩,⟨(R u45 Z2307 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z613 u80 80),(R Z4885 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u96 Z1456 96),(R (R Z5782 u63 63) u127 127),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u109 Z2357 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z172,Z3647,Z172,Z172⟩,⟨Z959,Z5097,Z959,Z959⟩,⟨(R Z1791 u39 39),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2554 113),Z7546,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z314,Z4014,Z314,Z314⟩,⟨(R Z1119 u24 24),(R (R Z5276 u63 63) u127 127),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1950,(R Z6817 u64 64),Z1950,Z1950⟩,(R u126 Z2769 126)⟩,⟨⟨Z506,(R (R (R Z4672 u63 63) u106 106) u127 127),Z506,Z506⟩,⟨Z1333,Z5476,Z1333,Z1333⟩,⟨Z2225,Z7082,Z2225,Z2225⟩,(R u60 Z3055 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z696,Z4947,Z696,Z696⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R Z5849 u63 63) u106 106) u127 127),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨Z2435,(R (R (R Z7465 u16 16) u80 80) u104 104),Z2435,Z2435⟩⟩,⟨⟨Z192,Z3716,Z192,Z192⟩,⟨Z993,Z5148,Z993,Z993⟩,⟨Z1826,Z6374,Z1826,Z1826⟩,⟨(R u113 Z2603 113),Z7618,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4156,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1175 88),(R Z5333 u106 106),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6886 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u103 Z2823 103)⟩,⟨⟨Z529,Z4745,Z529,Z529⟩,⟨Z1362,Z5545,Z1362,Z1362⟩,⟨Z2249,Z7205,Z2249,Z2249⟩,(R u126 Z3196 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3531,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z773 u80 80),Z5015,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u96 (R u88 Z1641 88) 96),Z6006,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u49 Z2494 49),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z259,Z3774,Z259,Z259⟩,⟨(R u88 Z1022 88),(R (R Z5189 u63 63) u127 127),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1848,(R Z6623 u104 104),Z1848,Z1848⟩,⟨Z2651,(R Z7769 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u88 Z391 88),Z4258,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u96 (R u88 Z1235 88) 96),Z5377,(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨(R Z2055 u39 39),(R (R Z6942 u16 16) u80 80),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u88 Z2873 88)⟩,⟨⟨Z555,(R Z4777 u106 106),Z555,Z555⟩,⟨Z1400,(R Z5610 u106 106),Z1400,Z1400⟩,⟨(R (R Z2291 u106 106) u124 124),Z7311,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z907,Z5060,Z907,Z907⟩,⟨Z1734,Z6206,Z1734,Z1734⟩,⟨(R u113 Z2518 113),Z7517,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z288,Z3840,Z288,Z288⟩,⟨(R u29 Z1044 29),(R Z5228 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1880 45),(R (R Z6783 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u113 Z2719 113)⟩,⟨⟨Z469,(R (R Z4467 u63 63) u127 127),Z469,Z469⟩,⟨(R u93 Z1281 93),(R (R Z5414 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2191,(R Z7000 u64 64),Z2191,Z2191⟩,(R u126 Z2979 126)⟩,⟨⟨Z580,Z4833,Z580,Z580⟩,⟨(R u60 Z1422 60),(R (R Z5679 u63 63) u127 127),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2315 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3403,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z591 u16 16),(R (R Z4848 u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1433 60),(R (R Z5701 u63 63) u127 127),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2322 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z146,Z3613,Z146,Z146⟩,⟨Z927,Z5067,Z927,Z927⟩,⟨Z1751,Z6266,Z1751,Z1751⟩,⟨(R u49 Z2526 49),Z7522,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z293,Z3859,Z293,Z293⟩,⟨(R u93 Z1082 93),Z5238,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6788 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2738⟩,⟨⟨Z478,(R (R Z4512 u63 63) u127 127),Z478,Z478⟩,⟨Z1304,Z5434,Z1304,Z1304⟩,⟨Z2210,Z7062,Z2210,Z2210⟩,(R u60 Z3003 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4900 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1472 29),(R (R (R Z5801 u63 63) u106 106) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z7451 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z181,Z3672,Z181,Z181⟩,⟨Z971,Z5110,Z971,Z971⟩,⟨(R u103 Z1808 103),(R (R Z6334 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2576 49),Z7553,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z329,(R (R Z4047 u63 63) u127 127),Z329,Z329⟩,⟨Z1131,(R Z5294 u106 106),Z1131,Z1131⟩,⟨Z1970,Z6839,Z1970,Z1970⟩,(R u126 Z2778 126)⟩,⟨⟨(R Z511 u106 106),(R (R Z4705 u63 63) u127 127),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1343,(R Z5490 u106 106),Z1343,Z1343⟩,⟨Z2236,Z7089,Z2236,Z2236⟩,(R u60 Z3066 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z722 u94 94),Z4961,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1564 29),Z5954,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7470 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3737,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1004,Z5160,Z1004,Z1004⟩,⟨Z1831,Z6426,Z1831,Z1831⟩,⟨(R u113 Z2614 113),(R Z7717 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z354,Z4190,Z354,Z354⟩,⟨(R u88 Z1181 88),Z5346,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2041,Z6911,Z2041,Z2041⟩,Z2841⟩,⟨⟨Z539,Z4754,Z539,Z539⟩,⟨Z1374,(R Z5566 u106 106),Z1374,Z1374⟩,⟨(R u60 Z2256 60),(R Z7286 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3542,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5028 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6074,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),Z7492,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z265,Z3801,Z265,Z265⟩,⟨(R u88 Z1027 88),(R Z5201 u106 106),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1859,Z6690,Z1859,Z1859⟩,(R Z2675 u124 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z4309 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u88 Z1241 88) 96),Z5386,(R u96 (R u88 Z1241 88) 96),(R u96 (R u88 Z1241 88) 96)⟩,⟨(R u109 Z2122 109),Z6949,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2893⟩,⟨⟨Z561,Z4794,Z561,Z561⟩,⟨Z1407,(R (R Z5624 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u45 Z2298 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3422,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z599,Z4863,Z599,Z599⟩,⟨Z1442,(R (R Z5760 u63 63) u127 127),Z1442,Z1442⟩,⟨Z2329,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2329,Z2329⟩⟩,⟨⟨Z160,Z3635,Z160,Z160⟩,⟨Z933,Z5076,Z933,Z933⟩,⟨(R Z1762 u106 106),(R (R Z6298 u16 16) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2531 49),Z7532,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z297,Z3864,Z297,Z297⟩,⟨Z1095,Z5243,Z1095,Z1095⟩,⟨Z1937,Z6795,Z1937,Z1937⟩,(R Z2755 u62 62)⟩,⟨⟨Z486,(R (R Z4617 u63 63) u127 127),Z486,Z486⟩,⟨Z1321,Z5445,Z1321,Z1321⟩,⟨Z2217,(R (R Z7073 u16 16) u80 80),Z2217,Z2217⟩,Z3041⟩⟩,⟨⟨⟨Z35,Z3462,Z35,Z35⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4930 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),(R (R Z5810 u63 63) u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2395 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z185,Z3690,Z185,Z185⟩,⟨Z984,(R Z5120 u106 106),Z984,Z984⟩,⟨Z1819,(R (R Z6343 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u49 Z2586 49),Z7559,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z334,Z4100,Z334,Z334⟩,⟨Z1140,(R (R Z5306 u63 63) u127 127),Z1140,Z1140⟩,⟨(R Z1974 u104 104),(R Z6848 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2791⟩,⟨⟨Z516,(R (R Z4719 u63 63) u127 127),Z516,Z516⟩,⟨Z1353,Z5499,Z1353,Z1353⟩,⟨Z2240,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2240,Z2240⟩,(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z746 u16 16),Z4974,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z5970 u16 16) u80 80),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7474 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z244,Z3760,Z244,Z244⟩,⟨(R Z1014 u24 24),(R Z5173 u106 106),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1835,Z6542,Z1835,Z1835⟩,⟨Z2628,(R Z7726 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4236,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1190,Z5357,Z1190,Z1190⟩,⟨Z2045,(R (R Z6935 u16 16) u80 80),Z2045,Z2045⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z544,(R Z4761 u106 106),Z544,Z544⟩,⟨Z1384,Z5573,Z1384,Z1384⟩,⟨(R u60 Z2261 60),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3570,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z883,Z5042,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6110 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),Z7498,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z275,Z3818,Z275,Z275⟩,⟨Z1031,(R (R Z5207 u63 63) u127 127),Z1031,Z1031⟩,⟨(R Z1866 u104 104),Z6717,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R Z2679 u124 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z4365 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 (R u88 Z1245 88) 96),(R Z5399 u106 106),(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,⟨Z2156,Z6954,Z2156,Z2156⟩,(R u113 Z2927 113)⟩,⟨⟨Z565,Z4808,Z565,Z565⟩,⟨Z1411,(R (R (R Z5637 u63 63) u106 106) u127 127),Z1411,Z1411⟩,⟨(R u45 Z2303 45),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3430,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z607,Z4872,Z607,Z607⟩,⟨(R u96 Z1450 96),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u45 Z2334 45),(R (R Z7440 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z165,Z3642,Z165,Z165⟩,⟨Z953,Z5088,Z953,Z953⟩,⟨(R Z1787 u39 39),(R (R Z6310 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2551 113),Z7536,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z303,Z3881,Z303,Z303⟩,⟨(R Z1116 u24 24),Z5268,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1946,Z6807,Z1946,Z1946⟩,(R Z2760 u62 62)⟩,⟨⟨Z497,(R Z4651 u106 106),Z497,Z497⟩,⟨Z1328,(R Z5466 u106 106),Z1328,Z1328⟩,⟨Z2222,(R (R Z7079 u16 16) u80 80),Z2222,Z2222⟩,(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3467,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z693 u16 16),Z4940,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1491 93),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z189,Z3712,Z189,Z189⟩,⟨Z989,Z5129,Z989,Z989⟩,⟨Z1823,Z6358,Z1823,Z1823⟩,⟨(R u49 Z2590 49),Z7583,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4126,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1167,Z5322,Z1167,Z1167⟩,⟨(R u103 Z2021 103),Z6863,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R Z2813 u39 39) u63 63)⟩,⟨⟨Z522,Z4741,Z522,Z522⟩,⟨(R Z1358 u94 94),Z5527,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u60 Z2245 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3527,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z767,(R (R Z4990 u63 63) u127 127),Z767,Z767⟩,⟨(R u93 Z1593 93),Z5986,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7481 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z251,Z3764,Z251,Z251⟩,⟨Z1019,(R (R Z5182 u63 63) u127 127),Z1019,Z1019⟩,⟨Z1843,Z6578,Z1843,Z1843⟩,⟨(R u60 Z2645 60),(R Z7741 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z380,(R (R Z4251 u63 63) u127 127),Z380,Z380⟩,⟨(R u96 (R u88 Z1229 88) 96),Z5373,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨Z2049,(R (R Z6939 u16 16) u80 80),Z2049,Z2049⟩,Z2868⟩,⟨⟨Z548,Z4771,Z548,Z548⟩,⟨Z1394,(R (R Z5583 u63 63) u127 127),Z1394,Z1394⟩,⟨Z2277,Z7307,Z2277,Z2277⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z901,(R (R Z5053 u63 63) u127 127),Z901,Z901⟩,⟨Z1729,Z6146,Z1729,Z1729⟩,⟨(R u113 Z2515 113),Z7513,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z284,Z3829,Z284,Z284⟩,⟨Z1035,Z5217,Z1035,Z1035⟩,⟨(R Z1870 u104 104),(R (R Z6779 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2705⟩,⟨⟨Z462,(R (R Z4418 u63 63) u127 127),Z462,Z462⟩,⟨(R u29 Z1255 29),(R (R Z5407 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2160,(R Z6958 u64 64),Z2160,Z2160⟩,Z2946⟩,⟨⟨Z573,Z4828,Z573,Z573⟩,⟨Z1416,(R (R Z5646 u63 63) u127 127),Z1416,Z1416⟩,⟨(R u45 Z2312 45),(R (R Z7407 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3439,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z614 u80 80),(R (R (R Z4888 u63 63) u106 106) u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1463 u124 124),(R (R Z5785 u63 63) u127 127),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7444 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z175,Z3649,Z175,Z175⟩,⟨Z960,(R (R Z5101 u63 63) u127 127),Z960,Z960⟩,⟨(R u103 Z1796 103),(R (R Z6322 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2555 113),Z7547,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z317,Z4016,Z317,Z317⟩,⟨(R Z1121 u24 24),(R Z5278 u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1956,Z6832,Z1956,Z1956⟩,(R u126 Z2771 126)⟩,⟨⟨(R Z507 u106 106),Z4676,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1335,Z5477,Z1335,Z1335⟩,⟨Z2229,Z7084,Z2229,Z2229⟩,(R u60 Z3056 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z715,Z4948,Z715,Z715⟩,⟨(R u29 Z1505 29),Z5853,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2446,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2446,Z2446⟩⟩,⟨⟨Z193,Z3719,Z193,Z193⟩,⟨Z997,(R Z5150 u106 106),Z997,Z997⟩,⟨Z1827,Z6378,Z1827,Z1827⟩,⟨(R u113 Z2604 113),(R Z7622 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4164 u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1177 88),Z5335,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z6902 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u103 Z2829 103)⟩,⟨⟨Z531,Z4746,Z531,Z531⟩,⟨Z1365,Z5547,Z1365,Z1365⟩,⟨(R u60 Z2252 60),Z7208,(R u60 Z2252 60),(R u60 Z2252 60)⟩,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3533,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z774 u80 80),Z5016,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6018,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2497 49),(R (R Z7486 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z261,Z3793,Z261,Z261⟩,⟨Z1023,Z5193,Z1023,Z1023⟩,⟨Z1852,Z6630,Z1852,Z1852⟩,⟨Z2660,(R Z7797 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4260,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u96 (R u88 Z1236 88) 96),Z5378,(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,⟨Z2083,(R (R Z6944 u16 16) u80 80),Z2083,Z2083⟩,(R u88 Z2875 88)⟩,⟨⟨Z557,Z4779,Z557,Z557⟩,⟨Z1401,Z5613,Z1401,Z1401⟩,⟨(R (R Z2292 u106 106) u124 124),Z7313,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z908,Z5061,Z908,Z908⟩,⟨Z1735,Z6210,Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z7518,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,⟨(R u29 Z1057 29),Z5229,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1894 u39 39),(R (R Z6784 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u113 Z2720 113)⟩,⟨⟨Z471,(R (R Z4468 u63 63) u127 127),Z471,Z471⟩,⟨(R u93 Z1286 93),Z5419,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,(R Z7009 u104 104),Z2197,Z2197⟩,(R u126 Z2990 126)⟩,⟨⟨Z581,(R (R Z4837 u63 63) u127 127),Z581,Z581⟩,⟨(R u60 Z1423 60),(R (R (R Z5692 u63 63) u106 106) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2317 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3408,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z593,Z4859,Z593,Z593⟩,⟨(R Z1434 u32 32),(R (R Z5704 u63 63) u127 127),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u109 Z2324 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z152,Z3620,Z152,Z152⟩,⟨Z930,Z5068,Z930,Z930⟩,⟨(R Z1759 u106 106),Z6270,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2528 49),Z7524,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z294,Z3860,Z294,Z294⟩,⟨(R u93 Z1083 93),(R Z5240 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6791 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2746⟩,⟨⟨Z482,Z4567,Z482,Z482⟩,⟨Z1307,Z5438,Z1307,Z1307⟩,⟨Z2211,(R (R Z7068 u16 16) u80 80),Z2211,Z2211⟩,(R u60 Z3008 60)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R Z4914 u106 106),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1473 29),Z5802,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z182,Z3674,Z182,Z182⟩,⟨Z979,Z5111,Z979,Z979⟩,⟨(R u103 Z1809 103),(R (R Z6338 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2577 49),Z7554,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4048 u63 63) u127 127),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 Z1133 88),(R (R (R Z5297 u63 63) u106 106) u127 127),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1971 u104 104),(R Z6840 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 Z2780 126)⟩,⟨⟨Z512,(R (R Z4706 u63 63) u127 127),Z512,Z512⟩,⟨Z1347,(R (R (R Z5493 u63 63) u106 106) u127 127),Z1347,Z1347⟩,⟨Z2237,Z7092,Z2237,Z2237⟩,(R u60 Z3067 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z724,(R (R Z4965 u63 63) u127 127),Z724,Z724⟩,⟨(R u29 Z1565 29),Z5958,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7471 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3756,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1005,Z5161,Z1005,Z1005⟩,⟨Z1832,Z6434,Z1832,Z1832⟩,⟨(R u113 Z2615 113),Z7718,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z357,Z4213,Z357,Z357⟩,⟨(R u88 Z1184 88),Z5347,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2042,Z6918,Z2042,Z2042⟩,Z2843⟩,⟨⟨Z541,Z4755,Z541,Z541⟩,⟨Z1380,(R Z5567 u106 106),Z1380,Z1380⟩,⟨(R u60 Z2258 60),(R (R Z7293 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3563,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5036 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6078,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z7494,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z267,Z3811,Z267,Z267⟩,⟨(R u88 Z1028 88),Z5202,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1860,Z6694,Z1860,Z1860⟩,(R Z2676 u124 124)⟩,⟨⟨(R u65 Z440 65),(R (R Z4310 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u96 (R u88 Z1242 88) 96),(R (R Z5389 u63 63) u127 127),(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,⟨(R Z2133 u106 106),Z6950,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u49 Z2902 49)⟩,⟨⟨Z562,(R (R Z4798 u63 63) u127 127),Z562,Z562⟩,⟨Z1408,(R Z5632 u106 106),Z1408,Z1408⟩,⟨(R u45 Z2299 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3424,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z600,Z4864,Z600,Z600⟩,⟨(R u96 Z1444 96),(R Z5768 u106 106),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u45 Z2330 45),(R (R Z7437 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z162,Z3637,Z162,Z162⟩,⟨Z934,Z5083,Z934,Z934⟩,⟨(R Z1763 u106 106),(R (R Z6299 u16 16) u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2532 49),Z7533,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z299,Z3866,Z299,Z299⟩,⟨Z1102,(R (R Z5246 u63 63) u127 127),Z1102,Z1102⟩,⟨Z1940,Z6799,Z1940,Z1940⟩,Z2757⟩,⟨⟨Z488,(R (R Z4619 u63 63) u127 127),Z488,Z488⟩,⟨Z1322,Z5449,Z1322,Z1322⟩,⟨Z2218,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2218,Z2218⟩,Z3045⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3463,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4931,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1483 29),(R (R Z5813 u63 63) u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2409 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z186,Z3691,Z186,Z186⟩,⟨Z985,Z5122,Z985,Z985⟩,⟨Z1820,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1820,Z1820⟩,⟨(R u49 Z2587 49),Z7564,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z335 103),Z4104,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1146 u94 94),(R (R Z5309 u63 63) u127 127),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1975,Z6849,Z1975,Z1975⟩,Z2794⟩,⟨⟨Z517,(R (R Z4720 u63 63) u127 127),Z517,Z517⟩,⟨(R Z1354 u94 94),(R (R Z5502 u63 63) u127 127),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2241,(R (R Z7195 u16 16) u80 80),Z2241,Z2241⟩,(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3508,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z747 u16 16),(R (R Z4978 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z5971 u16 16) u80 80),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R Z2484 u80 80),(R (R Z7476 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z247,Z3761,Z247,Z247⟩,⟨(R Z1015 u24 24),(R Z5174 u106 106),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1836,Z6546,Z1836,Z1836⟩,⟨(R u60 Z2633 60),(R Z7733 u104 104),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4240,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1192,Z5358,Z1192,Z1192⟩,⟨Z2046,(R (R Z6936 u16 16) u80 80),Z2046,Z2046⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z545,Z4763,Z545,Z545⟩,⟨Z1385,(R (R Z5576 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u60 Z2262 60),(R (R Z7300 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z894,Z5043,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6114,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z7499,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z277,Z3821,Z277,Z277⟩,⟨(R u88 Z1032 88),Z5210,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1867 u104 104),(R Z6723 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R Z2680 u124 124)⟩,⟨⟨(R u65 Z452 65),(R (R Z4368 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R u88 Z1247 88) 96),(R (R (R Z5402 u63 63) u106 106) u127 127),(R u96 (R u88 Z1247 88) 96),(R u96 (R u88 Z1247 88) 96)⟩,⟨Z2157,Z6955,Z2157,Z2157⟩,(R u113 Z2928 113)⟩,⟨⟨Z567,(R (R Z4812 u63 63) u127 127),Z567,Z567⟩,⟨Z1412,Z5638,Z1412,Z1412⟩,⟨(R u45 Z2304 45),(R (R Z7404 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z611,(R (R Z4875 u63 63) u127 127),Z611,Z611⟩,⟨(R u96 Z1451 96),Z5774,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u45 Z2336 45),(R (R Z7441 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z166,Z3644,Z166,Z166⟩,⟨Z954,(R Z5095 u106 106),Z954,Z954⟩,⟨(R Z1788 u39 39),(R (R Z6311 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2552 113),Z7537,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z306,Z3973,Z306,Z306⟩,⟨(R Z1117 u24 24),Z5271,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1947,Z6812,Z1947,Z1947⟩,(R u126 Z2762 126)⟩,⟨⟨Z499,(R (R (R Z4669 u63 63) u106 106) u127 127),Z499,Z499⟩,⟨Z1329,(R (R Z5472 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2223,(R (R Z7080 u16 16) u80 80),Z2223,Z2223⟩,(R Z3049 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z694 u16 16),Z4942,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5843 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z190,Z3713,Z190,Z190⟩,⟨Z991,(R Z5131 u106 106),Z991,Z991⟩,⟨Z1824,Z6362,Z1824,Z1824⟩,⟨(R u49 Z2591 49),Z7586,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4130,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1169 u24 24),(R (R Z5326 u63 63) u127 127),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2022 103),Z6869,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u103 Z2816 103)⟩,⟨⟨Z524,Z4742,Z524,Z524⟩,⟨(R Z1359 u94 94),(R (R Z5531 u63 63) u127 127),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2246,Z7202,Z2246,Z2246⟩,(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨⟨Z88,Z3528,Z88,Z88⟩,⟨(R Z771 u80 80),Z4997,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u96 (R u88 Z1637 88) 96),Z5990,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u49 Z2490 49),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z255,Z3765,Z255,Z255⟩,⟨(R u88 Z1020 88),Z5183,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1846,(R Z6606 u104 104),Z1846,Z1846⟩,⟨(R u60 Z2646 60),(R Z7742 u104 104),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4252 u63 63) u127 127),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1230 88),(R Z5375 u106 106),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2050,(R (R Z6940 u16 16) u80 80),Z2050,Z2050⟩,(R u88 Z2870 88)⟩,⟨⟨Z550,Z4774,Z550,Z550⟩,⟨Z1395,Z5593,Z1395,Z1395⟩,⟨Z2286,Z7309,Z2286,Z2286⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z904,Z5057,Z904,Z904⟩,⟨Z1730,Z6158,Z1730,Z1730⟩,⟨(R u113 Z2516 113),Z7515,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z286,Z3830,Z286,Z286⟩,⟨Z1039,Z5218,Z1039,Z1039⟩,⟨Z1871,(R (R Z6780 u16 16) u80 80),Z1871,Z1871⟩,(R u113 Z2708 113)⟩,⟨⟨Z465,(R (R Z4420 u63 63) u127 127),Z465,Z465⟩,⟨(R u29 Z1266 29),Z5408,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2162,Z6986,Z2162,Z2162⟩,(R u60 Z2949 60)⟩,⟨⟨Z574,Z4829,Z574,Z574⟩,⟨(R u60 Z1417 60),(R (R Z5649 u63 63) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2313 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z616 u80 80),(R (R Z4893 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1468 29),(R Z5796 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2359 109),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z176,Z3651,Z176,Z176⟩,⟨Z962,Z5105,Z962,Z962⟩,⟨(R u103 Z1797 103),(R (R Z6323 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2556 113),Z7548,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4036,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1122 88),Z5281,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1957,Z6833,Z1957,Z1957⟩,(R u126 Z2774 126)⟩,⟨⟨(R Z508 u106 106),(R (R Z4689 u63 63) u127 127),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1336,(R (R Z5480 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2230,Z7085,Z2230,Z2230⟩,(R u60 Z3060 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z718 u80 80) u94 94),(R (R Z4951 u63 63) u127 127),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u29 Z1506 29),(R (R Z5856 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2456 u64 64),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z194,Z3722,Z194,Z194⟩,⟨Z998,(R (R Z5156 u63 63) u127 127),Z998,Z998⟩,⟨Z1828,Z6386,Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R Z7705 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4185 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1178 88),Z5336,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6903,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u103 Z2832 103)⟩,⟨⟨Z533,Z4747,Z533,Z533⟩,⟨Z1368,(R (R Z5550 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2253,Z7209,Z2253,Z2253⟩,(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z776,(R (R Z5020 u63 63) u127 127),Z776,Z776⟩,⟨(R u96 (R (R Z1655 u80 80) u94 94) 96),Z6022,(R u96 (R (R Z1655 u80 80) u94 94) 96),(R u96 (R (R Z1655 u80 80) u94 94) 96)⟩,⟨(R u49 Z2502 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z262,Z3794,Z262,Z262⟩,⟨Z1024,Z5195,Z1024,Z1024⟩,⟨Z1853,Z6638,Z1853,Z1853⟩,⟨Z2664,(R Z7800 u104 104),Z2664,Z2664⟩⟩,⟨⟨Z406,Z4294,Z406,Z406⟩,⟨(R u88 Z1237 88),(R (R Z5381 u63 63) u127 127),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u45 Z2084 45),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u88 Z2879 88)⟩,⟨⟨Z558,(R (R Z4783 u63 63) u127 127),Z558,Z558⟩,⟨Z1403,(R (R Z5616 u63 63) u127 127),Z1403,Z1403⟩,⟨(R Z2293 u124 124),Z7314,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z920,Z5063,Z920,Z920⟩,⟨Z1736,Z6226,Z1736,Z1736⟩,⟨(R u49 Z2523 49),Z7519,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z290,Z3855,Z290,Z290⟩,⟨(R u93 Z1070 93),Z5230,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R Z2731 u125 125)⟩,⟨⟨Z472,Z4496,Z472,Z472⟩,⟨(R u93 Z1287 93),Z5422,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,(R (R Z7015 u64 64) u104 104),Z2198,Z2198⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z585,Z4839,Z585,Z585⟩,⟨Z1427,Z5693,Z1427,Z1427⟩,⟨(R u109 Z2318 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3394⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28475 ok28475)
