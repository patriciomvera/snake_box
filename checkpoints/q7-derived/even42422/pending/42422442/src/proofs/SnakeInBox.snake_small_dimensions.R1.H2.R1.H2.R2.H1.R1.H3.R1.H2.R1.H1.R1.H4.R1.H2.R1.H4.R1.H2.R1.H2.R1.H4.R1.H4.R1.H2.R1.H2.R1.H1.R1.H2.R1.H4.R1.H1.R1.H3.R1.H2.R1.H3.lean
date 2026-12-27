import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s39805 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139104597278908) (lf 7969732107153134878732) (lf 57349)) (node (lf 86441664234464075638292494) (lf 117658683621404) (lf 9003074058645175894072) (lf 86441664234464075638292494)) (node (lf 417819) (lf 95662343831580) (lf 417819) (lf 417819)) (node (lf 1008925627905638552) (lf 9298167919530025418806) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 1188989884648439812) (lf 3440927) (lf 6125057704176870785044) (lf 1188989884648439812)) (node (lf 127005875298439) (lf 1135014320159031342) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953551032) (lf 7822230222052832739358) (lf 12953551032) (lf 12953551032)) (node (lf 6510223393) (lf 1062934733338279944) (lf 6510223393) (lf 6510223393))) (node (node (lf 5570224147) (lf 3195205) (lf 9076897045045469675542) (lf 5570224147)) (node (lf 34637770711055) (lf 783709901133414424) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827885064449117683724) (lf 11274928200) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911015) (lf 118755510911008) (lf 16040911015) (lf 16040911015))) (node (node (lf 7896026202252887867526) (lf 3482023) (lf 9002893903664964468772) (lf 7896026202252887867526)) (node (lf 9002857885867424645268) (lf 8264961083723387158552) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400518164) (lf 9297978763947629002798) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577896691) (lf 1099009159217447022) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1204363) (lf 3195139) (lf 9076861010750892507148) (lf 1204363)) (node (lf 53330676293663) (lf 89620801503262) (lf 9076861041537218084932) (lf 53330676293663)) (node (lf 4362575925) (lf 105557948629020) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 7896161332227578953792) (lf 1810635) (lf 1810635))) (node (node (lf 13624254603) (lf 3227943) (lf 8707691946493453205524) (lf 13624254603)) (node (lf 828755251310133384) (lf 1008906383028650038) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1026932878448541828) (lf 86866653675550) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925349) (lf 1062934733606715404) (lf 1925349) (lf 1925349))) (node (node (lf 29139004465157) (lf 3408207) (lf 114354578391072) (lf 29139004465157)) (node (lf 35737416622125) (lf 711652308840333336) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436465227) (lf 783720898397323308) (lf 5436465227) (lf 5436465227)) (node (lf 1941613) (lf 1044925283906158628) (lf 1941613) (lf 1941613))) (node (node (lf 31337759285257) (lf 3506557) (lf 972868784883105830) (lf 31337759285257)) (node (lf 101717107957911) (lf 7822338305145354944536) (lf 101717107957911) (lf 101717107957911)) (node (lf 9002984002601856041108) (lf 8265096203806836424750) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461493) (lf 972852292208558088) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630814725) (lf 3358987) (lf 8707601871202370748430) (lf 4630814725)) (node (lf 29140078338053) (lf 112161461657676) (lf 9076897090125446414440) (lf 29140078338053)) (node (lf 1135012671898681516) (lf 123151745400860) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 6241820701) (lf 1135030259721961544) (lf 6241820701) (lf 6241820701))) (node (node (lf 13758472325) (lf 3178801) (lf 828744798566613014) (lf 13758472325)) (node (lf 24741897609229) (lf 1135014321366990912) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899512329) (lf 9298122870339612098590) (lf 4899512329) (lf 4899512329)) (node (lf 7852597349) (lf 738675560972320788) (lf 7852597349) (lf 7852597349))) (node (node (lf 954862087250813074) (lf 3473751) (lf 972891874627551264) (lf 954862087250813074)) (node (lf 16308953267) (lf 1134999475275661336) (lf 16308953267) (lf 16308953267)) (node (lf 1513262256791076940) (lf 7527136367765052981292) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 15906676909) (lf 129752774836272) (lf 15906676909) (lf 15906676909))) (node (node (lf 119307280507017) (lf 864774695634100248) (lf 1098979471933243440) (lf 119307280507017)) (node (lf 9076653868811560468630) (lf 783713199668314140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568621101266) (lf 9298023803242437673012) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16577781943) (lf 7969822176946659196936) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1543626759) (lf 3195157) (lf 8781623034677966864398) (lf 1543626759)) (node (lf 8412526040113757855906) (lf 94568939372588) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564847) (lf 1134999475678314526) (lf 1564847) (lf 1564847)) (node (lf 6376054815) (lf 90170356359204) (lf 6376054815) (lf 6376054815))) (node (node (lf 11745222791) (lf 3178809) (lf 7969741119849947774998) (lf 11745222791)) (node (lf 846771849111306380) (lf 123158389325902) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57730333745161) (lf 98967321378868) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547845) (lf 747682760361295894) (lf 16443547845) (lf 16443547845))) (node (node (lf 100615582834835) (lf 3195235) (lf 8560036937906308562980) (lf 100615582834835)) (node (lf 134702591025331) (lf 7895990173451506008088) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 8265096202707324796972) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 1107993270875504708) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302683) (lf 11275624476) (lf 1099008059235991600) (lf 1302683)) (node (lf 106115288719529) (lf 11274928156) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332287332425) (lf 7527136373262611120182) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852597305) (lf 8781623031379431981064) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 90119) (lf 16577847487) (lf 1098955282677366796) (lf 90119)) (node (lf 105014031999119) (lf 123158389325852) (lf 8560226106682844512324) (lf 105014031999119)) (node (lf 1564861) (lf 1135002771930857500) (lf 1564861) (lf 1564861)) (node (lf 778333) (lf 963875879145504832) (lf 778333) (lf 778333))) (node (node (lf 10268778631) (lf 3178785) (lf 8560027921910960783380) (lf 10268778631)) (node (lf 8486322021408760414342) (lf 107214463893556) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 819741998432305182) (lf 1613893) (lf 1613893)) (node (lf 123709958095064) (lf 698136016963354636) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 14161207443) (lf 3162439) (lf 882795691481792544) (lf 14161207443)) (node (lf 91277957943850287122169870) (lf 83567715778584) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 138549740404808) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257833) (lf 134148203479067) (lf 15638257833) (lf 15638257833))) (node (node (lf 18143619768341) (lf 3342711) (lf 8781587017975575740452) (lf 18143619768341)) (node (lf 65424767508519) (lf 864774696573861912) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 7822284274044454305838) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 7674512142180183867400) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 3350935) (lf 6051207674188580175886) (lf 1597587)) (node (lf 53330676293657) (lf 1008913529518686238) (lf 8781623070961850581072) (lf 53330676293657)) (node (lf 4094074925) (lf 963875879145439260) (lf 4094074925) (lf 4094074925)) (node (lf 1826971) (lf 9298122889031309770816) (lf 1826971) (lf 1826971))) (node (node (lf 7453250302387237781643) (lf 3375405) (lf 8560172037099036901396) (lf 7453250302387237781643)) (node (lf 1044936279962452104) (lf 107215269199936) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6912860233) (lf 1134993975838048286) (lf 6912860233) (lf 6912860233)) (node (lf 1925351) (lf 698140415144149006) (lf 1925351) (lf 1925351))) (node (node (lf 83418980732527781374738436) (lf 3539279) (lf 134148203610144) (lf 83418980732527781374738436)) (node (lf 1369129474381430828) (lf 7895918115857467949080) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 61028331806735) (lf 7084360466799689891884) (lf 61028331806735) (lf 61028331806735)) (node (lf 59930162339885) (lf 91269867372582) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 48930482233353) (lf 107212584484888) (lf 7674728331454972461094) (lf 48930482233353)) (node (lf 135802102669463) (lf 954846689524039704) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401683) (lf 9298167915131978907694) (lf 5973401683) (lf 5973401683)) (node (lf 1135041812513980596) (lf 7674584199774221926408) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 13221568645) (lf 3522827) (lf 972855590743572494) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 123158389915744) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592287) (lf 1008923970718318620) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 8265105227498765598796) (lf 15101305045) (lf 15101305045))) (node (node (lf 25840603750411) (lf 3162419) (lf 1098960780235374614) (lf 25840603750411)) (node (lf 59926672416805) (lf 116561319460936) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047159881) (lf 94569274867756) (lf 7047159881) (lf 7047159881)) (node (lf 7315693637) (lf 81372115238932) (lf 7315693637) (lf 7315693637))) (node (node (lf 1237015) (lf 3359067) (lf 1044953867785797664) (lf 1237015)) (node (lf 31339638579221) (lf 7527046284777389129752) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101206733) (lf 8265006130714777223212) (lf 15101206733) (lf 15101206733)) (node (lf 139104127590573) (lf 882806692436803640) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 119309428007061) (lf 107212584845336) (lf 1098986069003108400) (lf 119309428007061)) (node (lf 3825655861) (lf 918821190502694940) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568621101206) (lf 7822338320538517733428) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 7986913385) (lf 8560172030501967134728) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 188423) (lf 3375385) (lf 9002686729286012026900) (lf 188423)) (node (lf 1368103) (lf 1135001675037114412) (lf 1368103) (lf 1368103)) (node (lf 4362592289) (lf 7527046288075924013086) (lf 4362592289) (lf 4362592289)) (node (lf 15101321375) (lf 698136016694919176) (lf 15101321375) (lf 15101321375))) (node (node (lf 14026924173) (lf 3309881) (lf 7969822184643240591382) (lf 14026924173)) (node (lf 8707709974640019669132) (lf 1008922875703066708) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 864791195288076342) (lf 13758980235) (lf 13758980235)) (node (lf 7449944167) (lf 1044920335768289302) (lf 7449944167) (lf 7449944167))) (node (node (lf 118208171548823) (lf 3211625) (lf 936838887815643172) (lf 118208171548823)) (node (lf 134702859493557) (lf 7084360455804573614104) (lf 134702859493557) (lf 134702859493557)) (node (lf 46734814781461) (lf 9298167914032467279916) (lf 46734814781461) (lf 46734814781461)) (node (lf 16040960233) (lf 1098992668690514000) (lf 16040960233) (lf 16040960233))) (node (node (lf 33537319477269) (lf 95668450738204) (lf 8560172056890246201400) (lf 33537319477269)) (node (lf 106115288703129) (lf 783720896249823260) (lf 106115288703129) (lf 106115288703129)) (node (lf 48933972287513) (lf 8265006136212335362102) (lf 48933972287513) (lf 48933972287513)) (node (lf 729145) (lf 9003074032256896827400) (lf 729145) (lf 729145))))) (node (node (node (node (lf 1138821) (lf 15973728446) (lf 7969876222341210996748) (lf 1138821)) (node (lf 999903581552459926) (lf 774708756708950046) (lf 9076734940747651481668) (lf 999903581552459926)) (node (lf 1564851) (lf 98961281417244) (lf 1564851) (lf 1564851)) (node (lf 1007711) (lf 7822338327135587500096) (lf 1007711) (lf 1007711))) (node (node (lf 11342520453) (lf 3178789) (lf 828743699055116308) (lf 11342520453)) (node (lf 128104447402149) (lf 954870335466537012) (lf 128104447402149) (lf 128104447402149)) (node (lf 11953940561512800755716) (lf 864777994706092062) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 843877) (lf 738675560435449868) (lf 843877) (lf 843877))) (node (node (lf 29138736029715) (lf 3293511) (lf 1062939679260966944) (lf 29138736029715)) (node (lf 131403384971407) (lf 963853888912588824) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 117659019165774) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742795) (lf 747687708499165220) (lf 7315742795) (lf 7315742795))) (node (node (lf 31338296188951) (lf 3449251) (lf 8707836070477622345764) (lf 31338296188951)) (node (lf 34638307581975) (lf 9298023787849274884120) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 1008901980485648430) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566517) (lf 7231799291609604079624) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1107963581577822222) (lf 1409359877)) (node (lf 303139) (lf 107213927809068) (lf 9076861048134287851600) (lf 303139)) (node (lf 8389107757) (lf 5235081244) (lf 8389107757) (lf 8389107757)) (node (lf 999920077649821850) (lf 1135019264605519944) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 42334217805837) (lf 3506477) (lf 9076734914359372414996) (lf 42334217805837)) (node (lf 11745468587) (lf 107215269249088) (lf 11745468587) (lf 11745468587)) (node (lf 5839118343) (lf 9298077834343338311710) (lf 5839118343) (lf 5839118343)) (node (lf 1990891) (lf 85221681004558) (lf 1990891) (lf 1990891))) (node (node (lf 117108257235091) (lf 3375445) (lf 972878680487821344) (lf 117108257235091)) (node (lf 3691421747) (lf 783718704340123672) (lf 3691421747) (lf 3691421747)) (node (lf 7449731087) (lf 8264952087519248678956) (lf 7449731087) (lf 7449731087)) (node (lf 13429788191944845393964) (lf 1044926383417786406) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 84628054252200188107210772) (lf 107213659242520) (lf 9076734924254977064998) (lf 84628054252200188107210772)) (node (lf 105015642742935) (lf 7896161310237346398232) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839151127) (lf 819754093462863924) (lf 5839151127) (lf 5839151127)) (node (lf 1135041811574325428) (lf 7969741112153366380552) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 11074183301) (lf 3293453) (lf 7674728318260832927758) (lf 11074183301)) (node (lf 125905692598437) (lf 810742501865848876) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575607) (lf 783718704742776862) (lf 12953575607) (lf 12953575607)) (node (lf 16980353237) (lf 1135023662652096590) (lf 16980353237) (lf 16980353237))) (node (node (lf 43433863667727) (lf 3473717) (lf 6789140491931134230550) (lf 43433863667727)) (node (lf 90673421238059478307651620) (lf 112163272900684) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729796874309) (lf 1135001675372658732) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 882790749048438804) (lf 6778560549) (lf 6778560549))) (node (node (lf 47830836371475) (lf 3490139) (lf 1099008059235991584) (lf 47830836371475)) (node (lf 64325255864357) (lf 8264916047727113371672) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167571) (lf 963864884029227052) (lf 5839167571) (lf 5839167571)) (node (lf 61030076637231) (lf 1098979471933243419) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 972878684850667668) (lf 954852741401444376) (lf 1098992666072973360) (lf 972878684850667668)) (node (lf 35737953542169) (lf 1008893184392282140) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106603593) (lf 1008905279020580916) (lf 48934106603593) (lf 48934106603593)) (node (lf 974905) (lf 7969930263337716285448) (lf 974905) (lf 974905)))) (node (node (node (lf 11208302727) (lf 3375389) (lf 828743699054985236) (lf 11208302727)) (node (lf 10847144907794593103878) (lf 864786796906020910) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362543137) (lf 7084333437505344225310) (lf 4362543137) (lf 4362543137)) (node (lf 1843297) (lf 738675560167014408) (lf 1843297) (lf 1843297))) (node (node (lf 114358739894408) (lf 3473723) (lf 7969930271034297679894) (lf 114358739894408)) (node (lf 26941189349391) (lf 1008923977362178134) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551710789) (lf 1008906383364194358) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927719) (lf 91269867290656) (lf 7449927719) (lf 7449927719))) (node (node (lf 100615985488019) (lf 3195245) (lf 7231952429390097743908) (lf 100615985488019)) (node (lf 134702859460773) (lf 7822230218754297856024) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327403610133) (lf 8264952088618760306734) (lf 64327403610133) (lf 64327403610133)) (node (lf 130857723298000) (lf 1062977065811017832) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 85835946946058649289785356) (lf 105564055535644) (lf 8560226100085774745656) (lf 85835946946058649289785356)) (node (lf 864792845495992472) (lf 94562832187420) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510288921) (lf 1008906378532159542) (lf 6510288921) (lf 6510288921)) (node (lf 1007731) (lf 8707529812508821061644) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1138823) (lf 8389402689) (lf 8560262104693537964044) (lf 1138823)) (node (lf 35736342749213) (lf 819744752982736926) (lf 9002983993249698086980) (lf 35736342749213)) (node (lf 1466523) (lf 864791188308672540) (lf 1466523) (lf 1466523)) (node (lf 1007691) (lf 954868679756595264) (lf 1007691) (lf 1007691))) (node (node (lf 1138699) (lf 3309861) (lf 7231952420594004721684) (lf 1138699)) (node (lf 101716168319113) (lf 1135006073083625524) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111747289221) (lf 7896071241543333707806) (lf 117111747289221) (lf 117111747289221)) (node (lf 843811) (lf 882790748511567884) (lf 843811) (lf 843811))) (node (node (lf 29139004497941) (lf 3457357) (lf 828753594659684384) (lf 29139004497941)) (node (lf 1071961176664260774) (lf 6346391613663047041048) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707800064226900869260) (lf 1008923975550238806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 936838887815544859) (lf 16040943819) (lf 16040943819))) (node (node (lf 48932092846103) (lf 3391869) (lf 9076843009546522525732) (lf 48932092846103)) (node (lf 93696104730989123407855638) (lf 963853888912949272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 8265060175009817395246) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576213) (lf 738665108095631368) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483134469) (lf 3227913) (lf 7231862345302922264590) (lf 2483134469)) (node (lf 1368227) (lf 107214598897718) (lf 9076843038133824847960) (lf 1368227)) (node (lf 16980123837) (lf 138546787188764) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 1008922871206674504) (lf 8389402717) (lf 8389402717))) (node (node (lf 9887797121271134789636) (lf 3440943) (lf 9076843000750429503508) (lf 9887797121271134789636)) (node (lf 15772016811) (lf 963877535526600768) (lf 15772016811) (lf 15772016811)) (node (lf 1468229559387799558) (lf 1134993975838097438) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 1990819) (lf 972862741193359374) (lf 1990819) (lf 1990819))) (node (node (lf 117110136316053) (lf 3539285) (lf 972885277557686304) (lf 117110136316053)) (node (lf 12282405043) (lf 92369177870360) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412365) (lf 7527091331768779194412) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726061) (lf 107762541953072) (lf 15906726061) (lf 15906726061))) (node (node (lf 84122774184073) (lf 783715955561054232) (lf 9076843010646034153510) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 9298122867041077215256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653084887) (lf 864790089736650804) (lf 135804653084887) (lf 135804653084887)) (node (lf 13798700558169410289718) (lf 1044909887320358920) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1006706695) (lf 3293455) (lf 8560226076996030562318) (lf 1006706695)) (node (lf 99517413499013) (lf 94568939323436) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 92369580523550) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 8265105231896812109908) (lf 6510338135) (lf 6510338135))) (node (node (lf 9961593105864873598982) (lf 3408183) (lf 8560027923010472411158) (lf 9961593105864873598982)) (node (lf 130303739125925) (lf 1008918479804039244) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 963865989043896366) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 1071941933398343700) (lf 15638241445) (lf 15638241445))) (node (node (lf 84023517438318590189256710) (lf 3408225) (lf 6789149506826970382372) (lf 84023517438318590189256710)) (node (lf 93091568025198314593337380) (lf 783709902878392344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 8265060173910305767468) (lf 14430150867) (lf 14430150867)) (node (lf 1648378493358686254) (lf 1044942876092203076) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 237595) (lf 1008913529116033048) (lf 1071975465952673840) (lf 237595)) (node (lf 11511056563710617616408) (lf 98967321215004) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510288983) (lf 8265105214304626065460) (lf 6510288983) (lf 6510288983)) (node (lf 958569) (lf 9002947931467330224136) (lf 958569) (lf 958569)))) (node (node (node (lf 747680011046158471) (lf 3490077) (lf 1062930883167911956) (lf 747680011046158471)) (node (lf 127005338443943) (lf 107214061289518) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115624304824) (lf 9297942726354516951070) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510321697) (lf 882790748243132424) (lf 6510321697) (lf 6510321697))) (node (node (lf 13959790728) (lf 3375425) (lf 8560262110191096102934) (lf 13959790728)) (node (lf 61026184060967) (lf 1135030264486920288) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 963875884648546368) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 107762541953056) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782210711) (lf 3244399) (lf 9002839860469435924516) (lf 118209782210711)) (node (lf 9002857885867424759972) (lf 7084369463003828371480) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 7527091332868290822190) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 15973810384) (lf 1099008061853302892) (lf 15973810384) (lf 15973810384))) (node (node (lf 85837127663780156267462668) (lf 112163272884252) (lf 8560262128882793775160) (lf 85837127663780156267462668)) (node (lf 499739) (lf 963864884028997660) (lf 499739) (lf 499739)) (node (lf 119311441764505) (lf 1008906378532208694) (lf 119311441764505) (lf 119311441764505)) (node (lf 114852565098911132447113276) (lf 972854491231813644) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 90117) (lf 139104060407996) (lf 8707601870102859120652) (lf 90117)) (node (lf 86441664369572614550798358) (lf 117660831105052) (lf 9076861034940148318264) (lf 86441664369572614550798358)) (node (lf 1007667) (lf 918829986595848220) (lf 1007667) (lf 1007667)) (node (lf 119311374647448) (lf 918839882200711232) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 9740205143286557491204) (lf 3473695) (lf 738671705970737172) (lf 9740205143286557491204)) (node (lf 6715398561535624495238) (lf 819754099167117364) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1614019) (lf 8264952079822667284510) (lf 1614019) (lf 1614019)) (node (lf 106389051217826615441096736) (lf 1071941932593037320) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 82814444134824463330082835) (lf 3227973) (lf 747687700647411744) (lf 82814444134824463330082835)) (node (lf 61026049777679) (lf 810731499300290584) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 116559507521608) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 127553751547936) (lf 16577781927) (lf 16577781927))) (node (node (lf 7896026205551489900678) (lf 3391859) (lf 7969930278730879074340) (lf 7896026205551489900678)) (node (lf 1499191) (lf 9297978751853001097240) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 864786790799114286) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880275) (lf 6789041405042750504968) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1335435) (lf 3219847) (lf 666610812324053006) (lf 1335435)) (node (lf 35736342732825) (lf 107212987547678) (lf 9076870048736472842308) (lf 35736342732825)) (node (lf 4362575917) (lf 918839882200645660) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 8265096213702441074752) (lf 1810587) (lf 1810587))) (node (node (lf 11476787339) (lf 3260711) (lf 9002839851673342902292) (lf 11476787339)) (node (lf 1044936279962468516) (lf 1008913531129298998) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1026937276495052932) (lf 954849988058873886) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990885) (lf 1071941932861472780) (lf 1990885) (lf 1990885))) (node (node (lf 46731190509573) (lf 3440975) (lf 118753161773088) (lf 46731190509573)) (node (lf 1369129474381430828) (lf 7526983234382605828120) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 44535523139599) (lf 7895990184446622285868) (lf 44535523139599) (lf 44535523139599)) (node (lf 68726792478765) (lf 1062939682415673380) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 48929945329673) (lf 3539325) (lf 1098969576328527910) (lf 48929945329673)) (node (lf 105015777091751) (lf 7896125281440327368728) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 9298113871936450363438) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 1044909887320227848) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 9463472261) (lf 3391755) (lf 8781388847497343172622) (lf 9463472261)) (node (lf 55528894341157) (lf 116559508168788) (lf 9076870070726705397868) (lf 55528894341157)) (node (lf 1564735) (lf 138546787237916) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1135019264605536332) (lf 8389369933) (lf 8389369933))) (node (node (lf 13758734477) (lf 3211569) (lf 936831191234117654) (lf 13758734477)) (node (lf 59926403964941) (lf 112163272884296) (lf 59926403964941) (lf 59926403964941)) (node (lf 5973352521) (lf 9298167906335885885470) (lf 5973352521) (lf 5973352521)) (node (lf 7047258181) (lf 738671711003901972) (lf 7047258181) (lf 7047258181))) (node (node (lf 7822230218758660702340) (lf 3490135) (lf 1044949469739221024) (lf 7822230218758660702340)) (node (lf 8929043885775664726162) (lf 6641602569237720039448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1513262256791076936) (lf 864785691690139692) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980484301) (lf 130852286480432) (lf 16980484301) (lf 16980484301))) (node (node (lf 119309428007063) (lf 864780748853870616) (lf 936856480001851440) (lf 119309428007063)) (node (lf 1515577) (lf 810734797835190300) (lf 1515577) (lf 1515577)) (node (lf 999917878962176150) (lf 954862082686779444) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16577650871) (lf 9076626821371245559816) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2617368583) (lf 3277077) (lf 9076842997451894620174) (lf 2617368583)) (node (lf 8412490009117514285188) (lf 107213927071788) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564831) (lf 6641602572536254922782) (lf 1564831) (lf 1564831)) (node (lf 6375989279) (lf 129752774959212) (lf 6375989279) (lf 6375989279))) (node (node (lf 11745353871) (lf 3211577) (lf 936831191234248726) (lf 11745353871)) (node (lf 1062952877763674276) (lf 138549404860494) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5302231115) (lf 954862088324022324) (lf 5302231115) (lf 5302231115)) (node (lf 16443547813) (lf 85222217875478) (lf 16443547813) (lf 16443547813))) (node (node (lf 118207768879251) (lf 3309923) (lf 9002758795676143108132) (lf 118207768879251)) (node (lf 134702322573477) (lf 8264925054926368129048) (lf 134702322573477) (lf 134702322573477)) (node (lf 8929188018558074372242) (lf 9298113870836938735660) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1958063) (lf 972891879123910736) (lf 1958063) (lf 1958063))) (node (node (lf 1269907) (lf 13087604764) (lf 1108015258624950320) (lf 1269907)) (node (lf 106115288719513) (lf 116559507521564) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510288981) (lf 864791189248278582) (lf 6510288981) (lf 6510288981)) (node (lf 7852466233) (lf 9002983960264349253640) (lf 7852466233) (lf 7852466233))))) (node (node (node (node (lf 155659) (lf 16510730462) (lf 7674674273965792755724) (lf 155659)) (node (lf 122606218043535) (lf 138549404860444) (lf 8707800059272789360708) (lf 122606218043535)) (node (lf 1548467) (lf 864790088797028380) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 1008911876090298432) (lf 761939) (lf 761939))) (node (node (lf 11342520455) (lf 3211553) (lf 8707601874500905631764) (lf 11342520455)) (node (lf 8486322024707295297670) (lf 918833290969448500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 7527091324072197799966) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095056) (lf 698139315498287116) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7748434236364146507923) (lf 3211591) (lf 936838887815544864) (lf 7748434236364146507923)) (node (lf 91277957943849737030778894) (lf 918817891967795224) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306155323589) (lf 112161460961356) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638241449) (lf 135247849324571) (lf 15638241449) (lf 15638241449))) (node (node (lf 13745439023113) (lf 3375481) (lf 9002947946860493013028) (lf 13745439023113)) (node (lf 65424767508503) (lf 7822284261949826400280) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007239381) (lf 7896071250339426730030) (lf 134705007239381) (lf 134705007239381)) (node (lf 7852679253) (lf 7969660047360073564168) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 738668406630514702) (lf 7158066364012550996100)) (node (lf 10625612834976808796184) (lf 1134996726899245086) (lf 8707908152260916215888) (lf 10625612834976808796184)) (node (lf 4094074909) (lf 1008911876090232860) (lf 4094074909) (lf 4094074909)) (node (lf 1728715) (lf 9298167925027583557696) (lf 1728715) (lf 1728715))) (node (node (lf 1155085) (lf 3391789) (lf 9002893894868871446548) (lf 1155085)) (node (lf 1400875) (lf 918839888039215168) (lf 1400875) (lf 1400875)) (node (lf 5302198279) (lf 918821190637289502) (lf 5302198279) (lf 5302198279)) (node (lf 1990887) (lf 85221680873486) (lf 1990887) (lf 1990887))) (node (node (lf 83418980840614172431630340) (lf 3178833) (lf 135247849455648) (lf 83418980840614172431630340)) (node (lf 167130062790702) (lf 8264852997332330070040) (lf 167130062790702) (lf 167130062790702)) (node (lf 7449731147) (lf 7527082324569524437036) (lf 7449731147) (lf 7449731147)) (node (lf 68726792233005) (lf 882796796832153638) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 48932092911641) (lf 734173610880778264) (lf 7969876236634862157862) (lf 48932092911641)) (node (lf 100617327796375) (lf 963853888912998424) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376071255) (lf 7084369478396991160372) (lf 6376071255) (lf 6376071255)) (node (lf 1135041812513849524) (lf 7969732104954111623176) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 10000375941) (lf 3178765) (lf 7231952417295469838350) (lf 10000375941)) (node (lf 88255274414894044026257412) (lf 138549740724348) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 1135024762163740700) (lf 4228309039) (lf 4228309039)) (node (lf 15101305037) (lf 9298122895628379537484) (lf 15101305037) (lf 15101305037))) (node (node (lf 43432789794827) (lf 3375413) (lf 1107967979624333334) (lf 43432789794827)) (node (lf 59926672416781) (lf 123158389325896) (lf 59926672416781) (lf 59926672416781)) (node (lf 5973286921) (lf 918828893258481708) (lf 5973286921) (lf 5973286921)) (node (lf 7315693605) (lf 828743699054944276) (lf 7315693605) (lf 7315693605))) (node (node (lf 30238650343447) (lf 3391835) (lf 1098997064119549984) (lf 30238650343447)) (node (lf 29140480991253) (lf 774702704026288152) (lf 29140480991253) (lf 29140480991253)) (node (lf 1712333) (lf 9298023798844391161900) (lf 1712333) (lf 1712333)) (node (lf 139104127393965) (lf 936849887965347896) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 119309428007049) (lf 918823944382414872) (lf 1107993268392067120) (lf 119309428007049)) (node (lf 35737953558553) (lf 86866653331484) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951382) (lf 8265060178308352278580) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986913337) (lf 8707745983091911983112) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 319495) (lf 3408153) (lf 738671705165398036) (lf 319495)) (node (lf 30239724199943) (lf 810743601377476654) (lf 30239724199943) (lf 30239724199943)) (node (lf 35738221944865) (lf 7822194193255813709854) (lf 35738221944865) (lf 35738221944865)) (node (lf 1827031) (lf 698139315229851656) (lf 1827031) (lf 1827031))) (node (node (lf 14026924169) (lf 3359035) (lf 7674728322658879438870) (lf 14026924169)) (node (lf 1062952877763625100) (lf 1008922877850550356) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1053954476615417994) (lf 100066833006646) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 860263) (lf 1062934734277804054) (lf 860263) (lf 860263))) (node (node (lf 100615582834823) (lf 3309929) (lf 972867685371478052) (lf 100615582834823)) (node (lf 101716973625493) (lf 810731500642664472) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135158293) (lf 7084360467899201519662) (lf 64327135158293) (lf 64327135158293)) (node (lf 16040960209) (lf 1044953871208480856) (lf 16040960209) (lf 16040960209))) (node (node (lf 51129505521685) (lf 107214061027356) (lf 9002893914660080746552) (lf 51129505521685)) (node (lf 101716973658265) (lf 810742494416699420) (lf 101716973658265) (lf 101716973658265)) (node (lf 5973385241) (lf 9298023804341949300790) (lf 5973385241) (lf 5973385241)) (node (lf 7047159865) (lf 9076861008551869251592) (lf 7047159865) (lf 7047159865))))) (node (node (node (node (lf 1204357) (lf 135255903944894) (lf 8560172032700990390284) (lf 1204357)) (node (lf 999903581552459918) (lf 878296495940796446) (lf 8560262135479863541828) (lf 999903581552459918)) (node (lf 1564843) (lf 954862082686615580) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 7896125303430559924288) (lf 680011) (lf 680011))) (node (node (lf 92919001325701) (lf 3195173) (lf 1044916484390125588) (lf 92919001325701)) (node (lf 101716168335497) (lf 963869287243235380) (lf 101716168335497) (lf 101716168335497)) (node (lf 11953940565910847266820) (lf 7527136360068471586846) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 876645) (lf 747682759690207244) (lf 876645) (lf 876645))) (node (node (lf 29139004465171) (lf 3342663) (lf 1071946878649925664) (lf 29139004465171)) (node (lf 131404458746023) (lf 1008889885857382424) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886822541) (lf 123156577386574) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742763) (lf 90170355744804) (lf 7315742763) (lf 7315742763))) (node (node (lf 48930482233367) (lf 3187075) (lf 8781623046772594769956) (lf 48930482233367)) (node (lf 65424633159703) (lf 918817891968155672) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771093) (lf 1135002771931070510) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852564533) (lf 7674521149379438624776) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 6125057700878335901710) (lf 2483101701)) (node (lf 319523) (lf 98967321215011) (lf 9076897076931306881104) (lf 319523)) (node (lf 8389107741) (lf 116553870278684) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 117653516173384) (lf 1810525) (lf 1810525))) (node (node (lf 9887652997285959254020) (lf 3522861) (lf 8560262109091584475156) (lf 9887652997285959254020)) (node (lf 11611234443) (lf 954868685058244672) (lf 11611234443) (lf 11611234443)) (node (lf 1468220762757857286) (lf 954849988058923038) (lf 1468220762757857286) (lf 1468220762757857286)) (node (lf 1925315) (lf 78073580355598) (lf 1925315) (lf 1925315))) (node (node (lf 117110136283283) (lf 3391829) (lf 1071957873766367264) (lf 117110136283283)) (node (lf 3691405331) (lf 810740302104395800) (lf 3691405331) (lf 3691405331)) (node (lf 100949364644900102929465358) (lf 9297969755648862617644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788191944442740780) (lf 1062940781927301158) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 84628054252196339615170568) (lf 774708756306296856) (lf 8560262118987189125158) (lf 84628054252196339615170568)) (node (lf 135802505322663) (lf 8265096191712208519192) (lf 135802505322663) (lf 135802505322663)) (node (lf 7986667543) (lf 8264961099116549947444) (lf 7986667543) (lf 7986667543)) (node (lf 2023543) (lf 882780298319101960) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221666949) (lf 3162383) (lf 7969876223440722624526) (lf 13221666949)) (node (lf 99517145063557) (lf 819749701120606252) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575599) (lf 810740302507048990) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 1008923970718318670) (lf 16980353229) (lf 16980353229))) (node (node (lf 9961448981879698046982) (lf 3506485) (lf 7231862349700968775702) (lf 9961448981879698046982)) (node (lf 90673421238059478307651596) (lf 954875284275494988) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535120437257) (lf 95668786495534) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 936833944576983060) (lf 15906709733) (lf 15906709733))) (node (node (lf 47832446984211) (lf 3539291) (lf 1108015258624950304) (lf 47832446984211)) (node (lf 64325255864341) (lf 9297933715856727310360) (lf 64325255864341) (lf 64325255864341)) (node (lf 7718215763) (lf 1008900880974020652) (lf 7718215763) (lf 7718215763)) (node (lf 1648378493627318318) (lf 936856485035114564) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 972878684850667656) (lf 963859940656201752) (lf 1107999865461932080) (lf 972878684850667656)) (node (lf 4362543157) (lf 1134993975837704220) (lf 4362543157) (lf 4362543157)) (node (lf 5973401685) (lf 1135006070466002996) (lf 5973401685) (lf 5973401685)) (node (lf 7986815065) (lf 8560226073697495678984) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 10134610055) (lf 3391773) (lf 882786895388737556) (lf 10134610055)) (node (lf 10847144912192639614982) (lf 878307492130979886) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362477601) (lf 783713201413275678) (lf 4362477601) (lf 4362477601)) (node (lf 53332690018337) (lf 747682759421771784) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 114358739894408) (lf 3506491) (lf 8560226081394077073430) (lf 114358739894408)) (node (lf 61026184060971) (lf 1135024764781297750) (lf 61026184060971) (lf 61026184060971)) (node (lf 42336231399437) (lf 105564391145536) (lf 42336231399437) (lf 42336231399437)) (node (lf 974951) (lf 10402267168) (lf 974951) (lf 974951))) (node (node (lf 118208171532435) (lf 3244397) (lf 7674674287159932289060) (lf 118208171532435)) (node (lf 134702859460757) (lf 7896017195049270280216) (lf 134702859460757) (lf 134702859460757)) (node (lf 51132995510293) (lf 9297969756748374245422) (lf 51132995510293) (lf 51132995510293)) (node (lf 15973843176) (lf 1071984265065775208) (lf 15973843176) (lf 15973843176))) (node (node (lf 85837127537679366701088780) (lf 107215269134364) (lf 8707800052675719594040) (lf 85837127537679366701088780)) (node (lf 833265998702641304) (lf 918828887084204060) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 5973286937) (lf 1135007169977581622) (lf 5973286937) (lf 5973286937)) (node (lf 1007723) (lf 9002677717688710758412) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1204359) (lf 794689) (lf 8707836057283482812428) (lf 1204359)) (node (lf 53328528793629) (lf 864780749256523806) (lf 9076770969544670511172) (lf 53328528793629)) (node (lf 1400987) (lf 100060390408220) (lf 1400987) (lf 1400987)) (node (lf 104576584825608356753915930) (lf 963875879145553984) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1006739467) (lf 3326245) (lf 7674674278363839266836) (lf 1006739467)) (node (lf 128105521160357) (lf 1135014320561684532) (lf 128105521160357) (lf 128105521160357)) (node (lf 125907840311429) (lf 8265006123018195828766) (lf 125907840311429) (lf 125907840311429)) (node (lf 942187) (lf 936833944040112140) (lf 942187) (lf 942187))) (node (node (lf 46731190542357) (lf 3490125) (lf 1107976775717404704) (lf 46731190542357)) (node (lf 1071952929991475342) (lf 6420178589958019465240) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854109071898132620) (lf 1135030262674980960) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 936838892849070116) (lf 16040943787) (lf 16040943787))) (node (node (lf 18143619751945) (lf 3416479) (lf 9003074047650059616292) (lf 18143619751945)) (node (lf 93696104703966975552176150) (lf 1008889885857742872) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406084) (lf 9298077843139431333934) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576181) (lf 828737101985218568) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630618117) (lf 3260681) (lf 7674584203072756809742) (lf 4630618117)) (node (lf 1400995) (lf 105564391891008) (lf 8781713147352444665944) (lf 1400995)) (node (lf 12685058221) (lf 954875276826345500) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 1135023662652096584) (lf 6510321693) (lf 6510321693))) (node (node (lf 11610988683) (lf 3457327) (lf 9003074038853966594068) (lf 11610988683)) (node (lf 8633859947400709554314) (lf 1008911880586788928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416069) (lf 8265096195010743402526) (lf 5436416069) (lf 5436416069)) (node (lf 8929278100447367282850) (lf 1044920335231418382) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117110136283269) (lf 3359063) (lf 1044942872669356064) (lf 117110136283269)) (node (lf 12148170899) (lf 92369177919512) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412361) (lf 8264961094718503436332) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127639725) (lf 114359611818032) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 101715094462613) (lf 878297595049787416) (lf 9076861025044543668262) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 9298167903037351002136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881943) (lf 7822284277342989189172) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880279) (lf 1098953083654111240) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1543577607) (lf 3326223) (lf 9002947934765865107470) (lf 1543577607)) (node (lf 125906229502117) (lf 107213927022636) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 92369580572702) (lf 12819292319) (lf 12819292319)) (node (lf 6510338127) (lf 9298122900026426048596) (lf 6510338127) (lf 6510338127))) (node (node (lf 10671480971) (lf 3424567) (lf 8781388851895389683734) (lf 10671480971)) (node (lf 103915460010125) (lf 1135019267223158860) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333810761) (lf 1008901985317683246) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443613413) (lf 1098963531162615828) (lf 16443613413) (lf 16443613413))) (node (node (lf 84023517546404981246148614) (lf 3473761) (lf 7231871364596804927524) (lf 84023517546404981246148614)) (node (lf 93091568025198314593337364) (lf 7527055291976643887128) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309199059) (lf 9298077842039919706156) (lf 16309199059) (lf 16309199059)) (node (lf 1958123) (lf 1062957274601717828) (lf 1958123) (lf 1958123))) (node (node (lf 253979) (lf 1134996726496591896) (lf 1108004263508508720) (lf 253979)) (node (lf 106115288719541) (lf 100066832859164) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287348761) (lf 9298122882434240004148) (lf 53332287348761) (lf 53332287348761)) (node (lf 958553) (lf 9076734907762302648328) (lf 958553) (lf 958553)))) (node (node (node (lf 1122313) (lf 3522845) (lf 1071938082556870676) (lf 1122313)) (node (lf 100616656707719) (lf 1008901984982138926) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115624304824) (lf 7084360459103108497438) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510288977) (lf 936833943771676680) (lf 6510288977) (lf 6510288977))) (node (node (lf 1204243) (lf 3408193) (lf 9076843001849941131286) (lf 1204243)) (node (lf 34637904994319) (lf 711652306021744664) (lf 34637904994319) (lf 34637904994319)) (node (lf 59928820162573) (lf 1008911880922333248) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577798375) (lf 114359611818016) (lf 16577798375) (lf 16577798375))) (node (node (lf 6715326495144419672198) (lf 3285391) (lf 7674728330355460833316) (lf 6715326495144419672198)) (node (lf 9002857885867424759956) (lf 819738699897421848) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 819750794927980590) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 15839592656) (lf 1108015258624950299) (lf 15839592656) (lf 15839592656))) (node (node (lf 1302559) (lf 13086867484) (lf 8707836081472738623544) (lf 1302559)) (node (lf 1007677) (lf 1008900880973791260) (lf 1007677) (lf 1007677)) (node (lf 123709622509721) (lf 1135007169977630774) (lf 123709622509721) (lf 123709622509721)) (node (lf 139104664527037) (lf 1062926485121400844) (lf 139104664527037) (lf 139104664527037)))))) (node (node (node (node (node (lf 155653) (lf 1139544861982818492) (lf 9002749775282748817420) (lf 155653)) (node (lf 86441664369572614550798350) (lf 123151745048604) (lf 9003083065844430651448) (lf 86441664369572614550798350)) (node (lf 1007659) (lf 963865983540641820) (lf 1007659) (lf 1007659)) (node (lf 123159866687640) (lf 105558351347776) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 1188989885655097350) (lf 3490079) (lf 7674584206371291693076) (lf 1188989885655097350)) (node (lf 8486322024707362447522) (lf 864790095440904244) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663171) (lf 9297969747952281223198) (lf 1663171) (lf 1663171)) (node (lf 123709890961617) (lf 1098963530357309448) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 10134659219) (lf 3293509) (lf 90163174998048) (lf 10134659219)) (node (lf 91276186993368266130636814) (lf 819738698689249304) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939107644646129676) (lf 117659019165768) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 129752774836256) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551422750854) (lf 3506547) (lf 8560226089090658467876) (lf 7896026205551422750854)) (node (lf 31339772796967) (lf 864774696171208728) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704738771155) (lf 7527136368864564609070) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880243) (lf 666607513789169672) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1597579) (lf 3293443) (lf 6051198666989325418510) (lf 1597579)) (node (lf 53328528777241) (lf 1008893184392323102) (lf 8560262142076933308496) (lf 53328528777241)) (node (lf 4362575901) (lf 105558351282204) (lf 4362575901) (lf 4362575901)) (node (lf 1827027) (lf 9298113881832055013440) (lf 1827027) (lf 1827027))) (node (node (lf 13624270987) (lf 3309863) (lf 7674728321559367811092) (lf 13624270987)) (node (lf 1044928033423917192) (lf 1135007172595253302) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8412670172895966150788) (lf 963857187447832606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 1098963530625744908) (lf 1876163) (lf 1876163))) (node (node (lf 46732801187861) (lf 3457359) (lf 127550328537120) (lf 46732801187861)) (node (lf 1369129474381430828) (lf 711652309242986520) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449747535) (lf 8264925065921484406828) (lf 7449747535) (lf 7449747535)) (node (lf 59930564993069) (lf 1071946881670430756) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 48932092846101) (lf 3383707) (lf 7969822193439333613606) (lf 48932092846101)) (node (lf 101717107859607) (lf 8265060162915189489688) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834291348) (lf 8265105211006091182126) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134705544077493) (lf 1098953083653980168) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 10000343173) (lf 3457291) (lf 9002749776382260445198) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 117659019796566) (lf 9076897092324469669996) (lf 10773132750418740527108)) (node (lf 4362592311) (lf 1008922871206674460) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 8265096220299510841420) (lf 6241755165) (lf 6241755165))) (node (node (lf 918828891447050372) (lf 3244337) (lf 972859988789952534) (lf 918828891447050372)) (node (lf 33538393350181) (lf 10939383880) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047094345) (lf 783720904437121068) (lf 7047094345) (lf 7047094345)) (node (lf 7047258149) (lf 747682760227078164) (lf 7047258149) (lf 7047258149))) (node (node (lf 954862087049461892) (lf 3178841) (lf 1098992666072973344) (lf 954862087049461892)) (node (lf 1482805) (lf 7084324427007554584600) (lf 1482805) (lf 1482805)) (node (lf 1513262256791060552) (lf 7822284272944942678060) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16980484269) (lf 134150821412912) (lf 16980484269) (lf 16980484269))) (node (node (lf 101715094446217) (lf 878307490654584856) (lf 972885277557686320) (lf 101715094446217)) (node (lf 35737953558581) (lf 864777994168942620) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 1008905279020531764) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1112522164304265398) (lf 7674728314962298044424) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 122887) (lf 3162391) (lf 9076861011850404134926) (lf 122887)) (node (lf 8412526037914533249156) (lf 1008900885470511148) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581121) (lf 7084324430306089467934) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 130852286586990) (lf 15101321431) (lf 15101321431))) (node (node (lf 783713206178758790) (lf 3227961) (lf 972859988790083606) (lf 783713206178758790)) (node (lf 1062944631225090188) (lf 138551552344142) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214667) (lf 1008905283852566580) (lf 5302214667) (lf 5302214667)) (node (lf 15369543845) (lf 882790749182656534) (lf 15369543845) (lf 15369543845))) (node (node (lf 87421443301511) (lf 3342691) (lf 828752495148138532) (lf 87421443301511)) (node (lf 103916265447589) (lf 9297942723055982067736) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 8265105209906579554348) (lf 1744981) (lf 1744981)) (node (lf 16040943791) (lf 1044949473161969744) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269899) (lf 94568939094044) (lf 7674728341350577111096) (lf 1269899)) (node (lf 101717107875993) (lf 123156577386524) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287332377) (lf 7822284278442500816950) (lf 53332287332377) (lf 53332287332377)) (node (lf 860249) (lf 8707908112678497615880) (lf 860249) (lf 860249))))) (node (node (node (node (lf 9518673074317735018500) (lf 16510730430) (lf 8560117989505461846028) (lf 9518673074317735018500)) (node (lf 855771350710796430) (lf 92369916772382) (lf 8781587035567761784900) (lf 855771350710796430)) (node (lf 1548459) (lf 98960878764060) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 1135012667535720512) (lf 761931) (lf 761931))) (node (node (lf 92919001325703) (lf 3244321) (lf 9002749779680795328532) (lf 92919001325703)) (node (lf 101716168335525) (lf 98966985883700) (lf 101716168335525) (lf 101716168335525)) (node (lf 55531042086981) (lf 8264961087021922041886) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958062288) (lf 698140415009931276) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1220629) (lf 3227975) (lf 972867685371379744) (lf 1220629)) (node (lf 96218744414351) (lf 83568118431768) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 1008918477992099916) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108541542568) (lf 135250333057056) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 31337759301653) (lf 3408249) (lf 9076734923155465437220) (lf 31337759301653)) (node (lf 30239992635415) (lf 7896071238244798824472) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510599237781) (lf 8265006131814288850990) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852679221) (lf 8559955857719852957704) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1089541) (lf 3482023) (lf 828740400520101902) (lf 1089541)) (node (lf 10625756950164884652056) (lf 1135014319085289502) (lf 9003056057440805912656) (lf 10625756950164884652056)) (node (lf 8389107765) (lf 1135012667535654940) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 112155421147208) (lf 1728667) (lf 1728667))) (node (node (lf 24740957888523) (lf 3440941) (lf 8560226080294565445652) (lf 24740957888523)) (node (lf 3154485291) (lf 918841539252813888) (lf 3154485291) (lf 3154485291)) (node (lf 6912925769) (lf 7822338308443889827870) (lf 6912925769) (lf 6912925769)) (node (lf 1892547) (lf 738675560569667598) (lf 1892547) (lf 1892547))) (node (node (lf 83418980840616371454885892) (lf 3211601) (lf 882806686598234144) (lf 83418980840616371454885892)) (node (lf 167130062790700) (lf 9297870665461944008728) (lf 167130062790700) (lf 167130062790700)) (node (lf 5302214671) (lf 810742496161595436) (lf 5302214671) (lf 5302214671)) (node (lf 13429788191944845590572) (lf 936839992360697894) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 48932092846089) (lf 878288798956634136) (lf 9076680881059448520742) (lf 48932092846089)) (node (lf 135801968418983) (lf 1008889885857792024) (lf 135801968418983) (lf 135801968418983)) (node (lf 7986683991) (lf 819754093060210740) (lf 7986683991) (lf 7986683991)) (node (lf 1103514964915290292) (lf 9002749773083725561864) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 7969822180245194080270) (lf 11074117765)) (node (lf 99517413531813) (lf 783720904101576748) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309023) (lf 1135030259721961500) (lf 4228309023) (lf 4228309023)) (node (lf 16980386013) (lf 9298167931624653324364) (lf 16980386013) (lf 16980386013))) (node (node (lf 43433863536651) (lf 3391797) (lf 6125057705276382412822) (lf 43433863536651)) (node (lf 59926403915789) (lf 138549404860488) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028745) (lf 94569274916908) (lf 7047028745) (lf 7047028745)) (node (lf 7852564549) (lf 828747553519894548) (lf 7852564549) (lf 7852564549))) (node (node (lf 47830836387863) (lf 3440987) (lf 1108004263508508704) (lf 47830836387863)) (node (lf 64324987412517) (lf 7822194189957278826520) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843409) (lf 918828887084433452) (lf 1843409) (lf 1843409)) (node (lf 9298226494919463764140) (lf 1062950677531951160) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 828746454143238280) (lf 918841536568459288) (lf 972891874627551280) (lf 828746454143238280)) (node (lf 4362543159) (lf 954849988058529820) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 9298077846437966217268) (lf 1777753) (lf 1777753)) (node (lf 974953) (lf 9002893888271801679880) (lf 974953) (lf 974953)))) (node (node (node (lf 9597689991) (lf 3424537) (lf 747678904554356756) (lf 9597689991)) (node (lf 56628540203047) (lf 878300895061114926) (lf 56628540203047) (lf 56628540203047)) (node (lf 35737953509409) (lf 8264916051025648255006) (lf 35737953509409) (lf 35737953509409)) (node (lf 14967038111) (lf 698140414741495816) (lf 14967038111) (lf 14967038111))) (node (node (lf 14026907785) (lf 3391803) (lf 7969876227838769135638) (lf 14026907785)) (node (lf 1433647) (lf 1135023665269669972) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 100066833055798) (lf 1679437) (lf 1679437)) (node (lf 7047274535) (lf 1071941933532561430) (lf 7047274535) (lf 7047274535))) (node (node (lf 118207768879239) (lf 3342697) (lf 1044925280483147812) (lf 118207768879239)) (node (lf 134702591025317) (lf 7527082313574408159256) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 7527082325669036064814) (lf 64327403610181) (lf 64327403610181)) (node (lf 16040927441) (lf 1062968269717995608) (lf 16040927441) (lf 16040927441))) (node (node (lf 33537319477261) (lf 98966985670684) (lf 9076680890955053170744) (lf 33537319477261)) (node (lf 106115288604825) (lf 819749693805658140) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288969) (lf 918834384642572342) (lf 6510288969) (lf 6510288969)) (node (lf 13872483031964266987576) (lf 666609712812425228) (lf 13872483031964266987576) (lf 13872483031964266987576))))) (node (node (node (node (lf 1335429) (lf 1024097) (lf 9002947933666353479692) (lf 1335429)) (node (lf 8191210140077751713934) (lf 783715955963707422) (lf 8707836088069808390212) (lf 8191210140077751713934)) (node (lf 1564827) (lf 1008905279020367900) (lf 1564827) (lf 1564827)) (node (lf 1007699) (lf 8265060184905422045248) (lf 1007699) (lf 1007699))) (node (node (lf 11342651529) (lf 3227941) (lf 1062930883168043028) (lf 11342651529)) (node (lf 128105521160359) (lf 1008905283517022260) (lf 128105521160359) (lf 128105521160359)) (node (lf 11953940565911115702276) (lf 864777995108745246) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 827427) (lf 85221546786828) (lf 827427) (lf 827427))) (node (node (lf 46731190509587) (lf 3375437) (lf 1098968476816801824) (lf 46731190509587)) (node (lf 131403384938639) (lf 1134990677302804504) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 138549740404814) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 828752501791981604) (lf 16040960235) (lf 16040960235))) (node (node (lf 31337759301641) (lf 3219847) (lf 9076770951952484466724) (lf 31337759301641)) (node (lf 93694038668630720082395158) (lf 83568118792216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 7822338317239982850094) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852433461) (lf 7969669054559328321544) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 738668407435853838) (lf 4630585349)) (node (lf 417827) (lf 98967322124340) (lf 8707908156658962727000) (lf 417827)) (node (lf 12953559221) (lf 117653516124188) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 123151745400904) (lf 6510321749) (lf 6510321749))) (node (node (lf 9887797112474035109892) (lf 3359023) (lf 9002983966861419020308) (lf 9887797112474035109892)) (node (lf 15772000427) (lf 954870336271843392) (lf 15772000427) (lf 15772000427)) (node (lf 1468229558850879494) (lf 963857187447881758) (lf 1468229558850879494) (lf 1468229558850879494)) (node (lf 1925283) (lf 882790748645785614) (lf 1925283) (lf 1925283))) (node (node (lf 99516071190661) (lf 3424597) (lf 1107986671322202144) (lf 99516071190661)) (node (lf 7717969971) (lf 819747501359153176) (lf 7717969971) (lf 7717969971)) (node (lf 1712209) (lf 7084369473998944649260) (lf 1712209) (lf 1712209)) (node (lf 16980484331) (lf 1071947981182058534) (lf 16980484331) (lf 16980484331))) (node (node (lf 84628054252200188107210760) (lf 878296495538143256) (lf 8707836071577133973542) (lf 84628054252200188107210760)) (node (lf 135801968320663) (lf 9298113859841822457880) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 864790089333997620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896951) (lf 936823494652854280) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13221798021) (lf 3211535) (lf 8560172033800502018062) (lf 13221798021)) (node (lf 125906229469349) (lf 864785697394393132) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575583) (lf 819747501761806366) (lf 12953575583) (lf 12953575583)) (node (lf 1135030266232471756) (lf 1135024762163740750) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 9961593097067773902854) (lf 3522869) (lf 7674584207470803320854) (lf 9961593097067773902854)) (node (lf 90673421238057828838834188) (lf 963882483530252364) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745221) (lf 918829992770109486) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443580645) (lf 1044920335634071572) (lf 16443580645) (lf 16443580645))) (node (node (lf 47832447049751) (lf 3318163) (lf 1108016358136594464) (lf 47832447049751)) (node (lf 64324987297813) (lf 6641611576436974796824) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704933395) (lf 1135001672419442732) (lf 5704933395) (lf 5704933395)) (node (lf 13503516619794991923246) (lf 972885282054144068) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 972878684850651272) (lf 963877532842246168) (lf 1044953867785797680) (lf 972878684850651272)) (node (lf 3825639449) (lf 94569274638364) (lf 3825639449) (lf 3825639449)) (node (lf 48934106603545) (lf 8265096207105371308084) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986815033) (lf 8707800026287440527368) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 11208351879) (lf 3440925) (lf 972858889278324756) (lf 11208351879)) (node (lf 88859811120685952352403462) (lf 918841538044854318) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 96716463925156082222497824) (lf 783713201815928862) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6510338081) (lf 85221278351368) (lf 6510338081) (lf 6510338081))) (node (node (lf 13959807116) (lf 3522875) (lf 9002947939163911618582) (lf 13959807116)) (node (lf 34637904994343) (lf 1135024766928781398) (lf 34637904994343) (lf 34637904994343)) (node (lf 51132727140421) (lf 105564391194688) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986798631) (lf 8254783520) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615985488007) (lf 3309933) (lf 7969822192339821985828) (lf 100615985488007)) (node (lf 134702322458773) (lf 8264952076524132401176) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 7084369475098456277038) (lf 64327135043605) (lf 64327135043605)) (node (lf 130857723298000) (lf 1099005862830047336) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 85837127663781805736280084) (lf 10939334684) (lf 9002947957855609290808) (lf 85837127663781805736280084)) (node (lf 864792845495894168) (lf 94563234840604) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 103971162662587912732344344) (lf 8265060179407863906358) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2072701) (lf 6051207673089068548108) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 9003056020057410568204) (lf 1335431)) (node (lf 35736342749209) (lf 878307491057238046) (lf 9003056050843736145988) (lf 35736342749209)) (node (lf 855787295240175770) (lf 1008906378532012060) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1827037) (lf 1008911876090347584) (lf 1827037) (lf 1827037))) (node (node (lf 80396297311661228071944203) (lf 3162407) (lf 7969822183543728963604) (lf 80396297311661228071944203)) (node (lf 128104447385737) (lf 864791194952532022) (lf 128104447385737) (lf 128104447385737)) (node (lf 1026937276964839618) (lf 9298023791147809767454) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13060808272824844976162) (lf 972862741059141644) (lf 13060808272824844976162) (lf 13060808272824844976162))) (node (node (lf 46730922074117) (lf 3539277) (lf 101158828245024) (lf 46730922074117)) (node (lf 1071961176664260750) (lf 6641539518842936737816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854107422429315212) (lf 6641611587432091074604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772246187) (lf 936838890701586468) (lf 15772246187) (lf 15772246187))) (node (node (lf 31338296188949) (lf 3441021) (lf 9076861023945032040484) (lf 31338296188949)) (node (lf 93696104730989123407757334) (lf 1134990677303164952) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 963865983540903982) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706483601589) (lf 882780298318970888) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 2483200005) (lf 3293449) (lf 7969732108252646506510) (lf 2483200005)) (node (lf 1466531) (lf 107215269986368) (lf 9076861052532334362712) (lf 1466531)) (node (lf 16980091061) (lf 1008918473160097820) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 1008923970718318664) (lf 6241820749) (lf 6241820749))) (node (node (lf 13758472331) (lf 3506479) (lf 9076861015148939018260) (lf 13758472331)) (node (lf 1417261) (lf 1008913531800387648) (lf 1417261) (lf 1417261)) (node (lf 5973286981) (lf 9298113863140357341214) (lf 5973286981) (lf 5973286981)) (node (lf 1876069) (lf 1062934733740933134) (lf 1876069) (lf 1876069))) (node (node (lf 810731505810817156) (lf 3408215) (lf 1098986069003108384) (lf 810731505810817156)) (node (lf 16308936883) (lf 963862689435271192) (lf 16308936883) (lf 16308936883)) (node (lf 53331750395977) (lf 9297978762848117375020) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980484325) (lf 118757658394672) (lf 16980484325) (lf 16980484325))) (node (node (lf 119307280507029) (lf 810737553325326360) (lf 882806686598234160) (lf 119307280507029)) (node (lf 9076626847213796245654) (lf 92369580179484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 7896071253637961613364) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880247) (lf 7231952413996934955016) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2617319431) (lf 3424531) (lf 9076734911060837531662) (lf 2617319431)) (node (lf 125905692565637) (lf 918828892922937388) (lf 125905692565637) (lf 125905692565637)) (node (lf 1564855) (lf 963862689837924382) (lf 1564855) (lf 1564855)) (node (lf 6510338079) (lf 9298167936022699835476) (lf 6510338079) (lf 6510338079))) (node (node (lf 11745222795) (lf 3473719) (lf 9002749780780306956310) (lf 11745222795)) (node (lf 130304812884133) (lf 1135019269370642508) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933703852041) (lf 1135002774884286510) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676933) (lf 85222217744406) (lf 15906676933) (lf 15906676933))) (node (node (lf 84023517546408279781031942) (lf 3514795) (lf 7674593222366639472676) (lf 84023517546408279781031942)) (node (lf 93091568025198314593222676) (lf 783709903281045528) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14295916691) (lf 1008900880974069804) (lf 14295916691) (lf 14295916691)) (node (lf 16040943791) (lf 1071964473856475204) (lf 16040943791) (lf 16040943791))) (node (node (lf 221203) (lf 89620801110044) (lf 1099005860212703280) (lf 221203)) (node (lf 101717107974313) (lf 105564391079964) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973401673) (lf 9298167918430513791028) (lf 5973401673) (lf 5973401673)) (node (lf 958521) (lf 8560262102494514708488) (lf 958521) (lf 958521)))) (node (node (node (lf 1188963496369373188) (lf 3359007) (lf 1098959680723746836) (lf 1188963496369373188)) (node (lf 100617059360903) (lf 1008913530592428078) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953567420) (lf 810734799177547806) (lf 12953567420) (lf 12953567420)) (node (lf 53332287299617) (lf 972862740790706184) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1543675923) (lf 3506497) (lf 9076861016248450646038) (lf 1543675923)) (node (lf 61026184060943) (lf 92369177509912) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 1135012670488936512) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257831) (lf 118753161642011) (lf 15638257831) (lf 15638257831))) (node (node (lf 7895918115861830975622) (lf 3309935) (lf 7969876235535350530084) (lf 7895918115861830975622)) (node (lf 9002839869819446395028) (lf 7527091320773662916632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974708232082422267924) (lf 7896026214343152943150) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1990771) (lf 1108015261108060268) (lf 1990771) (lf 1990771))) (node (node (lf 18144022421519) (lf 116559171977244) (lf 9002983986652628320312) (lf 18144022421519)) (node (lf 516147) (lf 1135001672419213340) (lf 516147) (lf 516147)) (node (lf 123709622493337) (lf 8265096208204882935862) (lf 123709622493337) (lf 123709622493337)) (node (lf 139104597410012) (lf 1107962482066194444) (lf 139104597410012) (lf 139104597410012)))))) (node (node (node (node (node (lf 286725) (lf 16577847519) (lf 972854491231944716) (lf 286725)) (node (lf 86441664369572064459407374) (lf 123156241842204) (lf 7969930296323065118788) (lf 86441664369572064459407374)) (node (lf 94905178124558540946620442) (lf 1008901980485435420) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 123159866671256) (lf 954868679756546112) (lf 123159866671256) (lf 123159866671256))) (node (node (lf 1188989885655097348) (lf 3522847) (lf 7969732111551181389844) (lf 1188989885655097348)) (node (lf 8486285992611741450374) (lf 98966985834548) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 7084369466302363254814) (lf 1728707) (lf 1728707)) (node (lf 1013431976714764496) (lf 1107970729612066824) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 12013723795) (lf 3342661) (lf 828752495148040224) (lf 12013723795)) (node (lf 91277957943850287122169894) (lf 864774695634042904) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114897932) (lf 123156577386568) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1621353597059760200) (lf 130852286480416) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1253401) (lf 3252619) (lf 8707800041680603316260) (lf 1253401)) (node (lf 31339772698647) (lf 7527136356769936703512) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530389) (lf 864786791201767470) (lf 119311307530389) (lf 119311307530389)) (node (lf 1108019665060905138) (lf 6789068426640514777096) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 1335443) (lf 3326211) (lf 9002677718788222386190) (lf 1335443)) (node (lf 53330676293661) (lf 1008895937332641822) (lf 8707836094666878156880) (lf 53330676293661)) (node (lf 8389140541) (lf 954868679756480540) (lf 8389140541) (lf 8389140541)) (node (lf 1827019) (lf 8265105220901695832128) (lf 1827019) (lf 1827019))) (node (node (lf 13624500363) (lf 3326247) (lf 7969876226739257507860) (lf 13624500363)) (node (lf 1044936279962468488) (lf 105564055601216) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5839118409) (lf 1008893184392626206) (lf 5839118409) (lf 5839118409)) (node (lf 1876131) (lf 1107970729880502284) (lf 1876131) (lf 1876131))) (node (node (lf 83417800140907063963435012) (lf 3490127) (lf 129749620228128) (lf 83417800140907063963435012)) (node (lf 167129056133164) (lf 7822131139562495524888) (lf 167129056133164) (lf 167129056133164)) (node (lf 5436465167) (lf 6715425585324827770924) (lf 5436465167) (lf 5436465167)) (node (lf 68726792429613) (lf 1098968479434702884) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 31338296188937) (lf 89620398440472) (lf 9002839861568947552294) (lf 31338296188937)) (node (lf 135802102669479) (lf 9298077831044803428376) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 9298122879135705120814) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980628) (lf 1107960283042938888) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 11074084997) (lf 3490059) (lf 9076536752677232869390) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 123156577935456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592303) (lf 1135023662652096540) (lf 4362592303) (lf 4362592303)) (node (lf 8389369885) (lf 9298113888429124780108) (lf 8389369885) (lf 8389369885))) (node (node (lf 1171471) (lf 3309873) (lf 1062931982679539734) (lf 1171471)) (node (lf 26941055082509) (lf 13086867528) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416009) (lf 864785697729937452) (lf 5436416009) (lf 5436416009)) (node (lf 7852630117) (lf 85222083657748) (lf 7852630117) (lf 7852630117))) (node (node (lf 954862087250813060) (lf 3277145) (lf 1107999865461932064) (lf 954862087250813060)) (node (lf 31339638579237) (lf 774702703623634968) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206733) (lf 7896071249239915102252) (lf 15101206733) (lf 15101206733)) (node (lf 15906480301) (lf 135250333057072) (lf 15906480301) (lf 15906480301))) (node (node (lf 119307280490633) (lf 89620398800920) (lf 1044942872669356080) (lf 119307280490633)) (node (lf 31339772813337) (lf 86866250678300) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108004270019068054) (lf 1135006070465953844) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 974965) (lf 7969876220142187741192) (lf 974965) (lf 974965)))) (node (node (node (lf 2617434119) (lf 3277079) (lf 7969669061156398088212) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 1008913530458210348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592305) (lf 774706002158518302) (lf 4362592305) (lf 4362592305)) (node (lf 1843423) (lf 698134917183275016) (lf 1843423) (lf 1843423))) (node (node (lf 9597722761) (lf 3277113) (lf 1044917583901753366) (lf 9597722761)) (node (lf 1062952877763674252) (lf 963886881576763476) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772262603) (lf 1135006073419169844) (lf 15772262603) (lf 15772262603)) (node (lf 1892455) (lf 936833944711200790) (lf 1892455) (lf 1892455))) (node (node (lf 100615985504407) (lf 3178857) (lf 882795691481890852) (lf 100615985504407)) (node (lf 103916265447573) (lf 6715425574329711493144) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135158341) (lf 9298122878036193493036) (lf 64327135158341) (lf 64327135158341)) (node (lf 16040911023) (lf 1062963871671484496) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143888187405) (lf 107213926793244) (lf 7969876246530466807864) (lf 18143888187405)) (node (lf 106115288703145) (lf 138549740404764) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973385289) (lf 7896071254737473241142) (lf 5973385289) (lf 5973385289)) (node (lf 860217) (lf 9076842994153359736840) (lf 860217) (lf 860217))))) (node (node (node (node (lf 1106053) (lf 16510599358) (lf 9002839847275296391180) (lf 1106053)) (node (lf 999886538786652302) (lf 107213659291678) (lf 9002947964452679057476) (lf 999886538786652302)) (node (lf 1548443) (lf 918833285130780700) (lf 1548443) (lf 1548443)) (node (lf 1007709) (lf 918839882334961728) (lf 1007709) (lf 1007709))) (node (node (lf 10268778629) (lf 3293473) (lf 9002758786880050085908) (lf 10268778629)) (node (lf 92919941079177) (lf 954862087988478004) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953868503918762827780) (lf 9297978755151535980574) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 123709823844560) (lf 85221546655756) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 15944596496403) (lf 3260743) (lf 1044925280483049504) (lf 15944596496403)) (node (lf 131403384971431) (lf 954846689523630104) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323533) (lf 1135019267558703180) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 135248185573408) (lf 7449976939) (lf 7449976939))) (node (node (lf 18143619768329) (lf 3424633) (lf 8560262117887677497380) (lf 18143619768329)) (node (lf 65424633258023) (lf 8265006119719660945432) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771141) (lf 9298023799943902789678) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566549) (lf 9002677715489687502856) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 872488965) (lf 3514795) (lf 1071934784021987342) (lf 872488965)) (node (lf 10625756967207516225560) (lf 94569275613228) (lf 9076843033735778336848) (lf 10625756967207516225560)) (node (lf 4094009373) (lf 112155286896668) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 954875276826345544) (lf 1663131) (lf 1663131))) (node (node (lf 42333143932939) (lf 3457325) (lf 9002947938064399990804) (lf 42333143932939)) (node (lf 3154468875) (lf 105564055650368) (lf 3154468875) (lf 3154468875)) (node (lf 6912925775) (lf 8265060166213724373022) (lf 6912925775) (lf 6912925775)) (node (lf 1892515) (lf 747682759824424974) (lf 1892515) (lf 1892515))) (node (node (lf 99516071190675) (lf 3244369) (lf 936849882931986464) (lf 99516071190675)) (node (lf 1466419) (lf 774711505085366296) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 7822230229749414133804) (lf 7449862223) (lf 7449862223)) (node (lf 13429720636300764741676) (lf 972868789379727398) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 84626873552489231146975240) (lf 92369916723224) (lf 7969930279830390702118) (lf 84626873552489231146975240)) (node (lf 135801968418967) (lf 1134990677303214104) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401623) (lf 7527091336166825705524) (lf 5973401623) (lf 5973401623)) (node (lf 9298262528114529304756) (lf 7674593206973476683784) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 9002839848374808018958) (lf 13221601413)) (node (lf 95119098552453) (lf 878297596391964716) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 774711505488019486) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 1008922871206674510) (lf 14832804045) (lf 14832804045))) (node (node (lf 43433863536647) (lf 3424565) (lf 738672805482364950) (lf 43433863536647)) (node (lf 90671650296583557193433100) (lf 138551552344136) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933703852101) (lf 1008900885806055468) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564517) (lf 828743703551475732) (lf 7852564517) (lf 7852564517))) (node (node (lf 47832447000599) (lf 3473755) (lf 1108013059601661984) (lf 47832447000599)) (node (lf 31339638464533) (lf 7895981166252251250712) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 954857684640268332) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 1071957876786708536) (lf 1957999) (lf 1957999))) (node (node (lf 972861642219094152) (lf 107212584894488) (lf 1044949469739221040) (lf 972861642219094152)) (node (lf 3825655833) (lf 963857187447488540) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348821) (lf 954862082686828596) (lf 53332287348821) (lf 53332287348821)) (node (lf 974937) (lf 9076680864566774104072) (lf 974937) (lf 974937)))) (node (node (node (lf 10134560903) (lf 3490073) (lf 81367081943060) (lf 10134560903)) (node (lf 10846928735012479320070) (lf 819750800632234030) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362543153) (lf 9297933719155262193694) (lf 4362543153) (lf 4362543153)) (node (lf 1826975) (lf 85221278220296) (lf 1826975) (lf 1826975))) (node (node (lf 9530605704) (lf 3440955) (lf 8560172038198548529174) (lf 9530605704)) (node (lf 26941189349415) (lf 1135023667417153620) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388921925) (lf 963870387090407478) (lf 44535388921925) (lf 44535388921925)) (node (lf 909415) (lf 90170355646496) (lf 909415) (lf 909415))) (node (node (lf 118209782161559) (lf 3178861) (lf 1098968476816900132) (lf 118209782161559)) (node (lf 134702591025301) (lf 810731501045317656) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 810743595673223214) (lf 48933972254741) (lf 48933972254741)) (node (lf 15906709713) (lf 1098997064119549979) (lf 15906709713) (lf 15906709713))) (node (node (lf 51129505521677) (lf 100066497314844) (lf 7969930289725995352120) (lf 51129505521677)) (node (lf 864792845495992488) (lf 864785690750451740) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287234073) (lf 100060793208886) (lf 53332287234073) (lf 53332287234073)) (node (lf 1024123) (lf 7231790286609372577804) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1597573) (lf 1024065) (lf 9076734909961325903884) (lf 1597573)) (node (lf 18144022470681) (lf 810737553727979550) (lf 8781623064364780814404) (lf 18144022470681)) (node (lf 1466539) (lf 1135006070465789980) (lf 1466539) (lf 1466539)) (node (lf 679963) (lf 9298077853035035983936) (lf 679963) (lf 679963))) (node (node (lf 756688309476966532) (lf 3260709) (lf 1098959680723877908) (lf 756688309476966532)) (node (lf 128104447402121) (lf 1008913530995081268) (lf 128104447402121) (lf 128104447402121)) (node (lf 125908377247941) (lf 7822284265248361283614) (lf 125908377247941) (lf 125908377247941)) (node (lf 876647) (lf 828747552983023628) (lf 876647) (lf 876647))) (node (node (lf 46732801122323) (lf 3391821) (lf 1107975676205760544) (lf 46732801122323)) (node (lf 855780147877691534) (lf 756691609017630744) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8117504253868195217548) (lf 1008922876038611028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 882795697320525860) (lf 15906726091) (lf 15906726091))) (node (node (lf 48929945346057) (lf 3375485) (lf 9003056033251550101540) (lf 48929945346057)) (node (lf 93696104730989123407855654) (lf 954846689523990552) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206549) (lf 7896125293534955274286) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329169461) (lf 9002686722688942260232) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1409392645) (lf 3211529) (lf 6789140487533087719438) (lf 1409392645)) (node (lf 1351843) (lf 100066833752118) (lf 8781695132953935151192) (lf 1351843)) (node (lf 12953559213) (lf 123151745351708) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 138546787237960) (lf 6510321741) (lf 6510321741))) (node (node (lf 9887797121270128132100) (lf 3408175) (lf 9003056024455457079316) (lf 9887797121270128132100)) (node (lf 11745452171) (lf 963875884313002048) (lf 11745452171) (lf 11745452171)) (node (lf 1468229559387750406) (lf 1008893184392675358) (lf 1468229559387750406) (lf 1468229559387750406)) (node (lf 1990851) (lf 936833944174329870) (lf 1990851) (lf 1990851))) (node (node (lf 117108257235077) (lf 3490133) (lf 936856480001851424) (lf 117108257235077)) (node (lf 92487031301390908245950482) (lf 864783497632940056) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523156041) (lf 819749695013699628) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726093) (lf 101165472088112) (lf 15906726093) (lf 15906726093))) (node (node (lf 84628054252200188107194376) (lf 783709901133471768) (lf 8781623047872106397734) (lf 84628054252200188107194376)) (node (lf 7010591510958326464662) (lf 8265105198911463276568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 7527136372163099492404) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 972852292208689160) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1105927) (lf 3244303) (lf 7969930266636251168782) (lf 1105927)) (node (lf 125905424130181) (lf 878307491996762156) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581247) (lf 864783498035593246) (lf 1581247) (lf 1581247)) (node (lf 1826911) (lf 1135030259721961550) (lf 1826911) (lf 1826911))) (node (node (lf 9961593105863866925062) (lf 3359031) (lf 7969732112650693017622) (lf 9961593105863866925062)) (node (lf 95119232770189) (lf 1008918477656555596) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166948361) (lf 95668786544686) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 1062934734143586324) (lf 15638241477) (lf 15638241477))) (node (node (lf 84022336846697872777953286) (lf 3375457) (lf 1108019656671526944) (lf 84022336846697872777953286)) (node (lf 93089501971846011145191444) (lf 7084333434206809341976) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839151123) (lf 7822338316140471222316) (lf 5839151123) (lf 5839151123)) (node (lf 1648378493627121710) (lf 972885279906660420) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1269787) (lf 1008895936929988632) (lf 1062968266563715120) (lf 1269787)) (node (lf 4362543129) (lf 95668786282524) (lf 4362543129) (lf 4362543129)) (node (lf 53332287348809) (lf 9298113875234985246772) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986683961) (lf 8781587002582412951560) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 11208417415) (lf 3473693) (lf 1044916484389994516) (lf 11208417415)) (node (lf 100617059377319) (lf 95668451000366) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115624304824) (lf 8264925058224903012382) (lf 106115624304824) (lf 106115624304824)) (node (lf 53332555735073) (lf 828747552714588168) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 13959807112) (lf 3350935) (lf 9076734915458884042774) (lf 13959807112)) (node (lf 26941189316623) (lf 1135030262339436640) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 954868685393788992) (lf 59928820162629) (lf 59928820162629)) (node (lf 843815) (lf 101163324604448) (lf 843815) (lf 843815))) (node (node (lf 118208171532423) (lf 3162479) (lf 8560118002699601379364) (lf 118208171532423)) (node (lf 6936804533563976614036) (lf 9297969744653746339864) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 819750794525327406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15973843152) (lf 1071986464089030764) (lf 15973843152) (lf 15973843152))) (node (node (lf 85837127663781805736280076) (lf 13086818332) (lf 9076734934150581715000) (lf 85837127663781805736280076)) (node (lf 864792845361676440) (lf 954857684640038940) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123709622509781) (lf 9298077847537477845046) (lf 123709622509781) (lf 123709622509781)) (node (lf 8389566573) (lf 882782497342226444) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 9003074034455920082956) (lf 1597575)) (node (lf 53328528793625) (lf 918841536971112478) (lf 9076843027138708570180) (lf 53328528793625)) (node (lf 1548349) (lf 1135007169977434140) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 1135012667535769664) (lf 1810643) (lf 1810643))) (node (node (lf 9597722763) (lf 3211559) (lf 8560117993903508357140) (lf 9597722763)) (node (lf 128105521160329) (lf 107214598160438) (lf 128105521160329) (lf 128105521160329)) (node (lf 954875284410613892) (lf 918821190503039006) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892581) (lf 1044920335097200652) (lf 1892581) (lf 1892581))) (node (node (lf 46732801155093) (lf 3359055) (lf 107756703318048) (lf 46732801155093)) (node (lf 1071961176664227982) (lf 7084261376612771282968) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854109071898083468) (lf 7527055302971760164908) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1071986469458493610) (lf 972867689868099620) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 48930482233365) (lf 3473789) (lf 9003083054849314373668) (lf 48930482233365)) (node (lf 101717107957927) (lf 918817892102406168) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406036) (lf 1135002771931119662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 936823494652723208) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630683653) (lf 3326217) (lf 8560027918612425900046) (lf 4630683653)) (node (lf 1351717) (lf 13087604808) (lf 9076861061328427384936) (lf 1351717)) (node (lf 16980091053) (lf 1135019264605519900) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 1135024762163740744) (lf 8389369941) (lf 8389369941))) (node (node (lf 11610988677) (lf 3522863) (lf 738672804677025814) (lf 11610988677)) (node (lf 26941055131685) (lf 1135012670153392192) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047028805) (lf 8265105202209998159902) (lf 7047028805) (lf 7047028805)) (node (lf 7315726437) (lf 1071941932995690510) (lf 7315726437) (lf 7315726437))) (node (node (lf 954846693886673028) (lf 3424599) (lf 1107993268392067104) (lf 954846693886673028)) (node (lf 12282388627) (lf 1008898685709058072) (lf 12282388627) (lf 12282388627)) (node (lf 1513254010252525640) (lf 864785691287486508) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 15906676941) (lf 127553751547952) (lf 15906676941) (lf 15906676941))) (node (node (lf 101715094462601) (lf 819744752580083736) (lf 972878680487821360) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 774706000279355420) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164759) (lf 8265006135112823734324) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 7674674271766769500168) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 73735) (lf 3522835) (lf 8560262105793049591822) (lf 73735)) (node (lf 6641602578041397330052) (lf 918841537910636588) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 1008898686111711262) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 9298167937122211463254) (lf 6376054863) (lf 6376054863))) (node (node (lf 10671480967) (lf 3506487) (lf 9076536757075279380502) (lf 10671480967)) (node (lf 130303739076749) (lf 117660831105102) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874249) (lf 864790095776448564) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 738675561106538518) (lf 15906676901) (lf 15906676901))) (node (node (lf 87421443301523) (lf 3162467) (lf 7969741127546529169444) (lf 87421443301523)) (node (lf 101716973740197) (lf 7822203197156533583896) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 1135001672419491884) (lf 16309215443) (lf 16309215443)) (node (lf 1958119) (lf 1098986071620747332) (lf 1958119) (lf 1958119))) (node (node (lf 221195) (lf 107212987154460) (lf 1108013059601662000) (lf 221195)) (node (lf 101717107974297) (lf 11274879004) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973401625) (lf 864791188845625398) (lf 5973401625) (lf 5973401625)) (node (lf 7852597337) (lf 8707836055084459556872) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 9740205143286557491204) (lf 3408159) (lf 1107966880112705556) (lf 9740205143286557491204)) (node (lf 127005875364007) (lf 1135002774548742190) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953567416) (lf 810734799580200990) (lf 12953567416) (lf 12953567416)) (node (lf 6510288929) (lf 1044920334828765192) (lf 6510288929) (lf 6510288929))) (node (node (lf 3422740499) (lf 3547567) (lf 9003083047152732979222) (lf 3422740499)) (node (lf 25841409253391) (lf 774702701744455704) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 112161460944968) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577847527) (lf 118757658394656) (lf 16577847527) (lf 16577847527))) (node (node (lf 7896026205551489900690) (lf 3342703) (lf 8560172045895129923620) (lf 7896026205551489900690)) (node (lf 9002857884217955877012) (lf 7822239225953552613400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726246480931749908) (lf 8264961095818015064110) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 111830139851395719213236274) (lf 1108015258960576620) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 86440483642843358226989070) (lf 116561319460892) (lf 9076843020541638803512) (lf 86440483642843358226989070)) (node (lf 417835) (lf 864786790262095900) (lf 417835) (lf 417835)) (node (lf 123159866687700) (lf 8265105215404137693238) (lf 123159866687700) (lf 123159866687700)) (node (lf 139104597409980) (lf 7674584201973245181964) (lf 139104597409980) (lf 139104597409980)))))))
set_option maxRecDepth 524288 in
private def p39805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa24145829505da45a49e19172a7931bf411c92cd076a45cc9e3c28b278b0bb48b493c388de0caa9ddc02d006a00c49dd53c18dee20fc47b8913096e169c0bf93bf88c619bc40753bd810a02040c5802d006a4eee842917b0b224ee624186d709454c9e1198195070e4c9c04253b780be460c3f49173276e457411c86fd052a4b3414490d5074e065c8c6808526164eaa9dbd183272a1bec02f9393010a20fc41e88f712aa244c45293b10f024ed63ed918aa7670bdc13853b184661bdc13984b70706169c3e253af85da03929cad18300be46349d58909132620d49ca53ad92224e7413853ab8de616b425b53a988c64e9e3378210a74b003c00f86e10b1e128a9d1d29b12154e863ec918aa6c308cc0c8838702ae4d84139539f8f9a46329cec95511494e6e0c381cb038a460c84285af01fa05629ccc6270a294e5e97e8966800f01dc8ae86f700e640ec0018001000e0bdc9b9827103f6229c47b8913096e169c2d6817f075246329cac085272706a4885539185f209c29c7c6b10f4d17261a9812a8b8f171c31285c88b8b17e42ac85c4a71b1e0437086baa71715bc249537f80d212fc2d9937d26fe056a9c4c19122154e1e370858f260d4976241925ca70b063c88553838fd61f7c8b9836f23154e06019802f1ffd056625b815926ff0e04487537d8de616cc25b537b81064de64aa883ca6ef07041dfc06f012d0ef61de8411077d4dd636a870ca6cf08cc9b3537384660bdc13880d326e322849b7c98710ad4db6009800f02f54dae007817ca6d308cc138932501054d9e376806704e54d9611980fd031a0e1c139936382b64d86451838192f6219a1bec38108160df29afc6490cca1a1a9aec61d26b711744075359830641c40d19130830706840d6907482ff060c00d817e9f333e147d283551f311ec6082813c8f571ec435187aaa6af267c457c981115d4d563c887951c4922ce47f88b2a6a70ab418453518dca099a9a7c3b507520a8a9a6c5890c614d2e3c087a8842719a4109534988b6117c145534788b20eda9a2c10502f94d0e48b899b12414d0647b896c848f08c401c82cd048d4cfe0828142a67b1e043d6533b88aa11f24c7c407131e265a93cc1e124f218c299cc239266f1c0c145468f881a104c23e468d8d1e187434648f5880e23fc47a48db9322236a99ac55b0f0d4cce11d82b300554c3e02f930ea66349341f6813c87130e24139532f8dee12d298ec03326394cb603584b6a65708e438086baa65308cc0c7839300fa4c9e139932592be20d22dbc1090b6e158a991c2930e0201c41435321812e01b407a531f8b064c1a98ec231098e0174123931b8102224e4499319932a20da462c98711894c5e3838271262b257c4b3531393262302984d30526120202988d2fd12554c3e25a930d81024c2e4849309932620d249ac99112694c1e241804909454c16119889d121209cc3db84b6a6070f3c1eb8ddea6030f3c89a498f934a23aa415c82b131d4bfe44892fd9326242297dc6230c5e145a97cc231048d4bde6108bc7043a2c2297ac11917394bce36184d109214bc64278894a5df1e8c40052ed820a04fa975c66f08c6204292fc45b24bd4ba633587c3101d4b9e40683a7063d4b960ed844d0296080a971c1db089e034410252e18f3e1e6435d421183c20842306c4570cce203c37f84390c9a200c38a81468a0f199c96f45018a02183428352df88ae204296ec5b525b74a6444052d98ca6200a0a3c80110061e0436d86ba828305040098146890308dc02386e306da0a64132447f8902102423f52d780a6127a96ac837104700344118820a5a71c64275486d932221b2968c46110254b3e36b849ca59b08e41d2829505114b2e3628246a593117440652c78f020ea43e252c586821072961c64f0a354b0619c83b8a57f04140c048e792f6239a95ec483046e015401552bb932a21824bbc99312ed3afe75f8630a5731b9402a84a0a56f255448252b5932a224a953c7810f89226e0288375028520a6414889a81530794054494792f6251a43ed2a710f94ace4168882a5630a2c38092af8e06204a956c70305114aae11c828aa55304140bd52a7934a255a952c131026e00aa951c2b106394a86481884f930e213a94fc43908f9247e4d2891e90c725ec4314973930e25ca46ac7810f4d20c641888d4a53b193421e8802a5372654480493b934a24ea492c87312b120b641689249157266c455494392ba250a94cc82b127d4a5e4a1895d11bd4a56482895511314a4e467899110e94a46480899512d14a3e467899113394a361588318a51720bc4d05289886e11da943c3e924954a1611d823d08394a0e15882e6a503103418c527f888a498a93ec8fb10e7266c439527b849a10ec170527982120842466c99b119949de24284870c6149d6198835aa4e7174c2a8857aa4e3174c32f926f8aa216d2936c33924d70ac421d841ca4d3076432381f4906720cc49d85b4a4cf111c2228d76a4cb0c241ff8398a4c70cc41cc52618272075292fc1e102ce084292ec6e10945496e448895f9326227245fc831117d207e40f895f0d3922ee4c088ba916b269445a5259820a00aa92bc1e1042549562ac859e9333266c4cc525391f249464d2887c910b2574442524f81560b9a926c3e7249710d423b524988760b8a417c82f10f1491e38f841b0c61) (ReplayFast.packedGroup 6 0x1bdc0358233030e3c6c073910b207606740d582f7210a460c1388105114e23dc48984b70b4e18149a2818108b6084a194c3290d7a1f5c44453fd896a4fd606b936f121922268b9870d0df64f023ebd3f721aa0a5c8ae93f527f90ca68b98889065243549ff87d7011e2ce2a00c7cb23154ffe14b915d27fb3ffc8b49173012202549fe903b221611b45c293ff08221024104845116f64aa41e4837716d54ffe8b99169221611b45c2924d16121ec40f39084a7fb1bdc035823305ee026c1389373113e229c0fd899511ee208448984b70b4e4d140be908501f600dc0064329a2e605249fb832922ba0e1c9fdd10b22e645a42368ceb27f633ca194d3f711123ffc8b993f322f600ec37e8239050e0bb438686d3230e13f4248890512aa231c8b482cb279e0ca29fbc14922e60a5c8ae838722d245cc04a8b7b22164fec2368b849113010c8b993f7111243549fa87d6a7f309c41959313a62622723ebd3770fae460c8c687e30df64dd48c553f5812a45cc8b4910b08da45745c280e720760bdc5ac845308ee103418b4889a2ba1bdc0359173070e1c44453889d11ee264c4898889096e169c2d7918327f24fd422e8ceaa7f3442c8b9916908da4fe29fdc451076e102c23b53f9812a039c302903b0ce207f411753f7808608e414b86fd05124fdc86a83b5231a1f5e9bb87d723054fde37e829704720a24143845927eb442c0a48f1b01ce40ec10681fd18b14fce37e829727d54f8e4c98864a757120c9d553098b22164c984917aa7b716f41d4817e810b08cc04253d78e1e1cba9eac36f02814f1e3c2841ca78b0e4c9be8711273b4e7448853ab809e4f1a9cac5110a1218c29c9c5bd03011bce2ba918a8d2b461434a86f2a7031bf438653098d9a462a966d30b000123a602f93aa87670eb41d9841c8d2b1a4402f930911d24e5402f939327760204966915d0d2a45a2966d18d00be4eec040883f11ee244c9be90d5259a4afe3e8917291d34e4c4749183257e45749e2917b0906017c35e91690d2a02040169381278f144c25046958d2a1a4441e8955114a09c417c93daa78b017c01a86cd01024f8c8c552bf84724f5c11c918300be4f1a474c05f27261a5434893bb261e020441b883f107a20d44ca88f712aa264c4108913114a23a44638865096e169c9e2915d257e09c29e2c23927ae08e49ea93c5050d4f569dd916927aa1af434a87810f8a0e0c13b83b521aa06549e680fd210a164c3d6834527e311bc1ec53938d22017c9c993098dfa1bec8ae918d272a4eec984539380be461c364917b0d8e462c35e869127e2460c9c9883f11ee244c9d5918d27c71e049f15393a72600029f1c691107e20f447b89551226229425b93b10b4e16bc9f1915ca7e3017c24193bb0b1e020425192cf107e013c47b8913096e169c2ff864b0a364fbe313868aa7db08e414453eb8dae1c329f4d31900fd4f269e49172a7cf16641b787ac800b017c2d784b71212243c4c9897b106a219c00253e5a3161f1c8c646f5a10a0e260cd910a800b01fc002815a810f008406240858dea0e22000c0850002021a9ebd173052a4f461d38288a79700d424952bf8ed24f848c4475183764afa379d1850ea21bca9e3c1ad010a20fc41e88f712aa244c46393c7275646341da90d50b5e12dc37793daa77b02ac07c496189064f423a8c6d3279645cc9de915d0ea200b401a803127024eec8bd90852306120c28984a50b324ed23a8c6f70466017c9eb827101024c3c41b883f106a265447b899312c2244c982918d0df64ec43be869d0ea24f6e3b49188a7af017c453889d11ee264c4898835096e021404085df2776460a9dec05f04721bf4966829521aa0a241d3918d26fa1f3c4849183132620d49de53cb80be1fa48c193bb010220fc41e883511ee25544c98913114a4f2c8ae86f7260a463437d93d727614f2e02f87e923064eec040883d12aa231c4748837132a240411c86fd27960e0c1e693daa7974f048b493bb27ca4f2c0c381950342435484285bd257d4f969dd9169076a43540ca93caa7c71f141da90d4a7c30be48b453df8f9e46329eec87310fd4c6698c8900a7931fa48c153b783fa442a379d187230a017c9db93bb010220fc41e88f712aa244c45286f307061c448ae93c922e60e9c1d2918d26fa43529e4c05f230a4eec040883f11ee244c9e490d526fa065441e89550de623a441b8995120246348c28383279645a29e8c05309454f2e3ee846f23160f6436a8781068a1eb42b2858f27a14f2602f93bb010220f44aa88a50de60e0c388915d118e4f249e0c7d123191c4611986f704e51bce02f93bb010220f44aa88c7114a20fc47b8913106e2654410807b0de643549be918d2796457411986f704e612dc138916902a60bb417b82f9001a40ec8c480991012201c10880e48de720f44aa88c7106a264c379917303861c449e0915d0e271bf49664711907a255446388a5107e23dc4898837132a20844b08f190df64f242de915d0f8a060411986f7265e1df407d869d096e09c48b4800d0e1e1c44389865f05ee14cc49080f9133602ac9ecc84301391bce9ec918d0de64c148ae9169279e1bf411c93dba2d20a2c176832aa7b31bec2de87c527af1e049eac7dd23154f4e2b2859127a3124c8bd53cf88da442a9e6c157001a07ec04c80cb01ca40ea9e5c6fd0472)) (q (ReplayFast.packedGroup 6 0xbe48c48769230e11cc19682cb1ffe013c25084a30c9e14242c193b7041618c29e4d313064d4f060e193daa76f1bdc119871104e20e0c176817b276700840725363872616cc9b18710a737017c00284c122f6461436b870d052a457437b9329a1aa46141c5908503160a548ae82330dae120c9dd8f1b221601f4994883d231a255445288c704e20be48c48769230e11cc19682cb1ffe013c25084a30c9e14242c19393900e18c2003c00727914e2611993f8a57f071c696c045012d1bce2c7860287171b5c1c545c9913a264c41a807c875b1b5c8bd86bd0de600fc24a4007800e0eb47d485c922e64f040e085bd0c0618144b0c64911d7199c345415d81b2002c253815c9113002c0ab45c9800e4574035917322d24354a08889d132623042e4828ba0760bdc14545c9a30a001c8ae806b22e645a486a9411113a264c46083ad1f52039c8858fff08da0cac19682f905964e4c8c443ada2ba45cc8b4806b000a461403d84c1054245ec36b870d0df21bec8c4918d05f2021444e899311820a2e9e7832a800f45cc002918504721bf41099183000e017c034806509563ea486a903b052e4ddc386828726ea011402191690da60c348c5908506fa3ffc8c382e506a60b2c6964213800a461426584bd1f524fcc8bd4007a2e645a414590d50426461437e823922e6001c7d4829727e61c34143828926ea45ec36984592316461c1d68097008a010c842837d1ffe1bcc1a984fd031a2dc42e48b6c875b462c86a903b22d245cc78d81c722160834842837d03fa11b41a9847f18f5001e8c29173000a01ec26093bb032a45ec03e84830dae20dc4ca8861000e128c02780f2842745a48b9821305170a2c95f918c871716444b04367934a23ac203428ba30a1bf411c80050b7a0ed414482971f5213049dd917b051601f40c381a10c061644842428b8dfa08e41da828b05da20f44aa88c72785084e8c286fd22e64354109918d06ce3ea414b937528010d9e1c585b3000a461426093bb032a45ec36b836712c2421407e815b00fa219c4bd883a86cf163ca004213a2d2461437e823922e6084c14b93f30e1a0a1c144937522f61b4c18683ad2316461c1b38045008642141be8fff05ca1bcc1a984fd059634ac69785c98c9e147a1b3d1850da6461c8c586a522d245cc78d809701ce03740e38fff05ca00ac842837d0596042c37983530aba34ba109d0d5230a1bf411c9173000a3ea426093bb032a45ec36b807d106e20f441a899512aa264c43088c710ca001c4b0821307060a2c17693c28427435484280fd22e63ea40ca815b0b4e073430140078aca16442c79085231603f42e44005842646149c4800500e24574036903b22d20bdc37b806f21aa015c88580072306064c4444007a2d240ec88590d503fa0bdc37b800704660a7c78d939b031242149d9827507060fcc1fa8367276b115c23e53b3913e229c450899511ee261c480891310ae12dc06985a700064f4c301539b96424fdc5ac41cfa6124c1c8bd4007a76e4e6a002d18504264e247d4940f22ba1bdc0e78005000e45a24a2c43b06fd001e039903b00ae01e444e8993106a02049dd8007230501e611993b2800b3ea486a9385281e43548ae938900ae01e437b91830b5e12dc4848993128a20d47d4800500fe0e4c018918d210a506488540799f524eec02b8083107e20f447b89551226229402b90d5281e457437b84b700f2073c388815501be2c820e7c187281e457437b8fa92712015c0e781c302d606ec8c19085006201fc41f88f7122612dca0293b4839f061ca07915d0dee3ea49c4805721aa4fec8c185af096e24244c989452216073c9ef9419a30619fc2fa87db0aca462c36a836f26794fee0c393bb00fe435437b883f107a23dc4aa8913114a4df425b918d0b4e1bec9fd87110706504e3e286a30e191bce36b86d50de645ea9fdd0d5107e23dc489937d231a1bdc25b883d12aa2294885823307da1c44138916902aa0be48c48809100e08442398c90a7ef117c1065389a82601c403790d522e64e248ae917321aa0e1c9fb93fa8faf16bc3eb53d3a6124f4aa0bc6ef0a6212d2a09d41300e603daa0ac43d06ed504e86a8fa922e6015ca0986f7264d1f5e37b87d72821504ea07915ca8230e1c388540f80ea03da34ac457249916960dc80968b43168430f85a4865307f481d42138d2a3ea48c282130652061c14f809700863ffc02290852216079c5ef540d80d61c42a05c6690d15502684294078312442a194d1850d2a3ea41948212a80b169c2d6918d27ff1bec953488980ca16bc0fe84b702b22434005898710ae034a194c29f065243540df8097008a010ca014329853e0ca48ae86f700d622247ff93ff012e0114a01d0851ffe442c0f38b08a7ff072c0e2808f2306421488585af01fa00dc0f384b71216265443081290aca15c42b7918b22f61b549f2c4830945222602180e7012e442c81d81fd27350ca611c86fd05124dd41d393e4842745cc194821311114e4e3b491869113061c04b8045210a06748854213852e457410991688faf4e7425b4213830e45cc048938904264354885819d035642148c1930925d9084e0358187271243541098fff221606740d59085230604143eb8711010a0e0c9c9918c8faf1bdc035889f114e265447b8901122612dc2d3860327a6164401d917a8427) (q (ReplayFast.packedGroup 6 0xa4c433918d260a04a44c4829300e200140e58159097e025c024917a82b304a44c481cb052601c4433918d0472421400286eb1e361f248c5938722f60a2486a80fd0b6605649bf838305060fcc1fa843506c2114c20e910b061a0ca2144c129052601c443381cb04720e9414182890e02462448085bb25a12406176817f03f6038c81d94170a6224349b780d88ae700fc44f88a7132a23dc48089130922124c25b84b50ae615a499bc65f09c620f630d883d0b694ab611c83b525594ca611c934904194c269cb8706a60b1f4c8c148678472219a966c6c7231124ce4cd8932a4fb1b0c9c55187a4fa11d28c2c703074e4a9a2cac59526993ffe2ba849284e708cc1394fa98466505c18193ac825304a48b446c7800a1bfc3634d2d80ee08e41da9336931300143f39172825304a43f2800492ff00c40d1808292f716bc25b493f84664e4242dc5910392180a421c61b107b24fc4c8894c8deb1bb403c45b98d860e2637487068253460c7d4805f000a1334375812910860e248ae858722e61bd42d384b7122224242dc89551326229441a871107060fcc9c290d50b7a46343e4918b06de421401880808deb161c8b9838922ba210c7d4812910b643544bd86f510b643542c39173071245744218fa90252017c00284cd0c06164441e917b006a02024bdc005099a000441ec05f000a1334375883d106a25544c988a5260a1c4403c918d070640ec9e083f307ea08244bcc43508f924163c086e127cd219e38193d08713161c8b98fa910b60e2486a485b9f524e144218fa9000a13340948b3890873ea402f8005099a1bac78c81870b7212dc25a865f10b620dc41f883d132a23dc4aa882112da2294433915d046609c403c82f905de161c8b981c90386421486a803101fa03e400680ab09ca14cc04e89211336210a433c0050dd612dc2d3858722e6070c86a85b3231a1c0c1d392a70e0e1b048c5485b830e001426680008b0f1f9c0024129800a1c14154812921aa0a947d4838980be001426686eb074a070c03b858710b6169c25b8909132620d41c49085010200b401a917b10c31644976485b8386060408286f48b0f017c00284cd0dd60e940e180771e3616e45bd89c9096e169c3db85870c0a180c0c0817f231a192400981090cd21c0c3e292a70c62168c35194030a121282094cfa9270a04a2429c83f26821c1a094cfa9000a1c1415482a502520e0c4294857a68220fa429c05b000a1bac26685b926fa12dc8c685a70e061b1e95393a08b0f07242c386028b73001426692cc8b0f001426685650b224c248bd803527d2124a094c5b9210a03f4018805b000a1bac266858701060fac1f683e5106e20fc41a910b1bbe36b44ca88f713262184489886526fa12dc0ab918d0b4e086438192a702521e548c545b98392161e02d8005099a2dec1d3918d259a4df21d6c1c51a590a2e2c386308427017403e415d80ce4d92003c64f0b3d00160038057230a0eb47d4806f00e201b486a915d207608cc37b80050df21bec8c4918d060614c42d98393042500168b483ad1f520a2c8c28005053e4fac8bd84bd2306072c38686d3230e4dd48c586a3000e01b481d807122ba01bc86a80571e360bdc2c191890fee05741c183f307ea10d43ff85b9072646322dcc3830f8a16e44048763042a2d940a58c7882bb0bdc37b823304ea2284451898712f6215c433910b03fa0574069458385ee1bdc11985310b0625e44bf898711ee2434450885b097209d40aa80d8851745a414591728b0714c4251c70f0ea90a2e00383ad1f52015c03790d500e24574a08889d13262304036828a875b001c02b8005230a132c260918322f64eec1c59085075a1b9c37e86f922ba462411993cf22d10eb600284c122f6132c8c18007230a1b5c1c590852776015c38683ad052a45a48ae86f7094646349b190d500e640ec9db80788947001c02b80050996460c260917b230a1b5c38683ad22d20a548ae86f710a6007c00784a30b06128432793a523163c6c36390d500e616f49e0903b0c0a07ec33493730c62026c2848ffe8d8f1bdc11984ed071642149dd8f1b0316241413882f923121da48c386c70fee26247ff850927252626165807d0e6620dc4b8c99512e124161c5908503164eec2e4485383864ca21d6c007000a13048bd84cb23064e948c587dd22e5084e13a815ba73a12e2003c005230a001c1d69183099612f41098fa922f6457414f804927d608cc03586f7012e1be437d8187037e07148c4918d21aa42142d680fd0726056c433897b11464f8413a47b99326214a34dc98712f10eb6002918522d24e6c14f81cb257e025c84280130092010c8bd8fff075a1b9c37e86f90df645748c4918d04660be4482806b21aa03d49e98275114e23dc4bf89890ea61d6434d84a70f714f5e16586c909fa4f5a9e9c38307ea05ec22a820b10252416119806901fa0e4c2d98275114625ec433940702b50eb68c2870d26ea1af4369918b230e0b2c27e83ad120a25544ba87f70e654e6e8b48005230a3ea402f84c1277645ec1c5908527361b9c37e86f922ba462411993cf85f209c49dbc89d132620d4885819b00f94d8e02f818b01fa4d8a9cdd1691f524e6c0e19185000a13048bd86d70e1a0a548ae86f704660e2c84284832776017c78d910b033601f441e8955114a231c03c82712076) (ReplayFast.packedGroup 6 0x4d36432903d22d64d048af5349a056440c882806526831bdc17b8821904243528c5c6dd0941443e815910f00ca1bac8c5532f8b5a411a994d10d0fd6443a991c4c5221d4226261910c895b0014256937721121a346808527207a4c1633e8d06a1130014958918d27e6266e43284c322d640f493f915e895b01bc1e18005095a02544cd860525ce42242939035204a11b4982508987862e540ce9083210f11b423f8e0493370f0c4cd92e7264606ac0ce90869337266c293903d0cfa06ac5cd499b972a38d41128c30895b12b414b80052562070426284bb207e45fc293938710c2465c1e1908906fa067497444ad878601bc00284ad012a266c30292e7262e0674991cb950a4e40d493ec46d24f94c5e4329083204a4204984d1830dee0bdc41052d3972a38141148e3493370014969899aa60b067493ec47f170912b61e1800500de025443284c313361814973847f095a40d4812846d033a2e242538b8c895b12ec293930508da2e2470d819d095a49f484053058786420c8b3819d270e0df48b792e986a62dba973c105268a0604971c45b25af19a492b499ba2d640f4236899aa5a719f40d592cf8d1a2e6a966d3e50dc24112965d03d0fd640fa821c5270a4a410a95cc0d726e209c2958c4c3098a463a956c6250b3d2086489882104e149fe37b846d24fb0bdc9c4526d8e020a1a8c6c4c3097645f28c5c4b5121a24bc8c4c5431f5319c430249a5971e2cac10c8b12933745ac8af82f700c61bdc9c446c783721b1a4cac06b2761160e031858293271bb49b0499180c64dca4c3c05d26d1261622e92e68ae71bb42b949838d7e1c1a4c0c1e1265125963778fa88faf01ac3eb496384724ac2388c4830e21257602c86f492ab017403c495389064e324a7c06b278925360359410926f08c49654183834e060a306c60d0a0d07d60ec81f483ff076c0ff420583b608123fcc7ef0ff1092e118824a848b08c41224249846209220fbc1d903ed07e60ec81f883e307640f841f383b207ca47fc3c524fd081e0ed82068407076c101420183b6080213ac23304e909be119826e84e308cc13840c989aa0322081c8ff0205211e47f8846910f23fc443487b91fe21ea422c95d1089249e4ae89369237257449348f792ba246a437c95d10dd209e47b8826907f23dc41f482592aa2092488c9551221223e4aa888e90b3255442c485192aa214240ec981103924664c089189083264442048cf9322233a4a4c99b129123264cd88c89093266c424494b93364f6248bc99b122d23b64d288ec813b269404e48d7934a235a497c987125d22364c3888c909b2654426433793260cda006c99300191dfe4c2877e9293260c3bf469d92ca1a72479c9630d39186e4a9861a91e3253430d48ef929e186a476c9490c3523264a5861a880f23cc203485f91de101a42ec8f1080d21264768406866f232419b410390be040a420c85d02050276420809c908f212404e4845908e027240ec8450139003640e800c904b20940064827904e00328c1c6f700d6149c25a517b80ca505a8b9c5f726bd23a626588e8a2d308e49a4515d846e4d42885c2392645091e36582468b6f121c2db50d580d64cba842c48525a540ee33192e29e3b120c96b4f1b88a64a224b6c483259d042e0f1810a857708ec15d428784720a1a142c239050913ae24284ea84cf08dc1334265846e0992130c23704c1098e11b8262850708e4141449f8906127a252c48309490d0e11e83428ac7121c2b1425f846e097a107c1e1041d08560f08214841b078410644a18906128224ec4830939254603b92ac8e2701dc38948a788ba4ba244ec48325712196032806b20651c4628684a0800b00140358f1b22b916ee1f9843507e9161e2ac85c085d7057c01542e581b600aa0e7c2e5081a0baa0acc61b080e25b44a8412989aa49f2064c03f24f90016094800502b200144329169000a4e7c44e858722e6032400286eb02521f242de83a922ba15cc96640c9819243540e7940886534e8c25a41cf825200140e78159899212fc0ac9182839f43540028f1b22ba4f148c683290d7a1b0436181cf231645ec8c185990f024e0c3d64329800a032437585bb11ee229c388814f06513c6e09480050b0e45cc3e4939e9e331b749d5498988b249b243cc879080e25b64ae88f292130af40594901868a050a44ec129000a1b04361918b270e45ea064c005019221963f291828f9301c4149886681930324002858722e61f249d0482191ee229a3e4c129038e164c9ea46c7808a4bb2186c4e90a35073e09480050d7a1b0c0e740c9800a1f9409480052306032425f8159a2f64e1c9d040c99312460c0ac915d210a001418690d5274203248b445bb800a1bac4b6870681934f148c680fd000a1bac09493870f0245ec361803f01920e0c2b991890dfe1f142d383288ae708cc2b940c9800a1b0c37580c90e0d0c368428149230608cc00286eb22d20c348c586c10f9246341d485bd0d8e46242b9c2f9262d0c360949183000a1bac9c3917b0d860c34194d309096d0c368b48233000a1bac2d3830d0e2209c41c187b705f24b348c6430d8252460c9c3917b000a1b0c3758f1d1e321f342b940c984660014375812912d2259c4ca89931042219444e8909001a055c13a84b501920bb49e6806d20750a26024937682b32624002812900e2)))) (q (q (ReplayFast.packedGroup 6 0x19c437c85b3208612e4988854082bb12b41379029000a03244cd937d25ce0e2c8129387208a1bdc14f903706fa06341a9815d094e2dba137c0c904de2cec0389083852e36c69b88096967709bc038899b019212b400293510092025c149800522da4dfc9ce9323032207f42368605276211fc58f427588120f02137c0c904de435c4cd84ad000a181433893b109762cec07a82752106456a13ac0f5000a12ec13a8db1220a4fac78c86f92222160c88942758dee0194002852703fa420c8b382f701b22c949b7890d114212e40a78274a1074fac78c86f90eed420602486d709412cee29390d3219a012436b93eb0dee128437c84ed21b61504181892b12ee1d621c0c191167509be0028527000a12b486b829f0192266c85f826f22b2440c25d819122b64e1c1c5916306fa4ba4840426fa1ae0a7c256826f22ca4e5c967426f800a12b486b829f133642fc9b2838700c207f41c0826f05ee12ec8b3426f84de03621c0c1fd03220e1c030838b0dee253488788a321060e0407e8156a17f434486690cf217e019493f50dd88da4e2286bc00521ae12b49ce800522da0bdc37b806127364c8a86bc4c522c1422617b92b89337032400290891336130c81e5089a31a01240388097052e4ac2843c6fb0e19266e4cd8005095a4ac414f918d0dae4e7c88380f51e32130c8af91910b06464c510c6f90e19266e00293a113364222064ca210192072c8848095205640dc81a894788da11fc679490f841a116c22f82828beb115410640c9819212b4814903d0b5e2884002902b0cfa1a3471e40c98192288425680050bea43744a387c90a4e421c487910d232a07f42d98ca4a10f437c7194947800a149c4a3890f221a07f46504947a17e434484390ce8beb12b451085f4921f4f0400247d38a4e42fc86b90cd0cfa4ca48c145f5800a149c9a680050a4e4f0496540c9944203d40218187095a00140649109205240fc81e86eb0b5e01a425b890f128e4edc96685f5207215b43e987eb208a411c8c29036a63f1af425052ada1ae43443f590d8a1bf435c2d690de8193288407a8043030e12b400292ad038a44248149025205640fc819903d0dda01ac2d7867d096e242c487929b128e03249669038a59743340319341219d4ab688492cb206d44265108005012a342e2938d0098b7116c1064a2181ea12b40028a21231a071c86992e71b6207f49a88043012a0224685852721a64b9c6d881fd18b6083c9d886250c3a168c2ff4d0ba6ea1ab4357852718b6083c9d8862518b60834208810b005602f4685853d1a2536c625d9108944312b40028a2120524df4261903d038e072c9c393f3204a40dc822837d20660d4c1c392ad208636c2956c6f92789441e261916a944303d42418043000a28840e381c521124ac49d086d727ca12840988089017a266c11c802aa1bb01c437e8980944303d402184ad000a28840e5938706fa4ab436b93e5263e17f49f990dd278641ac8839103222a149c1c383531b6336c41de86fb278b02549f553c38dae437402184a1090607f404a8089017a1c34357802b0a4e042c205841108ee083464a8bcb044e32da86ed0d121ba02543e5870d0df6437a956c0f51e321dea510c0f50906010c256800521124ac49cf81fd0dae4f9425085270c9e4ac40e8829f14420224958829f008602f49e1802a94431abc5109375255a083a9e1c55d0216102c208833f067611f41f750d38976434a7fad3a3096d38d671a93b119410ca67fa90d921a61bac293806500760ca49af53c18a4e16bc71953bb925e240a9dbc67d20554b362fa87df0aca4b329d8c669041d4eb607e80370136208a92ec59924b94eae37c93eaa743130c8ba539f8986435a9cec4c521b14e5e86881fd220d4e4e41288a4895b12b49b8c04301e94c5e27c8490a62b124434884b4a5cf12ec81c52cf8dee443a8bbd291270545c698a9382895b01bc00284ad22ee45c404b9377037e45d481b91070cfa130c293868d1c6945c614b829f22ca456481b86f700c60bdc29382712682443c45084bb125e45c436b84a109da441c9cb9388a2ef01bc2568005259e025c9bb81bf256245d481b9177220e19f403286eb0a4e4dc2967c06f000a12b49ce809527264b3c1498527206d4b3e0028527207e1bac96786050c06159437992e720724cbc98b46f3a07e1bcc3ec90448a1302842849084a65f4e0c361803f12d24a6c24952cfa0560a8c002903d0cfa4b3c0cf93170ea24b9c1d4932f1c794b3e002902b207a19f4967539380de02549c98293206e45dc03286eb096a243497e892f12ce14fc383938309da1af42509170a7274e7c9a68fa927254e7e9a48b950cfa067c71a92e7262d4e76256800526fe0a4c002932322da4df4262806522c21bdc17b939b88e64e229cbc2210a814e4e2a1892b25fa4e4c86a9160a72721949c8c6eb09691bd603186f4a71b1bb41385385a65243529c1c6c30e0d4dfe2629176a6fb131481f516d898a45b29b9c6eb26e312d4994d3110a85443e03182f704e24dc406c44ad800a12b4887932926ca4dda9b4d0d5273a50329b2c29720564414881806505ee1bdc9b0c271114223149e15329800a12b4994426fa6e209ba994d10f205642242938d01052e4d22887d32326520704887535f89f24bca887d02b0a4e443a9a8c4c5097645fa1b9c3730b35) (q (ReplayFast.packedGroup 6 0x19cc8dd923d0a4e454c33e93848ce70a740238071220d0ca636c826283df03548ce923d208e03548ce8047247a098c36c86e3208248fa0f6d0412479066691f80d5233a48f43ef92450fd612049014159a56a25a438340d5a47a0564075923101aa039c11f81cf23c6408416384c322a619f40368049090607b452c8d5321fa332404a8199033e42f417291730d8d056683281ef246203b4810809b23c60b1c01c823f039e03540ac90fd00de012491e8065065248fc84084ed016e212c428895f11324be4122869122da01e48898096865324dc37584c91122332497e8095096e177c5a341efa0ca48f40f7867d22a507be0328527247a478c0f7923f098612b48898d0083df48f426d937282b3419491e81592462454c29384c30cfa07f40a48e3483db052491e85c70b5e130c6a84199a462130c5a341598292419411f923d23c603b481081cf22a60b1c0c981fd020242f40ac8095038a480c2368c4f0bea331a0accb19168e083c9d8866d16a2175c5a7410181360b1c01c8061046203f40f380b3001a212a069c0610f724f8c44480d281ab488491e84bd22a6488491e80d5217a15bc08080950082478c88482c7204203b491881592609035608081c501a90566910923d217a15bc68186490b3a18943434101865243f491e81012462440c4cd4101865243f4910823f247a478c0769021039e454c163819322ee2d1a06ac32921fa488402086d1046248f48f18f7b1efe480c0cc8947246203ac07690652042454c030809b03fa0b1c23692f9112222543dc800d109e223406a80d3020203fc05980b7045e138c17d82f103de07b43398158928f0ca487e923d2406066491091e3099e266c04a894722a5266e910923d099e0ca487e88e301ce41948a981fd0cfa266a471c535244208fc8f19021039e146416384f916910ca6910923d23c601bc59791832042039c076906522a648c4267867d0652480c23681ab232a222c471822f03f649f485e81b924d949f602086d127160d3c414c90710520922936c7b125520d141c183d8a32b0104368929b256a4e2c2498249217a15941a2916d267d0ca60df9221247a48c4267806f065246ec8c4c293012d0ca68f18329247e0a7c04b5183a3c62cbc02086d1247a0b1c97c8899256e45dc9c58493217a15940dc92eca2ef12f491e4b2f847e48f48f180450086024404790bd2042073c1638b2f033e454a8b8c06b127f1bdc49f516d837206fc901834f2179459e26a9108a2cb018c17b86ed2711458616d825ea2b714349185159a462488436b8710a2270a5c8dd504785320a7482351098da24be494a8492a20f1bf436c8989a7da0a1c132898904c5440e0c99152a1bf1b9413250db88260b9a86cc6e504c5435e3f3923ea1a7131425d923f07164882868c7d92489411e823923ea19f218c44b4cef87860ef41c38ceea19b1f9c90150bf8fc24912841c7eb2479411e3f592029203010424982490aca2402194c6ed065141063ef9244a07f20dc41a92b512be092497c827104e610a41a582ad0896212428fc8d90731146628c86210a3d208637b806b05f21494410448f807e123a486c6eb098a12d448692fd125e259c85f503d862a40e638092aa85cb04141729344a06f0c549365035a2ee1bca145c58d051525ee07e818d02ad01a6034897aa0670f8c23b492b807613e4495502b915e2172495c53f125a24ac94d92fd262940a6032917b05fa4fd2812c33906ed3ea638182869c670d0499a4def85721aea6d8d3a322f5036603080d8994b1b2404d803b059602dc950849099430bdc031809b007613e406b885525361244348908881b307f406c448f8ade123a62dc45d08392e660f681ef02b1201e32687fc87430e840c044ad80c64c22194d1710de905460a8882284df118c0aec66f24ad032625680c902ba09bc0388329205236c41499035206e40ac0c8927c865309bc03880c92106001425680c902ba09bc62d83288fa704cc08546f380764d7a194c0710de6025c024804306511bce86c86eb00ca149c25a890d125e0a4c8c492ac84df057406484ad000a09bc37987d3208640cc37b902900ce00148158807173212dc0c48193121a409481e892f07163ea481c87690a8a13dc82048078b6616bc823903d0c0a180c32488070d151f4e3799033095a40a40ae80c921aa2434497902b000a2e540c9918920791bce0ae80c9095a001429387d30de643323e9c005019212b40ae87d318b7001429386f38de62e5259dc6cd09251f4e8c1890d125e149c8c487d28de738cc0a7814d1bde316c650426f82ba03242568b3b205209bc59d9033054640fc37684ad2052019c0ae80c920561bcc0c48193204a40f442d90392706259c4af92fd26ce053c25b46f3a05240fc3768067173216bc81e86050de64ec481c8b21270605544b3895f04e52cee00284ad02ba2cec0648ca504df09bc62d8352994b057406484ad194942fe29f870709da4c7a652c0050a4e001459d8061269207f45ca8ca5041a4ec422a92d2994b0a8c652814f26d232248b083e10dd6324425a822926512cee29392ca93372e6c9d88b2086a72ce4682814d18b109be59c8d05029e33aa0aec0c9000a09bc0ae903300e24b9c9be8049052e025a0aec4ad04de40a44cd80c9000a019c9be92e70dee1b5c84084ed02ba421c30293eb208e) (ReplayFast.packedGroup 6 0x7b2295c6d70a5d036606c91e3248601847f58f7d00be14ac0ad84cb0982408491e9221005e0e2c85e8ccd106e20d495a895f127e46ec37e807524fa46741639041048a1b3c1a79088999b0e2c85e80611fd640840178c4f00f914ae92186ef00c23fac02f91e30a56488436b8ccd23760be44108271246222949bc852f24db02040179020999b14ac91092430dde01847f5805f01b23df403a927d233a49b40198ccd246149f602a8756a4db1b5c297902123c601847f5919d0066020441b92b5039e0b1c820824519921b3c14a924524060d3c85e910780a64972297c04f0e2114ae92186ef00c23fac02f91e31ef63dfc01a930f010214ac2978525106e20d494d92b512be4bf449f84b72376441c8ce86d12082456624984910c7a1544281891911dd441e37e86d905221c32844d203248a0a549ba47b9a33a1d5e148910681b3478c92180611fd6419417e8757240642244af87b922b246ec38990fd0a620362844c757240646540308feb23c6016492188351096020403e815b2042026c93690bd031643f437785310e2642248dd526d82b640840308feb22ee465436b805322da12848ce84ed058e02da8cac0611fd600b40198031233a42f48b6c29b0db20dac132475780c23fac921919520421d5c0168033006a00c48ce9221217a1b641c5923d035a45b441a800109ba1c44918516da5fa49b23abc0611fd6478c92182fd00b2460c41a897722da1d5a936c15b22f5456637889548eb30d448ac47578eae1a5c3ac519580c23fac8f1924305fa0164017809b230620d43dc916d01ad460e0308feb010201f40d681a1247a42f41c59177898248828b6c531248545863688490a2b31b3c124510f8da24c5a884c6ef005e3332881c33907754376483883f0101433e867812a82b701847f5815b0982013c91048a390c6228a86bc0611fd6069e0d39152a1a71fa491e504781024c941384fff8dde3336292930e99431b643864c4f8336454a5edcfff2489056e0308feb098e13048ac4101831e454a06ac36522c10186030804301aa056c90181cb02021bac37b923f23760a7c471c071012d0406030804301aa056c90181cb23c6040491f829f01da039c04b9377246241948a9807121fa149c0fe910f2375040603091e3189e0404038806d2376419437a895f12ce063407692308703259c383410180c2010c06a815b2406072c8f18097052603b407391bb2462419426284ac80c301840ad9203052646ec8f18bdb21fa019c14f923f0dda0a648ce902100720b1c49b889112be01e483292b512d2313c1c0406197b643f481091e300c248c4075906522a6026c0fe810100e246ec37b89908203018491880d502b6480c0e5915301d641945ed90fd2042478c1d68097217a011c080919c80c314d406a815b2406072c0308049264101868f1902117b643f4910803b09f2238c832809b00c2333403891bb0976149c6504ccd97b643f481080d502b6480c0e591e3075a025c85e804701fa467411882c7001a212c05b48e381aa056c90181cb17b643f403683ad012e454c85e80470312238c8ce4bdba04203545ed8289244200ec037815b2406478c1d69377217a011c8ce81cf058e1b448208895109e333491880eb20ca454c04d81e70165333629a84f90a32332a5edc15b2406478c14c829f0526467491f91bb0d8a1bb48208891256a257c4b486f520ca0e060759231031b1314383415b82b603541e191e3070206345ed804301ce4ddc83293b122a611fc87e846d03fa315a0c6c15b21ae0f0c06a86d707164fcc9838289217a46ec1de85fd21fa06341c38b3497b7408482392312442146427c84bb19fd0e06823923121ae478c14e8297012a46748dd838120ca039c81081cf22a60b1c2368bdb2442146447184f91a820f3c1ea8d2b1a7211449264bdba1ae03541c58ccc8703440c8f1806305ee43748a9415ba08e48c406a90d72206478c5ed90650a4e0e0414b80952376181403180790b4e056a1c0c38122a5314e27c8cfe8703435c823923101aa2f6c832852722060f0c8f18f7d01ea010c9bb90fd070207f404481c7221e42f48dd86730dfa26048ce9375069e0df46294bdb81ce408403690472462035486b91e317b60a7404a919d039e181c16380390aca33341c590d322124882666d153204242f40ce81e715fd2f6e8109047246203548f192bf17b646740e782c71992333429d8cce97b7454c81090bd03ce435c1e180d51efa19cc6a891bb21fa0ef41c38bdaa08f45b492191e3208e46ec88180ed01d64084832809b00c614c4844516d8eda435a823d0d7052e1bf4823511389224a443835103a2061bac91f51038dce1bdc8dd8297208f4dd43ee924481b303648a9504180720b1c97c4e35807e0d3c1244d51808e0a749bb4c4f81aa1b0c3609221270e4912597c93511e1266e3718264928f1bf49ba488988764a0a33ec13924a906660b1810a81ab03540cc41ef85ee334a06ac0d5233a48f40f784bd09864884918854b113907be06a919d03de0a7402386d904ca10ec8f1867d20ca01b4073809722a60b9c20992871112480c2368cf2911340848a980d5233a48f41b581bf217a43f42e381e70b5e30d233ecf7d01aa467433991bb03de0a7402386d904ca10ec8f182f70cfa48c4076928319a51b1e03781bf012d19f67be80d5233a))) (q (ReplayFast.packedGroup 6 0x3fac02f92ad247d43463368210a17f0c2445d885ca0cb1bb481bc6c50e0d33ce8a9847323c5257606a80611fd6027c072915303f606a411744ef89de467406c9037247e1be467986cf12b933ce06c9037247e478c06a830123761bdc0308feb00ba3334277919d006641949188081106a257c13882ef05ea4bf425b940d106e4ad498785210466031c7bd8f7f263a092482082c506420cc442f840719e6236c422847f001a0f0c0a98398a0cb1db406c503781aa13bc8ce80d9060246ec0308feb00ba4ab2666c0611fd6133491f80d900c2420c7f544ef81b201847f584ef099a131c666923e825300c44bf931902512cee3b680f88eb3013407c44ef81b213bc3ac923e92bb4dd492244f58aea2cea277c0611fd6036406a8301237601744ae90cd09de42f402884b306d6491413286c10dca488401a8083106e1f7c94d923d092607243ca8b3289df43344ae80d901aa0c048dd86f700c23fac02e8031010620dc41a92fd21aa12dc277836d21a113be32f80611fd600c494d84ef01b2035418091bb00ba031c3a78f7b1efe099402a804d2442408436184930de613d42a8800b1081069e0d3920292bb2574627cc4f2179257625990d090834a6c02e8233006a1b0c41184930922139431e87db8a6620b447747598df23282180c075206d03563ac80611fd6419402c8301244200d4040883512be03548dd86f725cd1d660308feb22ee0c0685f80d5237601847f5906500b23dec7bf875920421f6c91e838b0b2248fc420919d00660c0404084df22b63c72180c6c500661bb402c8837106a4ad44af8937049225749c68273066210a417f830124bb0d9c45482d2908342fc02987db247a164437293e48fb742fc029925d0fb649123acd0bf00a6210491f925d248a49fc420923f217e014c92e92450d8203548dd86ed00c23fac832859127ca1b948ce8759113e25548f1475980c23fac01792b50eb20924901834503920502420d0bf071648f40308feb099603548dd86f70dae419404d802f00a6043411980591ef63dfc25084ed259e20dc41a884d1046257c97e80b7016a09c4a068069096e10bc17f8301066616a4420885e8a23013c28884a0a5cf01e48f15183869e091285fd0bd217e48fc8c191e2a5731b9495c5297a52e16d28c1c0d5237601847f5803120ca45b602c86f5114a4de4869c4cd010142fe0308feb006203548dd906500b2036437b91e300f222949bc80812107131c666c76d24612f6e9bc808094671b3c1aa807d1203224c12447b980a245b234cc6d11201166633692568a8716640a240d383fa034a27ad29b00c23fac01784ef109a098413282bd00aa02cc91086c30926049408a8a33104513be35e86e50dc62f6c91044b380a21b8c1ba82648627013c24f4285806a02049bc896b270503560308feb20ca478c02c80d5050a0c4c956919d051a480c84180611fd60164956919d00aa1b949f2858f217d0e8e3629040873f1b9402a84a4862701847f5922109b200d4187c08126f225ac17dc6eb270502860509084850b01847f5805901b23dec7bf923f0eda1c2c148829524624674901803308de460c41b883510724a6c95a92fd118a24bc3ac832d0656491415f82c7058a0bec81082852442134c3688493049212441a384f509de23d429384b30a8619642a8861a850b013c9f2858f21a5035683291e301b2035491f876d24620a1490180611fd6016429380611fd6131c8ca830f01010a160308feb00b211bc142807721fa131c293819500020c3e41c892f0a861a048a9428580c23fac06c87011efa0a1c176832b118e4de48c1802d00661ee206ac7e700c23fac06c870100b23df4901839f050a4fb4189830f0036003c956919d01aa10741af83430d4609921cfd20300c23fac06c80591efa0e941d1839f21fa3334187841d25ce00b4974919d009a01540289021244242f404d84d90d8603f4040883726f2208c4b586990e0d4ba603092ad1fd54b9e06a9202a5a7231419340d580c23fac02c92ad233a03541b2902104be0af496952ad8dd613349564ccd873e0e8c06c870100c23fac02c82870032003c26686eb199a4674956c0330d8a4ac2666cf7d255a0af4969902101aa3332969c6eb00c23fac266802f01364b3c41b9379109a25ac05b93830e0e13b498f9220a55b097c13183650d420aec20e471b8e360aea936c0350105490e9bc896b00c23fac266890d8dd61c1a1c4c6b10d421eb206cc0d900c23fac02f80611fd6243481092ad12d64de496640d9a4864ab406c923f24da46743628388a59f00bc965c059010149b6967923d24da4de44b592caa59f49b441a895f248601847f592cf2376017449f91e2a59f49b49bc896b255a490c06c923f0dd24e0c38392210d7a1b043f58055248a480c1b6828d04c949b60308feb00be4ab40308feb121a49b2966c02f01014b2e956924301b248fc374870727061af43609221248a163c95cc05527c904060808082a563214c04052ad80c23fac06c84cd247d243606c923f00c23fac266890ca19f433c12452a192d64de4000529180c202047f54c4f80c2313c7f54ccd85ae1072486d24301b248fc37480611fd6017c948930f005a00d49108ccd121a48c2948c5310a4a41940749230a4ff1f7c91e50898b223c72666c0611fd600cc01a919d24421b9429741ed8b32) (q (ReplayFast.packedGroup 6 0x7d27bfd28f06b53dee068853299e70dfc20b82e2999b02ac0e74c4f886a4ed25ccc9350aed140605885009637114c23e49b78b0a18c24c3c14f073125ee198836692bb0d3416a46998cca1a62280c48b1212164c2804909885218f4058889b824a07e242ec0e325ad211e2fe88458c921a223ebc3ed08fd1a662fb86888cef103413483188b2b22fc4944593923221da277c047012d1396371826088d7417c8a481fd21f10f6e2758630873f267c48c8502872321cc43542f580a6462a162d13903ce429a157c45107b6492a115c277062d07a62289032834f017426586f701064c2c25b415b8da24102093c1b92689040636c80d9808e098a02cc05900f903560d08e350173224c000406189de02e403086f723760a548f181a701b1018617a8ccd03d2056c06a8127017213bc06380611fd63dec7bf822b21fa478c0a880d9052a46ec0808231106e20d495a895f25fa4be4a0684b5096e0b1415f8391071a054c42e882309ca207206cc0d500c23fac0938ccd02b60bd40f490fd23c60544810809f047e13bc06c92030542065403a83150106039441c81fb01d22234918915308da1a04117422ba3c6069e06c80d5034e20d44af839f106e4ad494d82af217a041403982f5199a07a411f815b024e02e427780611fd63df40a89021013e012c072820b08d6488434c81bb02ce08aa235c04b0dae142423542f5855e42f40f486d10d9e48848839244834f33340ad81a6855f33cc06c80d509de02e42c99203052a46ec37b91e3199a07a4118815b024e031c0308feb1ef63dfc3b6923101024c3c9c48837106a20e429082ef05ea257c462940d065a0b1c16282af01fa0e34411881d10b90abe2ca923d09de02e42c99203052a46ec37b8ccd024e056c0308feb010220d497e84b70b4e07a47bd8f7f21fa40fc0e186d10d9e0abc301459581aa02e427785932406478c0f48cf300c23fac06c876d24623334093815b010220e4462832d058e4084446883525fa0a548dd86f727120bb4034867b21fa01cc4ae4593999a07a411f815b01b2035409384ef00c23fac1a781a1010620ec473859308de478a2c9c3c307b20e0c115c22d054107a606c80b900c23fac84180b909de467414d920300c23fac2c990bd0342035414891bb0dee478c0ad81271ef63dfc9488987106a20e417682ef05ea257c97e888d118a50344a684b707060e1487e85a7030a07ec8a9846d0456079c0f4885d115e0b54196459381aa02e4277829123761bdc8f1829b2406056c09380611fd6164c91084c1252220d441c895f25fa22341cf940d129a12dc1c190fd0b4e061403990d7020a06040fd81bd22a648f4236867f045d164e02880d5017213bc14891bb0dee0a6c90186d902b6049c0308feb1efa0e2c9f2923d099606b494887d7130e20d487e82ed12be4bf40398105281a12dc95e83830b4e02940c2820b0b29056e06a80b909de01847f5802d006600d4018802f232a467491090bd2042480c11b829109060e2c04f815b237648f43eb90fd0a8701cc92c446b8b2a4f921cfc12701aa03641768315237607b637b8270834f049c9484151a6364102093c06100be3faa05cc0611fd6017c8ad919d247e01847f580b9005a00d40189221217a1b949f2859103d902e60308feb247e1334375915b233a13bc06a80d9252220dc41a883912be4bf49f188c5096e069c093814900d248f405c938d237601d418a828d045a478c90183830fc249143718151039a454c028837508da099c0abc2bd0645054606a815103f625ec0ab90bd01f604a20a8c9b701ca2c6c04c8150855f49142c79220845b01d481e41298b26226a05cd15b233a48fc2779153017246ec14690cc817348fc37580611fd61334948883525fa12dc09385b112be069c25a865f26f225ac41c888d106e213406a80c701b21d3c7bd8f7f04665034225838d02aa054c00684e5055e478c0948b99017104a62728847108a24a430d84070a6619dc235822e824f454c06a923f0dd601847f584cd22b64674948883525fa12dc2d390fd12be150c8dd940d07064e34176818503f601cc41b884d257620e4446937912d6069c48492030ea242f48f1822d2042049c04f8181257a070c91081292479049e81080611fd6257c9c682ef21fa1bac26692fd096e169ca06838301aa01cc9018751217a112c11984b5018e3dec07d800d09ca211c42280e91272237c9188399031a0cc49c186c1024e04ac0f585d30aa215da116c1e70171061603993b3030902e60308feb247e1334375915b233a08ac11683210e0e4e0c05c86c1244217642769245247a163c1cf490980c213bc1e182a68a870354039915b233a01847f5923f099a4a4441a895f0dd64bf425b81a71076239c41c888d106e213427780d9207a0c5414691e32406150c85e8909004205c40724909a2b646740308feb247e13343f092450dc60e0c06a8073046e454c23683d9068a2424810804d013e039401581671391242623681e7045607ec0728011013224241334543a2b6467491f84ef051a480c3f0924500a20dd408292430d86150c91041a78b4e456c8ce84ef00c23fac93f92e721fa313c14681a6989f018427791bb054e50341c18751189d4b9e27780611fd606540a79203281a0a348dd527f81aa01d403991bb21fa053ca06517780664c6c1d1515b80c2) (ReplayFast.packedGroup 6 0x1bd40c68ebd01d63d9aa19c4831eb612fc3828f3300d600ec74082a706d60db40408ed71ef220dc94d84f4a863078c0f282390056120c35294311d423d6c01d94331e46098c14782911d023dc426c830f80be0c3aa19c2c728663dc42418f5b0da20b1c01d8a31052e3a042609434a867120c7ad84bf14b550c6311862f09061474a1882c90d96297ca198e99008250e474f943b8dd612fc0ac8936a873188c31784830a3a0b2452f94331d3213dca1bc76d1d3550ce241803909fa13ec7a994330eda3d62a1ac05f02a150ce1648937112a15344628a6710360cb2a18c6a5090650c41658a5f09fa3c5c131828f052239e47ac84cd14b550c60f18e991d221b24131828d051e0a4474b8e671d3e00d426c805f0dd61c1c4b4896b25364de424980830aca061c0d0813f1d1550be0f181e5149e2934015542d85923a425edc1e503c64af474c86e904724cbc01586a504c612fc14787071cce25ac01a805f17b54cbe0f281e3257a3a6402380511cce3a2c26c932f0e0e15d44b58ea526f21b8c00081a11d2e0a34a154201829a0802977c651087a4bbaa15c36d04c150a605881f6a84f09dc1f282a6a84b1cdc39f86baa84714e431b80b103ee164c9be54218dba1b6c2cd541f8e3218c2a0ec23b04720c5aa0dc63b204150660b981770055505e2e385cb0ab2181a1bac3752441504615b831ca81f120c2428514a6fb18dc9be54098e7a1cd435d54078f361e8435d540588b619b40bc8210a8071aac34f87aca803116c0b3820ca7f720b44a053f98cda05a410850bd88b605d4106503fa41213047e949c984ee0c6a278c9c909e242f2633c5510baa15ea1cfc643073e4da2278c9c918ce13c481f535f88460c849fc5309812a03e2910c6e304cd15ae1f2827b05410c7e29c8e0486370c7c209831a89e3272463384f12442086469f842f26e218cc325864d1c0638343f7872b0ad64c243fc935f132d15ae10c8d3f26e218cc3258e030c9a38343248e070ad61a329fcc2ad05a515ae39587ef016210bc0ed85351c0a198c2718503122a247448c88ed10f6267c0fc856b26d14fde3a18514a443272491053f58aa223b29f4c76327cd48869f19220a7cf118440853e38a9a4f8632688eaa7b303a418e52598cca17ec3435221a4b230824e4cc6713921f5c91093b5086a11fc1f183c30a9a1a342fd81cb01ee031c9ec53df8f221e5471d53d999c233ac682833125ed48863eb939b27b248829edc3e308fd4f6640a8d06a7ab1e5c1ad53d38ac2042a9e8c43910054f3e467835888f7115c23d53cd8cd64b7a9e0c6df04c5165618485950a654ede21789090f2e21ec4d19368a7671e0c2b152a9874a01dc9544b93886a2c6a4e4cc6709e24f042a693b7042e2d1c4e389c9085e18349d193b511d62e745c984350c66192439593b3233a2e5c3fc928b12114ede2a6868d03b62fc44fb89f50c1a141c9d193b511d630e43b18c2f083e10d431986490fde300439593b3233a180c22782ad0ff2229c4cb897b276d44063db9100a78b034497b5317a62e0c229e1c07705054f069e08b0904362e6a9e0c217043e30da9dbcb7b042e306a9d9cb6b042e30329cec84911b20e5298bc8851179327e1e1847e98cf4c5c6488c67164211fc1f68c5898cf13c4633939d195210c440a8ca72746327c321854d11d619246518bc70f1e02c408d93b1a6d24a2c0fc53a38a8e192c47546998c921a629d0c27706314e7e45a83088c2f0d6c46588d306ce249c30b857aa73b4c5c648939b88724ed29b4c72b0c861fe298bd369262d4e5e1f282a0a6ff0ffc15f8358a6fb138c2815369a6e219349b453778aa2174c2da53738cca1a2a9b8c66726df153434553179036329a8adc7b7073123ce13e9346904b209447944f189e24c5c8ad9369902e32a28add31709e210fc8ad8ca7044e2f1a9b3c7bd0f824d963a087390d754d1604780f8a62f13c48198c90a19b10dc23e4f7b87d211fa278d0cd20664c5c5c2903f18424d142fe8e070c8217ec70485510cc217340ed854d26a23834219878f0fde199c345864b1c064d7c49889970aee1fe427b872109e21ddc477874f0ec620b46c18f7b1c094d7e2fe8e070bf638242a8866103b623b42718e04a6a310fc8ad534d8a92192c343533f817e4cfa9a4c2b108c20c729a2d203207d4a3e326928ea68309341bb533f817600aa994c24d05414c86313851aa62f0864819903f262e10fc92c531f8dba4f9249cc7050fd920c64188938a63b09ec1db5317902e456c61c531583fa14ca988c62b0a354c2e3268800a61319243268e070f1e3832982c8151c194bde226866102aa1edc103839925d3236c44052e78ec6118418c807506394ace11f8ccca5231574085528f8cce1a2293fc87b1271496640b8c38a07f40fc6108221186d492e33180d1040d491636f8264a48709341bc523f886e2c6a91ec5590b8548c617382e30ffe02fc4cd52219c82086c61c52038a9a1a328f1c4e30a6546ee03a802aa33b1e3c3c88dc2a32b01b4072518b917623728adc64d22a71d1440150cd830e43349da90bc89df0a6427750fd8e8e030c173436f86de1eaa87cc9170a05435e9598532a19b10dc85ed2f7217a088c10c8b20a17b2e1410b8c90a10719a492f503f84360864705503d88722c6a42ec45f10b940ce21b93b4a04304640fa4feba7ba))))) (q (q (q (ReplayFast.packedGroup 6 0x49476d4f4f8596103c20d82e70c5e188c7a7876d0a3600142638d4c9e9f13ec3b6800499970b2c34d840f08360b9c31786231e9e1db428d800509f6332a7a7c2cb0d36103c20d82e70c5e078c31181e5257a14746658f258eda50ca76cc69b1d7e07940f0831501c93afe03d80ee994b13f46524eaf92ea4adc2484d2f8efa207a4a3c57506aa34ba34dc41b0d360bb425a840f05ce251c0168eaf1db2399c02480471d32298c74886c91d7d3c5695a88c29db30b2c19388c312e24ad49eb82471d8b3b1402a80491ce13b1673c80471e2d3abe31786231d463a0c16580490a3a347c7ae49478836105434d831905da12d4016894714c63abc3658ebfa5f22f6e9698894928f106c20a869b063212d420782e70c5e078c31181e5257a14744a3497d922225f24a3c05103ca078c95e82ed005a078402f8ebf128e2f6c16583271186231c4b8937927ae01f47688187031606847728f49074a4db25edc4c11d31251e0f281e3257a020441b88392536231419382cb1d323a2c36484f51d4a2f6c74f8291128d3afe7518f5d059613f4665825304ee0a346958d3907923d3a757c02d14c63a4479283271186231c4b8937927ae3c5c0298ec11d5e017c03e4eaf83c607840c381a103163c5476f83a502f51a6e34d81e503c20394077498380ba24fa34dc40f08360b9c25a869b1306298c7578e910d960124387802d25f222544b988c50e5e50cc0758ebf1d113abe311862f096a012428e840f08360b9c34d89830e1e298c75786cb048e22544b988c527ae1cbca198ebf01d63ad275fc2fd064d3abe0248f171a3f13f40488cca9307298c7928d1f1d4618bc3118bd513063b64029851d1eba13f4665498393063a8a68fc6cb1d4600b4123889926f24adc68f804900a63a0c76c862f0c52188c31681e503c23abc02c80e51d7d3abe0cd8f069a3f3a8c016862f0c4614747ae84fd17e6124424a84c11d0601140498ed902362d2234dc4b5081e106c173862f03c6188c0f292bd00a2147434d8f5d1d463b6427e82cb17e6260e0f38f068dd31bf4143469b8c4618bc0f281e3257a147425a8047081e106c173870f0dd2260c74c8e670d921a6c74982870dce1bf49978e9e930707940f082cb130613f468f8eaf01ca2982757c629082a4abc1434983859639e43aa8f2b050e1bf47ac84cd19911d5617c8cc48dd3014402381e503c64af401682530eaa0b2c7578e791da21ba479582f90de20174193931304e11ba60f281e3257a0a341488f491eb2068437484cd2542260a757c2cb09fa1b249eb8d1f17e634ac4ba82f9256e124424a81251d8a39ac14884d91da91d56387804703ca078c95e8e991cce1b2434d8e9305223a7c374932e8d3707940f082f90de2017413888a10d361d5407285311d1112d625a8a818c5210544084a6394c650b47504a63858e0b2c7914a6194c20bf417b8f3494c318bc31486230c5a3abc17c8ebe94bb07940f080e4896b103c20d82e70c5e078c31181e503c212d47a08e9514c63c4c1668a5d0a3a120c015823914223ca412388910dee01ac4af827105da039453080d11d61297678982cd03c6079452e84fd1e72120c01586a70941298e74a8f41081e106c173862f03c6188c0f28237257a297c015851d1e7213f456184bf09823cfc14e8e7494bf078c0f28a62896b12d4207841b05ce50c431781e30c46079452f82c905963a4411b92bd0056147474c8a8128663a6ca1ac4bb15852a0616581e503c60b2474892bd1d32188c317851d1d26106c20a941d062e3a2454082f70e5629d2a0ec06b0dee03ac73380350982398a540ce930836103c20a8623062e3a2417b88031501398e0f281e101ca0bb48234a6384c608dc352802a94bf103c20d82e7286212d473186230c5e1474a0e8a5d286614d4063874f03c610540f281e1285e297c11b802b0d4a298c50989e71462099c33184e3249a14cc52b892908920864443820494bf078c0f294350056297c5185435945e297e3b682a494bb078c0f28a5d14be00aaa19d43309f613dc74c54339d3613f47a9542f83c607940f080eb286600ac5318a5f1426279c5188a5b012a14dca1789b4a86707845308a1113ca29745178a59012a14dc4d9942f842e3beaa0ec41b03c610540f281e1062e50bca19802b14c22844a0e8a5ca86707845318a5f142650760688eb509fa3a22731c40f08360b9c0f281e3090600ac35392bd096a50c431784150c46128428d9435145e398c749876d054a03aca0e94331d1150d60f281e3090600ac4f281e114224af42a48eef04362992a19c2f7285d398e0f281e3090600ac35384a109da1b2c123889512e6151c399881514c912d6207841b05ce50c431781e30c4607947508f33096a00ac11b86a71e4650cc7ad84a10a36398c44f92b507461db47b854339e6608dc7918ea102b622444af8e6383ca078437b806b1cc512d6207841b05ce50c47998ea10e9e07940f084831eb600ec37b806b096a3c8c16386d125f250cc44844b59e6601ac37b84831eb600ec35281e503c2098c13384b51ee20a7474084c1010220d4a19c95f1cc701e4527c271275e3af225acf3300d61bdc2418f5b0076398c20d81d7082a12fc3619433286a4adc488849309221bcc25a84b70c7a13cc2a8865f1192248429980c705ee0c5c4f580b1149d50d637b88a512d6) (q (ReplayFast.packedGroup 6 0x1f9c3e68f491ec21bfc4ca91851e550c3e7318285005e0c3a3f2c0f91cc61f940008ecd005e1bac02f8ec501023c7c9bc896b0e0e4e0c35e86c11e2e3c9c2858f478b1e127279bcec51e2d3c9637590349e271ac43a64ed98f9a1f647b087811ebd0a160f181e51d9a1bac02f92bd050a3a62766ce911d8b017c9564e6b89e23be2731c1e11aaf13c4737457380d615ca6a0c09b0a6240a2697c06527f9347e02f84b691cf1c5499544b583c226a44d68219138902d605a84b50fca3cfa05ac4b51e7e239c05a8d1f099a39d268fc049097e3ce2664c25905c1239e4738f3c98d331a479c48e78002239c5a38f39096a3cfc634c4bf01692d1e36e8a4f8a161282473c4b51e7e3a5400081e303ca3cec473802b046e08e47898f2900721b143768a4f098a1c1c4b492b504924c7c2c8858f1d8e0d547a24a4f9e763a5479c890389a240d2473cf3b096a3cfc74a862f0c4607842418f390a2e13e44fc8a1f0de6240c49784f909a23bcc10d854490a713e4a1a451d80be13ee0d68082896b0c5400044ab906a020218ac629082a1da44084111944e086455d40b98d521d3205ac1e109e23bca042c6d72701000625a80011e823a5405a8f3901720154024802d010a3cfc789824711324de473a805f21a5021602a8f131e823a54123889112be014c76380491cea005400b81e1062a044437e86fb00be3ca47a3940d26c602141c18ee31e6e070c9b643159d2a3d0478982cd1d8e103c20d82e70c5e188c20c851b1e7625b427d858f1e8a0dfc1aa8d2a82231b5c7898f41048e224436582310eda3d0431786290c4618b49238f430d761c3c3778d2e8173012473a8f3d099602e203ec89300f902e60248e7500a63b1c79e81a300aa3c4c05c8246816b000474a8f41096a1b2427e8315059a3c4c0238e750982014476380471cea00b42488903120e213c41f84ab00fe002408880b48957014476380471cea066c77943158c4618bc244851d00023a547a084fd096a103c20d82e7062a011c73a84c11a990c56311862f091214740008e951e8213f425a802d081e106c17383151cea3c4c27e86c9048e226495b84c109210c565f980451d8e04460f38ef2800312d4207841b05ce18bc31180011d4212ac28e8f5b062a3a040238a6302223af40758f6709f212ec6a64111808e3c8c3688231008a3b5c016809b00ca3c140f380b3011e212c4288aff001a2264088824a9077078434dc4f11e090c56000840f08360b9c25a84ab1eb63a84016869b1e46014441d8f7110a613640f281e100be1bac040937901ca398c4b58f330b720c547bb48538002103c20d82e7096a12ac7ad802d1d421a6c791805110763dc426c86c310a63af241dcf5b09823d6c34d8f230db23b5c4a38837106a20ec94d895f11ce13d47bc805f149e3ccc14886fd04c250ac9f683451e9a0e0c0d093f0949f07940f086f712aa293a4a3c05f01011a6e0ad889926f2017c2608080895700b402a804900a6298c7918e811dae12ac016805f00fa066c782469180b6062c03e44ab9d4220dc41a92b525fa4be412283a323061a4435e86cf068a3dc47a68f790d3612ac7b6469b881e163c24e92d90f5512ae02f84cb034623a466484b7168e3df41f285a727fd12a604d80b680030004207841b05ce12d434d8d1f128e0b2c31786230952122427e851d03c231a45f9840f082a39bc10c847d1a8112a6207841b05ce12d434d80011a3e251c7628e7900a639ac73782cb03c213c40f380ef14ba2fd41768315095612a4739827124b6091a68fc947059601240228d1f1da23be40f3809117a9347e311862f009214741658d1e994b12fc7814947805a18bc20786230832399c0248047008a147474c8a631d22329474f86f9128e1db4a19937501260a7c5a48e9706ee0f5469549479d163a4474c840f0c4610643168ea506fe168c4a34ca58d9250ea000c0010d3612d40168ca51d1234e474f86f91aae131ca1b4d57805a34e474f805f010220dc41a929b256a257c7668d5705223a4c37b80789d9b3a443658ecc9aaf00b40f181e5257a014474c8e8b09ea4dd47524ca5805a329474d84c71aad3b3653192f91d21355e02f81e503c2039418a8e930dee398a652c05f005a297417683151d263a3c37b8271283a229474c937900a601f40cd8e8a80031a6c25a802d0002017c6528d391d76297417683151e621bdc1388e63113e130495a8f59048e01547904d3980be1afc26686eb2561329602f82cb005a026c69c8ca51eb201540298f211daa08c41238891112a2264006884f26f202cc087807c994b13046524d398d7e1334429c6eb10a64b3a665c07b01f10006165869b096a00b4207841b05ce18bc3118419199608fc11886cb2082224444c9379000234e428d805f02a201f426084c71ea63da4029837f1da60d545f58d2b015e043c0064d398eda1a6a000c6cb20822254462897300020b2c399881706590006792805309f613b4365904111324de44b6858f0eda3b4c7b181a309960002665c69b059612d4207841b05ce18bc0f1862303ca3b646658f4f257a014436c8253053614749508f25081e188c4018bf31a56188c3168d5b1a72049408c8d57169216742fe88151ab134e6695841508323b343d483c90f020ee469c52a18c4618bc28e840f0c5a20142d18f251a562fcc6ad8d570f2e) (ReplayFast.packedGroup 6 0x25fc738829b1cee28c47398e751d06293e17c9360949b0e4c00689e71cd201d47398e7500ae1bcc3b48e8294631da41c946f385f24f2449f439381f200344f38e6900ea39cc73a8e6707260be47418e7f0836103c20a81e11cde1dac1738e81059613c4187854b08fa227423982a5198d0e4e73480751ce639d473f86f700e6015c00e800f04e2227c450895f253623144b38a131d0203841c98a310de6293473d46f38dee063441086f30d823a0c73c8e850e2a1bfc4a94a4d968e4e0c73c4a31898a0c3c5a38e7a872739b47398629082a10643168e870782172c2d983931af9284e165832689e713cc476497f857a25fa4f3c0c701dd25fe16393c11ce124b60cb85af034d24ae02086d112fe056a432ce99097e3a7a057c865097e02ba432cf5909923d523aac6a50d4e00aa006c001001a18a420a876b102114fe36e8049149d02d66528ef8815f12f47b5400d800214fc3aa800d0ed23d92006c00d015e08e41b587551ea6078c0f28865016a011c01584bf147d02d63aa8e9b016a02bc29f88650e020a1c176800d000a0e8c44a88c51255219600680af04720dac3aa8f530d863a6c05a828f000a410495a8969097e0bea3aac00d015e08e41b580b50eaa219414b828f125a3d6479084f900760b1c36892f9097625fe94a8490925b13147928f170dd605661d186c502b1219605788650a7d1d56057853f0eaa219618080f48eab0034057823906d63a640f082971d3e13443aa453f8a7e1de2429cbdb0745002629284f9001114fe05786fd001a0a5c00085178da61c3225acebb05ee3cc21b5c1e303ca120c024802a815f14fc00680b50836078c20a81e5096a214c18b80af1d263a2429382f719ae29dc048802a815f105420d8853062e18bc25a840f06d60b8429f800d016a0004311897f13ce145c49684f9015e3c444328ead0dee149c04d82f727f9279e20a841b062e25fc0f181e5009200ac52c8ac5058e149c756497f83c6079425d892d009200ac4f3876914c2293453b82c7208524b678b8eb51e560b1c29382f71a41214e25a840f08360dac170853f001a02d4000862f0c46214c496897f1462145c50984c5147b12ec7ac4a1383c2284c278809118a63be2509c1e303ca284c0154a3183c60794024802b13ce284e0f084f114b20b1c77749e7881e106426284c3263e3c847b5858f0b220b1c7ba8ed506fe0d54528497f8ed20002496c41b082a3d3a429c1e3081e10640f28e931d2224b497d80490056214c74f897f09863a741c593870ed23a2c752837f14ba0d5454648538dee01ac0f281e1098a214c832492d925a3a644dac6dd13630124250492d8dee01ac0f281e10976208475187691d3e4e0c429c96712be4ebc13844b5881e0dac29f80b5000218a420a8623090612d474c8e931d2212ec03586f70082208475187691d3e4e0c4b4896725364ad44af92fd25e624dc13890d5064214e423e868b157912d625a840f08360dac170862f0c46120c28b80170a7e003405a942f10a60b1c78b44b58836000431786230906145c29f80b5082a0c5c25a892d14c21da44d88f311e561bac48149b18dee0bdc75a84bb206a3aea496ca7514f213e42938eb4896b3a4c744852705ee29e21b5c53f03ca078c95e862f0c46145c00680b5000207841b58e9909761d5223bc9d91412085c514436b83ca078c11b804700564af436f8853008e3be423b829904ca0dac76881e713c511de77c840f082a078423b8f4908da28f450e89f3012a085c25a453f801a00040f1841503ca078477d892d046e1b7c95e804700563d4c29f826513c6283c10b821913624a1c51e453f83c214fa496ce9b001a02d420d81e3081e07940f082e1000a0b1c4968a31012a297c0158a1313ce085c4da4a5f83c228444f28217136528c60f181e5145e28c4015492d808a024476981e717a924ae193832b057a0b1c23780051e96011c14c8a5e8a7f0a747b284bf09e10c8e10c832280fb01f48c14009897600ec29f892b125a002442680b69a570fac1504a5d8a4a3a8a4bfc1e10eab13c474745c9912a2314237832c801b003407c428581024c9449f410f80ba172449f40af858e3532006c2851e3e39fc05a8e9f1d9a000420d81e3081e10540f2805f015e0bb418c8239021e120c36e92bd0a1600ac1708f2100a60b1c76a800d1e8e3dac265897f25a620e2087ce7f1eb2130448640af850a3c7c73f8ecd1ee63a7c05a8755047202bc7ac84c11a82297475d40af816a3a7c000841b03c6103c0f281e109061b7495e850b00560b84029800d1e8e3dac2658d4101ca3aea006ced51e420b1c118805f005e103c20c8f7506fe1b3c1aa8a33208234ac5f5810f112202bc00647559d9a0a1478f8f730dde39fc02f80b51d3e00bc20d81e3081e079479882f904e222949bc808109823d6495e82e11e420a9416387549e9f0c6452e4f4d805e00d474c4f1f8ede0002783cd4917de086c6324ed9a5e202da766c76b0001265626584c11ea90dd60288374921b0784474c4f11e051f9602f930d11d10a160008a810ed60a12187c4bf1cf10a16142830f098a39ea187c4cd050b078c0f28e630fca4af4142802f061e017c040937912d607842788f070b723be2187ce630fca0a1401781e503c64af4375805f010220d49bc895f25fa25ac68f85a7061e24343608f5f1db2))) (q (ReplayFast.packedGroup 6 0x170c66983531dc63b8417b8ea8896b1054038841b00da0c5c794894709710c56368804110510c3e0a58edc83df075c73140b583ae00040f084b5016a0e4c78c830f1aad02d625a800103c20dac05a81ef001a3c6418a84f11df60794293850d1d5507960f181e5158a2b1c0154315898a12fc7a941ef896a02d403681e1062a3adc26281ee862b12d405a8865082a01c420d806d062e01bc02b81e1062a000425f84c51ea63cb477386dd260e3c6411986f50b223a6c44f93ad1da5219620a8071083601b418b81e11e763ac42628315811629d205ac4b5062a000420d84150a7e03b4006807100da0c5c43280b518d1219603681e114ee07be2788eaa816b01bc0388865016a3bc404581ee90cb1bac0f084f1097e219479588e91dc912d618a81d71e7e39fc25a80ed1e06003474f807100da01bc7988ebb1dd21bdc474c09b03fa264225ac31503ae39fc79f8001083610547b288e900e201b45408a5d062e12d4293808b19ad23a60f0800d1e3228f44744a8180e201b479884ad1d7525960358964905313d41aa882894c7298c79d4a7980821b4497c44b980d63d0c0f0806d00de3ac468e8ee30a620c0c4528c7519ae244404684b9029a2d7218ac3150001075e0eb8a80929f0a4441d49478dde1bdc79a490d8dde39a2482c28503424dec44c4841844e088457d481f84362c1a0ebc1d70ed2000206ac6d101a90a163688e3483af075c26681d7050a000478c84c11eb1075e0eb890c8b7301ec07b450f823e09220ebc285000207840eb802d006a00cc28785131cd5143e0f280c505be3c6478b41d7903e16e4000805f010220dc94d81d709da39bc28741d780be020441b92b52536000405581e5018a0af416f893703ae00145a38f16903f16e440f80ab0002079494d890510824bcc27680c505be075a482cf19000121060f08e6a8b73013402780ab0b72207e41b89468b733cdc94d81d78d86075c02f86eb01024c3c41a937925fa25ac25b85b90fe21fcc7308231103d16e632f86eb0d86063424884e322b1143e28785131ea50a16000800d001e015c75f80751ce639b41428e931e6a00bc88480811e5a4de44b58b470b710a160068ebf00ea39cc0008e6d050a01cc02b86ed10823d3401780311d2a3a344a78ea31d1615cc99386c11d2e241475248418dda003402b800f0002020441a937912be25ac9c6884105f24c3c53c8b4727063ce2420c00d00ae1bb4040883512be09cc97e883700e6031c007807b0002075c7768e65261e12dc32f85b102a603e429a8b4710823d72142c00d00ae3cfc74f8f311ee600bc142494f9d3e3a347498ea7099a253a739c0010ed6332a737c6c30921255637b89549cdb003400784cd1cda131c7b24e6d899a13045a38f589cd314c49874d1d8de224fc13883031d6116e67988f350b723caa546c50b1139298e79682f71d6d20ee026883a81e3012c0784a3d947a3d924f3c06d0a1920ee36f82df04c51d563aa8219044228223aac9f304362af2388ca1d13be089c514450d81ce00321b5c00f00860032174c1e303ca1d52000c36b1ece0004007850d1eb620ec1748ebd00da01cc7408eeb099a132c7b88f6d0a561b5c1c593a51d424f9476b8f7913ce00bc2b280fd03163c8c34dc6cf06aa433a174c69b1e6620ec2868f5b0002003c1b58f670836103c20a8419018e1c44775806f1d0213342658f711eda14ac1c593a51dae3de44f38f2305d20dfc1aa8f41062e0bdc5318d1c93cf0e2c295841b081e279c17390d893cf106c207841905360b9c1bd915c8e232a3434d850d1eb60004007836b1ece022c4f3852b0e2238b637282a493cf0004546808b13cd2a36063869b1e66106c20a81e11e820c5c17b8e2d18a11a6e41d850d1eb6000402b836b1ece01c403b8e811dd613342658f711eda14ac36b86fd07164e947508ed71ef200bc0c5870d052228cc791450d83c21a6c28684c11d011436000806d00e201bc75e8f330dee3bac1b58f671e6614340768ea08a1b3c140fe809b13223d02000c001151a3dc41b58f670836078c20781e503c203b47408f0509e213647ad92bd009e14347394d7da4b64be2546c36b1ece2a3474081e1001a14ac7ad84c10d352a36076800086d7078478284f11cde3af42938e691afa39b4791840f0832078426284c31ee23db49c3838b1ef20dfc76b835518fe2a340fe836b00de3baa6bece6d0a6a188c31785151cde35f475080f70836103c0f280431ce70b8c0624e71a6364be2737cd7d1d42039c734ce691d0139b641d8e6d098e3a02736cd7d1d42013426284bb1ee23d6c14e832901864202734c4c71075399e29a80f69c5b07f47824d7d907635f474080ab1cd135f67168ebd015635f2716c5271cce3a0429a862f0c4602ac28d8e2d1eb6078478284f1210213147b84e2d89f212ec7164e698a6a18bc311851b09be134c7b88f5b0dae128400780009ccf01ec06380ab0a6a03c26bec06d0001353600780e4994b4eec2484c538436324a5eac07501c92cee67d8be50432317a53cc5251e7529de29f84bf1d6929d66808cd301a2316252ec4c51d7529664e182171435293647d84749463149c66b497f8a7214ca1c9c00d1cea279c7348075072625fc02b8e811cce0b2c59d8e731cea1bcc741497f872600344f38e6900ea39cc37b8e671cea015c0078a4d058e) (q (ReplayFast.packedGroup 6 0x3d4e22d8f529d030ce474050358cc2175481a41af910221b40d7526985460aa403892aaa4cb456446a5247808a04fa79cc1351e71490e136826b104946ee039817aa30b197c48f893b230714cc30985b4a2d3205c6264f4d86723d326abc4f71aad459e3368179042945863db85510ba605542da515da5aa020a8adc87b1ef13da67b483baa2b31b6c36a8770a21f05240d8510987ae276286cc66f24ed3dc637c8f70a1a71edc2a88a758cc229d21c8c391036d419632090649e873d0c67d50cf8c821094832c11b03e923ce0b588f286c7105c1b182e29dd73bac67d4f5d887609647ae5043802e00a409f504188761e843a487fe9feb3fd44405039886649a281ac55114e940a633593e6a0430ce41db4ff590da06d27bec75f25d53de64d187f89eef084403992569ed710ec7b54f758f4e0de27b9c7090d753dc637d88129edb105c1704f6b84b61b541bc4f698e0601d41434f678df620327b2c8d710e13d8e3a788109ec301bc0c04f5f879e2e3a7aec04305c13d6e03893ec9eb301c481c4f55821a0dfa7a9c17526393ae62308eb89e9f17549374f4d82f20eea7a5c14b07313d260a482109e8f205c6d4417782ee083a7a1cb3f079633c24b1c66f08c6258a7a0c66f25d64efc10892570e9e1ecc0a480c724c91cce3e188128e6310942118bfa8d271ccc34987309e7f04e41be4f3d849a073a75cc7670eca3ae279dc747039d0bae175861104093ce6129837c9e6f04d41bb4f358e864b62799c1c304213ca609c833b1e513cc611e8eba9e5f4a2c3a54f2d8c3a4c82758c2b508390bae0ed9251116a3ac41b3416582ca0baa795c7b3277d3ad61568eb482bb118c063815c9e53057c94845c582921712792c1e3067649aa791c259026a0df2790c23f06ed3c7e9af88af10ed3c5e1e68c1c9e2301dc1434f058cde497a781c6550c613bfe3d3837a9df71e9c1be4ef98cc64b92778c3d7079a2e02776c3cd19e13bae1eb8b3e9dd315444f34ee7888e112463b4ee5a83208424b1c96300ea0572770c14f03613b76055874a9daf0f346464def882e103420d8dee9dab2edc0aa8b2a9da7084493c81809da32e046ff814d19193b3619e87869d7f299453386ba9d7b190c3238c3c9d770cec0154eb9887649ac942833d0d753ade81d844f262d3ad69cf88709d630c141c681fe9d131f047444eab86323aac18e4defa50a37bc20e4ead889211146464ea3888e3a8a755c07527d93aa63b192ea9d4f0fd4752c24d05493a8e2228d7e9d430cf420e4e9f8d461a7c3e24e9d92e6225274dc41d250a0ad435d4e9980ee258a74bc25b039d129602784a49d2b00840c04e93a4b60922748c7830d753a3e03882829d1b028c15d435f86be1072745c66f08c6204a744c7bd0d753a1e40b8dbe9d0b052c0ff4e838e9e4baa740c45b083939fe126886506ed39ee15a871e9cf305248ad4e7782aa19841014e7588760934432837e9ce70954154422b856e08aa737c23f055139b612682a89cd70ac4171475d8eba1d8435d4a33807a28ca628cbd718a10e7625f839c9cd310bca1144fb80ba13ea28ec4cb0a391f9626587e49ccb10a49bf49938082459a0c6c6eb0319019e03389929cc701749934a318cb228c20ebc6cf03ad15ae046856a9cc314e49be4e35844a506a100c66104011a460188690929310ac81043a18876490a19bc039221d077601f938a80f3041c1d0406380c601e2081c1dd020508d611a83368eff1fc43bf41df8fe2252204ec1df013920760ef881c9297077c4a54b5d885e2d723a5c4330e95355e020916083db01ac0f64d1d887211ea27ac03f09e933660dd92a8824f01bc0934cd788624da2669c45525ad128e29886ef05fa128a63ac05521b1040614e810098d301548ae4c518cde4bac9df925f0dfe1f125ebc45527f12d763229428968f19148c39428966319a42fe8688958f18fc08d843303e92b1621e81390f460dea540c277268d29de333935a94eb4b741014a63882610241714a6189e2118c4744a5d8cc205341014a3da50211e2518c5cf24dd08ae22c822a93cf138c31e861a928f059c22d83b691d3495c2784865882e102c12682e290530c6418e809f23751d2e32381f68c5301d499c450d8e964b6225cc4610ec6203225ac663101e202c221874f21ae0812106c4630419100e2228321055a11d420383850609100636d88e6873b00d436186eb073a020c41b883525364bf424985d31a3d0e7637580350d8617ac2ef8ff509250e6e1ce83fd07350e4e8b4821086a7100c20088ee85bb1b7c16e826283df17cc2f885df1c79075e1aa8248832701cc07240b584323852000c1d703260e4c00080b51cfa07bc78c84bd1cf107be0c981ee83cb0fb4150419393ce02d4000841b082a07840f284b900e2022c044831703261224057876906a612d45308b3117ae085c6284193882a106c00080b503ca12e403883170116064c79e8eb91eaa3cbc29f82f714623d8a0c9c4150836000405a81e5097201c418b8089011601bc286853f1e723ad47958ee506a60bdc0c98b308a1b18a431680b50b86105420d83170986298c77385af19b112e600680ed1e320dae1b58f5509863d4a1b5c4bd09763d8a1a9cef9097a3bfa0f2c36b016a07841a9800d01da13c47558efb0a4e07921a9c41b0c52105431681e100e201bc0458089062e) (ReplayFast.packedGroup 6 0x8409f54c9885e07daa49c67129915246a48949295cf006400780c48bc3175c2f08ae6a9972d7469a4199825e0662a64c755143a089c4ef54c78b1e0deaa62c44914b9129628984a4a98752eca60cfc7097e3f72315c62b0c42167aa5cc2372971157684394168677157419d549b867a526aa5fc4d9240d3a060f08e80a5bb1d1496e4f23809e1682378c2f90de13a7674e872c86c710ec12c8f2306c60ddaa5ec42503ed52ee26684c1242552e611d82e2a96f18dc31a8e10a96b4ae428c54b38e4200020ccc561033152c644e849d1e3a1b841be54af8e124aaa9c7c6db271e1d32378c6f12711173e2e78b8b0bb638822e7c5e50b9e2e321b1c43b06c552b621e9407100952ae32985149e271a8c78943938e0634b41c9548f846e523aa54c4a1002a1aeaa53c5ed1c1152962f68e3ea94731945ae8bc4a943030401547d3867211741db433b86761f4aa4fc6a70d6a1d3206cc6df01b1066619d819881731a7c05c549d8c7218ec31b8c3ea9371e7499a549988224cd2a4bc79d06fd5256a10874c936f162c4db4e9b88763a6a679ccf30442089c5de54939436086c4f854918442089c4ee4cf399e6315aa47c239054152362278d84a91748942668fd098a7522c6298c22a91708841138bc899e7086c5ee4841887633ca40fc841103e210458f8225178921061148840903f087c40f54898dba1272252c6dd0949315662b83cd18a90d0622e87bd06810d962f88364a90f21f410143658bb2178c5d8435f86ca0d7a62dc33918b5521674f88d4966b2cd41e68b36a907105c206837ea90317642f18e20a8ff0cec097810aa8fb1b64843547b80e601d48105479816251de3c7915aa8eb18e431b8e16a8e749449724ebba50a3aec20e51b785fa0bdc8db51d986064762a38c6ab0d3e1e9a7bac237047a3dd2695c24d1a553dd635c86a71ee951be3c7872b24d551b680382cd22d551ae2228396a8cf17c4a3354698bda178c70354678bc62e2a77fd2791dfd3a5600c8e94873f1cac218839ea8cb1adc35687c4a8c74f7473b42ff889e076c17f54618cc20554103545f8d6e1a943d6545d812a03da84fc44f14b9403680681e7213d08560f081070429516e636821716a1516632892e1100150ae3ca942aa893177c76ac14d2502297217fd25111ae0d9c0ff82ff07293b4676a8ed0a8771134a1d54358dc61ea2a11c4a10b414b3e96794231bb94b3e3c89448920b00d448248938106224c97c4107820e1072863c7f7218d3b569678ed4a75f33c467283c519f50ebe9d78ddc820f0ebc08347938f2650d46df5457837e0842a2ac66b10213a4693b8e910c61514e99e880e8687046c6ea4107820e0d0aa28cdd516ea17546ec544f87d6094c04982a086871e141a1544d866210ac0ec82ad08960c2485f88b71172183c43988ab11b607e4167834f0731512e19892e9889a4ba244dc42b0c82226a772c1d903b62f42188c16106210d263368ee4868f07641a3834903f14eee08c93baa8931e3c6ea41af835e080aa23c331285550d62329434a88b10841ad544385820d5a7bfcf7f286d3ee67db84c91f7151061778394a87f15442458576a87b047c633543b9102236c7a55439855a10a44244f4b86620f1c7a55437885a1fe21a6c8cd06b50b464558849069a0b42a1ac79307ae2dd2a19c43f083950c6092907c9ee71c2c7b9542f902e3772a16c119027a41baa15c42b273e4caaa14c3c70731508e3ca8e5c92f7112c4bd4ee18bbe3b82a0ed293129121e64a4844b066221e2993c42b02324c9c4a4541b88564cac949932ea5f730ac5c792fb023243041dcc3b920e1459ea0d91671b7d506e1e983c91bd10ee69b687b086830d041dc53ff86620d629fec79122b54fc61e383568a1b10fc28653d58f121fe29e7c48b0b014eee08f8c44a75f0f1470053ad849e024c154430787fe0cbc18353a58f121ffa9cfc12526394e4e19f83baa21f1734887538d8e861ff29c5c1490f6623fa9bfc14d03614df61618366a6f74f3c42f479387a60f545c7473388ba1cca3c6c78d0f261a729b4c1250f2a0d6a8b3c3cd1b6540ae22d916686930d3c1a4902b059d0d1e2148346a6c7233c42f4ad980d64e4c0f64a8195b221d2188c33f1501028e18880a2a6c30f8423f434790e221dc1b388af068d0c1e1dc8269060d0d1e1ff8347059d044e0898121104d3da615f8406928f50040b38f69128d4d6e19f841ca6af0b8c02693478db2099299cc6d9039d4cbe09293d4a65710ac320812503e939de2268e76a1bf015486f532790ea233c1ab5321829e3692974c1550cc20e649748202a63b4a4c1ad515b8c8e10cc8ad874a933701344cd531b890e120c2cd5317a7ba2d7297dcc9b171e052c6f452f3887a3cd2978c42305a53cde1298f36a5bb10f43d1865110093bc677892dc9ebf3d7c2f985eb1c713d7e5d985e717353bc67788f5ea5bb3bc46f44855a56a215296ac44508e94b4e36c86d506f94b3e0a7814b197d1ac635886a90f894af69f3880d0cd61c0c3e252b18e060a9a957c23b04720c62956c37724f2098a954c279063505d60ba817100554a86025804d06f91c6e40b8bba8147028c38d52958bd639624c3c7b7130d4a2e2ac8f190b454a064408ad990da06c256bcad715b200aa93cc3770dc60dea937c917126613fc3098576a4d710c416993570ff1)))) (q (q (ReplayFast.packedGroup 6 0x213c37a80b323560b149f6828703720e0c17680d321d9056e356801f0906484c8c790192292417c020809b058e056c92d88952366213c46293ed050e02cca0082ed0646283a671d18f059248d2577c2c720352b865709207097e4892570c4c50976484a4cac6ad0d4a1c323a9d2290976485a2cbc4830ea625bc35286ad0e1a2b84241875312de2654577801f002e1db46be85971cfa0a6c3ab8ce308de130402f91ab0de2485a62ec2f92711165e3a984c109061d4c4b78c5d052a338c2cb8aef1afa11bc019876f15c2485436582c91e2a092262ec75300662bbc241896f1afa1db43b78ae10982017c8d5921518ba485a2cbc34515de120c3a9896f1afa1dbc570846f06a20d3c26086a50d6e120c90c90a7242a1eb42cb87a905924f44401843f14ad39f657087530906537a6becae10ea6120c680c4c12389338e5708753090613048f34c5d8d960b246be893e95c3132c3a9496f899652ea3a9caef19c612142438ae10ea639f43b785ed0bba179c5788aeb0ca2200c207866b0c611d4e57087f509062bbc35686a5003e005c62e8fc71a021dbc3b6870d1fbe3edc7f086ef0e1e1d4c7e0846f12de3eac3ab8fb105f201ac9c4496f8d9201041648e9d29fd1d4e38784831f8e1b2414a829b1f623eac3a982c912de1cb273ec483198f12f42648fc895c3338c6638af9102e2af45708e7d094e2bc273ec48315de338c33592df0eda34042f987e913b25384738c3ed1491331e35686a5198e1c342f68d009a17129c5584cc78bda2bbc2a584830d4a1adc2438fc71a021dbc3b68cc70f5253742f0881b0b362b0430e92de998f205440d869515812cee21a847a95df2cec6634a9b95de1e5454d4d018906530256ec4a715c11786577848b15b917462f08af10ba22baa671cce30a9a2cea671c54d198f120c6638fc709763f42663c4c7090613049034c5d8906265473e4be388be495a5efc64b281d2f6608d90749677132c24184bd09863f12599c33908764d0251fc64f2635284e43a89350af12606231897892a3199c93b44958aea1252449c6cb112516ce8ed85b321c9243e3b781ce8fab018c34b872e8f93047c08c8be284c7338c5ec811b1665055e03883ac81b3016c59d40678dd6011c6a08067098a481c07680eb2022471489c905302ae46ac3e491e708da1f5406c825f04c6485434f82cb1eb60abc66347c980e2414c89c86c70f9243b4487921b0b8e07f462e47d5808e01c404b9053227247141e1846d0faa43b448781fd18ae10dc78d81e91d1d1f564a887d52435055e04d804705ee1bd44c888a103fa23148768a130d8e48548f393c108da055a033cd41008e08dc4c09207147e342c03680e7012e404489c84f103f6036c0b28d01005643b429280fb242e0c048d5806723ce0eb41628bde9a1726049038d411a16414a6a0d1c50532479c14791ab1a82131490380eb2272414c23691649a830a644c091e7238a44e4236920708fe1a343408e0a93031bac07680eb2022471489c90530136260414791ab09e207ec4c84981a38a03b480880eb20a6350490b809b0dd6011c829913909e207ec4c891ab0e0201c47ad809702ce2602679c05f006639c259dc033032a020a3a9c9770dde0be43a9492b8cd21a2233dc4f9125500ee364803a8b5f33cc59d9149098a45022d6d0c50cf6430a2b8c5af0b5a432a2b6c57120e615b483e45718ae215bc89e4c5d8b663172a86c6cb29fd33ce67984c3098a11aa679ccf303fa4164264905699e743cc26490f09677130c26491428d0f1924343475599e62cea388c7550e21542e362818c9cc71bdc2638e628927010424955018c9a5402a84cc7501862272a83c5350ef5215e3768856a08f0174823539180ca149c9c8403b8076541a597c551165e319aa73c05f006206840414ad984662b62a63c591298d4c0e36184d92795215e383885729cd244e489883f29cd2dee9818b7b079a2e12a83c4fd092149b626c926c934b207c4d29505aa0a087410b8c2aaa0b326c1118bd0aa071b7c3bd4ca589ee1b246528544a4b71bdc031925b14f1540621c8800a9ff0b2497c54fd897e1324808500185924002a7dcf1514f153e697c8f159e2a0cb2a7bc6f90e020a92078c04501e153d62248421066211d417f88f8a9e7046c5409064a9e319a422a8210a9df052c97283c7250153b601a86c90925092e01e86cf0495224e164889293370db44cd45a580de01142d24419883210541db54eb80c612a442788a0a62701ac17c893f26260c92a74c0330101539e02e8080a65b1bdc996483b853a20ea757c4fd00763abc9eb497d92fa128aa72c4bd23c9538e25e8fb2a9c312f47de54df898245f27f5c64708663faaa6ecfdf0fee3f8aa6dc1f329b32494341434988aa0d2292ac6490bee4952a6bd03927ba080aa6ac94927ba2972a69c4391e695346230880ca99f034486b54c5885607d28b0c66122c10e7602f839c8a3b00cc28e5461843a531299dc44d28c10c461f283109e730fac79c4ebd8c723af2598c6491661075e01e81d6a55f10dc99d4e35885638d2677c41b00021c8420782e6880722f42014829a55e20a25dec14919dd0b9603982e4968f10bc5a34b17962e277c11289ac962f086c10f89a895fb2bf458b822517795336a6680c4a3b33f1c2688fdc95fb086c10f8afca36f46dc8ec91a0a99b) (q (ReplayFast.packedGroup 6 0x2c42418ff709162b2a507d32b13c749fc2bd47978f2e41f22e4c56d0b9126b6156885581a23ada2b6c0b3141111be2b69074816711fc2378029002e02cc09e81c90ba102ce23f846f152e215455183311ce202ca42ac3e11491121635286b70f521eb4328874527a102ce23f83c308de2a5c215816f016621541ad40b3919e2674469882f13b202cc2378a9702de21544d684852072252457c863327a126b6059846f152e10ac390874515f2191c3fc40b388fe0f0c0598a7d08de2a5c21581d902de1a94014801714ce099c1568a4907da0f8409e8aa30662112c4d6885506b6232c4698367105e183c76482c703f1215624184870f121e443ca8af910aa2baa4d6cec326c60d5a059c45308de1a9400b923f08fe11f45338267081a10e457c89ad1d5202ca4d6c4530d5a0fb41f187631d5502ce2378a9702de00a400b813d016641ac83782c705924ff2495c76306391666072945c88df1a54524416f82de27645248a0902322a5c34a8abd02de043423788590b311d4e21e84350b93172457c416f8ba21d4c0b787111256070c9d449a98d5a1adc4cac7c51323118c9fc492b82de1d4c0868711157a24ac1e68aa31492059c04a81cc925704344c8892b039926460b785d10ea61c4435686b7090607040b3816915461f1457887b71f8647b42608aca90b3120c24387a310ab19442d1416f8ea62af42e8810d10b224ac0e68acb1256120c42a83d3079a2a5c551833902de17fc562859892570254524485990b22a5c1f58a4890b317440e58acb10b217e449583e5149126262608fa290b30d1435286b715d61eb43ca885892572a8c35686b709062bc43e287b71f4e2286260913e90b3120c7d284c1227921567cd84c122591fa619883c90f6e4ba23a9ce7108fd17460328aca8b93205c55e4599902e2be21d0c865074111ae3c7846a8b2f034c50e822313591216059848513b2088c9578abc890b089c11292af138911de4fb8ac30162296a237caeb02362762235c79115210dae112811b29b50c9629c8ab0848f019455441fd890a120c9fb40d381a6271410b89f281a7087410c89a880cf1934242848700cd02be49584f080cf0784033406581a6153403285ed015e2b7457840af80ca02bc2f685f313b102be0578065099212f406985970d5a1a942418bd701d603b404a870d2276415480985ed145207f487781b91412079c854415b88aa1662057c0af00ca056c0578065048e19242f38ab4848f02bc34486651a162ae20adc5ed1579034e032815b097a034a0adc0650906130c2cb8995053e1fa4a7240d7853e1c32057c065090602bc06b815b048e12f4162c2c508e211cc8de42c5a25a11bc88f42478b2e007c1d680170d8e019435686a509064dd4843854d0b42171c2e840d780ca165c06b829f02b712f424184c9238e11cc89d40d780ca035c24184bd237a11cc89640d788de11c424184bd223d02be03284bd090601942cb80d301ae02bc00b801f0b2e019435686a509061b1c1d69375210e171c2d0868d0ba1035e0698483053e02be057846f0986470a069c4830992130c90440af8906130ca7240658b2e120c057806515c20a7c0ad80d708de120c0328ae1015e091c2cb829f01ae0a74069815b06d60b143ee921908d60c943fd843f242a0b2452b446b8d4a1adc56087a7102a2af43248950864b0b142418065048e481c79a8aad0a7a480c55e42c5815e165c241806515c20a7c23f4271858e456a123c4bb00ca091c9138597015e120c5708297235e1bdc035829f01ae056c3b48a4f0ea5091e0328597015e120c57084bb053e035c14e80d302b60b241918895118a4504236832c81af479c25d91ee80cb02bc2cb848300ca035c14e8297053e091c13891e7234a47ec8ba82c501d64132138c247015e165c06b829d064a01ac37b827108de1db462e919284e3091c23783250dee01ac06b80650eda09c462e923a84e3035c3b68325048e165c24182c92626485c1628270864b091c2cb80af01ae0a5c14e8065090646ac8af91b505921724191427181d64182123c0af0b2e035c14b91a100d61bdc123889112be09c4176801f004a1db48db92eb01ca4122123c0af0b2e035c14e916b00ca475c12380ed200d0c8e1648a78858b0b2492d40d780ca0c8c91a80d720be120c90980af0b2e11ac8d980ed058a406416586f700c6228446282f724b60c948c7846f053247e2235c483242602bc2cb8293051e47e48ea918f08de338ca7d4323890612fc05785970dd6035c829846b08ee46ac149832288ef120c8e282f72792018a235c4bf0906165c0578065242a35048be82c90589035e075859680cf19a431840658b2e03b42cb848301d61dbc3b582c508d612fca7e8067242e414c8be8065013614c417e83a310aa035a235d019246e452482f847300ca026c29882fd01ae0cac42c88c686471f9c8f340b3962e11da057c6ad0d4a1c340598597090602bc0339212815f165c00b801f09062b8407580ed01661a9435680af13120c8c04b84bf2366406437b905f013645244f1899103ce11ac0dc90b28647120c19140b3890602cc191c995058b475425f91c482b7473425d91c481671ab4352870d0165034e241918d000902ce00b801f0b2e025c0c386ad09062b8407680eb02b612fca7e917d2272414c01c809b058e0e8c448889512be) (ReplayFast.packedGroup 6 0x180a4ecd2ef0c012736408880b08ba51924e2c0b31562205c57249a988ba20424a8c43303f124ae33792de8d6710bc83246ad80f210722e8c45710190c9607380670a4a149c81740b3864a019603280b28adb1b2475744838e9a1dca192c0670a0d03ce228929e80cf019405980670a8e2f7c32587210ad9019e1928067206603cc03386b30d4a005c01280c50e9a120a2aec78f203d120e35686a501f211fc06b877a864b01942a680b281e74e6c033c0650166480c03380f313f2190456985f715aa2b0c2538ad081e7019c03280b32406191431e89ff0bee280c4fb84a713f5019e19289f3155a0194059801f004a15343b18a731562120c0338a1d01ca40ec43f88730aba4d445608edd01e9019e33389f32406173435286b701e6118c03385d10c92084456089c520862ad40a48433023653cc3d387dd20f9120e55884e300ca02cc333876313e6076490193e111d62b0432487ef156a120c50e8463277e174410887b3138a05242de8ab90cbe15442f0c8431e9d120e55a93e115822ac453986670d4a007c35b802503f603440728a610f4e14dc3c7905a864b0194059920312a24d4424185fb102e0c92241c0650166199c2a692030906034c475846312564efa241c95100ca02cc9a892030d4a1adc24189a920861e9c30188a70bc227341fa83f11cea1da489d87d92279273624182c493530194059895b8a9a25824a8c0650166199c3b1854d2406007c00b8025018a03d400680e512a2118c9df85d11257192410889258b7a180a3a9c0e501ed178640b85e1159d0dae2f2836a8b93038c5f1459782363fb22b6c00112a111ae2358a9a8abb27cc52b8b5d1559034e069859713bd121e31d824688ef5364995446f899a3f121d6d06502360e42192caf515ca129c56741fd88c224aa032c81b00c903ce0f090d880cb07f422b929f0aba1a9435b87a9090e07ec0fe845701e6152c00f80170906009423f90cd018a0c949ed87d714921d8c07280ef03960eb403285a1159227dc2788a89024a11ba192c1fd276a103c079854b08ae005c01290cd018a121c0fd8671162e0c94335856d0c0a019423b8ff8864b121c0fd855d01e6152c0fe85c9064a19c496f93e924ee1d3c4ad8654890f157407981fd08ae1a9400f80170d6e11fc866929f04ce27343378ea925d64efc6288a09072609bc3b683f3090b03ac1524247844a2492079c1fd08ae4a7c0fe824701e619c430389d8848f115c00f86b7004a4f6c524847f253e31443b180e501ee072c4ec40f383fa115c35986ad0d4a007c35b8025048e03cc9ed87d7149211fc8669287253e1c343b187a90ef603943a680f7039628fa079c1fd0ce21a94014801f002e1adc2418487004a03cc2ae813d0b46167424287a929a6031400692770cd618122aecc4f03f903ce0fe8457048e2c5c51683250ce21a94014801f002e009430e86330ca2193c96f93e9101e1d3c072895b086a0abc23d817b28ca0f9c91e855d0b9a025c3bd868301e61c844ab89590156494448b87531446398450f4753945a1d4c9728a3892b72c5c51686a50052005c35b8483027a1ea42d085cd0d06255c4ac925110e627343a9895b25ca113c81d8a9f14ba229c56f495b93d638d4536424788ae1acc3528017004a07844c090d90cde4abc504847f253e193c062874d01f21deca2b829f07e507f652d8a1d13e60c945588a79048e1734231866f0cb6205456081fd25d64efc556874f09c609bc0638533105a256c3418225042227140b389a894b7296c53cc6390c6e2b040fe8aac94b7091c55885cd14f219ac52d4a7983f62ac432d832527d229cca498a6790fa40ea52dcaa9094e2ae2527c40d08f5292622b92df101a19aca324a2d8cb6197451149258d06249471a487d90fa1a0a4ecc06513b1282622e866f04224efc1d4847e9377113ca6a4325864a07f44dd853b03fa276640a8ace93ab053ca7949cd902a28b2192c32515a214ec5614325864a115c29c89cc939f04640d849cda53e26ee40a8ae4864b0c94556497f8156532242cc4e301a225fa3a9c65d139a26ec4e78711a076138c068853921ad172631d863713f115b62f885d913a902ce059856d157902ce2e480b30cde282411189d90ba3497c4d493be8b93119438880b282df19043ca9272816702cc50480170052009400f85c903fa2b5c2e88483090e17a453380c501622b2c0b7865125de04f42d1416f82de00a400b848315d604fc2458fee8bd310fc3a287fe816728240598abd02de109400b8029004a007c2e481fd15ae19140fa8875126a17444ec878910b21d4c3288aeb159617a49e74859941202cc55e85d122111d4e50480b3157a1d4c0b78425002e00a4012801f0b9207f456b864503ea21cc47d86b30d5a1a9435b847510b229f41908ebf145310fc8a94859941202cc55e875302de109400b8029004a007c2e481fd15ae19140fa887124a217444ec93e91d5219ac5148a5d15e11d4e223844914fa3aa451445d18b9217440fec54b0ca607f22e8c16f0052005c3a98a970ba22baca2f81450f2a41f22e8c5d10bf22bc456e8aca8ea717243a98a4915d604e442c4a49941205bc0598abd084a005c0148025003e2b5c32281f510ea24d42e885cd0b921acc35686a50d6e292475f87451596122c9d285809493282400b8029004a007c56b82bd018a))) (q (ReplayFast.packedGroup 6 0x42348b1949f22ca152c822800501ce0d2c3d742bf93ca29a47578a530c8e0cc43c88f7e83d71ad43538015004607ac75b8355057e0b1c3cb84d10e9a271e0628ff089a3085c11285e515f21e4451542bf8fb2424a0f5c24104861a9c35c87a900024a1420f823903d6425c8f091a323ba527c37684ed0a96474415f91c91e3240241a5c4c503ce27d215fc4d1222507ae35386b90f5208e400a823b00460afc16387af01da039c062831713fa0d2c4e389a713b626fc4dc81d903d61fbc22588f51ef127f685b908f22ca409a4e3c6af003a009c35c8119023e06244f789fd0c9e1dec945818114021f1488047afa03e3fcc80e949f0a9640542628ac1138d09c621a86a70d7208dc3d78a8713c228d45258a2f0f521e441384a87886a1a9c35c847f150e1ea47984a8780f610d420f84650d4e005401386b9046e0f0c14f83ed07c24cc43d48abd153229444de8a83150e17cc1d68a8f04e239d43a5887510da06d40a788150fb22a4c54a85f7229139d611b8e75293e152c79782c7224213148924f2fa6460012138d12904e2445255ec6a70d721ea411b8abd1e5e44a483e911502320b1c8ad89da9e5f08e411b8eb7023241bc836906b20ee0b1c7f6916501ce408a55eceaf20fa1f6483b47af886a11943538239002a009c35c82370f5e294451789e505420a940f293310f522af44d947af886a107c3538239002a009c35c82370f5e0a8415281e507c24cc43d48f311e9e3cba798c9ed14161e4440a9151140e4e8ca4f4f2f88ca3dcc7978f309ee7276c55e8a989e9f08dc0558e750ede03e2798c64708ca1abc35c87f91d6e2af43c78815151e2a5457086990f892af611c82371f320464837906d20f201743b486f120f51ebe21a841f13c228d452586470f5e21ec4d18791286d1ebe525864703ee2d740558a410a9603e20f2c239046e07923cbc7911415179654a879115ed06ae2f28abc822352440888a06833f067c4de41a9835208a411289f08353281c1118aba833f04944d341838306067c0d481ab1f0d060e0c18fc1033a3e2a0c1c183033642720a1c9c3157e2a143538015004e1ae43d781430f2e2aca78dc11913f91e5e08f87969e2b0254a474f07888a111c5374edda63a40e24eac78906b517562ea89d49d93046c08f89ec95bb19840a68adc9d87130426390a4949b21245264ebb9d760f1c1e289c29d7726f41e58a849d7329443c88a689d6f26f43c889da9d5f29444d9811913c93a7633393e89d3728d4747c79114953a265258817147539f640d8a469ceb39d488882c7224d39d616682cb220939c6505881713e137be54c879515d935f620483b69aaf1e3c5474d419036205455f4d2f866250a2685c7351a16204430e86271006103438f4d0b8812104c40186210e3d338e53e92c898cf1efc56f4813878a511a3d1c763102519f63d1867c97c7115494f4bdf82aa0f243db844d24c52f662e990d2841f0064007820e962f1fbc31f88c895f319a455c4ad395a621c2107c66902ca037c1074af58daa2352287c50f101d2bc606d801695d71efc3dd86ba926b319c49a8a5c88d70ac49518317250611ac1704ae58bd60f5ca794ae18cce115c4074adf8cd6202a56ec21d08922b5e940820293c7278c0fa4ad5887a2002569d25120752b46333864d101e143c4084acfa99e40ea507c641024a283a565c14d206924d649a888086db31a463a836d054d2b2637d87850d75244e37b89131a3d2b1616580b69587027c025801695832a1c08c89f48a1f1bfc4018715028d100620087150f321d32249c03d25364ad42878492957b08945ec4ab98c962ad62a4868a956305840b585c886e31974a43868285b7013416d83712441150e62d87c4802f005c2a14349802e0d22556c01729512aa600b8e9a9547005ca564a9f802e3cc254dc0171d752a5e00b945882eb005c0ba4165802e0592548c0171d712a2600b8dee94fb005c7444a79802e4d9a414c0171051100600b840094e7005c9b2475d802e1d72536c0172831296e00b92a494af005ca044a49802e509251fc017280d28e600b933e85cb005c1724a2d802e4cca511c01725c1183600b860c828f005c0a346bb802e1aea015c0170055287e2698d56943b0a6ca3e4a0380a21d5a4ffd4050c0527ee024849e87773ea41dd828293f3005ca478f7293ef01c414b92be93e71bf414b8f5a866f0cdc98c92cc93d70174a74406580ca516c5fd49cda87223ea4e2c6eb206d239e2638cf2805f00bc8234853a7be46746e3459b8ab217dc2cd41f3823607ca3e4c43301624ec235bc417081a0dda352c2c710a5173e0698f0717f6086463645c9802e02f4a5040f181e204f2131c7c904c508c62e7823088d7005c36f88e6800734bc001930e864b004c9b542319c46389c2ea8b8e816b314c65780b51879034e069821b04422fba069cbbf044e3192032c065177e089458c40658436087c57f404184621b440208824802f005c03240b38a6e019e245920e802f480c00b85fb00ce199c4e6402981c6117c95140258cda172200fc6671015005e03280170cce153400f80f6802f005c333801f80ce007c01293e925d6039200bc54d01ea005c059806725d6034a00bc017003e025c033854d0ef20a7414f86a500521adc4ef91730cca1a2c32687a7138a04fc1be832508d645124efd20312c2) (q (ReplayFast.packedGroup 6 0x2a949d38445066239e2187c85508122b6c322823904761124a6a866113b626fc4389251040a031c187831701a229fa4dfcadb0c8a1094353801503ea4cac0868aed0bfa508a42acadb07a6134451584490fd22a9422e928510aa29a44f28b4690ab52cca5c420395e6272c42a843b09a228ac2248661274626fc438925128c239dc10189db154a05244e349bf95b61914212823b046e07dc05582e090ab29a44e589ed13b6279474e8a7f088e0ab44f78e9d14fe199c1e183cd137e2a94204908310220c3c515874f10a927be5a393a315b527b653489e515e6272c21283d71d3a29fc2238475168e23e456d925128c22be451549e586423a7453f49d3844608644d589d18cd208424dfc23d046e26fa4e5c8171415271e11c823d046e0f7c8108409137f0ddc09c8f74937b06a44d3822713ad18b622284470c5a117c5374993858e264a4d9c81b14c926be190847489a3078426848e982aa2f622f2c9b3134e118479a85e48f5f29941908a7a8f2f194c9c6462d8892111450c45e5939626e42ebc321168d16ce3b482a48b5f177c56e459f8bd653ca22fc2390476117c4f2451593b6177c57944d188c64a121a5c81b102e2bda0cfc34b033e27421a5cec91e362a3a187c81715c50afe23a881b1d4507ae2de860483cb3aec5418a9d07a226fa06bd17923820b2490040c988ae005411d801d047a008c0648439083a0004006872125b20312064c6a70d7207ac0f2847f061e0afc21a80c90f521abc35382370696179407680d70e421dea1a5c7af1d6e09c43fb82371532282c3cb81190c92134410b8a2b19a619a4075868a8193079423f82bf086a1ebc18781eb0d6a1abc35386b903960fb43d4834b04e216840648aac86971a9c35c87a90e421abc11b85e501da1c343bd40c9857e10d435386b908fe1ea41f681e5061e07ac11b80c901da0d2a064c6a70396005434680c90c9e4f92064c3ed0d4e1ae43d483e3039606fc3d7823701920d2e74d85e481931abc9f586a7002a1ae411b80e70bea4f942cf86250ab21f1406482c9148a16cc2b888e90b5e175c51342bf861e11fc0f281eb0e421a9c00a823b003a1ae411e8023083a18b4311862f001a0314076851506961ebc3d482bf0396001c9f242bf846e26f435386b90f521ebc00e81e1004e0afc4e3817b135e3ada4e3c3e113e926f677782c91de526be4d782c91d82062476f49af9d8e0624771434b802a00741f383e9012d0c3e23f823b003a009c11e834b07d20abc21a89b314a610740f08a5f142205ec187434b88fe07940f587210d4e1ae43d48eb90f5e28bc14f83ed0ef63abc83e854d06951ebe00a8027038a04f23cbc2371532282c3788af68ea70f5408c90a28de3046411284d08bcb179416682cb22dd179680282c9201107960f5847d08fe10d40f28a4b145e1cac52088152746291a0f2c6a7002a009c35c81e507c24cc43d48465046e17943788eaf0ea644a416491148ea7005411b80230f2e3eb48b7819b0596276c80288150ea603123cbc01500460b341648fbb2012066c06289db102a1d4e9d189d68de3423484b8f8f0d960b2401994f88bcb007401382371d723adc3fb8a9914161e5408c8aed09a227f410b8af714561a640c094f089a341bc164906a857f009c00a813d046e3d1476d8f2705923aba138cdef0f22355a0f5c001250a07ac1388435083e0afc0f28a3503ca278474784d08abb1d8c18c44d188fe0f8c0f283c3149628dc32383310ff2265c4ce88d7119e4cbc52184d1141a086c5ef8a470d322912268c6b918a10afe138847f086a1ad43538015004e1ae409e85e50f520afc4f689a70f2e27841f084d115f21d3485d819b1fd113464f789a7003a009c0bd89dd02963e5c0cd9068857f10d42f28027002a04f4138847f0786107c2328239003a08dc3d782a507c21bc42ae82bf09a2276c75b89bf0c8e1fe41988997133a235c467932f13a21a640c089d329e22f7c4d544d1847208ec00e802309a2527c3b787690c960c64a05875289a3046435386b90f52005401190bb212a134416389c68abb1a9c35c87a9004e005409e86b5003a008c54c8a51137a085c50b94f115f206043a680c515164954058855d151d1bc60138015027a1ad4353823700461bc410b89af142e294457c874d018a2a2c05890028de308e411b82a50d4e1ae43d48eb722c6466c7d6916f00ba1da4378919e935f1a9c35c87a9046e0464846908b09a2527a3d7c435146a292c51787af135d17962f2827093cb038c18b45e588fe0f0c21a841f14020f844f28a9513ae17945038af71542046432383311efd280652389e1044a26ba4feceb7044a1e5a0f5c6af0d4e11fc06b81ea93cb279411288151415279640a89da869728044f241eb80024a1421a841f08fe07ac4fe834a9403299411289b293fb0f0c35a86af0d4e1ae43d489f5038a06fc0e593db13c2292c51b864706621e443fc8997133a235c467932f1486168455680070c4a15641088a4517be28324fac015003a025a3d7c2170232191c3c88a0d0f922be4520434b886a28d20f5c001250a10d4138847f0786119435a86a7002a009c04a83e1266207ac4f689bd042e089450b8a9519a62be4075874d0ef507ae35386b90f520004942841f0d6a08dc15f81eb06963adc3cb84d102321d34845434b847208dc8cd919722de) (ReplayFast.packedGroup 6 0x61602b914f221644d43759037099209ca087c057229e000c76291168137000c88b800b2236015c8a7907f007a021417e91550e020bb436286dd1e323ff404d83a3058e26f444c84ed26f212840078049050e4aac7d382a90d220e9486540858d4a3ff478c806100c754341648bda8007015c8a7907f0dca000c01b80311ffa3e9c031911b0dea22944888a350a5e451a031c0c70109000e06380031f4e018c042c28f113a54242a580f480c7000c7d386e500ae453c88d86f5113e22944268911146a451c29f889d0a5e01842768ffd01362b12001c057229e41fc03181a1031644d4865800322da446a001c3a5051a01dc14193ed05da1b9c38084cd000614c48aa407d8fd64532031c059106a4bf444e8d39146a0184285914680af44ac02b903120fe018c8a3852b1ffa00dc042911b021e227403e9116821f14ac7fe809b09da142c0308ac5109625dc2518038810b14ac7fe86f70016445c546889d00c213b416594ea80c7015c29a80630dae399c14b938080c744ac88d800b222e03dc07a829d2a11015e83f806300e601b403a90cb1f4e446c1c09117225600c407e818b00ae003c95c8565010a44d414d93eb268e1be41a291550256228c49f40858062398c087914680c7021488b8185229a4ae42c7915700c60a6c3ee9134821f06b4087803880c7021488b805522563c3493e911b00d60ca415e93ab00c506168958085222e12ac7d38f0d24fa446c83f81a3006201742e68f0b1e1e24b40d384cb2196169c2d585a9010620d44af898322aa06143b69146830b0174041883525fa43544af940d070607b4176818504160824177823300aa031c29a85210cf60a6c0ea818101f603e48ae80ab0a12207447e863311dd19ee1949347087603e406d82d7153512ae786927d22360a74075912b228e130c4b293ab22a9021683f8381223644ac25591470a563ff403ec2c7007a4fcc7d3805f010a0a5489a81ad00f912ae1c0911b0a6a44ac9f98fa701f23c6403086cb0592239a0d6c1ad034245341c5907e8703002c8954273a29a4e1c3f0915682b303ac8a340b79ffa3c6403040398eda4552005c06b02b200e40058fa7098e13048a3913f0a563ff4163876d00c71bcc8aa400b8072002c89f84bb0955002e01c81590dee01ac02490810dae4f94276856514be451c261914d270e0e2c8ab907f007a075c448889512be213c03182732062039c0368ffd058e02dc005869b030e025c14f930080730e047d3803909550e060ac806b0cf6451c1c08ffd02a21b2c52980610ed2455233dc03302b220848aa89eb106e4ad4532438180660e0441a92cb0cf50e0637b895f00c619ea0acd14f0d8a1a4c0ac8fa70066215a0acd14f0d261bdc01c914702b20e02349d14f099a13147d384ab94be451a1c0d14f0702133452f8fa687033ff403583811f4e12ac4af89550cf703a481844ab806612aa1c0c6c50dee0e04256c95f01ce1bd481840398dee12b48188039229e05642a24039895a40c401c854581ce3ff201cc82122aa19ec163913f210213b401c889512e62314497832d0a8a1da403088190d2500e601c8a65aa1a1da40304a5f8dee03b40758ffd20620b1c01c806329d6496c44f84ed227e4ad48408937229d25964108965228e03ac8184a598b8e15c46824a5393d64c944c14a5189be3ffa482c7e122691fae3f59134866f0cdc4828ffd158641fa30dc64309c6186a525c6d50da61ff2523c013001e0602522c1e3147233ba235d0df0a310c5e22c82b1062e09f421f846b1472078c9ad446b887e11641588cef258a11aa33ec5f90cf923a622688e883e719040f947c98c8a1f220b7c12502dd125601f8494948701749664a41847a2b223d1c4610f4528de11190ce8b3719242cd41578526055a51ac4c5272128be36a934a84970d541254a2b88262a22513c44b1e810b4621482d0868f10bc1a34a198466490a47ecf771da5100e47e8402860f0ff41834a1788c24af2508c26917790d8e09a8362930f0f3c4c34a0d879e3b82505c433265d054601c8150940311347a549fd87d63cda4fac66b15d6203a4f7c66b13db10e422b850f8a1e4b7a4f2d3a715e209ba4f0c45f10a9157621f855c93bb030c79d49bd80723b6497c49a793e22a1400a8027285a270a42ac9bd10aa269a4edca3b13c2086450649a793ba08744d349bd94b227c20d4c9bd0352270a4e9c64d081e52cc40149cb878a0cc4a22455d8e8a52e211dc239047615724e3c23d046e50524dfca9d089629c24d5c4250c8a07d20f2c1e515091576230855c875b29c422f9490840710ec1bb41e5833e2a5440c8a98833f119410189ab075a229c0f283f1033d0eb611e86a70406480c35c85f70f4e26ac0138015027e08dc1bf8409138e0f0c9f285cd0cca272c21289bf101e16f42a689d3102e276c566811b1d860eb24e3c6a7002a009c35c8237027e3bea0cfc6a7002a009c35c87a9027a4954138819e937f205c57649ab840625162fd92028407205c1014855844608644d5419f833e428a28ac23d046e2512101c9cb0d5e1ae410182230432276c5159083061f1f149df4203a7461a9c35c82030f522a644e58adb0c8a0c3c4a489bf13b50c3e4e58af304062a6435386b90f520c3c515885508120f4c333887110ea235c43689c713b6145408c8f490361271e54c83d32106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ff200bc00922360174001913f006a3c2c787800b222e00e400b889f114a4a6c9bc891109f6020c8a681870342065483f90cb020a04a48ab932d21aa1b3432f84912796138c31e85670bc100e600188a0802f002488d805d000644fc01a90dd0012446c02e8003227e00d49868009223650341c281ed129a002c88b932d21aa005c030876922aa260c89540178cbe0174001913f006a08cc7858f0f0d9253b424885510c7a138c00b88f1106e4a6427d85b4802f138c32f90cb046e000c89f8f0b1e1e1544246863d11e24a642da81dd20fe00e402888230132033400b90308073155408189e68017015c004c003227e002414b8fa70982002c83f8003227e002414891170da20a5c7d38035052a44d4895823900be05447fe803f106e4ad4a86803900c2451c3b48080807f000c89f8035259603640424039800644fc0048291222e1b4489582971f4e017c0a88ffd006a5434030876901d2455448690308017000c89f8009052e3e9c14a91350522445c142889926f21304a734009807200247d38003227e002c83f803f225601a48188077120e20fc02c407780123e9c005907f0dfa000c89f937522ae130427a4069807200247d38003227e002c83f803f1e1a01d418091550982017c0348061112615b488b8ffd009a1d5a034c76f00123e9c001913f001641fc786914709a601a489a80d5222e01dc03a87590ead01de00480f680d300247d387132196016c001913f09a600e4005907f007e1bf403f8837253613d403e403980123e9c005907f0342062c89a871321950026005907f0dfa3c34339911700723ff4004903101ea1dbc03082cd000644fc27e803f0952214444c93750496455a004c0391ffa000c89f8f0d0ce6445c36886fd001641fc180912b22aa00248a3876f00c213f49eb8975256e4dd424a915680130b1c0018009227d00e607691471e1a19cc88b800b20fe1bf403e8003227e12ec18a400b8dfa08e40018f0d0016169c01c80691f4e27dc0388f5b008a453437484590ae204140dc8127075600ac1729257056e189430e841d01e20dcc97640698072451c001913f006a134c03490cb00b601dc88b87b9096644d48ab81950d9a01fc41b929b092213dc27c8061129e3ff203bc039228e01a4865805b000644fc269803500ee40c418080819ffe455203bc003227e134c01a8081106e20d494d92fd143e01843b4917b22a901a678680771406445c3899135000644fc01c914709a608e402f833700d240c201cc1851f4e3c340ac9117140601d401c9030830b002c4fb914d0b4a15c20acc003227e1b4437e876f00c21db48aa912b0e1e0b24191889512e61cb43fb807da6ea455a034c0c70b71002e005806901ee01a4818800b1f4e00e6001913f098200d4965883525fa45ec01c406980163e9c001913f1e1a01d41808a032256455488b8069228e1dbc03084c100be1bbc19192ff096d01a61809155000644fc01a84d31ffd002e2d289f7229a000c89f84bd0b8e3412001c0691f4e01f48a7800327e6446a001d12b000601f48a7838b229a01a47d381590b4a15c42e390cb0016445c3dc8a112269056603e914f00d23e9c0abc29d016d01a6001807d229e0e2c03491170f72453489a910702571f8c8ab4069800601f48a7838b229a132c02f80330256432c0cb8083106e20d495a92fd00d21bbc8aa8a65225504ae1c0911b000601f48a7838b229a1c4c89a812b220e455a095c6cf006614741a88900816f0e0488b409b93d6445a042d0cb158640c203ec003220e455c3f08003220e455c03e911725721644042407da26a000c88391570d82014c03e809b0702446c149912b1f4e00cc05b85911e3a4c7c27680612a1a0b2444a92b512e625a439786970e0d02de03e82931f4e00cc895809b0006453409590cb00b6065c8bb8893016d04ae0828cd9037601dc1d281810cda03f42c485c081fb014c976409b80fa015c14984cd1f4d01f603e8fa7099a0e0488d82390006441c8ab8053013603f42c88f1d27ca4c7c681869f0d42181c325878f0f2a34245518ce081fb000c883808522ad026e0e480858fbe453203ec00302ae015e1c0911a80ab1f9c8a74003800644aa01bc0490396238a001c09b000640c402b914f01d6451c2628057229e026c03e938722ae1b043758707010a445c372809b00fa4c1c2b28003206201b402a907f12d24aec0ac8265012e0a241a2818701ce432c7fe80fd006e04aa0acc057229e026c03e938722ae021488b8299120901f602b914f01364534042911700fa12040ac407d80fa453a0acc7df22ad026e7d3809b2236015c8a7907f0062021488b84cd02b2215c36086bf22ae01841b682df01f1056602b914f20fe00c40429117151a056204dc057229e41fc018809b02b334e4030409b810a445c001903100ae453c04d915506020a34087c7e72269026e02b914f010a445c83f809b151a451a04dc03114a10216001903100ae453c83f803d0016446c0428fa70136018436e810f12d24ad41d1893703ae3ff415e91570a2612940748401228e29448aa410f9f4e453c266950b00be451c8bb80e91ff9026e7d3914f007a543495a8969099a2712042d14f010a4ad44b4950b02b102161d185448007000c88b800b2236015c8a7907f007a021417682fd22aa026c030950d256a25a40c2810f1f4d) (q (ReplayFast.packedGroup 6 0x1f640d8a9480d3157411b906f20d601a47f682c7136501a611b906b20de157400a8023018a1d0c83c82c91365015e02e803f00aa00540138237004627c455d89c300d2157452a8057134e04f4542807d023241ac83c82c70e8603147f640578aba270c4f88015004e008c21e92ef1e6a04fc55980c500ae165a03ec9c313e200540138237027a1bc45424069957e017401f8055102a2aea02ac07d27c61a9c00a80270d724dc49d1864900d2050c09f805480fb4f8c0cf403f80fa00fc0418085012a153407c4085833e15743538015004603142a48ab90d1a1d0c31385fd27ca52aa041c03f00fa026401f805d00fa199c4f886a7002a009c35c8f15108e0fac55987a704e20514a188a8480d31ad435380150046295406280570e9a01a47fd403f8106017402c807d046e02144f88abb1436076431d8f1507860f941f58a9d150a10ac19887e928562adc55985f9007e157452a80d904762a9c53885ed055a44347808407058e20bc0fb40d9a24617b4553408580ba016403e8f15010a032640d8a06810b10940ec808507d60f0c35a86af0d4e1ae440d8a95066200fc2ae8ebf047629ec3d782ad1dea2932042c3e510362a82041c6af0d72118c337899124be1f14407405d80fa020c02e855d0192021478a83e5013204444c886af0d720c3a04cc55d01923c541f28a9d07d62a141988095078619342a680f724b2031c55b92f70102286a042c55d019206a4040885480bb020c03e8239046e021403b8a1b0222017442a809905420fac54e83c30a9a2a1407b8331018e4bdc4a28ab6810b021495780c8810b020c4f88059003a009c01f808501b24ea49df818101e316f490140858ce22afc3f7843303b2117c53881fb00fa1a9c35c81871e2a025484183eb045e0f0c54e8a850f52222c447888d0a9a0cc43c892b5118e20e407c80ab010a03c41b382ad065903c6323843310e2232c4cb81f906b250dc090950c810b08e411b8fbb22de468c01982128107020c232807d0206021204cc07d047208dc078408588ca02149f18110810b119435786b908c619bc04081a9132a203a02cc08500fa016404c80c9020708e411b80d901e301749cb885481b35014337925f035203569b880b7a406026e324860280b3016404cc62d0192026454e844d1d52286a04ccf07137d01660648059047629c42278a1b280a2adc55784a7154d016604c823b00b102662238015004e1344337925f1d5227a44dc8083087a04f4535811908ce41ba042c09b0132026c04280b7153a157473884430d5e1a9c00a80270d7208f401f823b14ee29c42278a1b03c2420c9d48aa9138604f41d481e502320f5483840b7889608ec538409b8886433204cc07d010a157422186af0d4e005401386b9047a39c455f8099013621544f089c303c219a4538821108962a749df8aa90f520ea40f2813d0f221d4a04dc07d010a026411c82370136420c1f2805d0541026e0428099153a112c2268a7110ba286a04ccabb03520eb478a844b07ca2a72042c55d0107067c1a540818cd201fa03ec07d010228ec2ae80c8810301f49f18e7c80ff19349b7407d9d1201de81980c880d32afc3958aaa80bf02c478f8b5c80bb276c04a885480b3111c2248a1480af29544f880b1155501563d3851480a310ec62d403f9a820d2c55d403b84a239aa01ccc7500a2168201ac331078e4c9a00bc7790e2a1dea005c259153d00261d883ab0839000e004914f000644fc25f8009229e1bac001913f00163e9c00b929b260615941ce914d27061bac02f896712d64bf49bc8d1f24da169c0c38602802f25a4001913f00120bec8a7400b800644fc004914f0dd6002c4b493828017000c89f8035002e446c0388039257e41fc004914f0d864a6c27a9157001644d40e584811672124c88b4039802e446c004914f0526043a01ac009229e005c88d914d006a0a4c3f54035a256453401a8009229e296436387ea806b00248a78003227e010c02280471ffa41fc88b856f1325005e001913f0012453c361801700c244ac2b99155006a1dac8a340358012453c3768003227e1b0c0c68967120612b47fe4017800644fc004914f0dda1b0c3838969253600ec7fe8967095a44aa005c0550013002488d80b7001600d400b8fa7000644fc36c80470072453402b907f007e072c24080970e1a455c03686f909ea40c46d89154807f005c7d38039229a3544865800b006a002401f911a80af005c7d38039229a3544865800b006a002488d87b9007f44d41de838719d500e601c907f0f7200fa01cc0390df2455400b8fa70016015c8a380eb206244ac3b7917b12fa018202bc0390df2455400b8fa70016002488d8003227e149486a890b2536123c27b84f900c220ec7fe403fa26a00d4259812a807300d4650400b806a000c89f800b097a453201ac0171f4e00240ab911a801700d400b8fa70016445c001913f0976451c3b680eb22aa40c42988009002e3e9c88d91351aa2432c1c383bd19d900d6004911b016e005c7d3829f0396002488d8003227e1b640238d510e1a025c86586f900da44ac25d91552062451c2c1876f00c1005e001913f0982005c89a8009223600d400591170db20a6c89589831442455201ac009223622949bc809b114a4de444f929b0012446c00b9135000644fc3dc829b20fe13d48ab899b1486) (ReplayFast.packedGroup 6 0x15c45ae8c64896b12a45c38b1f0cd6197431b8315171240ec06884e324a212d44ab87bf0f761a0c03e832328cd1b1615982b509d51b0e31d8c228d832f144a48c7a8d7f321c81d8de28d7b196c32e8c948a8b2d744a48d2885f7532c60c4047903615142cb85450b8e1514023818b05f617c432d94750d062564439856189ca2d741b5c8151a950bee02385f10316011c2a294750cb61a0c4ac887305f61394a3a894909c10bee27e82fb06d513f605f80bb0ac10bee21d84fd03be0b9c12c825b05660ad417d436b8a8a011c1b586bb902a38921b5d47509ca10ec27e846306d602ac0ef82e704b61ade15a81648a8b062c2318315114e4efc0b287bf0e7a0c8ca3385450ad310f43d087fe808f12a45ab9405008e2de22aec0850421062e40d818a83bf13f40e7418b914e062c0ef84ff844a139640a8c2c83bf062c1128c23044a207c0f08bff184a306423192eb277e09bc9d484e30cb6112c1e7874f0f66031c0a485331246236c697839918160cbc21e841d0aba028a0c5cb5716f212a440f80478cd62e245c389c103c24bac9df826f27522c1c3a786ff014a16fc3dd80c701b618c40428651005a2e2c03e85ab0d7a011c5a280bf09c9011e32d84e30a6624a445f8921122e21cc416844b0c6e0ab421780b112960c2c0fc84ff1cc209b413585690e4a0d4c0ef4045808e011435b8f5c80b7016c0c58a328d2f1d6c34b459d8c9e125c2ce46b98dfa1dca0e2c1c527a51ad632886308d5f196c8f142e1945a0b82353c70b004d1a7640a8c608d2f115c0b24693902a2e9a347c4370d1e0b8a348c81516c91a1e40187ff0ca2500a33ec44b035119ee3ca8cbc827f2bd409f88408ce71b4c99c46358c3a4e62316c66b0e6518ae35b927a8c4f34b42e1460d91aa0df22f7c2a529ee4aaa2f2c251054917869ab82e6834b4d647c28f9b034a3e822e4c5f92479171e40a8e168b73205464e45ab862a050c013875f15bd16a6216842b1859165e40a8e1e8b1f20546c744e1902a370226ac4e109aa3f122c4c5ef06e1160e27180d109691606328867c8afb19ac9f445738cd61cec3a48a9102864b422b8c5e9062a0c3c034456fa6da4bb22b6c43b1cfd159e0a18ade8ac7122428c4561810a4ea22aec66d08c6203c97590410eb6050a2aac6390c7630b22a4c63b0c6a309a25bc43f0c3e157c40084b7100505a60b4866d0b851516289853f8b7a4ea2298c70b0ee914be29784bf131114be89d84cd1f39144e1f881a72261142e5488828814b1c6405284ea834f144c0d3850a8a57178c6c445259aea0f246b54513834e144a28ec24d2491145632e8caa8a270f5c1e98b668a1f0c041e0450b96f20f546d54509a6aa37043c78dba89fb118c39c874102c913ee1e78ce887830ce41e044f58f1e15ea237d03f097e11ba272c25d039d13462af878687b700842b083da895705b425544b78e921eb2259c745250512b619f94328957058c01144a9902a2e42252c10309710d961b29295176d077e08a88270d3a1e2c2a987b503bd04263c181090ac5128e3a4873b004d127676890c0892b1e5408f9444892711649d0449186620f24a15448f885607da246c5fd0d0d0236385808d284d0e2e32e838a88cf196c70d445f9b16100681d8e1a8763046ca6b43ad853a1dea1d5c64712910e96302862a87473a842a1439d8c76312a1c5c65b19690e1e40a8da6870b052c1b843818f6628021b9c46303c210e44958c5101464f1c9df41a388b6068c04f92d686db21fc440884911b651021a8c72b00bd097ea1d92e48073097c272803885f7050c17d434b8cd6156432887fd10061e7c204840f02ca507c4084349887e143424e94890dc21ffa19bc43902210ca636a877a8647194402a87fc862f086481d43158eb6342a049c11907aa49d2046c09306220234011415988c60562187c75f18cd0bee335855905cb02142e542df88c61f0c7a6429784de0a3e06f80db00450a3608293a8850b037c85e41818ca20602141c149275109ce10b8a5c84e301ec9de42658c96199455a424ba75216f49df423d89ce009a11dc54922e508e6250859a846f111c2eb4233843223a2109d3a911fa3a54842420fa4ca007a105c795141d0796326868a83bb2e6447841b98afa182c2c041ad84a21c2c15441a992923d9469741a7879a0f3c1e48b68834719a40878210830b115c21c865303090686230928c833f038c18d4197832e067c5848125172d067e08c811f1865065e6068b6b0236370a0cac1c307520fca00ac015062d063600a8a44830b00542874181802a27b20bac01513dd059600a89f482b300544f24157802a2b0a0a8c015041d051e00a8ce2828b00545584143802a2baa095c01515a104a600a85c8824f00541a44121802a3a42088c015152d043e00a8174820b00540b24103802a29f206cc01514f1032600a8a72813300543ae4085802a29b2041c01514b501f600a8a5680ef00545244069802a28fa02ec0151471016600a82e480af00544a94055802a288a01fc0150c1900ae00a8146804f005435d4023802a00aa00ec0950549005603b805d007e015402b80c900ae016402e803f00aa0d2c02a8015003a009c011855d00d210f49778f35027e03144e3800d07864a1411d85e500fa046c837881b0f5d01f640d8ae880d30054013813d00d201f408c881b13ad))) (q (ReplayFast.packedGroup 6 0x207c35e85f10ac2206497786011e023bf441181f30d0614e46128c951b0e3864227811b15961f1c49a41f392ae49440f984e311da154464b903b1b1107ce4ac893310e6255c61281f31c31208e35e86371932386c6c588218a72299a2b0c2af0f0e0c7e2ed86bd0c6e16e418f814d0d060dc44ac844f10e6163c3dc85608f0f205471446c18c6e1e1c9cd881f0d7a17c438886c110330c543b193e9094a1e7e30e873d14961dca388cc291b7a1c4470d47878f0e1e7a360c6c10d0614e46128c951b721b246c346c192ae256492888730d8229742278bff129235aa3cfc6bd09c217c418f848709c91e1e22e8637219a1d7437787870a721c4c39287eb1292046443a886d0f3d1e1e37785db0cb209cc341876312ae256492888730dd6080406381fd130a293a3aec6370f0e0e2c402875d10e625642f887328ebb18dc40a875c900b205472a47fd963611fc20683a706311fae40a8dd284e7176c32c868312ae2564928887304e61bac81d88151812121c6b946eb902a32144a48bd284e7176c32c87130dd6121c139844f1add0c2e3a7830a8eeb1dd4341479f87aa1e7a106c3cb0735067e33787a30ec6038c0cf83b5041900a63b180288fc73a5410647e1948e1d4496388fd0f5f195474f86052845122624485a28d5b028c3d744398cde118c7bb93a904de078421c892b1a3a028c356475d8eba312a099c3fb02651f7e2f48315277e4bac37f80688f73118479282b1087607f497380dd031a01746648a9a8f5f1ac4745450f829e1edc71a8d2f08962ffa1fdc24d07f504ce21d8e810566117419c81e11d6204cc1bf879d0f4a2aa4081875f1d1504ce09d8133021e0a3c10643fb88763a04159845d06720784758825b04b2040c0878e8b0a1e08320f9c1d90aa241940f9811b07f51ea63ca943c8f4f30a44a48dbc8af31bfc1d144f3882e10341bd43fb8af20fec27947a1829e1edc2da479f8bb6087c9bf4787844a087c5e747758a72386a0bac9590eea05d228ac65b0a291d861e887608ecb25246db4761879636ba2b9c65128420d2a285c7612551128e06e80e1004500ee230866b27ce1d940b2880f0f761d9c158843f0a16128c01d92308a1710fc23082b11e4a142c311800119de1c8405f9249100a20a412d879b0131142e23082b10ae6222492480bf04b6142a3bac95712b2494443992e512922d74693475d92922d74699417590e605d239dc2950ef11cce29c8682808f15f4023417592922d7463140478e66011c0ba873b0eaf1d5c591821b16151d5e112821f17911cce02387330e7750140ad4733808e4e6c399804702ea19c481993b500ca10d439d8b2d15f62c9458e87538162138c29c87498f220e7a39dc21b102a2c52399c047273605d4377c21f044a0e1640a8bd283032bec5968b1d276e2c9a0bac04702ea19ac22b88a7101e1efc1c28d79102a366c35f81811ada36542488c02870b1bbc02381750c6e229c0ad825f102a36046cf844d0a720e145b2425f902a31e20bac04702ea097a397c81519611cb640a8c3e8e4b205465c4713902a310a12fc25f0ddf4e6c023469382960f3c56b438d871a0c2a23cd3dd25c9097e12f80470cd6115c453880f02b61a4c3d98815187e37dc658844b029606a46e6843508f20f9c687447d88621cac3f78b5d016221c443b915b06ce22bc4ae425f808e097c453847d02b61bb640a8b2c88fb011c12f88a70e26056c40a86ed17a632e45ae865b042314e4a6c415b8cd64b7c34b845712c608440ad847d08fe05cc2dd86ef051d1c7604882a48e27011c62787128e3320546474713a0661c6438988150cb6357a38cc81517f91c4e40a85f11a66357c388c539090d097e023825f0cd64b7c3a786f30e0320545d746f38cba1c4212fc0470de6229c12f84350cba19ac96f847b0e021d3c1f3887f110621cc4168b5d10b22f8212fc8a70cba19ac22b92df101e1d3c3d9870110fe220c439882d16ba1c1c12f885918211c0632e87008de7011c3799033102a2d4a379c047189e1bca387c81519a11c1e40a8c1e8e0340ec97286f7902a37ea379c8a70cba19ac22b880f20661ecc379825f102a34ca379c8151a79162629e85888de314f429c8e3682eb18cc0ba949c8ddf024412b870b05491bb62f88b2c8dd731fc5e58e3516491ba63a08e968dcb1c7415d425d80ba128c17381cf056a28b412e80268c4f189c2e046af87aa273a27ec5f10bda178c5cb438d871a101a0aec957123e05740d241df89fa077a2cbc81b0b2d12de2ac84b6892b0f5c24a461b8fde186a0d2c5390d5d060e0c181a48a631d0429840938856024a2d4c4210b5112ce21f84b2806f0a4c01b46e187ce1eaa368c463144d1b361e294f48807108c201469b807a1a6a131c18704c51b2610b89ba8d87085ca6a46bf862a10f412380690c3e1ffc39e807d02863b32023c81b008d0c7e29c8596848f10f40348800808f011c0c5c18b1c1e14ec701418b8a7a0c7a023c81b048e011c0c58d8516ae31c431b88a71aea11341c242479036091a25ac8151bd5091e12380470b72171c0c586be848f229c123844f0316011c25a86c91bc217c40a586c306e11b26123818b008e1afe35f84b4870b17c41c246bf8be218dc453844f0cba0dc4341814b12ae494435f4247808e324c0c584b50be218dc5e286bd0d06091c4ac8c7b10e6) (q (ReplayFast.packedGroup 6 0x2e243d985cd029216f45c584e3171a197c41ec551107914c65ab8531166d19ce333854d08ba29dc40880d90f7a1f043ad877b0ce6009a298c6670a9a2e242718663170a14dc5678583094e1d3c5c68531109a1dda444c45d14ee204406c87bd0f821d6c353877a90b3205c5b2484b88f6212c2b8485591f223ec928887320764cac5d4484b90962152139cb1704e5215e3ad810290ab4d4440b8b4090a3040c53b484fa7ba0c5a425c81726a2212c333935116ca15345d784e30cc62e7429b8acf0b061d3c25385310eee2ee4426c7390285212e596883fa77e4dc49d492030c9224922b8c47b1d3a15c241dd48912da1dea3f5c8f9079a15823d4c3d3168d15c623d85710f524efc9759371275209bc90187b30b7a1d3c3248149018e17343f58b8716922d6c5cf8ba31742111c41cc3210cbe15449a985b5104f250c45e47eb8fd6205c5a247eb8e56205c583947917151ea63d487af902e2e1a3d4c7a9102e2d5a3d4c817168a1ea458f457188f615c40408b9116a62d945d3844706420204975826f162a1d3c0638eb516b915c623d857127c62e9a3d4cb0716ba21c4928903b171115c69f18b9116a62d945968b1516ba21c49288317175d11ee2b890330ae22e945a8847b0f522dd41578b810f5e3aa459547af96262d7443892511cee15f45db47a9974a1ea43d78b508f5315c481e847b8ae211ec59587a913022dd23d4cb51174a1ea43d7cbbb0f22335c4d0882f16ba2c4a3d4c47b16562f8c2b8447b96c615c45d287a917761ebc5ba843508f60f9c59f47af96a2113c0ed82ad08fa2c4a3d4d39b0ae11c6e22383c5066227342b043478c8a02c41a38b468ae32e945c7871b0ae23aa42b88b2b0f522e043b2c57d0eca2eda3d4c8190ae32e3c38d87a916a213fc2b847a9971e1c6c5b18b8f064215c422387a91de22d1c58947a98642111c5898b4707a61fac5ba4571971e2d8c59587a916a21c6c5958b8f0f5e28a42f48b13170219443c48bb3102623a45ba8571176d208e43987568f5f2cac0ed88a714522eb45db86510cc640ec5d98601110e15442e98f0113cd1ea65b18b13175a2b4c5ae47658fd223a45ba92ef17651d5e32294bc8e5b08fc9ff46ad854e3a941f844d7a412489426b8fd2895b0ac422c84ac8a2b530c4b78cc688732c1c5c5812516d10c964748e10863f05fc33e42138cde118c109422980b2011c18f82250eae08a421c872c863f1ab402c831f1036308a18fc6ad00b2011c18f92eb0ebe0c9428a8765087a16223b2c63b1052176c2d6814f0e5e206c6db45ad9036378228ac325008e0c7c9df92eb0eb61d7c35680590ce21fac3de882900fa176c191860102821ebc83a43258d5a209a18fc6ad00b2011c338832502fe209c41485db0f520c7a192c6710d5a18ec02c80470a2a209c18a88191052176c419814d104621fc928887312ae1a0c3b28535087a4bbc4ec8247067216b49ae83250752040c97692788ecb206c3b248339036324a414c81b1c25209e02c88259036171a3f0c14d02b916262c493be8d5b4e6c356475d8d0646144ab46ad8d5a115c337925725d64efc37f80a527523ddc023867114121f8423f46ad8d5a10d402c847b07ce2054687472f878e0572356c04700b21cbc356415d82ba2522397c5db293a1cb4397814d102a37343ae89488d5b2054725460b8c1620ca15dc6ad057508a6114822518451ea60a7814d1915091e18a82470d3f1a7c3d44823a8c2523452e47eb862a4bac9df875f0ad31ef4081807d0ad11f8e3d78c0f023e30ea3d7c119023637223d4c75f028d12c625784b110491e9e22687b714e91d963b28c228ebb04641ea8a808e230f44210847480b3206c02c404b8096533235ac8b526a519d692985618846111c4d74545a4a240ec72a450f90e224ec5184439a55e10e2139c93d0b6905d671a815d82322a0202cc04702ea078433792eb277e1d3c3d9805902ba09cc11286750cfe09bc9d48c29184a031c0528149034a248c94c8a310b6a309c2a786b484e705740ba84ff008e05d402c85f102ba4efc3d992eb0ebe1d6c75486370eba1f142b0843d0e22196413985390d06255c4ac88d710e6151417d850f181509ce6c38c251b7209cc6f1475d8be218dc3de810300fa0c8c2b487110cb21d7429c868312b221cc499854518161ea4613475d984a36e470c855104151c4670d865b0e2113fe975875f0eb64efc3a285e90fbe0c8c3c087ad0daa1b8c3bd81cf01d209ba0aec17500b213fc0ba805925d61d3c31b85f10b2e196c29c815d0d0516263e28561a5d61d6c75493bf08c607843c087850bd2107415d8e8d0fc5016602393bf25d61d7c33784630ce22f8c13793a914120294523805911fa4a9c3d7431fa18a276433e41f386e214e44748e1882eb19c4023817503e6313c0bf881f0b1215842ed90c513b20c7a2c4c6371932379c0a5844d0b123822375c44d0d8320546c04479902a33020bac04703e605fc31b8175103e11e42b0867d834e0fc48604561829e053464344799932379c3d3865d08f105d69cd817484e7053c33e4175808e15842ed865908ae18dc37790cd04e61d8c25c86b11d3e1d343bb85350d06255c4ac817524a221cc3838e770dd509ce37785db0cb218dc13985390e261c943f581190d9253bc6bd456188ae43343ae41f38c6e011c33886c1055e) (ReplayFast.packedGroup 6 0x11a4603424397f634c46b28d61016e3c142e74117862a1a7c09f8247114e3c14772876708e2045c5e88c83197e11a465d4117855a0c8422383150d3e04fc12388a70432281460a8c491882311433084e301a218f42a885d30f2a1e7c3a7859526a622dc45d88cd126623241a9944506b215dc3f887f3007a045c12184f9129612c23cfc31508ba20443cf8146827f0c5419180550e7a04fc03e4767888e0c843b38bd10f52320a3b3c767182a15c46e847678642111c3d4872d98820f4c33ac67520751afe47f8f65121118ae18a86511d3e04822b4c1e104de118c9df92eb1d1a15e2187c30f0d7d091e18a824726ba1f042b446178c8a02c4a648875119e20bc1e2833106ae3da45a345b18e5a0a922bdc42b26d115ce215889b0f2a4e7a256ce2704ff226c93f816e84bb022401141a18aba4a4c44d401588c20ac421f801501c2063425692c504ba09fc3b381a08abb04942ae457184324c5c18b413586423d8ca26412f825e04d401142eba4a20baa2aec795139514862fc85590ae50e366ae8e53071a37e2280c4f5271648f227bc24d07d618aa27ac5f90b0d0e8e05b8e22871b518c5ae420b825e008a0c0cd49016230aa09fc1031c6502de2a885d30415026e32f87da80cf01441d1809b016e14fc2a686650d1618cc34c9203107601fc23f83c30b9a13c40338b23174e2e8458590331d3a229c9da87ef071a1e3c5a48b5b16fa10d422782ad16da0cc4092861680cf40cc2a6866500fe1a6423f8507114e4ed434b84350b761eac385877b0e42060403384f517522d3409f8b7089eb1e3c245855d0a6e483a033cb0d161e14dc0334181975e2d4c58a8bb516ee14dc280413f8162138c29b8748816f0e8c2a6813f016e502a09fc3a300a200fc2a69033027e2e8c5918b9f174e4dc49da81db0fde2c2c3198649086a2e845b687ab02821e3c0b78125126242bc29087fc827f0e8c74e809b0746014401f813f26e24ed43248435030104fe01f854d12c2076c27a86430fde480c2e6850715c24ed43a787b3086a04fc33084f717522d345af8b7109c61cac22780d10f2250dc4cb925111da16c410344f78cc2076c1c686430fde15443c7855d09c61ff447888ef1262265c94c882d0aee1fe49bb84f7262915765868b4b276e2dba27acbb916a62c549b893b50c9210d45da8b7708d305bc93f890880cf1e3c033438d886610c457f420f8a6e13c209fcb4f16222ec49db8b728217154427a405188d20e8c9f180510a9a45cc5c58b07172210cc3f781d9170e3a7429f88a716ae2c7c5bc844f170a122c3c7883b1712138c06885370cc641448e1920f041e1d3c1168533235224a448d82ef110e22fc1c6820680a311a41d193e317222e340288b87160e076432287ef277e4dc490193a917121ecc32485cd0292138c32f883d171501465c693e3163e19845838b9108661fbc5c3864503b2153474e937124062d5c30f86230c9217342278b8b0f1e15442ae8b8909c603444f387fd110e24c44cb933b040e15ec0b787f916f205240868b690e4219cc53b80510672042c3bd80bf05ae04fa2aed3710c922e2c3c787ef170e2c1c32281d9168a2e2466b84e30ffa265a234c3a3013611a42ae8081109511a61d1809b107215c442e866926a2153423484730d1a1a2c9df826f27524bac29f85cd0c6619243d980c702921d3c40b8b1516ca2ed45dc8baf03b21544271865f0b6a24f44a088c911761014184453fa77e14fc9014571a6a215c241cc3a30136223c040885d10b2223c04086690a9a1a3434586330c9217349df826f27524bac44987b30b7a031c0a4874f102e111c5a98bb910722ed2449cb0d16962ebc5d480b1055a0c84a37488fa7c615c640b85708303060458c46d191f222d446b86d08ffb197c9fa4571965a086458a455d96460864585412b887a04aa1d1c3a30aba4abc2ae85711d522d8a2b8cba5074615742b88bbb16a21ff4176872b02b609bc9d4898125d64efc58980db148e2dd43ad875f1d3e02c40628791254e1d3480f457187462f8c2aecb2b074615748198ba507462d4421887ef03b6313c5ba87910ae2335c4ce89a3119e1ff45c0844d07920cc473288f48ffb11fc1f08b3e8ae310c43f781db0f22335c4cb89a311ae15c45c0844d06622f7c47a8bb7055a15f45b145718f2215c41568b630f5f11443b187fd097115c6395864324d602c4589455d87464e6c5dd43a387462eec40b8b8e8747026c1d184ff134914c637d877288f719b42ae43a3971e026c2398469174a11ec0f08b511d520c5413792eb277e118c5b18b13018e3a343a7875f01624d4c45b887311564d7c3908323176624245ba843d0d7e0e8a23dc9a5013714c4819853108f63a7404d8b0b007e4dc49da8ba70c9210d45d08b6d02821eac3c794308137026c2b8447d855a11f22b8c47f0a9a1ebc23f83e7007e4ed4475841f0c921b840a0888f0ae2224c5a18b7101621caca3b489383b21e4483e8125169a2d7c5bf82ad089611f2447caff16022c0c5828b150f220ab422583310fde3c24445c98f19ad1ebe2dd93b48ae300fc4758b77170619242488bb48a2f02e428b409ba406153447588a7013514c623d8e9d08f615c49a885310f5e2e9a426c7410ef5212e40b8ba68a6311ec2b8884b160e07649a88b910c861fbc2988b1f26e24efc90193a90c92)))) (q (q (ReplayFast.packedGroup 6 0x459c15582e3060728a432883450bd20e2421f874509fe323465d855d0342234c0558927039e0b9c0b786e30826059465f42e38bd21e2451486510e8a08641718da1092235fa171c21908420b8c6fe8e4f062e21fc43988cd0eae4acc9ff42e384321244995884f1bf10aae60e83311452194460383450bd20e2430e861f0e8a10fc8b38ea309fe31045e884e3278a31243ed874f17ca198c068826b017e02ec255830314c60b8c0b282ab0daa1dec29a859508e62b3a181c2510286172a135c1cf05ce0944209816482a70d1400e874500ce054c51485e90c3a19441c4925f04d632ec453935d197e09b6081827f0dc63332135c21903fb28a432883450bd20e243a2843f0d0e229c9ae810300ae1b54371877b039e03b42978e39016e38f20a9c345087e1d1451485e90d0e19441c481179452194462285e90e8a229c9ae8c490206015c2e986d50dc61dec0e780ed186e17fca61401d822e0074033815303fa34ec6988bfb04d63aa4636426b8afa359497782331ac107f6033801d022e054c0fe824104da10f404a83eb097200ac37d92b084833aa464141fd848209ac10c8b5d10e2494473b81fd0afa34620fec87124a211240fe42d380fa1ffa135c21916ba21c4928844903fa33c2120c57d189231042538c3682a7054c69d8ea90afa31b42e787e91ac9054e0a9824104d609b67548c5e84d708642be8cf10fd23462120c153068a459c04a824104d609b40588645068a459c2108ea90ec611849f48c8d1d5a32ec65b861d0662138c1698b5d06060c6418482ab081a234440188af0e4211cc97843039d5232dc27193e90c4a12e43d98c8d0ec6459c1348279052a0e5c015830311bd0c269f4861d08c212e43b18319081a00ac40086fb0f1216c2169d3e90c3a12e43d984610ec621c443b88d7123251ac1348319081a00ac40186fb0e421de429a8502848309ac1208ea90afa32fc65b82cf894e13c2136c909252609b2120c09516ba21c443a88d7119e09b42108ea90ec612e42308c8d19761ecc19882410cee51aa136cea90aba3232135c44904322d74438925103f90906328880310021cd43c4879927fe27e473741fda7d2195c10280c70a1607f4206802b862a12e49f4861d0055054e0a98ea917a1054e1a29167026b2f9460e83310afa0c5425c8c4927d24bdc30e80c703fa142c206802a822f206400ec01d00cd033e27187fc819b036c04a809d825e073200ec315022e00746bf8d25180e02746b8843d25de0c3c6d08da5046615a463b409d980e35fc04e8c7703c219bc4c8826f27524efc97580a502921ecc3af86bf0c56368204ec0b104322d7443892511cee369402a81a11b41007608b8ea3062a007469d8bfb013a31b40f0866f132209bc9d493bf25d635746b280c7014a05243d9874f0ebe138c32f862b1ac215440668d31087a15a2066c64503b223fc09288d911ba21cc46488bb135610142398308813b086404e8d3125de0c3c6b088e91ac9027610c80411aca01546b0932b10e2494418b8d5c80ab0c5402a404184321fa200ec1171d460c54190801d013a03340209167019e3b5a020c3211d460c5402081e10cde264413793a908c64efc97580c71d1a02940a487b31d3e1d3c3af9353004e18ac45c87852532107421e8dd11bb249c46ea404199064bbc65d830f197e174c190804118bd044e21e831510061ffc30e8069022314c440540cf887a0c3c2b440cd864208642b88353061e0e3204ecc1525de0c3c78b8c451892174c5f2804187d617fc8df401d86420d14368835308e20c841a28353043202c418a879f008200740d08cbb00ab14842d5816502861e64a4c40418cde09bc9d48463277e031c0a487b30269007619082ad068a0d4c10c80b10c8a07642118315197e068465d80410816102400e8cb70ebe138c191805500fa4cd43c180ce808319443db8331055a0c84211811110061b9c39082d324ba22c430c88f70082140c0638c5f0a6a517200ec321055a0d141a982190162068465d86510f6e19140ec8423062a20444068cb70c4a138c06680cf0dce1c0c37d8041060622c41678c5f047e0072020c2ad0642108c401872105a622a445a809d060a09ac02040cf8ca202c4322802b06461c8416988b1105e23dc0fc810d04d9033627180b1034232ec32887b7144a0cc432281d9055a0c8421180cf019a044c37386fb00820c0c46f88b1080e23fc9af82cf0fe21fcc0a98729048212c2181c645105e23dc0fc810d0ee609b632887210ff6122428240418662108c40088030f121c84169925d115222b445887f10fe6235c46788f711fe0d6428281530081044e19881d9055a0c84211832300aa1c84169925d115222c43f988d7105e51ac0fc826d0606044c3c68f808f3f32340f0866f132209bc9df92eb1bfe029437f827f0c5637f2368c321183a083c5e8826f27524efc97580c702921ecc3a788ff23164d4a107c2ad183a0f143988c4906421b443cf84091882034433184e303f61f6c3a7820e8fb719ac18a880b18ce1eec0a1807d0ffe1ea636a87728f3f07ec15694550e9e3104271866301a2083e10785948e630cc49e28c408da330741e28321048615843688bd089f32f4460e8c4511d231221a9d167168d090e60e83c50ac223e4928903b1881045e18a88a7048e1a7c09f87310486045c6d28d711b42) (q (ReplayFast.packedGroup 6 0x8cc6ec416fa2ce36fc1908db3088a017c0b78c8313224efc975826f275237646e887b30e9e031c0a4865f26a6209c9bb416f9b7e08641fb8560826b051c8b3805f026a05bc7118c2b1bd20cc428589911c4d05be02f8135028e459c0c3831513223aa49df92eb04de3a7c3a7875f018e009c3c08797003a391461e8d991c920c840b74135828e459c10781351c4636346158de90afa0cc42858e26826b083c0a3813522ce06846468c7719760cc42be850b197d068610c81a10afa1b446bf41a184320c5402f818704861d0c2a587971e6a500c2048057015606846fe87e91cb106860d080b71bfd090e00e8212826b459c5e88135180d083e7728429028e459c156820f1c46326c6158de90f2a1904092844d06620d6c2b988cb11a602ac0c08367124e385430a857f0e86152c2b1420f862a459c1078243191a32ec0d08491015602c405a87430a961e5c79a94030812015a121c21905a1083e756831522ce30745e882430e62083c62480b50697194c3a1854b1e6a10240b282c194961dea0a3c05f058236fc7828c151906086418a88191ae20c843b38dd11b9626b42a587970e9e051a160c05f1e0a0b041a543578bce382a1a5c819114e301c6c68da118ee369416dc219016d0b06176805f030e0c5422e88a70d3e3c1416087430a961e5c79a8057015602f416d834b1c4612b4615434b85da0d5c1a5850486af0bb41688755069715ac2cc4147a2b2051a02bcf2d0a32015c40742d185da158428d88f911f64944439835726560c5c65d42c18426054c7118c2b030212b2109c0b5187a391405b8e4883e337a400e8df4835333ec00e8d0c80bf4e6c1d1805f035235245a88bfb044634ec69881f10e5235746b2814f0c1507c61f88b511a622fec08c8d4904460f4469d8c6d029607c20d4c05f16a234c45fd8d4904460e8c69d84911ac1017e1d181a91b7e2dd460a8db30426375416081fb182a088c6d98445084609041c68d710e421d0c190805f0a410b066df8b751b6630541098dd504460c7c60a8223084615f41a58d710e421d0c190805f0a5d084e11183cb0846167c359814b10e623ec12085611ae106a61d182d1042606a41d183f1171e30ac08c8de9078e050433e8e2283530b441d181a905823bc41f8847104271944975838d0e521d0c10944718662111421481410912088c9dd8c451d963b3c24a85eb119642741b38601055a11c2244c331088a10a40338b1317661d0c0ec857b0342049485088cb1d9e4df2160cb81044630720d4c2d1074612241f886bf0e363aa419883d10e5a0b0419081a90e524c82396c445180e158447c88d7130e3124394c315277e0d2c39e81428e370f4460e8ea91d4635fc1908b471bea1c463a1838c8d7f12241e8814127763b2c76786bf0e363aa4368cc070922368235fd3bb028237f433ec5eb0c0e4272244cb131702019c3a1849117660e3618a93bf25d61bfc19142d1934a0e8c77883f125f60e8c4d2831f0afa0b421a3c141277641c2168c3a3134a3b9477883f11dee0b44756831f071a04641a390710e860d2c0a04347868e122438d8d98868f35fc6fa82ad06420d1a168cb8116561d9416843f791f2494481d8dd0863f3b4418f43a381e60e8c1fb8cfa827f0c5434f813e87ef19f41d18eeb07ee2694a028b3f0446305462483150bbe1a7c09f81412776180484e46b58642336a33ec3a307ee3bac18a88a70d3e04fc0a0860120e244c4a2883650ba64eec5d943a390320e8a24cc129093116c629b8e0a8abb04640d885b102b90e8e18a88a70d3e04fc33e8793134a0e8c2ae8cbb19062f4405b8cbe8abb15745b18d710d7e36921d1cdbf1c4e0e8c615455d8d6a15741908d311aca1afe9dd84b08abb05042ae93bb20dd1ad65a88b75162621542b0467d84de4ea49df80db0206043c3858257269d19de672833119e1186659f8c5f042e2f920b7c16f0a1624c41fe86b48c2f1edc0a785df130e236446f8849128618542da460b8232177c50687b70cbe1cbc2d8c60b10d116be0b881288b57190419c902506f204343c489e28b2b1acc5ae8e448abb1804a2891228a63052c1e7859e88eb177c1b243b99c3a389c2538e0a83e30ee433e41a983b21114211833102324efc3d98d2f0352236446d860f10e6233442f944303e10b06222842308ea23ec0ec82c08a4330f40ec85208583046419882c08a4330f46e587611bea046438883310a4114be7518ee508ca541461e8d991b961d846fa856106620464290c2c111f5146e603872d17a1142e0b788310af5126628c851b093213a401143579ba24cac72742d197022d8c38d8b748583233443981f503e20d5c1ad860f059a0b04168450587a63392258c3d70b5d122611181d90846046430b4471804a301a1cbca5d1bfe3be4729438d980e307477b871a86b313fc1238c8285c715ac159812e84d700740a982e306b204446bf8d7125ba3684119830f1b49044621f8745062a28a42f4861d0ca209ac034875f022109ae10c8db31ba2375418b823310fe37644398757015609ac672435985c608641a9c745062a11744538247145217a46ec8d711ba218749ae866109c62044081874f0daa541c56743099cda0ad43cd89f885c7305460382e309fe2f42171d2dd188a31040688247183a0aac1878c488557458496d933a82a70d14033801d02a6) (ReplayFast.packedGroup 6 0x6640d807900322da402c8db6803301e440d82c109c1003e00c800f0112037c077410f902a2dda066c815182d01e640d846300f24a1c02880cd12c64ea413780db020a513c40a8cfc80f3206c03c92af021e01e4231866f1eee08a4061854b13ba03e41268259012d01e64c08079021f02d4254407988c60c7c0878435249a0abc13780db08c619bc7bb93a9148e01e40ac8a9f2559043e18f810f0452118c3378f772752152c0b885af026905c6114864f08c619bc9d48671148e23f40ac84e7074a1e943ce8f7d004d043e18f826f01b6118c3378f77275202d4114854b067605c408793bf02521f043de83a900ee146424d92b901fa183219dc6710c024ea4523815909ca06ac35d431f808e118c3378f77275205cc094826f01b611ec2a593bf0f7e1eec03b8519009203e215dc2bb025204d209dc13b20490c2640a8d1486071764a5343018882028a16fcdcd00b22dda160d3bf0ca6152c3cb82430e861e0416087ac82cf030c3a394b513b904d609a93be819b116c19c940107be059c4a38285019901463ef8050857705c419d417988c640ac31682df0f8605e41e083dd06010ac62a5945c84eb1d1405581130ffd08461088b5c83ff076c0a5836d03fe0bdc178939c84db152c061874708d6277203cc1e100f20aec20e426b842e0eaa051c1e108c64bac9df826f01464ea2077c0f701de152c06242418662112ca1c851e826b1f043de8077026908f6227924a846711643b1834114560c6210ac763097215f43bc87731d3e1ac42a5874c84271d8ca68846108fe4ed420692e710ce0c620feca2f26961b6c3b941d182c24e4a09ac5192586125c11e409982220262083c40b04e9028e05181068223044426a84d68223133c26d84dd1f9103a67e984c9291502668ec8fd0803b00446a64015803a143400e84ff002901a609d8158802b0054819801c805741041588745096617a4514879b0c42026438f87730eee01a437e80e9063500560158187022204d47a183f5134a0744187801483e3104c35b41d182fe127209ac01d002a1d14820824d087e200c3ff886514c61874311879b1d62204440781178dfe009a088c2470029038e52387b08077061c23a4015803a40cc0888015005600ec754950480770444230801d056210fc01d80e30cde08549df403b822200ac0c3801d00760c7a00ac0150039044608b81111b7e37a401583c7030e0fc400e802b030e13fc51489a50ca20742088c117026a372c60a81111ae107a636286308223007427f8111190504d601583d1022e061c00e83f1145219440a093bb212211cc0e8802a822f0074015811709fe541208bc135003a0d6400e8745087e17a451486870ca20e2400e81fd022d04d6015818703f607a46c68dbf1c2a30ac4d2842b0232191409a81f483d30074015821d03e2061c5148651028207a20f8c3531b9507a6015821d114e0074514865100564eec0c386011ebe41d20e8c18702820d1c83883431829054e209841707ca0eda0a3c55110864582032c5ff03a1017e3a2851d012a0fac18483a08057017c00e84ff00ca00ac00e8745087e17a4514861d0ca24fa48198c9b1bd238747118d8d01a20aac713830f022602ac6158de91c46459c0a38dbe8227073c17386e30826514a032c01d00ce00ac21f81e9185604fc18a82470e8a388c6df85e91452229c9ae826d1c4d00ae00e84ff003a1434015806508ca00742f48a290f12187432893e9022608641358df51c8a08cc4098e49061e372a089c01d0bd20c543a28303190601a43af811280cb00742328bd1187a09ac514861d27d1017e286801c8057007427f801d0a1a229c232801d00be0054232826b0055017e09f82470426372a015c465003a32bc0a98358803b017c21e8f3500be00ac00e818703e24bbc5f18d6118da0abc69d806511d20c3c6b241f18056352400e805f030e091c18780b525de34ec6b28c6d1ac20874474401d8056356402f80671ef600746a4402ba73600aa05ac247048100ae0f8818700be00ac05a8241887a4bac187875f0b1107c6015805f00ce014621e83151d5226442b4402b80a202d46f48c9b00be10f418792ef1c4e388c15580c71c3a03446c684b90ec600ac381831a826b21c4928903b1c3901460288187003a32bc05a81f1003a30f402f92ef061e39141198e4880a3017c02880b51de22694756842325de04d45e88cbb061e3b442cf4135861e13e41cb93dd0b2902d6123805fa73602d402f8187026a09043a18f05071a26449df87971d3e4cf2120c0b500be061c09a8bfb0a9634c46a485cf0f2e090c3c48d61102602dc69d88a71ac904d66a4801d1ab102d69cd80b5026a0b446df805f030e00746e540b5a736017c05a8241026a1c440d4c1e100aa19bc9df92eb04de1d7c052862a816b04d41688241016a326c02f8135030e0cfc0d48de907461c8418a876306461c243b943a3985638540588c2b0c8a01547138e1d17be138c46c85b121f10cfe02f8135016a090464d91671b1a37a419f80551c4d0cfe19893c51c3902d609a805f048202d4168c54b04871d0c18a8f35064610243af880d0df61dc205ac18703e2007465780b50fd201547244241827e04d2107c0dd282106862058d7c82df0cfc0989290826b4e6c09a4147866215ca09ac147026a36fc6d98c151baa05bc6b8857d0482))) (q (ReplayFast.packedGroup 6 0x325c9d481490965183632c8bff178a3064612844b25d6006413793a906621edc3a783c9018e05242fa83988c1719643ae45f591ba237c41689432305143e7078c951a8638646dc93bf275224243d981490a1d147e4ab895924a221cc81d851e8bc7165c25385b089f307843378463277e4bac78292570d623a7c3af84f88b8f35d42d78de285f7255c4ac925110e639dc17d451f8a3e2ffa1b8c6590afe1a0c1b8895702aa49446c0903b1bf516e63af87788b63206c98245af8c6e20822cfc53904522e1a2cccb8900b2383a2cac99719ad10d61ed858104362c0a1d6c47f0a9616249d48a0925d64efc21a875f258d09b658a8b5303b2086c5968ea9275228245b2814909662e0a061c54b01861d1c4ee826d075a03e2113cb45044e2bfa2c7cb03044e2da22c4c0df0bea01bc07b458187b6006458e457f8de238c429d8e4288eb178c6dd4323820a064a127c21b087e1d1418a8a290bd21a1c191861d08ea044c055857280530254014826f275219bc2318f0501be036c0af81051d3201741279309121e0a922bdc5df0f41126632784988ad32bf430c410b8c7e042a272c81b09c90cee3318ace816b0fac19d405180a202d2160d2f3058104462e6811089fb13f47af446b845211aa2b1c6a90d3d105e03c8d7087b70d1420b436d868a0db21b9c34506e5016627680588453061c11441e383c60f6a0eac1d528da0b2c80041d5a3222bbc8eb4157812a4c24a2e815703a9154e57380e48a5f1e54a1f45258cb2197464c4521888e31e228fc079265636220b7c16102dd146e1b5887316ba171a285c33107924bda0fac1f51a8a4cac69441f596ba07d470881251b6d14163a187630eed0c462828c7b0436302a110c3110436088461445058442089c5e142fb85f6378227cc0a5024113a66918c051b2e36743a98da689cf138c3a444dd902a2f9a26ac81519b9133e0ec84b388960cc432c83c90bb21edc12083990c2a4a5a0b4c5f90ab205a2256c0191a8e386c4848871123e3a0c0d244678cb2119a254c3310792142a24ecd751b12362c29283310a15126e055827e88eb2f341138c9686a72f2c1138c9486230d4c64c412989d63c0a070c0a9075203840949345004508ae0688c2481bb0fac19c8277062223cca27802301ba08aa211c78f184d0f460e093a886db0db43dc834506da12e43b184750452011c1e884970d2a0abc3588e9f0e9a421c3b943d1868a0db49f4861d08ea08a4211843d10061c8424d849d207a206c1e8449d808e2e8c5a78bab1cd22c4224dc22916462c645928e6915f511d623a92f3189e125e40d84a8892b3a7c84344758be211d2244cccb036911d640d847525e6108c1a2836d0ce212243b1857d09721e1c0a6854b0eee1cfc39b810302fe18148624489868a2e4c1b64475a5e6108c1a2836d17260d62054c2b701ba13a405e80a8871719641c5447182521462235c63b0c6e2c2a22dc61f262110bea4d802683eb10bc31d81f4886b1d4409a4423868a3aa41b6441780320db4627881e880320545c143f78c7218ec58a436d989e206c1b6837300322c7c1e8c81517224bbc1238b8b11d22de21b6c37300f2006440d836d0452205422792f30aaa297492889570cb24bcc1c4c3890b2d0db61b68228843f0f4410f821b16210f465948225179d0f0640a8bb8876f205462543a981ee03d4044812887471cfc3bd43a18cba40ec29d887c84bb023c12e415782ae074a1b9cc4f06e50e5e4cb899f06ce22bc1978f2105a90dce40d83730c6e0e5c03c80191932197440a8e2925de30a4a40821b080249444ab877486e70e5c1b98828872f206c1cb8373008e01e41d083a90b021394335821b074621fc4398b5d06d6165c29c86f30b061d3c3df87bb28aa032420884130a3a1dcc924870d143a3daa1d1c58107450ea61d4821b061e13921d4d4b707420c3c2cb865d0a7240ec928895728d21a0a1d1d03b0b2d0e861878824872f0064187835886e70dcc03c92f3072e0e7610d822109c90e5e40d92f30b2e197481d925112ae4bcc2aa881507130e24341853b1c190e262f68e0c86e700641b6d2f306b3206c2dc4353844e2f3a0b3c54b02cd0d1e31c863b17a50d0e07a919501f10d0631c839c866b178c613425f8f16154c3da83350efd01e612f807904be206c9cd8d6a86770254994425f84be3dec00c833b0682088410d8bfe868331c41138bc0867700641a0833b05be4bbc40d8d8b1b1223a41238d7486830c3c16f433b903631c216cc1550f4d097e16c825f16aa20546b994d304510b6612f881b1ad5097e00c82d904be20549cd8b6484bf0abc114833b29a6097c19f863b102a17c46c08d9f029611341b8853b1b250cfe40a8c088677087c1128bc085b30b6497982df9036163a16cc81b05bd0b5e16c82d70a310b7e5ab80591b0901e640a8d72803300641378079103605c416f903306e61f5c18fc81519cd0b7e9d4826f0292031c78289911b7a36ac6dc8db70f6e13840d492eb1b761d3c51893fb034905c69d4826f01b60414047815f0cde118c7bb815b8a9604a407c4019803209bc063866f00f22f8c96f903314121d3c0ad817104520b7c5b78b0316862db439580b1034a4d0c7304171941219bc9d480e3277e4b7c3af92a717c619c409a8601019a05c40d5810e82e320546eb41358cde118c32783a511f9) (q (ReplayFast.packedGroup 6 0x34e6148e130c6e119c70d853901a619445148d4706060752069d48108ee3882003c34500a200e43c3857d114e0b7c25a83310896034c2aa85a909ca076400381a7092e4c9c71a823f10e620bc4ee895906d60ab420387ef0c220e22003c4e50aaa034c01c87870afa0b7c028817106b200e43c3866b068a165c81d887f10e64caca6286bb021a15642fc859d000e4d2c2e040d380721e1c2be82df00a20164412899106b216a4272859728ea19ac29c86f30b0640ec3a787bf0f7621fca2a88730a36102420981f70192493a028c03900a201f4069857d061e062a069c03900a236f41b98ea9044101f60ee87870afa0dca028c0510a9601f406983151e6a1e5c3a1840906520592069c34500a2030c22084e50146086c1ac407d80721e1c160822080a300e402c83450d0219e433f867103522644453820100aa314c028821b190e325c19883c90ae602c412785ce80a326446298055184e3094028848b09e101464c88055184e1e542be8051178a08ac0ed88a71832113419883150cd60d14069940300fa2fbc21f8745096e044c05580bf017649bc2558921034a1d3c2e587730daa050a03ec8a718320cc418a8225124206943a78adf0f76050c03e87a881a717a40698225124206943a7945515be319c20487bb05a5089649994390c2a15da100c1a913220e741ac41a980721e1c61482211d5213fc782826f0352031c1004059808e016210ad16b18d2471202ccb8d00b2384a108c5610a8a23e2100ce13095a38820f9c4330fde0764832887124a21ff4296820083ab18ec10840cd92b2147c4398db926563862028cbff043631c201cc051007240f401c8051247e03320bac3d50ab9033602880cd0071043e3eb8212819b1ebc58d840d08fe114c10a84b90ec61bec18c82951d5500e6028903300a2043c01c822929a6033440a80e39ba6129c6e340cd80a2043c01c822929a6176c0668a090dde038c0a6881507aa07540ba8c0883ab0f5440a80510452534c227944902321c4c0a7c4a71871038e028810f007208a4a6985db019a282432c8385090e1c9429d881519510336028810f007208a4a6980e30dde053c066807903aa176c31d88151ba60e846e3414f8dde053c3f487070d8218ec364414f8dde176c1a3838504861c62071c051021e00e411494d30bb6061c2d386710032053c23f93bf25d64ea41d68e9f0dfe4b1c0718a470c02452c133907506aa44320a7c0190bb6196434082250e0e1c4c19f93bf25d609bc0a7844b0f661d3c06385f51a5d043e7bd83da807301449cd805100724f6c3808a090dda091c1fb8691102a17641d08b9c807300e40f986ed048e043c3f48400848f014421a881504d907ce9d48019029220545b28b531706133c58a403980a21f5c18f80510fae00e40b8869d09ba089c31d84d50bb207cc1d087e90ded089e10d869c8073527402887d709ba00e410d85d909aa113c40a837083e71fa4675403980a21f5c01c869c83ab2054642403980a21f5c22b847f0b4e19c433793bf25d6314427c826f27523ccc37f92c71e26195406d8323037600e42d0804f0bb206ae0ea870e83170064188405f824a122c509890880a3014402f85e3103607ec40f836d0ce2169c2ec818b05a218040a09075087207cc60581ab1b7507ce08c811f184d062e2ec81fb103e0db4114846b03162c1c5b487e903e604fc5bc41dd90361382090c0770eed017e40d80510b4e0774123831500be04fc32892ef05a228a40d383f104522e1c5a28b1f0162078433793bf25d60e3474f875f0b321dac090859f0142402a02fc5d90b4e19c4300805f10323aa440f836d0a25017e1ed822700be08a45c580b70b01089e3388225134a163c5c584ff058209fc11380b1170d091e02881dd0cb2176424b83591d5200642cb84870a7616c2121c14f0e5d07765838bc504520b042724051903601442f1831503ba18ec10d82471e6a1d0c2a592f30f2e102420f82432806015c16780ab03ee21c4928903b0a0a362405b8078848f176410d863b0cb2062c0f9813f0ca24bbc51482fb0d06091c6f087e91b6d091e977813f0a72378c3f48db88317196440c93e90c3a28a417d818b0d0507ce2ec821b0c7619640f98247059e147c34185391c2202dc6db42cf9c3202dc6dc41f3843607cc1928de083e7176410d86590b8e176410d863b089a05540f941dd984a129c6104051903607742f182cf00a2017e2a592f30582090c63d80b7192d01462f182cf0c76077432c85a700a2194451484f918ca20cc5ae85d910e62564341853d192101462f182cf0c7607742d3948100a220cc64b80b718f6325432c85390d06256443994a300be315a028c63b00a24efc97584ff04de4ea428781f50f661d3c063814910e2182c49d853914623842167cbc51d523c1416085d9184a183429c8c2283bb206c2f1831503ba3cd43a1854b25e61e5c1608409048631eca018bc5192e126c02b41dd83ba11a475482cf06a5077633c867f0bc619642d3867109fe28a42f4835310662f14328878909c617fc278834903b2325c24585511eae0772234c5e3093a3c14123813f1066034c64b8bc508d231ea24ec5e3093a06a41678c94893b1a0433f85e30c1a127464a80510a1d127624e8019059d12762d38345093a12cc2d68de508d234d2259c4b309523512259c1d90952) (ReplayFast.packedGroup 6 0x2d4224bc0071a49123e0038c76891b001c5b14487800e36a223cc0071c9911de0038c4c88eb001c6bf446b800e3072234c0071b65119e0038df488bf001c6f8443f800e37a221cc0071c0110d60038cba883f001c5d94401800e388a1fbc0071cb90f6e0038d6487a7001c72943c5800e38f21e0c007197d0ee60038c48876f001c72443af800e389a1d6c0071cbd08be003822e8747001c65343a1800e2f421cec007195d0e360038c8c8717001c6414389800e326a1c3c007171d0e160038e2a86e7001c70a4371800e382a1b6c0071a610dae0038dca86c7001c5ba4359800e37521abc0071bb10d4e0038dbe8697001c6ee4349800e2eda1a3c00717010d060038b12867f001c5dd433d800e2e6a19bc0071ad10cd60038c6c8653001c6ae4325800e3562191c0071a910c7e0038b3e862b001c68c4311800e3392184c00719b50c0e0038cce8603001c62f42fb800e33c2171c0071a350b7e0038bfa85b7001c61542d3800e30da168c00718790b3e0038c148583001c62242b7800e345a13ac00717c909b60038d0c84cf001c6834261800e1502127c0071cad091e0038c408467001c6fc422b800e344a114c007180d089e0038da4844b001c6c64221800e2eb210fc0071ba1086e0038cc28423001c7204205800e3712100c0071b2107de0038d5283eb077410e822317a507760038e2b03ea077471485fb172217dc71285cd0a7e3a7464e8c2d114e363c227811b042e37ac34986631c3d07d60038e2b0d1a001c2a68e2a83bb387c2538e0c83ab10948c38a3682a3093421d927b05c640920a7c40921b5030e21d83eb275a0d8c4fe8709067a0322059c0410147001c1dc405f800e33ea02bc041000e015c0148cfa80af001c00a83008083001c0208057002a205c72f4057808202cc15e805f0cce01fc02b80a31d3a0f4c40b8cc11b4e086410840a3902e376a02bc8171895010600380b3057a015c00a84410146001c00a80c3029e01040a8414f800e0054061814f102e00ac68d4041902e330c0208e0082a3001c8b4414f800e0f4c00a80e3102e330c6d482190cea395a071c007002a45a2061c007285d015e05982bd00ae017e33480a300fe110202bc0b30186038c333854d1d3a480c9b893a300fe12342e68633102e015c0a7821909e232c465e855100bd053e1e980b71b46175c72340e3902e199c03f814e8187199c40b80c300fe321474e93a31ae637342b88dd2818701fc60b40b381c606a40a88007102e397c6b3854d0cce12340618e550f56396c41d8e3f1c961e5405941518352205c0a881c5800e390400384a71cad054640b80e30352053c0ea81510a9a480c9d483d102be07120eac54d0cce12340ea8d6305b631ba0eac1d504fe12a405b80ab043219cc64741d59c76129c728414f829e310a071c1a9102e038c6ed41c5860206ae02e80f88353001c9f18014834b0694640878f190906963c8867a8223001c1ab8e228133026408881a509ae134c90941a589be52fa0c5c007075d044e0038f4681a7001c40b8cc2819b001c40b8c9a80571d8c230802a8183001c74340bd82920902046c5d3021501f60038e1c80af1124290405587e611fa023c6fd0779003e1e2800e807301bc0be402b8ac609dc1f2831904660adc046400f88424b52003c055000e003c3eb803900ae011c5b9802b29a608a203cc45521a10156003800f08ae011c94f8054808f1f5c9e680470d2e152c02cc70b07450156003800f0fae00e41db80550cb6016440a85f1090e14ec71f405980720f02007c00708ae4a7c01c800700ae003c18f405797260dca015c039102a376a007c00f08fe001a007c345001e00ac45383f28057001c9cd802a80a3500c9ba402b800e003c5eb93db0afa4f349da86970ebe102c351802b0a9601dc3bd86d70a3202ac05e80c10956014426e863b091e21c49288057018e1a74184865d040a40ec37540578752071407b4051844e1372015c007001e4f343a7857d17ae40cca4e84dd044e1a74015830900a2015c37984d480af17b467f40518cba1a0c4ab9251207633540ea8cc4805720542bf4019814a18c2007c0070426001c1a28039001e0fcc2b18a09043e00aca6983b70032014402a903b10fe21cc71a8b3c80ab00e44024051807211e2015c007071600e410f867104522e8c5b08bab165220542d78bb906ca0c5419b400f800e00e49cd83b70682003c0b882270056006601c8386801f00e4003939b068240cc1a284e90032003c015c02b00721a7468883a11a09003e003939b0072003c015c8152949006601c800727360edc33f821b08f2003e003939b20664f6c22b86710cde4efc62884f92752003c7998e9f0f023c4c32a875104c2168428881aa800f206c01c8051000e01f418a802b0afa0c3c00c80791b7231ec35e903b10fe21cc02a854b05a23cd43cb850d0e861024a018d29181615244bf805680ab0c3c6db80590b5e015423a402b9b7a0dcc754802b25e64bbc2928d471c26520470d81d51851001e0288039000e0c54069834b01a6229c335857d00b2264402a83450d7a044c0c5842b019a069443892510352378c2488e18835352dc81d852b0e6636120d2d4b703ea07dc21f82748317308c5ff8c25066a16ba089cc87178a124464b40d381a60b441608e21193230a4995849110e2379c928881908bd))))) (q (q (q (ReplayFast.packedGroup 6 0x29e23a83c9082d00c67548962801f0054053800f067e032c061857d0061030e1c2847701be086c2958425090e10e422282e3012a030c0638075066e0ab419082eb0fd501d61f58d2b1cda01d4a5740c38872121c17183eb012a0764127831701a222140bb8337018609340d6821113ba0f342508f830982412a0bbc3211d66100a06fc26f12c6036c146944f05c5032e00a80a7070a10e4007833f0696062c06583ad0afa121c4c8847706620e1410d852b28560fdc335824f0bf20c5c44088db0a01032e00a80a7070a003c282833e814f0054007833f08fe0fb4171400f802a003a019c0a70839003e0078031838a0eb2012c10d0749003e007821b006200940b993a8806319b406f8176804b003c10d8297001e086c01292eb277e1d6c0a182e301221c2c12b85ee805f5074049400f801e0054017821708ed00be00a8439189e00541a583c70662052c22681db08ee093c08c842b0cc653bc0d792e510fe220443988cd11b625240498545072a183c019400f801e005421c814b03ba08741e5844503620bb49f4857d0972195c1d687b3049e4b942ef944905b24ba444188810c26155c1ff886d11b606d410684a7006212bc56c802f019620720d8c01503ba166c00a81dd043a10e41e5848705fe23e42b0814b088a0afc1ff832f0a260b8c29e88831102093421d88bb11b606c43d987b7071e0eb41278adf01a20c2a0d8c98b10d20f2c00a820d04d208442f981b1036a043403d837f054a1e2449c42ff843a00549288512857f0054243843903ba0e640a5821d079611140ff82ff11f20afa1ccc015090e10e40a581dd043a0f2c22281db080a18449728617110249441d6886d11b623e433583950732158413482e30f661f3c29e824d15be203c0da8a6300f616ca007c01503ba087421c83cb088a061c1a5833108420fc43f483ad0afa121c0078ef703fd143e28783368c1b50e443f823c8c17119402043bb87761f4a2d6d03b02323faa074c0e9098e16b2304c0910eb117d639d83188be3069410b87910bdb1e54623428b82820a2c42245e98c9a00521e0c8a70781179e1c58217059d166e2128476847308e4029c59b00a649522f1c7090d4d176e11181d48bb347942608fbe8baf08143c882108b9f181c27e91fc86b3046c1ac45c786a60b6c21f84910801170e4c880b28b630f7459945af9c123084330814d29ad16b62d684c51fb916b626180e981d2132ca4545a18b5a2f241118c9289f70f5c27d40fd8b2203f2237c5a1098a11ba09dc43b04b204ea2d6c21d042e308a1d8c217076116a61558e108b4311bc25d84c71f9112ce2598225089e0e2220dc0db051907a620d81e88b3f18849f7459d80821422004c009278516661ea94488b2f046410b94d68abb1574304815c8b1f193456a457b81b609ba2bbc0eb04dd14be1c2847704460cfa270c4e129c63eda270c4cb1a010fe67dc84cb099a475216fc8471c0d01564bc8054840f088c2128ae481030b7c0408207177e118c1fc8aff27f22cc408543f9830e0b7c103883f177d02065f78207177e0b7c40b808117f9081e16f820727c62ff2103c207102e2fba007c14b043a003c36688f90c2251ca103c20705be1a641fc420785be256c085c2df17ee042c2708bbf1d3a081a270c2df17e22fe42e994f115f21154841814917e64a1c5f6863d17d61edc1e483310a5e24c446b8399094e3a742258d2082172fe45fb810b15fd0fe61fc820797d20b7c2708aff040e00fc5fe420797ee18fc16f8bf10bce113c0ed86671ef6141c9d18beb0e9e2fd45f980d10cc614dc2718533124224a44998b17110e14bc2a7820717f205242fd85c289c30b7c5fb818709c22ff43c7854d08ae4e8c4bc8bf517e62fac0a087ab023e42bc29b8bf089c300fc16f43f99d3a0b7a085c2df02164e8c5f9410b97ea197c2a882df007e2ff43c7863f0fde2b843d985070e9e138c08588c9165e24f408f857b17d60abc5f6410b89c6197c2a8878f0c7e17ac16f83f903b62efca788cd30292031c2da893d128224cc4cc882d021615dc3fc84a70a660474270458191360ada2bfc5470ef515ce2e9841e8a8b0cc408c93f0841700540688229090e11fc2a2820b0aab1f5c184454581a2198c10b826b10e24944972854507c20c222a4c21f0716034420b4545871a034423a420b891a034424e4151846608841e3821e8243152c09040bb82a209340618b33017615ac105454187260e1c00a84b5902e0cfa1c9c187096a0f5c12ac8a70145067e0cf93bf25d6215c33783391ea61c2c12a8393054511c603b84708a1b143423b453d866e205c191453b8dae1b743bd4539902e0e1a296c43b083a2a6c00580bf0a35144681c85108a57086c1c2821908ed14961718521902e017a28fd47126e9146e2058f6c8a33205c23c4513a076093a288c9ab08f1143e33a824e8a1b205c16d4249902e07b6112903b00f900ce265803313d61b3c3f28cf3106e20d495a895f049207b4120940c8a0b169c02043b18cc205341d844ff828613d2003c0071dcd13e600393ba89d3001c33b44e5800e1ad200ac0070029019e00380668303001c0c044e1800e329226fc0072a0913760038ed089af001c9d744d5800e4b3a267c0071dc912de0039166896b001c77844b3800e3ab2256c0071dd912ae0039384893b001c595449b800e) (q (ReplayFast.packedGroup 6 0x42c0d183ab12921914718932b1c760f5408c8093033e09a4227823b289238fa0d1cc4f00a6067c05f810b12b606ca0cbc0bf00ce03ce9d1819e8127014c0cf80bf02162c8401f8ca9158e256c651403f807e067a029c19f12b6014c2a6819e80a7024c0cf80bf0d1a180c4538227079e2b842de87b301e6014c0cb8c4f18f9065e43888d724a24b940a58663218612ac1cd40f3833e03c6a788ae101e202fc06a4093833e02fc0338af9017e2c8443892510345014e0cf80f30d32014c0cf887124a202fc0cb809300ce2be459081a3833e02fc74e8b9520762d620cbd3611a09024e08581190126191c029842b10ea20ac467886d033e1e441ea85df0fc20d7435781b715c208fc0a4807b0f6653c43f6870518b20f8415440f3868a02fc0a0819701261fd43d5879120f9024e0298345017e024c0cb814101e61eac429907c8127014c228929f033e1924085887510da21c492880bf173a04641ea80930cd253c488786888127067c6548e9d04f9014e0d182270662042c215834510ea233c0cf80bf07921244029819704ae38ea029c1a3044e067c1a28875119e21b443888d7017e042c32481d500ce04640498a0d0f12540471f866524aa014c11c813d0d42078a0ead4d30a8e2be48b98ca917be38fa0d1c227033e21d446780bf02161e440498040833f042c0cf8205017e0cf400a8211075621d446781a3044e175c04941a3817e0cf40cf82050216005410883ab10e249443d78a09114e08041d1909f0789067e34a8266817f11fc1f683e919c211fc1f1822707da02fc085819f1a06124425484f117ae34120cfc6490bfa2cc434c80af18b21fa468240bf8fae099a018d3a306e100a614b854d052e4f840d180bf005200c414b846505a6205c6aa8e3b021607545ce81ad274638c45a383c305b20f346848ca9033e089a16cc2d91b2615c471b41d587ae0752169c2d9052e111c224926718e61534a02908313bd02fe01481a305a60a5c2a6810b0062205c1858e3b044e02fc1e68491173a371c1f5911c83470a5c2a681a2817f0f5c085803103aa111c05f42d3902e34220d1c961052d00a617582ff05b200a440b8d92817f0b6414b844924ce31cc33980bf034500a614b866700620c8440b8d551a120c2c113831d062a1de4169877b0ebe38c43908741019238dc000833b028620243c18e3f005232a447487e91c76371c324843b03d23a8219dc2970216199c0188465277e203c6548413207621fc43989ab0eae02ac93d8dc7035a4bd218ac297063a0c2c113810b0cce00c418a93bf101e202c71b8ca90812104c3b4903b21fa0b9c43f8e310156208a18ec7390eb61dda18ac7b30e161c241e682970cce00c4013814314821e0471f8029195223a473b944b1c7622046e3884710da10ec1268b9d1eaa2832014c02913bd0c2e333888885ff0bac9f0829685d7153414b42d99d3a0a5a169c7470afd00c601882970082088c0854041a746019a018c4f108c60a5c23289910216010409584f1019609bc06d899108ca010409793a902be09741478297210600c43348227079a118c57c88471022203c74f86ff0a9a480ca2788d50e1a06ac79992a1201a205c3ec8d551c6202c480742cd8c0a0afe0f79130852f005440b821084fb364c81d8e3684d33a746c9425b9c0638247748e0484af2754a8041b5836a0d041b18125083d06d627c8359059d042e0858c3927c60b4a085c2d3021606d406a410b82160b4a0dac2d304ae17dc61985fb1612173412d8bc709e2169c40b8c2115c2229c3d98227089a052c1e78e9d180230c411e866311021a4c43688db023a06d4489839a84b70b4c40b8c2129e22b842de8257a4060b4a085c66704ae2f1c0f0899104de4ea49df92eb16624e8c61a80a50292057c3d98c31185e197c9d986310c9a30e49018c35166230cc2a885cd0b6a24f440b878f1332308466b92af0215095e12d8257044d096e74e8c010cce229c61a8c310cc2480c2fe8c330aa2096c9d18c2e84b707ec278903b110e076c03f861b1871095e33381fb09e2480c42385fb186623a461a422784ae37cc11388171bbd095e9f1845e844f117c113803f1be5089e22f8e9d1aee089c6f6825709e232240ed844f08ae40cc4bc8c1b1a6e11f46d6425788be11fc901854d044e37b4334845528164abc79989791836192469b919d032e1f22113d3a308bd0856271833a8367065c81c8dc681bb1d8c10a83df08b2083c06e827d025e06cc19c8459063a103415c92790949085629a854b0f5e085411341b3901a0e9c1da81b2842b037413e845909721d8c9a483a7076a083c0d940dd88b203743b1928c81bb152c29a82150f5e0374113c01500820e1403e837306460d4c0bb84e6842b1ebc0e9c0150a4906ce07581cd03a6020c2ff415d814e205c11240a7814e155424640a7830e0d140ae80a708ea1e4421682290c8e024c08c802f11a623344678217105e21bc4c6899d2066123c0fc87f9092e4efc9d482cb059a08043d9814903d617cc0d987ed09b208520aeca09091e229c11493db044e191c246814d0bbe0f5410b815c841b40ec11941c585f60c2411584e906024f1418a41b188563b720d7c74104b61e9442041ad928a01020c5c18d0a5905de0c0837281bf109c218832281974ea4039826e8187030c1a98425059d030e210842b05b5) (ReplayFast.packedGroup 6 0x2be419f402583fa123422b802512f20d8a012d03309360ab41ff834707f20cfc21887ef04420d24033834506621e441e493c5093a078433793bf25d60d0474f934b0ebe076425487c512f6107c3c188cb0c9e18c4012835a83fb114c1ff834707f208841a48ea909721d8c24e817f09ba25e419f806706c607f43c8850b21fe14a42a590f487ff11fc1f0831e87f3534c0334233902e093a0d5c1ab06e507fe2be876309723a7c358848281e70f8413b80f282a31fbc119821f02a20cc421681fe87cb33dc3c78cfc87c70b647cd42c187c60b7c160905887c7415c169905e879b09cc7ce43cb8c4a156c3e287a2878b433421b84130bc10eee1348fce874b484414b8fda87470e8c1d243b584d23f621d3c8510eb626a21d2cf9d04fa3e8a053c0a7082d0e8e175829722750e6e44d92931415081e00a833e835b04ac10f41ab8736205c0d581b708f106ae9a88817035a30fc231854d26e2274434680cb0c920524723820700ce057c0e081aa835b205c9a88cb1035a086461f41ad902e4d446588e9d1b36153461f8e43207621fc4398d0f061606b41d18066835b153423281ad012a01d4a2e43a3902e28dc72391730256392a1cdc325102e4f8c6ad433b889e068e10b81a2811b046c046430788a20c1a0f2c4350a9a199c5e6833b18d60e6c64b8ab903ca115c6568979197a32cc05884e3034a00a41cf433b886a40cc64b935106750e6e21a854d27c20cea1ccc45d06720eea1cac4ad00bd0bfe0f782ff06910e46219843101010e3e86390c886e3040c217435981621cac28141178f02045a00cd3a925d64efc137810900310cf62fd860a8677205c65e43278af22042171c2e3229209cc89d42e385be09f489c42c79d3a367a109c2d304fa483a105c1cb2406074e10583e303a5082e0e9827507d20c4400a82e30f221fbc8198303085213a40df81cb078607641098457275208ac0e2815d28aa0c04105866b089e0ab43a78407217e4dec91e882f058e1602014c53700510c56269802885ff177401442eb899a00a2170c4cb00510b7e264802885b3131c01442d3898a00a2160c4c300510a5e260802884fb12fc0144273897a00a2134c4bb0051099e26d802884b7076423e41478cc2051a12bc2170a6102ee1f280ba81fb06f407e407f80fe0052084c5bf0211090e2c7801483ff112c0ff414783b6051a11dc02909c225b41fc410b87120d4c03e843f070e0b6c331810a847318fc32382c0844f057420b421189ca0c0a102c9a52239080616486cb05ee0c9c46188c112e2257c3ea41f78c5e39ea0f9c38507121d2c0f1d3dd03d9075675383f081170244045802282fb01bc7b092e302f906de9a880148037004c00d809683670174170419fa7c20052057c0af00510086010801b01c9026604c8028832f13cc54d413f8dba4c1a095c4a70051042e226814b0b2d03ce22c8a3c81e30c0c13687c905c5029e053848681d3177c35740d59e660fd205fc94902320e4205ec4fd0c0e1eac0a084d5036a42d205bc4fb166902be2ec84bb098e3ef204dc0e90051024e237802880a71454014403f891600a2018c5f3005300a401f83710062382434c803f0052381c0188e090136042c0298e0d08660dc40498227015e2e14298853f192102be01f8029006238244a28370812700fc0148093006300a401f8371015e169c0188c9121060352018c029007e38141b880af0062169c04d810b00a638343238667016e2e140f98e07017a360c81d844f0d9221fc2d78db5135221cc086875b16ba21440d78d3e817b00a401f8e9d06e102de014803f06e202dc74e8d82816f00a401f8e050cbe00c427685a70136014c70687ef06e2199c08581d92076221c12d82de815f089c04d810b007e00a40298e0d08660dc40578b8516f617547038649005200fc9b88370815f1edc04d803f00520dc433380af192223a416f40af807e00a47028029007e0dc49d481490062014c706810b03b202945988e06814b174c05b4031805200fc0188e02813700a401f83710cce298406384f10216014c70686470fde0764975874f014a4d34057868d1c06192429a8e071c0a138c04d853f1c11026e2a8809a814b00a401f8371014a4e8c70140a5807e00a427893bf275216f470485cd0f6605241b8866700a6383408581d9014a1a2c3248e071c0a02de2a884e30cbe09ca052c029007e0dc43338a6109e24bac27680a5277e4ea42de8e090b9a1ecc0a481e10216014c70686470fde076434286311c0a153c99b4053805200fc1b886670c9a274c0298e03016e13c40578a610d164ea497593bf0b9a031c052853502921d3c3d985bd1c0a18c470484e30cbe153c29993fb0b6902de0858029007e014c701864506e202dc9778db5017a17342fe85f7170a3824121813f044d02de014803f1c0e02fc05b8db4817f00a401f8371025611742318227192223a41878e08817b00a401f928f06e102de014803f0216124405b82270127229c7044053805200c401fc053007e042c278845512f2081423f83c3255e07dc00a82110fde07649df8a091d524ea43d98227017a0802029c03f01e213c201fc19f00a6192401f854d2815014e04980530216065c563803f01e638bc5ae92af1a9d024e01f8be300a602fc0858b9d1c761acc9578d54807f00fc04941a382321662049c19700a6))) (q (ReplayFast.packedGroup 6 0x335c39083730a960ea407c877b0eee0074116809f03264ee415081cd06ea051203bc0190fea01da056c0f1017a021400c80cd000e191c219866b102e10fc03e844d0f1e042443f8883110a21cc4cc88bb04be1d2c81c87f901560454091872127d2089406880ad064610ec37480c2815b02b416587270e460b0c50c830482134fa40f640f1817a205c20040bd989e02163fa808501c602f433592df0d2e042426a90330fae0adc188812501e104263d584d5017a152c3eb847f0a76082c0a24085914e0212061c1f105cd0216042853901860fbc060c4b70fea135407180c1102e100421f812506620e6c50580950156234c07c89270a96044404e81b88187006425b87f50f5613543f7866b1ea2038c06180c1102e0e24200843f089a0cc450593e9119647040ae836705e20bcc177904f240a08b48d340858fea13543d58393030e229c1f885ce8033005400c815f00f1006613780db277e4ea408480cb25d61d6c3af8015003219bc0f0818702b2038c00381290446003c2a5808502e105660718019080200541c2818704de036c9df93a90212032c975875b0ebe19bc0f0811b000e04a42a585eb0f1e0564042c173010a1eec0ad804908e105669d48015148e1804a428159216905c62198541102e100421f85d5075d057e00a866f08c6078478293f9275209bc065815f01b609749df81090d62056c094401988c625e43378019030a05c405e40198cde078400a8655003107ee210842d070905d60ba81fa84e7103c2068409054a0d7c15342678c960c320fbc1f7226d089e1138fd6845308a47d742558fee0772123c2e10799090612082e104e63f32120d219052e3f8a119c233240e0b847e24233852e09cc7e841fb83f6482a114c2972351089e14b920c842308448e1421d852e3ebc8b88fd684230a5c7da4207852e3e220fec807002907ee14b8fd483ef0a5c7cf41e585b23e720d1c635157105d613482d91f9505361698f8c81d3085c0a686610bbe068c08c83d501d205d41fe886b0f8e0d320f1d0f105b23e520e8ccf719f22f7413f8cde828b05147ec8297241d06362f68c1682f305e416f82eb1fbd05e67f282e1246900ce019863082df05bc7ef82731f9505be14b82e124290526969837d28e21c320a2c14505b23f320a2c315076904ee193880e825f311c08c81039bae046c60b40d983ca085c10e8c2681a7439c871826721c902a60fe82d304d244ea04ec401007e0dca032c21100bd00261138486800f001c12a8065002a3c14046809d020602a4782801508ba038c08980d3114e158c305833907be10ec119831710fe21cc288810d24f2002406c92c08207038c28c811301a614f41a88571049d038608983210a7900261ef845d01c21f0414081d10011038622e8f112206036606c87bd067211740818aa90eb607da004c43b07be0ce41cc8287031a002435582b3145a04bc09d8efe8153001c05d80e1000d02760038f05002a095407180778432034a032c255000e01dc05488a70c160ce41ef88f3025e152c032407784aa001c22e88a70ac6182c1ef807722064b0404e8f1080ef04843ad854b0ac600543de810300ee1dec38585248243158c96487bd024104ce3858e7281c3229c059406581c205bc0b08064819f04ac03e4007800e023600a856309721d8c3de8525092609dc4e482b91456178c3b987790dbe1212003c54101c602340678007002a0cfc1a5852f275250140a483ad0bbe3cac2ae4007819e001c00a8384800f033c0468007002a0d2a003c0e3019e081c00380150436229c0d183ac819f033c071808d134a205c1c3838906a6078c13540cf81c61fd403c80cf0446501405140cf8fea01e4071808d102e0d4c1d5887510da229c1d7828301d1023600a80e3011a033c0998079102e088c1428015066e121c1908447168e176c23c83f70a960aea099c0cf002a02344d2811301a6205c28740cf811a00540718387019e269409983730a960e2445381ed03e60ebc44080ab029a177c43684888267038c0c081f2819f05e4051408d802a038c0ec8145070e0e143f7864703f60e240bc83fb02660ebc4ee840106e6023449880cf00f907ee00a8145070a08941c3843b0672117407181fb042e113c453856303e60ebc05583b119de1ba42008eb106e105160718015102e14bc19f82290436005445383ad028a12c2114c015084a10ec0bc83fb02660eb41fb803b0aa216ac1ee8524828b149408685b0813b02542a582b1261251ec04f81450139038e11080e305b508861ad83c9068208a40a493a9044108a662782cf273611dc16882292066020413a8791048e0f241a0835b08d60cc43f7844b0482133c30683a084830f1c4b1826f27524bac9df80db0ebe1ecc0f5803104823dbc3c092a7145e50d438e808485a30d6c2358ea907422e4c16783f905a2265c46b8bdf0afa0ee21fcc35b001d0b46168923f01010b46168834107931f5c13a42d1830e114c1ad8b93059e1e4466b82d10a964ed43b1840d08fe17d402a4363a3e209f48f2435ba6c209d21acc64305b601f42718358869315f405143478c8a2d742c98358841b083423a422188d6052c1d041b58f5606d40a090b483fb44dc13e914280f307f403c8817070e260405e407983fa14e4033854b0cde009403c92df0b1205cc9df875f09321eec03b41fd80ce) (q (ReplayFast.packedGroup 6 0x1cac9df92eb0aee4ea40f5876d0ed605e2029c54d0442152c033811900ea115c00680c3006a02f49df92eb0aee4ea44b1808300aa07ac3b680531c5a1a5a05ec0cd0739020e2a686050a9601d49df92eb0aee4ea474f876d00a6291c25040758a96019c2a680c31d7a08840068015006a027415780a700ea02f408c8083019b0cd43c887c88107085c04140c38a9a00542a58479001e0274006821b090e030c1c293db055e019c1a582210c8a1b2445383ac818700d42a68015066e003c0068487013a086c127854b08f215c423b408d82560f6a041c94910e249442a6903b0d92229c1e940758a9a08842a5801508f23af450482af114e4f6c1ce836b076e1b24033400d8a9a1d8c041800d01e60232006c0830ec611842a6803b1d5200d42a5800d081a0ae49da80c30e12178ca2a880d07961e0405c84610ec6204430e9455081a4ed401d80750b462274a41860b0691030e2a5854d006a00540ff40b980ce2694060400d81061d8c23080350a9a00542a58319001a11fc50b82951e261dca006c76308c2020c9ec92e7001a153401d8319001e3aa401a801501721dbc14a829128aa203450b87850f0210740618f3f088102e604184610ec60c6413c854d006a00542a5877328aa0492041c4610ec602e404183190d720382041c54d081a4ed4046876308c2020c7b3876301721dca041c0b90ec611843b994552826203203ac4610ec6083c0418131026e022403a40b98ec611842a6803b006a00542a580b91e265154408880d0c4a18740708a2b0db61b742d180cd01ba3a7a070c4610ec6153407040cd8a9a00542a5803501721d8c23080cd081a038675587af011903362a582f508c21d8c408861d0c4a00d42a6801528aa20343b78ea9276a033418d80eb134a0e8a066c721000202e43b18461019a0ecc75540cd80760ae43029494817b087c453812b06ad02d6331821702963fd497240a58226089201ac54d006a00548198524806b40cc052876d057a153400a854b0a6a06ac05a80670a82038c322803b0ec61d6c3af8007001e02f44d280c10cd60334934911d047e093412880350012050c2c18150819b156433580a50ec61db43b5854b07e23cf428e80ed03e207a40ea81af0b1a189a05ec57712c61ab205ac54d0076153404a80a50eda02f42f280b501931d6c059866b09fd031e0a185c0817b02942a6803b0ec602f4059866b0bf2156431340c3934a13740bf838e814b1534819854b000e4bac05293490f72118406380c328aa182c1a98389087e142c1d740c3800e019c4d290290181029697580c30a9a0054052800881874bac2a6803b2066152c05280c3016619ac2fc84f5247a1efc3dd816302da032402e814f28a9030e00384b705da019c4d283f101820814899866b05f20bf488c902d004218a48dd9416814b153481980070a9600ec12680bd00ce26940608adf0f7e1eec06480a4818305fc26e860503de431205ec09507d604e4736876f0ad900d61c68035071502965319454813b28240034013802602440ad4077a63e3cb478e40758ec6118410784a301dd00ee060803b0222313c061403b807603041f483df021d00ee03a81090bfe152c0608077167652c401d809d0246148204ec03b0182042403a85ff003201dc59d8007019a152c052809d025202f4a5887f50eda045411d846101c1027603b80c1167600ec04a852080770304084854b29622cec03a85ff00ee150401d91e7102e0272094c0c11676001c03a81090bfe1dbc060854b296201dc1718b3b00320334052821901c5049678987c51019048e04a8052822b1fd44068e9f290a1bec386809502de1fdc12040a583b610041d7807d087e0dcc3db815501490426060810902230abc0034109818204447bd80750bfe0454084807700ea006406687ef0472205c20083af00fa10fc2e982ab028e148c8f7411580ea044408483950bfe055a088c10900ea006426e817f0c0200ec8748c9f0a8104260848c4f0181030e03a80190185043e060807700ea006429083eb0187180401d80c2821301dc06087f5000e04241f5852482130fd403a803b0c02030400c83dd018713740bf80c32189030603b87f500ea042406087d7021d030608480770fea01d400380c1021d042603b87f500ea0424087c4d50c0200ec0da410980ea182c084847f00bd04261e18075003204249ed810f0389042600383ee81e302540e940c38032269205ed033017a00644d280c2807700ec2b98364818702f403a8601003202b40bf84dd00ee431440b8230817b02b415e80770fde01d400c903301c608e40b381ab019a03c406180bc81e3086421f8401075e01f427181468187006405687b900ee01d481980bd01c603343fa824910fe21cc3a590390156043427b8524817b182c2e340ada066001a03bc075003201dc042c015075a086c0078385055e1ebc9ed834b014e0ffc19d80e280ef003c232800680eb01d4453800e80eb038c0568085017a001c3358019134a01dc3aa87b907d6025403a824d1cda51743b6876f14c6204203bc0bd0032269403b80950ea901de05e80190eaa01dc05e83230afa00644d2808507d6030c4cf89a1123220bc07885350a960d641b940f18c8e517407c809f0156254408681930399030e05e8019134a02141f58077064615f4078878f0332001c32384330ff2) (ReplayFast.packedGroup 6 0x1dec38585e302ca050c2088415029e4cd42c380a1136d00d601280750ec6005403d8009000e003c3f78045001600d41c4843f09660d4c1b981fb0a7a076c3c88331055a222a01ac057004a01d43b1801500f60024003800f0016115c3eb80e31d7a019c01a8119017a085c364826b00ca21c4335925111ae203c1c08068806b038c005836b08d20e2c2a4836d0bce4c5c01a402580f601d40068007001e0114005805700be020c64f80590d2e13740bf8025010a07bc3028079053e078a042c00d00ea015c02c8045000e003c3b1807b00be020c34b8025001605fc26e80850c0a0054004809b1eb207bc16080d305ee4382042c00b000e05fc26e80e300f601d43b1801d004204f406081ef0c0a179c08c90668107002c085405f80f601d400681090fae025405980c90bf214ec385809880af01ec03a8763001a042400380450016017c22b805508fe0f0c07880f701f2027c0c98057038901ee62780750ec60114003843f00160e2403e807b070e150400680150106038c4d280b504e207ca041c04500f600c41c3407b808a01d4006810900f60ebc2fc855900be19ac3ad809507d604cc063407b808a033a03ac00d0eee1de43698721000e003c3f780450016042403a8389087e076c226807b01c610cc32380830afa51542b382250822102418e8737064605dc1b982ad00be02141a9879112f61652042c7ef02720fac1bd839727a9020e0228075014501ee03d8075008a0e1c0068779000e1ddc369800b002a038c4d280c10afa159c39b817703e501ee006877900ea001c3bb86d300161d1c18e8567017101d622b807b12f201d203dc00d0ef2174437d87770da61f5c386407580ea11fa03cc2ff0c0a43a203ac00b279a001c0bf84dd001a1de41f9829f05fe18140f14069801608341c64007800e002c9ed806908fe0f842b44069808a002c453808501c6191c9ed83ff002a0abc3d780a700d2113c03286c3035901a6022800b114e0214071864708664f6c1ff8015055e1ebc05380ad066a0f041c583d50bbe0eac3c88119017e21c443a887b036202f403d88b5119e268c090835d286e1d3c180823f05921c841f082a9060e28bc06b406586ae16b41e940578cd61722022c465102e001c007403b8e1216e2017c00d0ef603e478c8092803300a489740138a7626c2005c03b001a0274754896308c609bc06d800b27f20254984828d009a513c15083ed00ad002e005826f01b64ea406584630076003400a8079003201140b9847b011600bc009824b0466038c111807d00520dca022c00b0032005403c80e30446028a00cd3a9019602747548963003200ec00a869501624efc74f847f0ea2291c0f5934b018500ee06e808d019900ce9dc802f809200ea005c09d006615ec0058463005e2604006808308f601141fa809100ea091c11982d91f41011623180330af6020c23d8019005e01a400a8079130215040058ea90306029488e804500c9020e0178015006601e44c0854100160afc00a803300f2002c0178981001a02741fa8083053e07bc8a082d32291020e04e898107ea4ea452380cb003201a42bd84630cde003407c809b1ee24efc14d92a7290604d40c580c48067002c231866f003200bc006809d04de4efc79480db04ba026c9308f710105002e2bd809d005e2604337846301be03541ca80330032003475481e100d2032c88e80650876062c12c800b032e531c15a82d709d626da06fc033005e118c12980df0af611ec30240df883609ba019c4630cde00640178033049618147998f3e80673aa406f84630cde006401781e10f3a26dc2c5858501c20fac1b483610c0a107401981df0dc90386231809d1d52258c337802f13020a8c1508f71277e02543e285410149037e01780dd9302033604e8521001d01d6048803a805f01d4006809d1d5200bc2c4801912c64ea423f87d725d64efc3af81eb01621d4452392c71d3e030e09a9422816309bc06d92eb275200340b98697024e022c3858609054900be071809d096e005403a802f0b860fc425a82cd014b003413793a9225e036c0b9808b07c500be04e800f0c8e10fc1a98791005e170c1c34075813a003c03a80a50a42027422a83f32511029604e84e9062201d4071800f206602cc26b816928360ada03ac08d0b8601d4188408d801a027422a801925d64efc3af93a908fe065402a808384de036c9d48991020a06fc0dd92a71e4603e203ac09d001e038c323843303b21fbc754830305f60c2418f82ad10f1014e92293470ef5011e3869087008d00ee02780f8806b1134742400d8a9a0054029800d014a14342a680c300a6005400380750c8e076401d8565001a00d429e80df0fde152c29a82ad0896205c041807d06e606041ac872b09c6245448e8347073e0d9c43d88b30f120cbc19981f905aa017c086869b047e137c1bf92eb0aee258c3b682728107205c03e83730302139c1a94075902e10fa029c0c30a9a152c01a85350442014c7bd87d7060608ac13684e301621d2418840538a9a115c006801500a625e405340538a96019c2a68221006a14d4029821700ea0c9419482150e9e4f3404640758a9a08842a5806700a6085c227807501863af401a83910fde14d41568c4f01060d1c12d84e3043d020e0ec836b10f2119a029c45712f2152c061854d006a014c1b5838b06da)))) (q (q (ReplayFast.packedGroup 6 0x1cc17480592729018e049803903820efc2d280430082019c03580f504120084054819d0056018c4bc826280c70704031406b83820efc021801101420d0a020c0410109018e01c89ff07e9008601080ce80c309a47c8402b80560d8a028c00d00930124108403d807a0352023c26903c900ce00687790a2e1dda009c00d002500ae134804680470dec1be843b0201000e006806500d209a4028802300e200cc23f8061038e02544f9849500060b1401586f900c5000e006803323da01ac8e5846d000501ae23f802b0dce1be437d9223235a01ac62e91ca80571c349ba86d900564b4c040406180a211fc006806500e201a4019802304d203e407b81e50092018404f846d0fa203b437d8e9f0f8a1e0484380590106067c9f481450c5214241508f39049a0312038c069001a038c017809500a209a4006847f01b602a4038808b0a4e33d2038c05108fe00bc04a802304d201a4032800d01b602a4023808b01060f4462a8cf50052384c2d48de08047014403480230136025415492b900e1026e04d80b90c3a030a04dc023005e008c0288269001a01a40e380e3001a008406d80a90116011c3f3800d01361b6c3bd409b88fe0034a81917f06fa01da045c46d008f0b4c8f4402380a211fc1348069001a00cc01181c70382025402386d525a61b6401580c701031424855918123d601de1a78cde805717a45254023801a0194034803300a211fc782826901f203dc0f2804900c2027c2368023039a043403b802b01ca09ec2b583bd034210640a98081036e0dd405a40818e120034019804900c211b407c80ab01ee11fc1c1818703ba2bd43f781450a120d1405d947b0a860f6457384230722110c3be88e111ca13b40ec8647111a231449781f9045e0cb4195826110e20ab49288367047a03fc11a4077808e1b4c36a814503fa0f92011c00d00d200cc134806503ca0124028806108da03e407b809f015611fc0de816b02c2008c026807703a2409421e814880ef003407c816b01ee027c0b08023009a3c14150827717a901c6006809280a301c4034800d010620ec0e5806500a20fac006819f0f5616740a240638f66007a028c1cb00d20034041883b005e012413481e500e201442398063001a00dc064851f04aa0512028c07100d20034041883b0386072c134805103ca01240a28077006e07f4239825480ef0fbc36990870e1a11cc37e8509020e02d2038c069001a020c41d81cb03860fb41f4809b012601440a280770da6421c0384077801a03dc04980a101f2027c1e2855280c71da43699087003d009613480370c06018ca02802500ce003405681e50bd21eac0a287f7034a085c0c640638c06003403183f307e21c2c34b877680e31f1c076406388fe069c030c26905b23ef2024c26905b23eca01ec26901b5009600680248073003402b4037806e00340ba8057006500de00680371faa0b4c7f2403785b20bac915403183e21472010c2d304d242a2007c14d1f11001e0188007001a0b4c06840078196003c0248039263e01840c389fb09da4ae4006803105a60014001803d23ee00dc8e9905d00da039c04b90171e5a116c00386a50116180c17682e5004100f60ce8191216203f487b4037806e46c410091d28073000c018800d0b22018c03a8565001e061c0c4819d05a64e1c02491f7246643dc3638037053246c4002803923a60d5401e81d701f6224444b895f10c61bd4096905d03ce039c80b406385a642c2007c031001a003a018c0312472018c7f38297243e000c0c7819b21f603f485c406380c600349178269243e012402b931e80c7018c87d800d245e09a490f804900c200c491c818723be020485c859121124ae42769199000606448ff80712372080483180e700ee116c2e5885a8103018c87d81890005018e0189239001a48bc134921f270e49040248187051201bc43090b90006477c0308187033a47fc14984ef23724664164803d03ae018c44a82f7118a418c19680e70446073c04040ef874a03b616c83ba81d7003402b80e3810620ea06ac00d01aa473a070c2eb05a63e22038c0712311017e02f80410625037e00680f681bb07d43c780d880af00d403e80690149011602b8035008a017c30140bd8452089c10e89831f8900e605e828f0071034e069826905a6487206dd1c305a6471a067c0cf2159035e16990ee81ab09f48e140d3842648b2068d22f04fa4842067c27d2149033636d88d48197003401a400784ce001a064d29d000d031e19e800681870e9c00340c1858e001a05fc265000d02f60be800681734dc400340b5a616001a059c30b000d02c61458006815b4dcc00340a78b3e001a052c9df000d028e29f8006803f007c00340a19d3a001a04ecab9000d026ea7880068133334c003408d94ee001a042c8eb000d020e9d1800680fb45cc003407b8a0e001a03cc665000d01d62fb800680d317f400340658bf6001a02fc649000d0166333800680af19a400340458d16001a020c64b000d00d63468006804b068c00340158082001a007c2d305d63f6a005d0eb04fa43ca003c0352066001a004c70b1099001e01a8057004a01d43b1801500f600243ad800d0212001c007804500160e2421f807d096e0d4c1b981fb0f220cc4068864325ee0ebc33580590e421d043fc8143132e4944124823d0b8a269202cc66b0eb6) (q (ReplayFast.packedGroup 5 0x9a029d1eb04d247d2005c00b015100be00180628043000c04b40018002003422b807b00b2000c03380cb08fe015c05c86031076029c9da89790c461a5c45380b10fc616ec3858020800300340018067008a1684023807d1076005c006804700fa20ec453800300ce01142d0802f00021ddc3af875b00a20fd405b801b0e1a491c96987e30115014645380590e160a7c14e85e302ca050c2af84110812172c268856f06ee1eaa000c8a700b2019c39087690da6000456f88110ace319c38680cd0822102438b829f053a0de40d380b10fc641c2023c003007500be001802f00770034052402f801a000c033802f2752168403e883b015100be065877b009e00bc01d80458146011201dc0670b4205fc9b6807d093e02a2017c0590186023436f934e804f1b6c08b400f801a1dec010813f001d002601c800901960034001807b2736115c3018697114e14ec02a86950e16009c3d5802f01a5009e00680090196000c01c860300f61a5c29d86950e1605046e78b6f00e23042004c08303520024065800300ce30940ee843300c6003403e88a7014638646f18257192900260018067001a0f5c40b8c430182390c2128223088e08dc6af831d1a2a02cc004803b1bf6009c023807d0146394412b8cb8808f032c2e6800d000601143018e5519723b5407487b725d204346e9832f049a10eca4b40358abe156c301402f8f2a1e44728402395ce4db4043817a800700340018034802f011c0fb4003801a067c0298065005e01a400680831076023c04a8089038e07040e58003010a187c311947f00b6005c28f805d0055005e02c84f3002e008c20584110275005e3bd8779002e014416e86df0ebe009c068878506f5017628f86e311aa1f44068405b801a0df40a4877b271e017428d820280a701a4006802f039611fc0478095038e000c03287ab00a600142ce860b215e01dc8fa405180561f2c069402f81060034034883b005e01440a281a9017501463c48051048602d2028c069001a20ec032802f00a2000c3ee87c7015e03bc0e181c9143a0184039800500b60d547cf8fc508e615d46dd93db0fae125205ac065001a01a441d802f016a0f7c1f587c7092a03ba05dc0690f56147c1f580b5812602bc05a87dd0a3e051205ac093015e1f743e8870b028a2354077400b8016062401040ab8fee020204dc13f015101c608d80208017002c13480708117426c134909880c3018487582971f25018616c80608103040c1a2811f025d01ce10390a480e3035c005406b834a17c410b8c130f1e305a007c00f01c20b6485640638072180a027c063051200e407c804f27ca1a8c2db831301ee) (ReplayFast.packedGroup 4 0x2639c8566800f03ac0068005800e024a000c00d001603e400780cb0016000c006809f00ae180c03c80ad013a17a402f80c5009600b4026804900021ddc004938f0052051405e800500e60d543678e92801f037c005c1a9000600340528007001e1b4c3b4801f210e0a7c0418001136a00340018045002a002c02a807d019a014c00480dd0031003e0068003008a0054003800b00aa1ddc37c875b0012020c0098001008e00a403e88a700a2006c1fa93750e1a491c8fa808b23e64b4c055400780060034003804100cd001e00680110196000c02b860300f201fc3bd813f0016001c069824b01b9001e00880cb001a1dec02b813f007a11cc00180550056180c03c807f013a0004056861f0ef2002c01387ab271e12041b780070b960d141b482bd001e01bc0278091065a06cc4618173256a03643e6811d007e09148bf40118072003404d877a8017032c001800d08fe015c3018079017e01fc03389fb0022024434a829f0dc2000c0a0800d001602a4069806b013205cc1474011801a032c00180570c0602fc00880f5008640cc5738020802301b401080110142000c006804501c9015602388a70006003403e8c9f034e0c3c00a83d7079e37ac6f280a11aea003400180451832321c10b8ac710e2494481d8008802b000c00a40278e2a))) (q (ReplayFast.packedGroup 2 0x1ddc00580eb000601540578059000e1c2c05188a70eb6050c1f880310bc600d42e5800b0006003404e802301f1001e00580cb0072001c02c807f0a3e00bc075800d01f203dc00b8049028a003c3b4809d006e1fdc23981dd0142092c04f801d20660312007c00d0196001c02c807f005e02743bb80330da6) (q (ReplayFast.packedGroup 1 0x2001c0030076002c01b800d000e03ac0018055015e0a6c06580750352003c37080bf07ce1a3c07c814500ce012c01287f7010201ca007c0cb001a) (ReplayFast.packedGroup 0 0x75800d000a011c0018769000e003400580eb00aa02bc14a870b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39805 : (runProg 6 (evenMask 217) (s39805,get4 s39805 0) p39805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [60] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h35 h60 h64 h72 h78 h80 h88 h100 h103 h120 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u99 := (R u35 Z1765 35)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s39805 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3207 u125 125) u128 128),Z6952,(R u1 Z3 1)⟩,⟨Z746,(R Z4166 u78 78),Z7724,Z746⟩,⟨(R u29 Z1478 29),(R (R Z5105 u78 78) u100 100),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R Z2291 u124 124),Z5700,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3463,Z7202,(R (R Z164 u8 8) u20 20)⟩,⟨Z982,Z4416,Z982,Z982⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5240,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u64 Z2455 64),Z6010,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R u1 Z421 1),Z3633,Z7395,(R u1 Z421 1)⟩,⟨Z1165,(R Z4907 u78 78),Z1165,Z1165⟩,⟨Z1947,(R (R (R Z5374 u20 20) u100 100) u103 103),Z1947,Z1947⟩,⟨(R u113 Z2614 113),(R Z6323 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z562,Z3830,Z7528,Z562⟩,⟨Z1359,Z4997,Z1359,Z1359⟩,⟨Z2162,Z5530,Z2162,Z2162⟩,⟨(R u113 Z2921 113),Z6691,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3319,Z7029,(R u65 Z28 65)⟩,⟨Z787,(R Z4222 u103 103),Z7761,Z787⟩,⟨(R u29 Z1501 29),(R (R Z5138 u78 78) u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),Z5732,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3501,Z7243,(R u65 Z227 65)⟩,⟨(R Z1036 u88 88),Z4494,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1761 u100 100),(R (R Z5269 u100 100) u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2507 113),Z6082,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z476,Z3682,(R (R Z7426 u80 80) u88 88),Z476⟩,⟨Z1203,(R Z4927 u100 100),Z1203,Z1203⟩,⟨(R u35 Z1978 35),(R Z5423 u103 103),(R u35 Z1978 35),(R u35 Z1978 35)⟩,⟨Z2734,Z6378,Z2734,Z2734⟩⟩,⟨⟨Z579,Z3878,(R Z7571 u88 88),Z579⟩,⟨Z1389,Z5022,Z1389,Z1389⟩,⟨Z2186,Z5567,Z2186,Z2186⟩,⟨Z2990,(R Z6786 u80 80),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3361,Z7090,(R u1 Z45 1)⟩,⟨Z900,(R Z4278 u20 20),Z7840,Z900⟩,⟨(R Z1552 u78 78),(R (R Z5167 u78 78) u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2336 45),(R Z5781 u100 100),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u72 Z286 72),Z3545,(R Z7296 u80 80),(R u72 Z286 72)⟩,⟨Z1101,Z4548,Z1101,Z1101⟩,⟨(R u35 Z1822 35),Z5301,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u49 Z2524 49),Z6178,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3721,(R Z7461 u80 80),(R Z508 u78 78)⟩,⟨(R u93 Z1293 93),(R Z4950 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2054 u8 8) u56 56),Z5455,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u120 Z2773 120),(R Z6474 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z600,Z4077,(R Z7640 u88 88),Z600⟩,⟨Z1412,(R Z5059 u78 78),Z1412,Z1412⟩,⟨(R Z2236 u99 99),Z5606,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u127 Z3043 127),Z6832,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3413,Z7154,(R u1 Z99 1)⟩,⟨Z931,(R Z4338 u103 103),Z931,Z931⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5206 u20 20),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2395 45),Z5899,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u72 Z332 72),Z3581,Z7325,(R u72 Z332 72)⟩,⟨(R Z1142 u88 88),(R Z4632 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1838,(R (R Z5342 u20 20) u100 100),Z1838,Z1838⟩,⟨(R u113 Z2556 113),Z6242,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z541,Z3767,Z7495,Z541⟩,⟨Z1337,Z4973,Z1337,Z1337⟩,⟨(R u109 Z2122 109),Z5489,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u120 Z2820 120),Z6562,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4126 u20 20) u78 78),(R Z7679 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1444,(R (R (R Z5080 u20 20) u78 78) u103 103),Z1444,Z1444⟩,⟨Z2253,Z5654,Z2253,Z2253⟩,⟨(R u60 Z3067 60),Z6865,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3255 127),(R Z6979 u88 88),(R u1 Z8 1)⟩,⟨Z767,(R Z4172 u78 78),Z7742,Z767⟩,⟨(R u93 Z1484 93),(R Z5113 u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2297 45),(R Z5711 u100 100),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u72 Z172 72),Z3469,Z7209,(R u72 Z172 72)⟩,⟨Z986,(R Z4432 u100 100),Z986,Z986⟩,⟨Z1712,(R Z5248 u100 100),Z1712,Z1712⟩,⟨(R (R Z2484 u80 80) u128 128),Z6030,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z3642,(R Z7401 u80 80),(R u65 Z447 65)⟩,⟨Z1172,(R (R Z4911 u78 78) u100 100),Z1172,Z1172⟩,⟨Z1957,(R (R Z5380 u20 20) u100 100),Z1957,Z1957⟩,⟨(R u120 Z2661 120),(R Z6337 u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z566,Z3857,Z7542,Z566⟩,⟨Z1369,(R Z5004 u103 103),Z1369,Z1369⟩,⟨Z2171,Z5535,Z2171,Z2171⟩,⟨Z2946,Z6756,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3328,Z7054,(R u65 Z32 65)⟩,⟨Z796,Z4236,Z7799,Z796⟩,⟨(R u29 Z1505 29),(R Z5142 u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2321 109),Z5741,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z244,Z3527,Z7251,Z244⟩,⟨(R Z1041 u88 88),(R Z4516 u100 100),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u35 Z1771 35),(R Z5275 u100 100),(R u35 Z1771 35),(R u35 Z1771 35)⟩,⟨(R u113 Z2511 113),Z6106,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z481,Z3688,(R (R Z7431 u80 80) u88 88),Z481⟩,⟨(R (R Z1225 u8 8) u56 56),Z4931,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z1987,Z5432,Z1987,Z1987⟩,⟨Z2753,(R Z6402 u88 88),Z2753,Z2753⟩⟩,⟨⟨Z583,(R Z4052 u78 78),Z7589,Z583⟩,⟨Z1396,(R Z5029 u103 103),Z1396,Z1396⟩,⟨(R u35 Z2191 35),Z5579,(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨(R Z2994 u124 124),Z6798,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3370,(R Z7111 u88 88),(R u65 Z65 65)⟩,⟨(R Z907 u20 20),(R Z4296 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1556 29),(R Z5178 u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),Z5802,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z314,Z3553,(R Z7304 u80 80),Z314⟩,⟨Z1108,(R Z4564 u100 100),Z1108,Z1108⟩,⟨(R u35 Z1826 35),(R (R Z5317 u20 20) u100 100),(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u49 Z2528 49),(R Z6187 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z512,Z3733,(R Z7468 u80 80),Z512⟩,⟨Z1310,Z4957,Z1310,Z1310⟩,⟨(R u72 Z2071 72),Z5459,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2778,Z6494,Z2778,Z2778⟩⟩,⟨⟨Z607,(R Z4084 u100 100),(R Z7649 u88 88),Z607⟩,⟨(R u60 Z1417 60),(R Z5064 u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2240 u99 99),Z5618,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u60 Z3054 60),Z6842,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z103 1) 35),Z3432,Z7185,(R u35 (R u1 Z103 1) 35)⟩,⟨Z936,Z4362,Z936,Z936⟩,⟨(R u64 Z1616 64),Z5213,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u109 Z2412 109),Z5958,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u72 Z383 72),Z3586,Z7346,(R u72 Z383 72)⟩,⟨Z1146,Z4654,Z1146,Z1146⟩,⟨(R u109 Z1906 109),(R Z5352 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2576 49),Z6270,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z545,Z3794,(R Z7504 u88 88),Z545⟩,⟨Z1346,Z4980,Z1346,Z1346⟩,⟨Z2145,Z5501,Z2145,Z2145⟩,⟨(R u120 Z2867 120),Z6618,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z683,(R Z4134 u78 78),Z7691,Z683⟩,⟨Z1451,(R Z5088 u78 78),Z1451,Z1451⟩,⟨Z2257,Z5658,Z2257,Z2257⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6875,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z6994,(R u65 Z20 65)⟩,⟨(R Z773 u80 80),Z4194,Z7746,(R Z773 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5119 u78 78) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2304 45),Z5718,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u72 Z179 72),Z3488,(R Z7227 u88 88),(R u72 Z179 72)⟩,⟨Z1019,Z4444,Z1019,Z1019⟩,⟨(R Z1735 u33 33),(R Z5258 u100 100),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2490 49),Z6046,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z462,Z3649,(R Z7406 u80 80),Z462⟩,⟨Z1190,(R Z4915 u78 78),Z1190,Z1190⟩,⟨Z1968,(R (R Z5391 u20 20) u103 103),Z1968,Z1968⟩,⟨(R u49 Z2687 49),Z6350,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z571,Z3861,Z7547,Z571⟩,⟨Z1377,Z5010,Z1377,Z1377⟩,⟨Z2177,(R Z5546 u100 100),Z2177,Z2177⟩,⟨(R u60 Z2959 60),Z6769,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3339,(R Z7080 u80 80),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4256 u20 20),Z7810,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1509 29),(R (R (R Z5149 u78 78) u100 100) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z5759 u100 100),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z267,Z3533,Z7270,Z267⟩,⟨(R u93 Z1070 93),(R Z4524 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u35 Z1783 35),Z5283,(R u35 Z1783 35),(R u35 Z1783 35)⟩,⟨(R u113 Z2515 113),(R Z6122 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z489,Z3707,(R Z7437 u80 80),Z489⟩,⟨(R u29 Z1255 29),(R Z4938 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u35 Z1996 35),Z5438,(R u35 Z1996 35),(R u35 Z1996 35)⟩,⟨(R Z2758 u56 56),Z6426,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z588,(R Z4060 u20 20),Z7610,Z588⟩,⟨Z1403,Z5036,Z1403,Z1403⟩,⟨(R u35 Z2204 35),(R Z5590 u103 103),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨(R Z2998 u124 124),Z6811,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3378,Z7129,(R u65 Z69 65)⟩,⟨Z922,Z4318,Z922,Z922⟩,⟨(R u93 Z1580 93),(R Z5194 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2361 109),(R Z5821 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z320,Z3568,Z7309,Z320⟩,⟨Z1117,(R Z4592 u103 103),Z1117,Z1117⟩,⟨Z1830,(R Z5325 u20 20),Z1830,Z1830⟩,⟨(R u49 Z2532 49),Z6194,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z525,Z3739,(R Z7480 u80 80),Z525⟩,⟨Z1322,Z4961,Z1322,Z1322⟩,⟨(R u45 Z2084 45),(R Z5467 u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2803,Z6521,Z2803,Z2803⟩⟩,⟨⟨(R Z614 u80 80),Z4094,(R Z7664 u88 88),(R Z614 u80 80)⟩,⟨Z1425,(R Z5068 u78 78),Z1425,Z1425⟩,⟨Z2244,(R Z5627 u103 103),Z2244,Z2244⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6856,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3451,(R Z7191 u80 80),(R u65 Z117 65)⟩,⟨(R Z959 u20 20),Z4378,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u64 Z1625 64),Z5224,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2435,Z5974,Z2435,Z2435⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3594,Z7370,(R (R u72 Z401 72) u80 80)⟩,⟨Z1151,Z4676,Z1151,Z1151⟩,⟨Z1930,(R Z5358 u20 20),Z1930,Z1930⟩,⟨(R u49 Z2588 49),(R Z6298 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z550,Z3811,Z7512,Z550⟩,⟨Z1351,Z4984,Z1351,Z1351⟩,⟨Z2152,Z5516,Z2152,Z2152⟩,⟨(R (R u120 Z2887 120) u128 128),Z6654,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z692,(R Z4146 u78 78),Z7706,Z692⟩,⟨(R Z1462 u124 124),(R (R Z5092 u78 78) u100 100),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2261 60),(R Z5667 u100 100),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6912,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3280 64),Z7016,(R u65 Z24 65)⟩,⟨Z780,Z4206,Z7751,Z780⟩,⟨(R u93 Z1494 93),(R Z5127 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2309 45),(R Z5725 u103 103),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z194,Z3495,Z7238,Z194⟩,⟨Z1029,Z4462,Z1029,Z1029⟩,⟨Z1756,Z5262,Z1756,Z1756⟩,⟨(R u49 Z2498 49),Z6062,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z471,Z3675,(R Z7412 u80 80),Z471⟩,⟨(R Z1196 u88 88),Z4922,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1973,(R Z5403 u20 20),Z1973,Z1973⟩,⟨(R u113 Z2719 113),Z6369,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z575,Z3874,Z7555,Z575⟩,⟨Z1383,(R Z5015 u100 100),Z1383,Z1383⟩,⟨Z2182,Z5554,Z2182,Z2182⟩,⟨Z2978,(R Z6779 u80 80),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3353,Z7085,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4268 u20 20),Z7821,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1530 93),(R (R Z5155 u78 78) u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),(R Z5769 u100 100),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z273 u8 8),Z3539,Z7281,(R Z273 u8 8)⟩,⟨(R u93 Z1083 93),Z4532,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u35 (R Z1791 u33 33) 35),(R Z5290 u103 103),(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u113 Z2519 113),Z6142,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z501,Z3715,(R Z7446 u80 80),Z501⟩,⟨(R u93 Z1281 93),(R (R Z4942 u20 20) u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2032,Z5445,Z2032,Z2032⟩,⟨(R u120 Z2764 120),(R Z6454 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z593,Z4066,Z7621,Z593⟩,⟨Z1408,Z5045,Z1408,Z1408⟩,⟨Z2221,(R Z5600 u103 103),Z2221,Z2221⟩,⟨(R Z3025 u63 63),(R Z6823 u88 88),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3388,Z7146,(R u1 Z89 1)⟩,⟨Z926,(R Z4330 u100 100),Z926,Z926⟩,⟨(R u93 Z1590 93),(R (R Z5198 u20 20) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2383 45),Z5838,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z325 u8 8),Z3574,Z7314,(R Z325 u8 8)⟩,⟨Z1128,Z4604,Z1128,Z1128⟩,⟨Z1834,(R Z5334 u20 20),Z1834,Z1834⟩,⟨(R u113 Z2552 113),Z6218,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z534,Z3759,Z7490,Z534⟩,⟨Z1329,(R Z4969 u100 100),Z1329,Z1329⟩,⟨(R u109 Z2110 109),Z5476,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2812 u56 56) u63 63),Z6546,(R (R Z2812 u56 56) u63 63),(R (R Z2812 u56 56) u63 63)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4104,(R Z7669 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1434 u20 20),(R (R Z5075 u20 20) u78 78),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u60 Z2248 60),Z5638,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6860,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3456,(R Z7197 u80 80),(R Z139 u99 99)⟩,⟨Z969,(R Z4392 u103 103),Z969,Z969⟩,⟨(R (R Z1654 u88 88) u128 128),Z5233,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u64 Z2451 64),Z5990,(R u64 Z2451 64),(R u64 Z2451 64)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3614,Z7377,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1155,Z4704,Z1155,Z1155⟩,⟨Z1937,(R Z5367 u20 20),Z1937,Z1937⟩,⟨(R u113 Z2602 113),(R Z6310 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z557,Z3821,Z7519,Z557⟩,⟨Z1355,Z4991,Z1355,Z1355⟩,⟨Z2158,Z5523,Z2158,Z2158⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z6678,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z696,(R Z4156 u78 78),Z7712,Z696⟩,⟨(R u29 Z1471 29),(R Z5096 u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2272,(R Z5682 u103 103),Z2272,Z2272⟩,⟨Z3183,(R Z6939 u80 80),Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3208 u125 125) u128 128),Z6954,(R u1 Z4 1)⟩,⟨Z747,(R Z4168 u78 78),Z7725,Z747⟩,⟨(R u29 Z1479 29),(R Z5106 u78 78),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z5708 u100 100),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩⟩,⟨⟨(R Z165 u20 20),Z3464,(R Z7203 u88 88),(R Z165 u20 20)⟩,⟨Z983,Z4422,Z983,Z983⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5242,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2457,Z6014,Z2457,Z2457⟩⟩,⟨⟨Z429,Z3635,(R Z7398 u80 80),Z429⟩,⟨Z1167,(R Z4908 u78 78),Z1167,Z1167⟩,⟨Z1948,(R (R Z5375 u20 20) u100 100),Z1948,Z1948⟩,⟨(R u113 Z2616 113),(R Z6326 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z563,Z3835,Z7539,Z563⟩,⟨Z1360,Z5000,Z1360,Z1360⟩,⟨Z2164,(R Z5532 u100 100),Z2164,Z2164⟩,⟨(R u113 Z2933 113),Z6737,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3320,(R Z7038 u80 80),(R u65 Z29 65)⟩,⟨Z789,(R Z4224 u103 103),Z7764,Z789⟩,⟨(R u29 Z1502 29),(R Z5139 u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2317 109),Z5733,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3503,Z7245,(R u65 Z232 65)⟩,⟨(R Z1037 u88 88),Z4496,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1762 u100 100),(R Z5270 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2508 113),Z6086,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z477,Z3683,(R (R Z7427 u80 80) u88 88),Z477⟩,⟨(R (R Z1222 u8 8) u20 20),Z4928,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1981,Z5425,Z1981,Z1981⟩,⟨Z2743,Z6382,Z2743,Z2743⟩⟩,⟨⟨Z580,Z3879,(R Z7575 u88 88),Z580⟩,⟨Z1391,Z5023,Z1391,Z1391⟩,⟨Z2187,Z5570,Z2187,Z2187⟩,⟨Z2991,(R Z6787 u80 80),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3363,Z7091,(R u65 Z62 65)⟩,⟨Z901,(R Z4286 u20 20),Z7844,Z901⟩,⟨Z1553,(R (R Z5170 u78 78) u103 103),Z1553,Z1553⟩,⟨(R u45 Z2337 45),(R Z5794 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u72 Z289 72),Z3546,(R Z7299 u80 80),(R u72 Z289 72)⟩,⟨Z1105,(R Z4556 u100 100),Z1105,Z1105⟩,⟨(R u35 Z1823 35),Z5305,(R u35 Z1823 35),(R u35 Z1823 35)⟩,⟨(R u49 Z2525 49),Z6179,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z509,Z3722,(R Z7462 u80 80),Z509⟩,⟨Z1304,Z4953,Z1304,Z1304⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5456 u103 103),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u120 Z2774 120),(R Z6478 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z601,Z4078,(R Z7644 u88 88),Z601⟩,⟨Z1413,(R Z5060 u78 78),Z1413,Z1413⟩,⟨(R Z2237 u99 99),(R Z5610 u100 100),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u127 Z3044 127),Z6837,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3417,Z7161,(R u1 Z100 1)⟩,⟨Z932,(R Z4340 u103 103),Z932,Z932⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5209,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2397 45),Z5935,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u72 Z334 72),Z3582,(R Z7335 u88 88),(R u72 Z334 72)⟩,⟨(R Z1143 u88 88),(R Z4642 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1873 45),(R Z5345 u20 20),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2557 113),(R Z6246 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z542,Z3773,Z7498,Z542⟩,⟨Z1342,Z4974,Z1342,Z1342⟩,⟨Z2133,Z5492,Z2133,Z2133⟩,⟨(R u127 (R u120 Z2822 120) 127),Z6602,(R u127 (R u120 Z2822 120) 127),(R u127 (R u120 Z2822 120) 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4128 u20 20) u78 78),(R Z7680 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1445,(R (R Z5081 u20 20) u78 78),Z1445,Z1445⟩,⟨(R u60 Z2254 60),(R Z5655 u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3068 60),Z6866,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z6984,(R u1 Z12 1)⟩,⟨Z768,(R Z4182 u78 78),Z7743,Z768⟩,⟨(R u93 Z1485 93),(R Z5116 u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),(R Z5712 u100 100),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u72 Z173 72),Z3470,Z7210,(R u72 Z173 72)⟩,⟨Z988,Z4434,Z988,Z988⟩,⟨Z1723,Z5249,Z1723,Z1723⟩,⟨(R (R Z2485 u80 80) u128 128),Z6034,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z455,Z3644,(R Z7403 u80 80),Z455⟩,⟨Z1174,(R Z4912 u78 78),Z1174,Z1174⟩,⟨Z1962,(R (R Z5382 u20 20) u103 103),Z1962,Z1962⟩,⟨(R u120 Z2667 120),(R Z6341 u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z567,Z3858,Z7543,Z567⟩,⟨Z1370,Z5005,Z1370,Z1370⟩,⟨Z2174,Z5536,Z2174,Z2174⟩,⟨(R u60 Z2949 60),Z6757,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3333,(R Z7068 u80 80),(R u65 Z34 65)⟩,⟨(R Z798 u8 8),Z4246,Z7803,(R Z798 u8 8)⟩,⟨(R u29 Z1506 29),(R Z5143 u78 78),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2322 109),Z5745,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z247,Z3528,Z7254,Z247⟩,⟨Z1042,Z4518,Z1042,Z1042⟩,⟨(R u35 Z1772 35),(R Z5277 u103 103),(R u35 Z1772 35),(R u35 Z1772 35)⟩,⟨(R u113 Z2512 113),(R Z6110 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z483,Z3689,(R (R Z7432 u80 80) u88 88),Z483⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z4932,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u35 Z1989 35),Z5434,(R u35 Z1989 35),(R u35 Z1989 35)⟩,⟨Z2754,Z6410,Z2754,Z2754⟩⟩,⟨⟨Z584,Z4054,Z7590,Z584⟩,⟨Z1400,(R Z5030 u103 103),Z1400,Z1400⟩,⟨(R u35 Z2194 35),Z5587,(R u35 Z2194 35),(R u35 Z2194 35)⟩,⟨(R Z2995 u124 124),Z6799,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,Z7118,(R u65 Z66 65)⟩,⟨Z908,(R Z4306 u20 20),Z908,Z908⟩,⟨(R u29 Z1564 29),(R Z5181 u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2357 109),Z5805,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z315,Z3563,(R Z7305 u80 80),Z315⟩,⟨Z1111,(R Z4572 u100 100),Z1111,Z1111⟩,⟨(R u35 Z1827 35),(R Z5318 u20 20),(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u49 Z2529 49),Z6189,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z518,Z3735,(R Z7471 u80 80),Z518⟩,⟨Z1315,(R Z4958 u103 103),Z1315,Z1315⟩,⟨(R u120 (R u72 Z2072 72) 120),Z5462,(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨Z2780,Z6502,Z2780,Z2780⟩⟩,⟨⟨Z611,Z4086,(R Z7650 u88 88),Z611⟩,⟨Z1419,(R (R Z5065 u78 78) u103 103),Z1419,Z1419⟩,⟨(R Z2241 u99 99),Z5620,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u60 Z3056 60),Z6843,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z104 1) 35),Z3433,(R Z7188 u80 80),(R u35 (R u1 Z104 1) 35)⟩,⟨Z953,Z4370,Z953,Z953⟩,⟨Z1620,Z5215,Z1620,Z1620⟩,⟨(R u127 (R u109 Z2420 109) 127),Z5962,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u72 Z386 72),Z3589,Z7354,(R u72 Z386 72)⟩,⟨(R Z1147 u88 88),Z4656,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z5353 u20 20) u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 (R u35 Z2578 35) 49),Z6274,(R u49 (R u35 Z2578 35) 49),(R u49 (R u35 Z2578 35) 49)⟩⟩,⟨⟨Z546,Z3799,(R Z7505 u88 88),Z546⟩,⟨Z1347,(R Z4981 u100 100),Z1347,Z1347⟩,⟨Z2146,Z5510,Z2146,Z2146⟩,⟨(R u120 Z2869 120),Z6630,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z684,(R Z4136 u78 78),Z7694,Z684⟩,⟨Z1453,(R Z5089 u78 78),Z1453,Z1453⟩,⟨(R u60 Z2258 60),Z5661,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3072 60),Z6876,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R Z3263 u125 125) 127),Z6995,(R u65 Z21 65)⟩,⟨(R Z774 u80 80),Z4196,Z7748,(R Z774 u80 80)⟩,⟨(R u93 Z1490 93),(R Z5120 u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z5719,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z181,Z3489,(R Z7232 u88 88),Z181⟩,⟨Z1023,Z4446,Z1023,Z1023⟩,⟨(R Z1736 u33 33),Z5259,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2491 49),Z6050,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z465,Z3651,(R Z7407 u80 80),Z465⟩,⟨Z1192,(R Z4916 u78 78),Z1192,Z1192⟩,⟨Z1969,(R (R Z5392 u20 20) u103 103),Z1969,Z1969⟩,⟨(R u49 Z2688 49),(R Z6354 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z572,Z3866,Z7548,Z572⟩,⟨Z1380,(R Z5012 u100 100),Z1380,Z1380⟩,⟨Z2178,(R Z5549 u100 100),Z2178,Z2178⟩,⟨(R u60 Z2961 60),Z6771,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3341,Z7082,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4261 u20 20),Z7815,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1510 29),(R (R Z5150 u78 78) u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,(R (R Z5762 u100 100) u103 103),Z2329,Z2329⟩⟩,⟨⟨(R Z268 u8 8),Z3534,Z7272,(R Z268 u8 8)⟩,⟨(R u93 Z1076 93),Z4526,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u35 (R Z1787 u33 33) 35),(R Z5285 u103 103),(R u35 (R Z1787 u33 33) 35),(R u35 (R Z1787 u33 33) 35)⟩,⟨(R u113 Z2516 113),(R Z6123 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z495,Z3708,(R Z7440 u80 80),Z495⟩,⟨(R u29 Z1266 29),(R Z4939 u20 20),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2001,Z5441,Z2001,Z2001⟩,⟨(R Z2760 u56 56),Z6430,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z589,Z4062,Z7612,Z589⟩,⟨Z1404,Z5037,Z1404,Z1404⟩,⟨(R u35 Z2209 35),Z5593,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z2999,(R Z6819 u88 88),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3382,Z7130,(R u65 Z70 65)⟩,⟨Z923,Z4322,Z923,Z923⟩,⟨(R u93 Z1581 93),(R Z5195 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),(R Z5823 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3569,Z7310,(R Z321 u8 8)⟩,⟨Z1119,Z4596,Z1119,Z1119⟩,⟨Z1831,(R (R Z5330 u20 20) u100 100),Z1831,Z1831⟩,⟨(R u113 Z2549 113),Z6202,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z528,Z3741,(R Z7481 u80 80),Z528⟩,⟨Z1323,Z4964,Z1323,Z1323⟩,⟨(R u45 Z2089 45),(R Z5468 u100 100),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2809 u56 56) u63 63),Z6538,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R Z616 u80 80),Z4098,(R Z7665 u88 88),(R Z616 u80 80)⟩,⟨(R u60 Z1426 60),(R Z5071 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2245 60),(R Z5630 u103 103),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3060 60),Z6857,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3452,(R Z7192 u80 80),(R u65 Z125 65)⟩,⟨(R Z960 u20 20),Z4380,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u64 Z1626 64),(R Z5225 u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2442,Z5978,Z2442,Z2442⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3595,Z7371,(R (R u72 Z402 72) u88 88)⟩,⟨Z1152,Z4686,Z1152,Z1152⟩,⟨Z1931,(R (R Z5363 u20 20) u100 100),Z1931,Z1931⟩,⟨(R u49 (R u35 Z2589 35) 49),(R (R Z6302 u80 80) u88 88),(R u49 (R u35 Z2589 35) 49),(R u49 (R u35 Z2589 35) 49)⟩⟩,⟨⟨Z551,Z3813,Z7514,Z551⟩,⟨Z1352,Z4985,Z1352,Z1352⟩,⟨Z2154,Z5519,Z2154,Z2154⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6658,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z693,(R Z4148 u78 78),Z7707,Z693⟩,⟨(R Z1463 u124 124),(R Z5093 u78 78),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u60 Z2262 60),(R Z5670 u100 100),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6914,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 (R u60 Z3283 60) 64),Z7017,(R u65 Z25 65)⟩,⟨Z781,Z4210,Z7752,Z781⟩,⟨(R u93 Z1496 93),(R (R Z5128 u78 78) u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2312 45),(R Z5726 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3496,Z7240,(R u1 Z195 1)⟩,⟨Z1030,Z4464,Z1030,Z1030⟩,⟨Z1757,Z5263,Z1757,Z1757⟩,⟨(R u49 Z2499 49),Z6070,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z472,Z3677,(R Z7421 u80 80),Z472⟩,⟨(R Z1197 u88 88),Z4923,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1974,(R Z5410 u20 20),Z1974,Z1974⟩,⟨(R u113 Z2720 113),Z6370,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z576,Z3875,Z7558,Z576⟩,⟨Z1384,(R Z5016 u100 100),Z1384,Z1384⟩,⟨Z2183,Z5557,Z2183,Z2183⟩,⟨Z2979,(R Z6782 u80 80),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3355,Z7087,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4270 u20 20),Z7823,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1531 93),(R Z5158 u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),(R Z5772 u100 100),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u72 Z276 72),Z3540,Z7284,(R u72 Z276 72)⟩,⟨Z1091,Z4534,Z1091,Z1091⟩,⟨(R u35 Z1819 35),Z5293,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u113 Z2521 113),Z6146,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z505,Z3716,(R Z7447 u80 80),Z505⟩,⟨(R u93 Z1286 93),(R (R Z4944 u20 20) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2035,Z5449,Z2035,Z2035⟩,⟨Z2769,(R Z6462 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z594,Z4068,Z7625,Z594⟩,⟨Z1409,Z5049,Z1409,Z1409⟩,⟨Z2222,Z5601,Z2222,Z2222⟩,⟨(R u127 Z3037 127),(R Z6826 u88 88),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3390,Z7149,(R u1 Z90 1)⟩,⟨Z927,(R Z4332 u100 100),Z927,Z927⟩,⟨(R u93 Z1591 93),(R (R Z5200 u20 20) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2384 45),Z5841,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u72 Z328 72),Z3575,Z7316,(R u72 Z328 72)⟩,⟨Z1138,Z4614,Z1138,Z1138⟩,⟨Z1835,(R Z5335 u20 20),Z1835,Z1835⟩,⟨(R u113 Z2553 113),Z6222,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z536,Z3761,Z7491,Z536⟩,⟨Z1330,Z4970,Z1330,Z1330⟩,⟨(R u109 Z2115 109),Z5479,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 (R u120 Z2815 120) 127),Z6550,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4114,(R Z7671 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1440,(R (R Z5076 u20 20) u78 78),Z1440,Z1440⟩,⟨Z2249,Z5641,Z2249,Z2249⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6861,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨Z141,Z3458,(R Z7198 u80 80),Z141⟩,⟨Z970,Z4402,Z970,Z970⟩,⟨(R (R Z1655 u80 80) u128 128),Z5236,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u64 Z2452 64),Z5998,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z406,Z3615,Z7386,Z406⟩,⟨Z1156,(R Z4904 u78 78),Z1156,Z1156⟩,⟨Z1940,(R Z5368 u20 20),Z1940,Z1940⟩,⟨(R u113 Z2603 113),(R Z6318 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z559,Z3823,Z7523,Z559⟩,⟨Z1356,(R Z4992 u100 100),Z1356,Z1356⟩,⟨Z2159,(R Z5524 u103 103),Z2159,Z2159⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z6681,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z724,(R (R Z4160 u78 78) u103 103),Z7713,Z724⟩,⟨(R u29 Z1472 29),(R Z5097 u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2275,(R Z5685 u103 103),Z2275,Z2275⟩,⟨Z3202,(R Z6941 u80 80),Z3202,Z3202⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3209 u125 125),Z6956,(R u1 Z5 1)⟩,⟨Z748,(R Z4169 u78 78),Z7727,Z748⟩,⟨(R u29 Z1481 29),(R Z5109 u78 78),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z5709 u100 100) u103 103),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z3465,Z7207,(R (R Z166 u8 8) u20 20)⟩,⟨Z984,Z4426,Z984,Z984⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5245,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2472,Z6018,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z434 65),Z3639,(R (R Z7399 u80 80) u88 88),(R u65 Z434 65)⟩,⟨Z1169,(R Z4909 u78 78),Z1169,Z1169⟩,⟨Z1949,(R (R Z5376 u20 20) u100 100),Z1949,Z1949⟩,⟨Z2628,(R Z6330 u80 80),Z2628,Z2628⟩⟩,⟨⟨Z564,Z3840,Z7540,Z564⟩,⟨Z1362,(R Z5002 u100 100),Z1362,Z1362⟩,⟨Z2165,Z5533,Z2165,Z2165⟩,⟨(R u113 Z2934 113),(R Z6749 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,Z7039,(R u65 Z30 65)⟩,⟨Z790,Z4233,Z7797,Z790⟩,⟨(R u29 Z1503 29),(R (R Z5140 u78 78) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2318 109),Z5736,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3505,Z7249,(R u65 Z233 65)⟩,⟨(R Z1038 u88 88),Z4506,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1763,(R Z5271 u100 100),Z1763,Z1763⟩,⟨(R u113 Z2509 113),Z6090,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z478,Z3684,(R (R Z7428 u80 80) u88 88),Z478⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z4929 u103 103),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u35 Z1983 35),Z5426,(R u35 Z1983 35),(R u35 Z1983 35)⟩,⟨Z2744,Z6386,Z2744,Z2744⟩⟩,⟨⟨Z581,Z3881,Z7581,Z581⟩,⟨Z1394,Z5024,Z1394,Z1394⟩,⟨Z2188,Z5572,Z2188,Z2188⟩,⟨Z2992,(R Z6790 u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3366,Z7092,(R u65 Z63 65)⟩,⟨(R Z904 u20 20),(R Z4290 u20 20),Z7846,(R Z904 u20 20)⟩,⟨(R u29 Z1554 29),(R Z5173 u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),Z5797,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3547,(R Z7300 u80 80),(R Z298 u78 78)⟩,⟨Z1106,(R (R Z4558 u100 100) u103 103),Z1106,Z1106⟩,⟨(R u35 Z1824 35),(R Z5313 u20 20),(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u49 Z2526 49),Z6182,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3725,(R Z7465 u80 80),(R Z510 u78 78)⟩,⟨Z1307,Z4955,Z1307,Z1307⟩,⟨(R (R Z2056 u8 8) u56 56),Z5457,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 Z2775 120),(R Z6482 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z605,Z4080,(R Z7645 u88 88),Z605⟩,⟨Z1414,(R Z5062 u78 78),Z1414,Z1414⟩,⟨Z2238,(R Z5612 u100 100),Z2238,Z2238⟩,⟨(R Z3049 u124 124),Z6840,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3422,Z7165,(R u35 (R u1 Z101 1) 35)⟩,⟨Z933,Z4350,Z933,Z933⟩,⟨Z1606,Z5211,Z1606,Z1606⟩,⟨(R u109 Z2409 109),Z5939,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3583,(R Z7336 u88 88),(R Z352 u103 103)⟩,⟨(R Z1144 u88 88),(R Z4644 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1886 45),(R Z5347 u20 20),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2558 113),Z6254,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z543,Z3774,(R Z7501 u88 88),Z543⟩,⟨Z1344,Z4977,Z1344,Z1344⟩,⟨Z2136,Z5494,Z2136,Z2136⟩,⟨(R u127 Z2828 127),Z6606,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4130 u78 78),Z7689,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1447,(R (R Z5083 u20 20) u78 78),Z1447,Z1447⟩,⟨Z2255,Z5656,Z2255,Z2255⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6869,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z6986,(R (R u1 Z18 1) u33 33)⟩,⟨(R Z771 u80 80),(R Z4190 u20 20),Z7744,(R Z771 u80 80)⟩,⟨(R u93 Z1486 93),(R (R Z5117 u78 78) u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),(R Z5715 u100 100),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z175,Z3471,Z7212,Z175⟩,⟨Z1017,(R Z4438 u103 103),Z1017,Z1017⟩,⟨Z1729,Z5253,Z1729,Z1729⟩,⟨(R (R Z2486 u80 80) u128 128),Z6038,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z459,Z3645,(R Z7404 u80 80),Z459⟩,⟨Z1186,(R (R Z4913 u78 78) u103 103),Z1186,Z1186⟩,⟨Z1963,(R Z5385 u20 20),Z1963,Z1963⟩,⟨(R (R Z2678 u100 100) u124 124),(R Z6342 u80 80),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩⟩,⟨⟨Z568,Z3859,Z7544,Z568⟩,⟨Z1374,Z5006,Z1374,Z1374⟩,⟨Z2175,Z5537,Z2175,Z2175⟩,⟨(R u60 Z2950 60),Z6758,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨Z35,Z3335,(R Z7071 u80 80),Z35⟩,⟨(R Z799 u8 8),Z4248,Z7805,(R Z799 u8 8)⟩,⟨(R u29 Z1507 29),(R Z5146 u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),(R (R Z5753 u100 100) u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z255,Z3530,Z7266,Z255⟩,⟨(R u29 Z1044 29),Z4520,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u35 Z1773 35),Z5278,(R u35 Z1773 35),(R u35 Z1773 35)⟩,⟨(R u113 Z2513 113),Z6114,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z484,Z3690,(R Z7434 u80 80),Z484⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z4935,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u35 Z1990 35),(R Z5435 u103 103),(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R Z2756 u56 56),Z6418,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z585,Z4056,Z7595,Z585⟩,⟨Z1401,(R Z5031 u103 103),Z1401,Z1401⟩,⟨(R u35 Z2197 35),(R Z5588 u100 100),(R u35 Z2197 35),(R u35 Z2197 35)⟩,⟨(R Z2996 u124 124),Z6803,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,Z7121,(R u65 Z67 65)⟩,⟨Z920,Z4314,Z920,Z920⟩,⟨(R u29 Z1565 29),(R Z5185 u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2358 109),Z5809,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z316,Z3564,Z7307,Z316⟩,⟨Z1114,(R Z4582 u100 100),Z1114,Z1114⟩,⟨(R u35 Z1828 35),(R (R Z5319 u20 20) u103 103),(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u49 Z2530 49),Z6190,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z519,Z3737,(R Z7472 u80 80),Z519⟩,⟨Z1316,Z4959,Z1316,Z1316⟩,⟨(R u120 (R u72 Z2076 72) 120),(R Z5464 u100 100),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨Z2785,Z6514,Z2785,Z2785⟩⟩,⟨⟨(R Z612 u80 80),Z4088,(R Z7660 u88 88),(R Z612 u80 80)⟩,⟨(R u60 Z1420 60),(R Z5066 u78 78),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2242,Z5623,Z2242,Z2242⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6845,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3434,(R Z7189 u80 80),(R u65 Z115 65)⟩,⟨Z954,Z4372,Z954,Z954⟩,⟨Z1623,Z5217,Z1623,Z1623⟩,⟨(R u109 Z2421 109),Z5966,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u72 Z392 72),Z3591,Z7355,(R u72 Z392 72)⟩,⟨Z1148,Z4666,Z1148,Z1148⟩,⟨Z1924,(R (R Z5355 u20 20) u103 103),Z1924,Z1924⟩,⟨(R u49 Z2579 49),Z6278,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z547,Z3800,(R Z7506 u88 88),Z547⟩,⟨Z1348,Z4982,Z1348,Z1348⟩,⟨Z2150,Z5512,Z2150,Z2150⟩,⟨(R u120 Z2872 120),Z6634,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z685,(R Z4138 u78 78),Z7695,Z685⟩,⟨Z1456,(R Z5090 u78 78),Z1456,Z1456⟩,⟨(R u60 Z2259 60),(R Z5663 u100 100),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u60 Z3076 60),(R Z6902 u80 80),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u60 Z3276 60) 64),Z7013,(R u65 Z22 65)⟩,⟨Z776,Z4198,Z7749,Z776⟩,⟨(R u93 Z1491 93),(R Z5122 u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2307 45),Z5720,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u72 Z184 72),Z3491,(R Z7233 u88 88),(R u72 Z184 72)⟩,⟨Z1024,Z4450,Z1024,Z1024⟩,⟨(R Z1737 u33 33),(R Z5260 u103 103),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2494 49),(R Z6054 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z466,Z3671,(R Z7408 u80 80),Z466⟩,⟨Z1193,(R Z4919 u78 78),Z1193,Z1193⟩,⟨Z1971,(R (R Z5395 u20 20) u103 103),Z1971,Z1971⟩,⟨(R u113 Z2708 113),Z6358,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z573,Z3868,Z7550,Z573⟩,⟨Z1381,(R (R Z5013 u100 100) u103 103),Z1381,Z1381⟩,⟨Z2180,Z5552,Z2180,Z2180⟩,⟨(R u60 Z2962 60),Z6772,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,(R Z7083 u88 88),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4262 u20 20),Z7818,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1527 93),(R (R Z5151 u78 78) u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),(R (R Z5763 u100 100) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z269 u8 8),Z3536,Z7275,(R Z269 u8 8)⟩,⟨(R u93 Z1077 93),Z4528,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u35 (R Z1788 u33 33) 35),(R Z5286 u103 103),(R u35 (R Z1788 u33 33) 35),(R u35 (R Z1788 u33 33) 35)⟩,⟨(R u113 Z2517 113),Z6130,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z499,Z3710,(R Z7442 u80 80),Z499⟩,⟨(R u29 Z1267 29),(R Z4940 u20 20),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2030,Z5443,Z2030,Z2030⟩,⟨(R u120 Z2762 120),Z6434,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z590,Z4064,Z7613,Z590⟩,⟨Z1406,Z5040,Z1406,Z1406⟩,⟨Z2212,(R Z5598 u100 100),Z2212,Z2212⟩,⟨(R u60 Z3003 60),(R Z6821 u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3384,Z7131,(R u65 Z71 65)⟩,⟨Z924,Z4326,Z924,Z924⟩,⟨(R u93 Z1582 93),(R Z5196 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2381 u78 78),(R Z5826 u103 103),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R Z322 u8 8),Z3570,Z7312,(R Z322 u8 8)⟩,⟨Z1120,Z4600,Z1120,Z1120⟩,⟨Z1832,(R Z5331 u20 20),Z1832,Z1832⟩,⟨(R u113 Z2550 113),Z6210,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z531,Z3756,(R Z7484 u80 80),Z531⟩,⟨Z1327,Z4966,Z1327,Z1327⟩,⟨(R u45 Z2090 45),(R Z5471 u100 100),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2810 u56 56),Z6542,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z617 u80 80),Z4100,(R Z7667 u88 88),(R Z617 u80 80)⟩,⟨(R u60 Z1429 60),(R (R Z5073 u20 20) u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2246,Z5633,Z2246,Z2246⟩,⟨(R u60 Z3061 60),Z6858,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3454,(R Z7195 u80 80),(R u65 Z126 65)⟩,⟨Z962,Z4388,Z962,Z962⟩,⟨Z1627,(R Z5227 u103 103),Z1627,Z1627⟩,⟨(R u64 Z2445 64),(R Z5982 u88 88),(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3596,Z7374,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1153,Z4688,Z1153,Z1153⟩,⟨Z1935,(R (R Z5365 u20 20) u103 103),Z1935,Z1935⟩,⟨(R u49 Z2590 49),(R (R Z6303 u80 80) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z555,Z3816,Z7515,Z555⟩,⟨Z1353,Z4986,Z1353,Z1353⟩,⟨Z2156,Z5521,Z2156,Z2156⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6662,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z694,(R (R Z4150 u78 78) u100 100),Z7709,Z694⟩,⟨(R Z1464 u124 124),(R (R Z5094 u78 78) u103 103),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2264,Z5675,Z2264,Z2264⟩,⟨Z3158,Z6918,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,Z7024,(R u65 Z26 65)⟩,⟨Z783,Z4212,Z7756,Z783⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5133 u78 78),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2313 109),(R Z5727 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z218,Z3498,Z7241,Z218⟩,⟨Z1031,Z4470,Z1031,Z1031⟩,⟨(R Z1759 u100 100),Z5266,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6074,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩⟩,⟨⟨Z474,Z3679,(R (R Z7423 u80 80) u88 88),Z474⟩,⟨(R Z1198 u88 88),Z4924,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1975,Z5418,Z1975,Z1975⟩,⟨(R u113 Z2726 113),Z6371,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z577,Z3876,Z7559,Z577⟩,⟨Z1385,(R Z5019 u100 100),Z1385,Z1385⟩,⟨Z2184,(R Z5560 u103 103),Z2184,Z2184⟩,⟨Z2982,(R Z6783 u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3357,Z7088,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4272 u20 20),Z7825,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1533 93),(R Z5160 u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2334 45),(R Z5774 u100 100),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u72 Z277 72),Z3542,Z7285,(R u72 Z277 72)⟩,⟨Z1095,Z4536,Z1095,Z1095⟩,⟨(R u35 Z1820 35),Z5296,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨Z2522,Z6150,Z2522,Z2522⟩⟩,⟨⟨(R Z506 u78 78),Z3718,(R Z7450 u80 80),(R Z506 u78 78)⟩,⟨(R u93 Z1287 93),(R Z4946 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2041,Z5452,Z2041,Z2041⟩,⟨(R u120 Z2771 120),(R Z6466 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z595,Z4070,(R Z7633 u88 88),Z595⟩,⟨Z1410,(R (R Z5057 u20 20) u78 78),Z1410,Z1410⟩,⟨Z2225,Z5602,Z2225,Z2225⟩,⟨(R u127 Z3038 127),Z6829,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3405,Z7150,(R u1 Z91 1)⟩,⟨Z928,Z4334,Z928,Z928⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5202 u20 20),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2386 45),Z5845,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u72 Z329 72),Z3577,Z7317,(R u72 Z329 72)⟩,⟨Z1139,Z4616,Z1139,Z1139⟩,⟨Z1836,(R Z5338 u20 20),Z1836,Z1836⟩,⟨(R u113 Z2554 113),(R Z6234 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z538,Z3763,Z7493,Z538⟩,⟨Z1333,(R Z4971 u103 103),Z1333,Z1333⟩,⟨(R u109 Z2116 109),(R Z5483 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2817 120),Z6554,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4122 u78 78),(R Z7675 u88 88),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1441,(R (R Z5077 u20 20) u78 78),Z1441,Z1441⟩,⟨(R u60 Z2250 60),Z5645,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6863,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3460,(R Z7199 u80 80),(R (R Z162 u8 8) u20 20)⟩,⟨Z979,Z4404,Z979,Z979⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5237 u100 100),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨Z2453,Z6002,Z2453,Z2453⟩⟩,⟨⟨(R u1 Z408 1),Z3618,Z7390,(R u1 Z408 1)⟩,⟨Z1158,(R (R Z4905 u20 20) u78 78),Z1158,Z1158⟩,⟨Z1943,(R Z5371 u20 20),Z1943,Z1943⟩,⟨(R u113 Z2605 113),(R Z6321 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z560,Z3824,Z7524,Z560⟩,⟨Z1357,Z4993,Z1357,Z1357⟩,⟨Z2160,Z5526,Z2160,Z2160⟩,⟨Z2893,Z6682,Z2893,Z2893⟩⟩,⟨⟨Z729,(R Z4162 u78 78),Z7715,Z729⟩,⟨(R u29 Z1473 29),(R Z5100 u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2281,Z5688,Z2281,Z2281⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z6944 u80 80),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3254 127),(R Z6975 u88 88),(R u1 Z6 1)⟩,⟨Z750,(R Z4170 u78 78),Z7741,Z750⟩,⟨(R u29 Z1483 29),(R Z5110 u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2294 u100 100) u124 124),(R Z5710 u100 100),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z3467,Z7208,(R (R Z167 u8 8) u20 20)⟩,⟨Z985,(R Z4430 u100 100),Z985,Z985⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5247,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2483 u80 80),Z6022,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z446 65),Z3641,(R Z7400 u80 80),(R u65 Z446 65)⟩,⟨Z1170,(R Z4910 u78 78),Z1170,Z1170⟩,⟨Z1950,(R (R Z5377 u20 20) u100 100),Z1950,Z1950⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6334 u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z565,Z3854,Z7541,Z565⟩,⟨Z1368,Z5003,Z1368,Z1368⟩,⟨Z2166,(R Z5534 u103 103),Z2166,Z2166⟩,⟨(R Z2942 u125 125),Z6753,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3327,Z7050,(R u65 Z31 65)⟩,⟨Z793,Z4234,Z7798,Z793⟩,⟨(R u29 Z1504 29),(R Z5141 u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2319 109),Z5738,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3506,Z7250,(R u65 Z239 65)⟩,⟨(R Z1040 u88 88),(R Z4514 u100 100),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u35 Z1770 35),(R Z5272 u100 100),(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u113 Z2510 113),Z6094,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z480,Z3686,(R (R Z7429 u80 80) u88 88),Z480⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),Z4930,(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u35 Z1984 35),Z5431,(R u35 Z1984 35),(R u35 Z1984 35)⟩,⟨Z2752,Z6390,Z2752,Z2752⟩⟩,⟨⟨Z582,(R Z4050 u78 78),Z7585,Z582⟩,⟨Z1395,Z5027,Z1395,Z1395⟩,⟨Z2189,Z5575,Z2189,Z2189⟩,⟨(R Z2993 u124 124),(R Z6791 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3368,Z7093,(R u65 Z64 65)⟩,⟨(R Z906 u20 20),(R Z4294 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1555 29),(R Z5176 u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2339 45),Z5800,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z300,Z3550,(R Z7302 u80 80),Z300⟩,⟨Z1107,(R (R Z4560 u100 100) u103 103),Z1107,Z1107⟩,⟨(R u35 Z1825 35),(R Z5316 u20 20),(R u35 Z1825 35),(R u35 Z1825 35)⟩,⟨(R u49 Z2527 49),(R Z6186 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3729,(R Z7466 u80 80),(R Z511 u78 78)⟩,⟨Z1309,(R Z4956 u100 100),Z1309,Z1309⟩,⟨(R u120 Z2070 120),Z5458,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2776 120),(R Z6486 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z606,(R Z4082 u100 100),(R Z7646 u88 88),Z606⟩,⟨Z1416,(R (R Z5063 u78 78) u100 100),Z1416,Z1416⟩,⟨(R Z2239 u99 99),(R Z5615 u100 100),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6841,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3427,Z7181,(R u1 Z102 1)⟩,⟨Z934,Z4352,Z934,Z934⟩,⟨(R u64 Z1615 64),(R Z5212 u100 100),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z5954,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R u72 Z380 72),Z3585,(R Z7337 u88 88),(R u72 Z380 72)⟩,⟨(R Z1145 u88 88),Z4652,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5350 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2575,Z6262,Z2575,Z2575⟩⟩,⟨⟨Z544,Z3793,(R Z7502 u88 88),Z544⟩,⟨Z1345,Z4979,Z1345,Z1345⟩,⟨Z2144,Z5497,Z2144,Z2144⟩,⟨(R u127 Z2831 127),Z6610,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z682,(R Z4132 u78 78),Z7690,Z682⟩,⟨Z1450,(R (R Z5086 u20 20) u78 78),Z1450,Z1450⟩,⟨(R u60 Z2256 60),Z5657,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6872,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z6989,(R u65 Z19 65)⟩,⟨(R Z772 u80 80),(R Z4192 u20 20),Z7745,(R Z772 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5118 u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2300 45),(R Z5717 u103 103),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u72 Z178 72),Z3473,Z7224,(R u72 Z178 72)⟩,⟨Z1018,Z4442,Z1018,Z1018⟩,⟨(R Z1734 u33 33),Z5256,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6042 u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨Z460,Z3647,(R Z7405 u80 80),Z460⟩,⟨Z1187,(R Z4914 u78 78),Z1187,Z1187⟩,⟨Z1966,(R Z5388 u20 20),Z1966,Z1966⟩,⟨(R u49 Z2682 49),(R Z6343 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z570,Z3860,Z7546,Z570⟩,⟨Z1375,Z5007,Z1375,Z1375⟩,⟨Z2176,Z5540,Z2176,Z2176⟩,⟨(R u60 Z2958 60),Z6761,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,(R Z7078 u80 80),(R u1 Z36 1)⟩,⟨(R Z802 u8 8),(R Z4254 u20 20),Z7806,(R Z802 u8 8)⟩,⟨(R u29 Z1508 29),(R (R Z5148 u78 78) u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),(R Z5754 u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z256,Z3531,Z7269,Z256⟩,⟨(R u29 Z1056 29),(R Z4522 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u35 Z1782 35),Z5280,(R u35 Z1782 35),(R u35 Z1782 35)⟩,⟨(R u113 Z2514 113),Z6118,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z488,Z3691,(R Z7436 u80 80),Z488⟩,⟨Z1254,(R Z4937 u20 20),Z1254,Z1254⟩,⟨(R u35 Z1994 35),Z5436,(R u35 Z1994 35),(R u35 Z1994 35)⟩,⟨(R Z2757 u56 56),Z6422,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z586,(R Z4058 u20 20),Z7605,Z586⟩,⟨Z1402,(R Z5034 u103 103),Z1402,Z1402⟩,⟨(R u35 Z2198 35),Z5589,(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z2997,Z6810,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,Z7125,(R u65 Z68 65)⟩,⟨Z921,Z4316,Z921,Z921⟩,⟨(R u29 Z1567 29),(R Z5193 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2360 109),(R Z5818 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z319,Z3566,(R Z7308 u88 88),Z319⟩,⟨Z1116,(R Z4584 u100 100),Z1116,Z1116⟩,⟨Z1829,(R Z5322 u20 20),Z1829,Z1829⟩,⟨(R u49 Z2531 49),Z6191,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z522,Z3738,(R Z7477 u80 80),Z522⟩,⟨Z1321,Z4960,Z1321,Z1321⟩,⟨Z2083,(R Z5466 u100 100),Z2083,Z2083⟩,⟨Z2787,Z6518,Z2787,Z2787⟩⟩,⟨⟨(R Z613 u80 80),(R Z4092 u103 103),(R Z7661 u88 88),(R Z613 u80 80)⟩,⟨(R u60 Z1423 60),(R Z5067 u78 78),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2243,(R Z5625 u103 103),Z2243,Z2243⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6846,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3437,(R (R Z7190 u80 80) u88 88),(R u65 Z116 65)⟩,⟨(R Z957 u20 20),Z4374,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u64 Z1624 64),Z5220,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z5970 u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3593,Z7356,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1149,Z4668,Z1149,Z1149⟩,⟨Z1925,(R Z5357 u20 20),Z1925,Z1925⟩,⟨(R u49 (R u35 Z2587 35) 49),(R Z6294 u80 80),(R u49 (R u35 Z2587 35) 49),(R u49 (R u35 Z2587 35) 49)⟩⟩,⟨⟨Z548,Z3810,(R Z7509 u88 88),Z548⟩,⟨Z1349,(R Z4983 u103 103),Z1349,Z1349⟩,⟨Z2151,(R Z5513 u103 103),Z2151,Z2151⟩,⟨(R u120 Z2878 120),Z6641,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z686,(R Z4142 u78 78),Z7705,Z686⟩,⟨(R Z1461 u124 124),(R Z5091 u78 78),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2260,(R (R Z5664 u100 100) u103 103),Z2260,Z2260⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6907,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 (R u60 Z3277 60) 64),Z7014,(R u65 Z23 65)⟩,⟨Z778,Z4202,Z7750,Z778⟩,⟨(R u93 Z1493 93),(R Z5125 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2308 45),Z5723,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R Z191 u100 100),Z3493,(R Z7235 u88 88),(R Z191 u100 100)⟩,⟨Z1025,Z4452,Z1025,Z1025⟩,⟨Z1755,Z5261,Z1755,Z1755⟩,⟨(R u49 Z2495 49),Z6058,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z469,Z3672,(R Z7409 u80 80),Z469⟩,⟨(R Z1195 u88 88),(R Z4921 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1972,(R Z5398 u20 20),Z1972,Z1972⟩,⟨(R u113 Z2713 113),Z6362,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z574,Z3873,Z7554,Z574⟩,⟨Z1382,(R Z5014 u100 100),Z1382,Z1382⟩,⟨Z2181,Z5553,Z2181,Z2181⟩,⟨Z2965,Z6776,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3352,Z7084,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4266 u20 20),Z7819,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),(R (R Z5152 u78 78) u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),(R (R Z5766 u100 100) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3538,Z7280,(R Z270 u8 8)⟩,⟨(R u93 Z1082 93),Z4530,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u35 (R Z1789 u33 33) 35),(R Z5287 u103 103),(R u35 (R Z1789 u33 33) 35),(R u35 (R Z1789 u33 33) 35)⟩,⟨(R u113 Z2518 113),Z6138,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z500,Z3713,(R Z7445 u80 80),Z500⟩,⟨Z1278,(R Z4941 u20 20),Z1278,Z1278⟩,⟨Z2031,(R Z5444 u100 100),Z2031,Z2031⟩,⟨(R u120 Z2763 120),(R Z6450 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z591,Z4065,Z7614,Z591⟩,⟨Z1407,Z5042,Z1407,Z1407⟩,⟨Z2219,Z5599,Z2219,Z2219⟩,⟨(R u60 Z3009 60),(R Z6822 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨Z88,Z3385,Z7145,Z88⟩,⟨Z925,Z4328,Z925,Z925⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5197 u20 20),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨Z2382,(R Z5830 u103 103),Z2382,Z2382⟩⟩,⟨⟨(R Z323 u8 8),Z3572,Z7313,(R Z323 u8 8)⟩,⟨Z1127,Z4602,Z1127,Z1127⟩,⟨Z1833,(R (R Z5332 u20 20) u103 103),Z1833,Z1833⟩,⟨(R u113 Z2551 113),Z6214,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z533,Z3758,(R Z7486 u80 80),Z533⟩,⟨Z1328,Z4968,Z1328,Z1328⟩,⟨(R u45 Z2096 45),Z5474,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2811 u56 56) u63 63),Z6543,(R (R Z2811 u56 56) u63 63),(R (R Z2811 u56 56) u63 63)⟩⟩,⟨⟨Z618,Z4102,(R Z7668 u88 88),Z618⟩,⟨(R u60 Z1432 60),(R (R Z5074 u20 20) u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2247,Z5636,Z2247,Z2247⟩,⟨(R u60 Z3062 60),Z6859,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3455,(R Z7196 u80 80),(R u65 Z128 65)⟩,⟨Z967,(R Z4390 u103 103),Z967,Z967⟩,⟨(R (R Z1653 u80 80) u88 88),Z5230,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2450,Z5986,Z2450,Z2450⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3613,Z7375,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1154,Z4702,Z1154,Z1154⟩,⟨Z1936,(R Z5366 u20 20),Z1936,Z1936⟩,⟨(R u49 (R u35 Z2591 35) 49),(R Z6307 u80 80),(R u49 (R u35 Z2591 35) 49),(R u49 (R u35 Z2591 35) 49)⟩⟩,⟨⟨Z556,Z3818,Z7516,Z556⟩,⟨Z1354,Z4989,Z1354,Z1354⟩,⟨Z2157,(R Z5522 u100 100),Z2157,Z2157⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z6674,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z695,(R (R Z4152 u78 78) u100 100),Z7710,Z695⟩,⟨(R Z1465 u124 124),(R Z5095 u78 78),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2269,Z5678,Z2269,Z2269⟩,⟨(R u64 Z3169 64),(R Z6936 u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3318,Z7028,(R u65 Z27 65)⟩,⟨Z784,Z4220,Z7757,Z784⟩,⟨Z1500,(R Z5136 u78 78),Z1500,Z1500⟩,⟨(R u109 Z2314 109),(R Z5730 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3500,Z7242,(R u65 Z221 65)⟩,⟨Z1035,(R Z4484 u103 103),Z1035,Z1035⟩,⟨(R Z1760 u100 100),(R Z5268 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2506 113),Z6078,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z475,Z3680,(R (R Z7424 u80 80) u88 88),Z475⟩,⟨(R Z1199 u88 88),Z4926,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1976,Z5422,Z1976,Z1976⟩,⟨(R Z2731 u125 125),Z6374,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z578,Z3877,Z7561,Z578⟩,⟨Z1388,(R Z5021 u103 103),Z1388,Z1388⟩,⟨Z2185,(R Z5564 u103 103),Z2185,Z2185⟩,⟨Z2989,(R Z6785 u80 80),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3359,Z7089,(R u1 Z44 1)⟩,⟨Z883,(R (R Z4276 u20 20) u100 100),Z7835,Z883⟩,⟨(R u93 Z1535 93),(R Z5163 u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2335 45),(R Z5777 u100 100),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u72 Z285 72),Z3543,(R Z7293 u80 80),(R u72 Z285 72)⟩,⟨Z1096,Z4546,Z1096,Z1096⟩,⟨(R u35 Z1821 35),Z5298,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u49 Z2523 49),Z6154,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3719,(R Z7451 u80 80),(R Z507 u78 78)⟩,⟨(R u93 Z1292 93),(R Z4947 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5454 u100 100),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2772 120),(R Z6470 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z599,Z4074,(R Z7636 u88 88),Z599⟩,⟨Z1411,(R Z5058 u78 78),Z1411,Z1411⟩,⟨Z2231,Z5603,Z2231,Z2231⟩,⟨(R u127 Z3042 127),Z6831,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3410,Z7152,(R u35 (R u1 Z92 1) 35)⟩,⟨Z930,Z4336,Z930,Z930⟩,⟨(R u93 Z1593 93),(R Z5203 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2393 45),Z5855,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u72 Z331 72),Z3578,Z7318,(R u72 Z331 72)⟩,⟨Z1140,(R Z4628 u103 103),Z1140,Z1140⟩,⟨Z1837,(R Z5341 u20 20),Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z6238,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z539,Z3765,Z7494,Z539⟩,⟨Z1335,Z4972,Z1335,Z1335⟩,⟨(R u109 Z2121 109),(R Z5486 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 (R u120 Z2818 120) 127),Z6558,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4124 u78 78),(R Z7676 u88 88),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1442,(R (R (R Z5078 u20 20) u78 78) u100 100),Z1442,Z1442⟩,⟨(R u60 Z2252 60),(R Z5653 u100 100),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3066 60),Z6864,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3462,(R Z7200 u80 80),(R Z163 u8 8)⟩,⟨Z980,Z4414,Z980,Z980⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5239 u103 103),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u64 Z2454 64),Z6006,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R u1 Z420 1),Z3620,Z7392,(R u1 Z420 1)⟩,⟨Z1160,(R Z4906 u78 78),Z1160,Z1160⟩,⟨Z1946,(R (R Z5373 u20 20) u100 100),Z1946,Z1946⟩,⟨(R u113 Z2612 113),(R Z6322 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z561,Z3825,Z7525,Z561⟩,⟨Z1358,Z4995,Z1358,Z1358⟩,⟨Z2161,Z5527,Z2161,Z2161⟩,⟨Z2916,Z6683,Z2916,Z2916⟩⟩,⟨⟨Z745,(R Z4164 u78 78),Z7721,Z745⟩,⟨(R u29 Z1477 29),(R Z5104 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2289 u100 100) u124 124),Z5693,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R (R Z3206 u125 125) u128 128),Z6951,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39805 ok39805)
