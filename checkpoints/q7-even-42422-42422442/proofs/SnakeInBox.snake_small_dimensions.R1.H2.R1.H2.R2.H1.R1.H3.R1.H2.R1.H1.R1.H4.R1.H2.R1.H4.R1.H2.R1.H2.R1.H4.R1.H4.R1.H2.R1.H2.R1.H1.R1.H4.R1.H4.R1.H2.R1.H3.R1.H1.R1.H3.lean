import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s18164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008893184392413214) (lf 57349) (lf 57349)) (node (lf 3691421747) (lf 1152996279988322312) (lf 3691421747) (lf 3691421747)) (lf 53332287234073) (lf 3260711)) (node (node (lf 9740205143286557491204) (lf 1130512367248523272) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1564827) (lf 972858890352525332) (lf 1564827) (lf 1564827)) (lf 1153045214564942040) (lf 3260771)) (node (node (lf 117110136316053) (lf 14496235547) (lf 117110136316053) (lf 117110136316053)) (node (lf 57730333745221) (lf 134154378182736) (lf 57730333745221) (lf 57730333745221)) (lf 9224444023324234301610) (lf 810737553727979550)) (node (node (lf 1286299) (lf 138004547862632) (lf 1286299) (lf 1286299)) (lf 14295916691) (lf 140753999134904) (lf 963886874261880899))) (node (node (node (lf 1597579) (lf 14362001452) (lf 1597579) (lf 1597579)) (node (lf 64324987297813) (lf 882782499758440460) (lf 64324987297813) (lf 64324987297813)) (lf 1558296054108602394) (lf 3178809)) (node (node (lf 42334217805837) (lf 1130538755796418572) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564735) (lf 882787997316579350) (lf 1564735) (lf 1564735)) (lf 1892515) (lf 3252619)) (node (node (lf 47832447049751) (lf 891802896575283236) (lf 47832447049751) (lf 47832447049751)) (node (lf 44535388872717) (lf 1062939679261524004) (lf 44535388872717) (lf 44535388872717)) (lf 7449927727) (lf 98966985670702)) (node (node (lf 1288063580369010702) (lf 666607518621007880) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 121510599237829) (lf 1056865) (lf 98959536521232))) (node (node (node (lf 13221568645) (lf 963869282075738164) (lf 13221568645) (lf 13221568645)) (node (lf 65424767508503) (lf 114358739402766) (lf 65424767508503) (lf 65424767508503)) (lf 6510321741) (lf 3457357)) (node (node (lf 9597698182) (lf 1130517865612050452) (lf 9597698182) (lf 9597698182)) (node (lf 1613893) (lf 114360350015526) (lf 1613893) (lf 1613893)) (lf 7852564517) (lf 3441023)) (node (node (lf 7896026205551489900690) (lf 1130511270958104632) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8707854109071898132620) (lf 1107993268392362052) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577880275) (lf 1008913530995081268)) (node (node (lf 10773348927598900822020) (lf 129751499767816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 65426781003847) (lf 3244303) (lf 6715317487938654404632))) (node (node (node (lf 9597689991) (lf 123159664394326) (lf 9597689991) (lf 9597689991)) (node (lf 12416639129) (lf 101165002326036) (lf 12416639129) (lf 12416639129)) (lf 15101321375) (lf 3277145)) (node (node (lf 14161207443) (lf 1130534358420930582) (lf 14161207443) (lf 14161207443)) (node (lf 117661100425350) (lf 129755526299716) (lf 117661100425350) (lf 117661100425350)) (lf 6912794663) (lf 89620398800920)) (node (node (lf 10330573028832560988168) (lf 1130522267014070342) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 6510223437) (lf 9445795929609149972560) (lf 6510223437) (lf 6510223437)) (lf 16577880279) (lf 14362894422)) (node (node (lf 12416491657) (lf 9076680864566774104072) (lf 12416491657) (lf 12416491657)) (lf 135804653068487) (lf 3522845) (lf 86871887822876)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10603790366) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282388627) (lf 90169349013516) (lf 12282388627) (lf 12282388627)) (lf 119311441764505) (lf 3391789)) (node (node (lf 10268778629) (lf 1130533257969762312) (lf 10268778629) (lf 10268778629)) (node (lf 2056371) (lf 101165136543766) (lf 2056371) (lf 2056371)) (lf 843877) (lf 3211625)) (node (node (lf 6641530511650192507012) (lf 15838961772) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 48933703852041) (lf 129756868477016) (lf 48933703852041) (lf 48933703852041)) (lf 7315693645) (lf 86866250981406)) (node (node (lf 1286173) (lf 1130537662861443182) (lf 1286173) (lf 1286173)) (lf 64327135158341) (lf 2056435) (lf 810731499300257808))) (node (node (node (lf 1089541) (lf 12214255662) (lf 1089541) (lf 1089541)) (node (lf 134702859460773) (lf 8707836057283482812428) (lf 134702859460773) (lf 134702859460773)) (lf 2056413) (lf 3391803)) (node (node (lf 918820095354028164) (lf 1130494775464869902) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4228243487) (lf 8707800033984021921814) (lf 4228243487) (lf 4228243487)) (lf 1990851) (lf 3187075)) (node (node (lf 87421443301511) (lf 1130537657895387172) (lf 87421443301511) (lf 87421443301511)) (node (lf 100344237589254090412032012) (lf 7674728341350577111096) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2105583) (lf 1597486)) (node (node (lf 999903581552459926) (lf 7231799291609604079624) (lf 999903581552459926) (lf 999903581552459926)) (lf 134704738771093) (lf 3219847) (lf 4832215056))) (node (node (node (lf 11074183301) (lf 112162400469046) (lf 11074183301) (lf 11074183301)) (node (lf 101717107859607) (lf 130851414065166) (lf 101717107859607) (lf 101717107859607)) (lf 761941) (lf 3457359)) (node (node (lf 44531361898505) (lf 1130537656821645332) (lf 44531361898505) (lf 44531361898505)) (node (lf 97926681115943859833552900) (lf 140748629475366) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443547845) (lf 98960543219728)) (node (node (lf 1253401) (lf 138001058168888) (lf 1253401) (lf 1253401)) (node (lf 5436399631) (lf 9076734941847163109446) (lf 5436399631) (lf 5436399631)) (lf 7852564533) (lf 1335368)) (node (node (lf 1368103) (lf 7305658325498614562824) (lf 1368103) (lf 1368103)) (lf 12617969311018801217558) (lf 3457297) (lf 10200907800))) (node (node (node (lf 11208351879) (lf 138004682096667) (lf 11208351879) (lf 11208351879)) (node (lf 1515673) (lf 118757188632596) (lf 1515673) (lf 1515673)) (lf 1585320401323098192) (lf 3473755)) (node (node (lf 29139004497941) (lf 16845668388) (lf 29139004497941) (lf 29139004497941)) (node (lf 44535120453701) (lf 114362497499206) (lf 44535120453701) (lf 44535120453701)) (lf 16577781959) (lf 1008913529116033048)) (node (node (lf 119307280490633) (lf 1130537660177088582) (lf 119307280490633) (lf 119307280490633)) (node (lf 6510223377) (lf 9003074076237361938520) (lf 6510223377) (lf 6510223377)) (lf 1112522164304265398) (lf 15033983072)) (node (node (lf 7181033515) (lf 8707754990291166740488) (lf 7181033515) (lf 7181033515)) (lf 9076798002144061571222) (lf 3473695) (lf 7896017197248293535772)))) (node (node (node (node (lf 1335429) (lf 123155906297886) (lf 1335429) (lf 1335429)) (node (lf 64325255864371) (lf 108861046964236) (lf 64325255864371) (lf 64325255864371)) (lf 15101272277) (lf 3408175)) (node (node (lf 9597722763) (lf 1130484879725854732) (lf 9597722763) (lf 9597722763)) (node (lf 1548349) (lf 10067181590) (lf 1548349) (lf 1548349)) (lf 1892581) (lf 3244397)) (node (node (lf 7822230220957683957892) (lf 16846323828) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99135754527527676485877768) (lf 16375513192) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906726093) (lf 10939121708)) (node (node (lf 85837127663780156267462668) (lf 7231754255613330292744) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 102762974726248130400632900) (lf 1711438234393477180) (lf 810733698323546128))) (node (node (node (lf 4630585349) (lf 14362001454) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759956) (lf 82472901722126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 2056415) (lf 3178821)) (node (node (lf 1171471) (lf 1130485979774369812) (lf 1171471) (lf 1171471)) (node (lf 565315) (lf 101166076067876) (lf 565315) (lf 565315)) (lf 7315726437) (lf 3416479)) (node (node (lf 118207768879239) (lf 1130512369261789222) (lf 118207768879239) (lf 118207768879239)) (node (lf 112713566560397) (lf 891820485338775620) (lf 112713566560397) (lf 112713566560397)) (lf 1941713) (lf 12080930868)) (node (node (lf 319523) (lf 8707538817509052563464) (lf 319523) (lf 319523)) (lf 9003002018649834406084) (lf 3449251) (lf 918833285130780688))) (node (node (node (lf 1006706695) (lf 14227767368) (lf 1006706695) (lf 1006706695)) (node (lf 9076653869361651925142) (lf 972855591817641998) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 761885) (lf 3375445)) (node (node (lf 1225023080250851336) (lf 1130493676490096662) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 954875284410613892) (lf 118759604551736) (lf 954875284410613892) (lf 954875284410613892)) (lf 7449944167) (lf 4832387088)) (node (node (lf 31337759301641) (lf 1130512371275055172) (lf 31337759301641) (lf 31337759301641)) (node (lf 7449665551) (lf 1062958370959196230) (lf 7449665551) (lf 7449665551)) (lf 16443547861) (lf 13690830915)) (node (node (lf 12282290311) (lf 7305739390291907379208) (lf 12282290311) (lf 12282290311)) (lf 122610110881991) (lf 3162391) (lf 7896017195049270280216))) (node (node (node (lf 13356032135) (lf 1130484879457419272) (lf 13356032135) (lf 13356032135)) (node (lf 417835) (lf 135249863294996) (lf 417835) (lf 417835)) (lf 123710025179345) (lf 3408225)) (node (node (lf 83418980840614172431630340) (lf 13153894427) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 48933703852103) (lf 130855172161606) (lf 48933703852103) (lf 48933703852103)) (lf 197919140266084) (lf 10940022812)) (node (node (lf 972861642219094152) (lf 138002668781648) (lf 972861642219094152) (lf 972861642219094152)) (lf 15101206733) (lf 17249001689) (lf 116561319460936)) (node (node (lf 59926403915789) (lf 936823496263729160) (lf 59926403915789) (lf 59926403915789)) (lf 1777753) (lf 3195173) (lf 116558702215196)))) (node (node (node (node (lf 1335431) (lf 12214255660) (lf 1335431) (lf 1335431)) (node (lf 31339638464533) (lf 135249326424076) (lf 31339638464533) (lf 31339638464533)) (lf 1008925627905638552) (lf 3424565)) (node (node (lf 24740152582149) (lf 1130494775330652172) (lf 24740152582149) (lf 24740152582149)) (node (lf 4094009373) (lf 7305739397988488773654) (lf 4094009373) (lf 4094009373)) (lf 1876131) (lf 3195253)) (node (node (lf 30238247673875) (lf 17180917787) (lf 30238247673875) (lf 30238247673875)) (node (lf 13758980235) (lf 135255768875116) (lf 13758980235) (lf 13758980235)) (lf 909419) (lf 13086818348)) (node (node (lf 990895282651873420) (lf 78074452492296) (lf 990895282651873420) (lf 990895282651873420)) (lf 119311307530437) (lf 210015311806526) (lf 819741997224149008))) (node (node (node (lf 4630683653) (lf 7896026217641687826484) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 91268994875406) (lf 1499191) (lf 1499191)) (lf 2056395) (lf 3162439)) (node (node (lf 3154370575) (lf 1130494775867523092) (lf 3154370575) (lf 3154370575)) (node (lf 1614019) (lf 135250937036836) (lf 1614019) (lf 1614019)) (lf 7852630117) (lf 3539325)) (node (node (lf 100615985488007) (lf 1130533259983028262) (lf 100615985488007) (lf 100615985488007)) (node (lf 121509793800333) (lf 972885278631592004) (lf 121509793800333) (lf 121509793800333)) (lf 7852679251) (lf 98960878886964)) (node (node (lf 1400995) (lf 108860778528776) (lf 1400995) (lf 1400995)) (lf 1761367) (lf 3211529) (lf 13690830864))) (node (node (node (lf 2617368583) (lf 117661435084876) (lf 2617368583) (lf 2617368583)) (node (lf 31339772813337) (lf 82473304375316) (lf 31339772813337) (lf 31339772813337)) (lf 14832804045) (lf 3359063)) (node (node (lf 5570224147) (lf 1130512368188047382) (lf 5570224147) (lf 5570224147)) (node (lf 1630279) (lf 108864805060676) (lf 1630279) (lf 1630279)) (lf 7986864231) (lf 123158389325840)) (node (node (lf 48932092846101) (lf 1130534361507938372) (lf 48932092846101) (lf 48932092846101)) (node (lf 1504262754050555918) (lf 8707836094666878156880) (lf 1504262754050555918) (lf 1504262754050555918)) (lf 7986896951) (lf 14228676692)) (node (node (lf 1515687) (lf 7674728314962298044424) (lf 1515687) (lf 1515687)) (lf 135804250415255) (lf 3391773) (lf 112160387203096))) (node (node (node (lf 40133852209157) (lf 1130493675550572552) (lf 40133852209157) (lf 40133852209157)) (node (lf 1548459) (lf 7969885233938512265236) (lf 1548459) (lf 1548459)) (lf 141302345474265) (lf 3514795)) (node (node (lf 86321931657349) (lf 13288824902) (lf 86321931657349) (lf 86321931657349)) (node (lf 48933166964745) (lf 118761215164496) (lf 48933166964745) (lf 48933166964745)) (lf 197919140249672) (lf 107212853280796)) (node (node (lf 237595) (lf 1130533263338471512) (lf 237595) (lf 237595)) (lf 7718232147) (lf 17248985273) (lf 963882476215304259)) (node (node (lf 61026049810471) (lf 972852293282758664) (lf 61026049810471) (lf 61026049810471)) (lf 53332287348809) (lf 3326245) (lf 7896161312436369653788))))) (node (node (node (node (node (lf 155653) (lf 98966650126366) (lf 155653) (lf 155653)) (node (lf 7717969971) (lf 9003074032256896827400) (lf 7717969971) (lf 7717969971)) (lf 12691792317210438565960) (lf 3309863)) (node (node (lf 9740205143287027277830) (lf 1130517864806744072) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 2056383) (lf 8707836061681529323540) (lf 2056383) (lf 2056383)) (lf 1153045214564942032) (lf 3309923)) (node (node (lf 99516339626117) (lf 14496784472) (lf 99516339626117) (lf 99516339626117)) (node (lf 48933166948361) (lf 135253889826896) (lf 48933166948361) (lf 48933166948361)) (lf 1941613) (lf 10940039198)) (node (node (lf 1302683) (lf 138005084799080) (lf 1302683) (lf 1302683)) (lf 14430134419) (lf 135256306548920) (lf 1008922877850550356))) (node (node (node (lf 1335443) (lf 15033172012) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593337380) (lf 7969885229540465754124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1827037) (lf 3211577)) (node (node (lf 112710479093899) (lf 1130484879860072462) (lf 112710479093899) (lf 112710479093899)) (node (lf 4228309039) (lf 7674737329858134196246) (lf 4228309039) (lf 4228309039)) (lf 1990891) (lf 3277175)) (node (node (lf 84023517546404981246148614) (lf 1130512369127571492) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 59928820162573) (lf 8707800042780114944038) (lf 59928820162573) (lf 59928820162573)) (lf 909359) (lf 376867)) (node (node (lf 10551816850382935736334) (lf 8707529810309797806088) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 121510599237781) (lf 2105569) (lf 360464))) (node (node (node (lf 10000375941) (lf 7822338320538517733428) (lf 10000375941) (lf 10000375941)) (node (lf 65424633159703) (lf 118756785979406) (lf 65424633159703) (lf 65424633159703)) (lf 794717) (lf 3490125)) (node (node (lf 10604372106) (lf 1130522263658627092) (lf 10604372106) (lf 10604372106)) (node (lf 46734412161093) (lf 130853024677926) (lf 46734412161093) (lf 46734412161093)) (lf 6778560549) (lf 3473791)) (node (node (lf 7896026202252887867526) (lf 1130512370469748792) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8707854107422429315212) (lf 7969930297422576746566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9224480056519836713138) (lf 12215148598)) (node (node (lf 12148056197) (lf 134149546344456) (lf 12148056197) (lf 12148056197)) (lf 65426781003799) (lf 3375377) (lf 85772107743256))) (node (node (node (lf 10134560903) (lf 137997836312584) (lf 10134560903) (lf 10134560903)) (node (lf 12416622745) (lf 107762072190996) (lf 12416622745) (lf 12416622745)) (lf 14967038111) (lf 3359067)) (node (node (lf 7748434236364146507923) (lf 1130537656955863062) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 126457193447558) (lf 134153572876356) (lf 126457193447558) (lf 126457193447558)) (lf 16577847527) (lf 107212584845336)) (node (node (lf 84122774184073) (lf 138001997692998) (lf 84122774184073) (lf 84122774184073)) (node (lf 5436448785) (lf 1062968266563846232) (lf 5436448785) (lf 5436448785)) (lf 16577880247) (lf 15033172003)) (node (node (lf 1515657) (lf 7674737322161552801800) (lf 1515657) (lf 1515657)) (lf 135804116066455) (lf 3359007) (lf 10469343260)))) (node (node (node (node (lf 1106053) (lf 112160789856286) (lf 1106053) (lf 1106053)) (node (lf 16308953267) (lf 91268860657676) (lf 16308953267) (lf 16308953267)) (lf 15101272279) (lf 3457325)) (node (node (lf 83572078723204) (lf 1130534357481406472) (lf 83572078723204) (lf 83572078723204)) (node (lf 1400987) (lf 107762206408726) (lf 1400987) (lf 1400987)) (lf 942181) (lf 3260777)) (node (node (lf 7822122132367603810436) (lf 16846258284) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 57729796874249) (lf 135254426697816) (lf 57729796874249) (lf 57729796874249)) (lf 7315693613) (lf 107212987498526)) (node (node (lf 10478020865789331144716) (lf 1130538762373087342) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 64327403610181) (lf 2056427) (lf 10200743952))) (node (node (node (lf 872488965) (lf 589870) (lf 872488965) (lf 872488965)) (node (lf 134702322458773) (lf 1062926485121990668) (lf 134702322458773) (lf 134702322458773)) (lf 1810587) (lf 3506491)) (node (node (lf 112159649513604) (lf 1130512367651176462) (lf 112159649513604) (lf 112159649513604)) (node (lf 516143) (lf 8707836062781040951318) (lf 516143) (lf 516143)) (lf 1990819) (lf 3219847)) (node (node (lf 100615985504407) (lf 1130538757407031332) (lf 100615985504407) (lf 100615985504407)) (node (lf 100344827939109294114947084) (lf 882806689014251576) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1958097) (lf 10939334702)) (node (node (lf 999903581552459918) (lf 7305586267904576503816) (lf 999903581552459918) (lf 999903581552459918)) (lf 134705007206597) (lf 3293443) (lf 112155286683664))) (node (node (node (lf 13221666949) (lf 123157516910646) (lf 13221666949) (lf 13221666949)) (node (lf 135801968320663) (lf 134149948997646) (lf 135801968320663) (lf 135801968320663)) (lf 6241820701) (lf 3539279)) (node (node (lf 44531361882121) (lf 1130538756333289492) (lf 44531361882121) (lf 44531361882121)) (node (lf 125908377247941) (lf 107764488110136) (lf 125908377247941) (lf 125908377247941)) (lf 16443547813) (lf 1335312)) (node (node (lf 13745439023113) (lf 1130534360702631992) (lf 13745439023113) (lf 13745439023113)) (node (lf 7449747471) (lf 9445669823322025230406) (lf 7449747471) (lf 7449747471)) (lf 7852433461) (lf 589891)) (node (node (lf 10847144907794593103878) (lf 7969741112153366380552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12618104419557713788950) (lf 3490065) (lf 10200924184))) (node (node (node (lf 13355835527) (lf 138005219033115) (lf 13355835527) (lf 13355835527)) (node (lf 499763) (lf 9932963860) (lf 499763) (lf 499763)) (lf 1585337444088905816) (lf 3539291)) (node (node (lf 46731190542357) (lf 16845684774) (lf 46731190542357) (lf 46731190542357)) (node (lf 48933166964805) (lf 118760544075846) (lf 48933166964805) (lf 48933166964805)) (lf 16577781927) (lf 734173611149213724)) (node (node (lf 119309428007061) (lf 1130538759688732742) (lf 119309428007061) (lf 119309428007061)) (node (lf 44535388905489) (lf 1099008059235991656) (lf 44535388905489) (lf 44535388905489)) (lf 17249001717) (lf 112161125400648)) (node (node (lf 128654337392778) (lf 9076689871766028861448) (lf 128654337392778) (lf 128654337392778)) (lf 9076770979996205891734) (lf 3490079) (lf 100066027552796)))) (node (node (node (node (lf 1597573) (lf 7896125284738862252062) (lf 1597573) (lf 1597573)) (node (lf 29140480991253) (lf 114358605185036) (lf 29140480991253) (lf 29140480991253)) (lf 123709622493337) (lf 3457327)) (node (node (lf 13624254603) (lf 1130485979237498892) (lf 13624254603) (lf 13624254603)) (node (lf 4094074925) (lf 129752439291926) (lf 4094074925) (lf 4094074925)) (lf 1925349) (lf 3285391)) (node (node (lf 7822230220957885309060) (lf 16509747227) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1663051) (lf 16509747304) (lf 1663051) (lf 1663051)) (lf 15906676941) (lf 1335340)) (node (node (lf 846763051944411276) (lf 7305541231908302716936) (lf 846763051944411276) (lf 846763051944411276)) (lf 102762089264516544363790356) (lf 1711431637323710524) (lf 10469212176))) (node (node (node (lf 2483134469) (lf 15033172014) (lf 2483134469) (lf 2483134469)) (node (lf 9002839869819446395028) (lf 7674521152677973508110) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1826971) (lf 3195205)) (node (node (lf 25840603766799) (lf 10403086356) (lf 25840603766799) (lf 25840603766799)) (node (lf 581699) (lf 108862657576996) (lf 581699) (lf 581699)) (lf 7852597349) (lf 3441021)) (node (node (lf 118209782161559) (lf 1130517866820010022) (lf 118209782161559) (lf 118209782161559)) (node (lf 121510062301381) (lf 7969930296323065118788) (lf 121510062301381) (lf 121510062301381)) (lf 2105553) (lf 12080144436)) (node (node (lf 417827) (lf 90169080578056) (lf 417827) (lf 417827)) (lf 8117540287063797563540) (lf 3482023) (lf 954862082686615568))) (node (node (node (lf 1543577607) (lf 14362001480) (lf 1543577607) (lf 1543577607)) (node (lf 9076626847213796245654) (lf 8707836058382994440206) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101305045) (lf 3391829)) (node (node (lf 1225023080250834952) (lf 1130494776001740822) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1026932878448541828) (lf 12348883000) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7986815079) (lf 13086818320)) (node (node (lf 48929945346057) (lf 1130517868833275972) (lf 48929945346057) (lf 48929945346057)) (node (lf 1504262754050588742) (lf 1107994367903989830) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 16443416757) (lf 13691805772)) (node (node (lf 15503646887) (lf 7674674271766769500168) (lf 15503646887) (lf 15503646887)) (lf 122610110881943) (lf 3277079) (lf 100065759117336))) (node (node (node (lf 1122313) (lf 1130485978969063432) (lf 1122313) (lf 1122313)) (node (lf 11584834534455200006170) (lf 7674674278363839266836) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 141302345490649) (lf 3440993)) (node (node (lf 86321931657363) (lf 13154607172) (lf 86321931657363) (lf 86321931657363)) (node (lf 57729796874311) (lf 134153707094086) (lf 57729796874311) (lf 57729796874311)) (lf 1621353597059760200) (lf 10469531676)) (node (node (lf 972878684850667668) (lf 1130534362313244752) (lf 972878684850667668) (lf 972878684850667668)) (lf 15034097868) (lf 17249001657) (lf 117653516124227)) (node (node (lf 11068316684945203691532) (lf 8707800026287440527368) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 53332287348821) (lf 3227941) (lf 117658213859356)))) (node (node (node (node (lf 1597575) (lf 589868) (lf 1597575) (lf 1597575)) (node (lf 64325255864357) (lf 140746884644876) (lf 64325255864357) (lf 64325255864357)) (lf 761939) (lf 3359031)) (node (node (lf 24740957921293) (lf 1130504670935449612) (lf 24740957921293) (lf 24740957921293)) (node (lf 499757) (lf 7674674279463350894614) (lf 499757) (lf 499757)) (lf 1925351) (lf 3277173)) (node (node (lf 30238650343447) (lf 17181139072) (lf 30238650343447) (lf 30238650343447)) (node (lf 1053954476615417994) (lf 135255903092846) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7449960495) (lf 117653516083244)) (node (node (lf 8117414155484147122316) (lf 81372987424776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 119311307530389) (lf 210015311740990) (lf 10603446288))) (node (node (node (lf 4630814725) (lf 12080185396) (lf 4630814725) (lf 4630814725)) (node (lf 31339772796967) (lf 101164599672846) (lf 31339772796967) (lf 31339772796967)) (lf 9224371956932425629850) (lf 3293511)) (node (node (lf 81604190059559036492267526) (lf 1130504671472320532) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1630403) (lf 101166210285606) (lf 1630403) (lf 1630403)) (lf 7315693637) (lf 3359103)) (node (node (lf 118208171532423) (lf 1130534359494672422) (lf 118208171532423) (lf 118208171532423)) (node (lf 130305886822541) (lf 8707836088069808390212) (lf 130305886822541) (lf 130305886822541)) (lf 7986896979) (lf 918833290969448500)) (node (node (lf 1466531) (lf 114358336749576) (lf 1466531) (lf 1466531)) (lf 65426915254343) (lf 3293449) (lf 14227767312))) (node (node (node (lf 2617434119) (lf 123158993305676) (lf 2617434119) (lf 2617434119)) (node (lf 1405154423445291032) (lf 7674521155976508391444) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 14832803997) (lf 3408215)) (node (node (lf 82814444134824463330082835) (lf 1130517865746268182) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 5839069255) (lf 114362363281476) (lf 5839069255) (lf 5839069255)) (lf 7449927719) (lf 10939990040)) (node (node (lf 48932092846089) (lf 1130538759554515012) (lf 48932092846089) (lf 48932092846089)) (node (lf 1504262753647902734) (lf 1062963868517335120) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 7986798679) (lf 14362001443)) (node (node (lf 1368201) (lf 7969876220142187741192) (lf 1368201) (lf 1368201)) (lf 135804116164807) (lf 3440925) (lf 116558433779736))) (node (node (node (lf 40133852274697) (lf 1130494775062216712) (lf 40133852274697) (lf 40133852274697)) (node (lf 1548443) (lf 891794097059708948) (lf 1548443) (lf 1548443)) (lf 141302345474257) (lf 3162467)) (node (node (lf 99516339658901) (lf 16845946950) (lf 99516339658901) (lf 99516339658901)) (node (lf 57729259986953) (lf 13959495760) (lf 57729259986953) (lf 57729259986953)) (lf 7449976939) (lf 918841536836894748)) (node (node (lf 253979) (lf 1130534362850115672) (lf 253979) (lf 253979)) (lf 102158438002440724053245970) (lf 16443449529) (lf 963882483530252364)) (node (node (lf 61026049777679) (lf 8707836055084459556872) (lf 61026049777679) (lf 61026049777679)) (lf 53332287348761) (lf 3162407) (lf 10603560990))))) (node (node (node (node (node (lf 286727) (lf 100066161770526) (lf 286727) (lf 286727)) (node (lf 12282405043) (lf 81373255860236) (lf 12282405043) (lf 12282405043)) (lf 123709622509781) (lf 3326247)) (node (node (lf 9740205143287027277828) (lf 1130522262853320712) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1466539) (lf 1062930883168501780) (lf 1466539) (lf 1466539)) (lf 1153045214564909264) (lf 3342691)) (node (node (lf 117108525670533) (lf 16846094424) (lf 117108525670533) (lf 117108525670533)) (node (lf 57729259970569) (lf 140751448047696) (lf 57729259970569) (lf 57729259970569)) (lf 7315742797) (lf 10603749406)) (node (node (lf 1269907) (lf 138005219033192) (lf 1269907) (lf 1269907)) (lf 8929188018558074372242) (lf 140753998905528) (lf 702645106632753168))) (node (node (node (lf 1597587) (lf 12080021550) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593337364) (lf 891789699013197836) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1810643) (lf 3277113)) (node (node (lf 112710479093893) (lf 1130485979371716622) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228309023) (lf 891795196571336726) (lf 4228309023) (lf 4228309023)) (lf 1925315) (lf 3342711)) (node (node (lf 87421443301523) (lf 1130522264732368932) (lf 87421443301523) (lf 87421443301523)) (node (lf 59929625468997) (lf 8707836071577133973542) (lf 59929625468997) (lf 59929625468997)) (lf 16040935654) (lf 1335342)) (node (node (lf 855771350710796430) (lf 82472499068936) (lf 855771350710796430) (lf 855771350710796430)) (lf 134704738771141) (lf 3187075) (lf 112155286667280))) (node (node (node (lf 11074117765) (lf 7896161325630509187124) (lf 11074117765) (lf 11074117765)) (node (lf 93696104730989123407855638) (lf 9530310670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6510321693) (lf 3359055)) (node (node (lf 10604372102) (lf 137998642249748) (lf 10604372102) (lf 10604372102)) (node (lf 97926681079912863791333380) (lf 134151559610406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443613413) (lf 3506559)) (node (node (lf 7896026205551489900678) (lf 1130517868027969592) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 5436432455) (lf 936857581124190278) (lf 5436432455) (lf 5436432455)) (lf 2007157) (lf 12214362166)) (node (node (lf 15369412773) (lf 135249057988616) (lf 15369412773) (lf 15369412773)) (lf 65426780905495) (lf 3408145) (lf 6641539518842936737816))) (node (node (node (lf 13355786375) (lf 137998775836694) (lf 13355786375) (lf 13355786375)) (node (lf 1515701) (lf 108861583835156) (lf 1515701) (lf 1515701)) (lf 1843297) (lf 3391835)) (node (node (lf 1220629) (lf 1130538756467507222) (lf 1220629) (lf 1220629)) (node (lf 1035945575395639430) (lf 135253084520516) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040911047) (lf 918841536568459288)) (node (node (lf 119307280507029) (lf 1130533262130511942) (lf 119307280507029) (lf 119307280507029)) (node (lf 6510223433) (lf 1071975465952804952) (lf 6510223433) (lf 6510223433)) (lf 16577781975) (lf 15033720928)) (node (node (lf 101166211170440) (lf 7969885227341442498568) (lf 101166211170440) (lf 101166211170440)) (lf 9076798002144061571270) (lf 3408159) (lf 10469359644)))) (node (node (node (node (lf 1138821) (lf 116558836432926) (lf 1138821) (lf 1138821)) (node (lf 1482805) (lf 101164465455116) (lf 1482805) (lf 1482805)) (lf 123709622509721) (lf 3506477)) (node (node (lf 1138699) (lf 1130537656016338952) (lf 1138699) (lf 1138699)) (node (lf 2056347) (lf 108861718052886) (lf 2056347) (lf 2056347)) (lf 942183) (lf 3309929)) (node (node (lf 7822230220957885309074) (lf 16846274670) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 57730333745161) (lf 140751984918616) (lf 57730333745161) (lf 57730333745161)) (lf 7315497005) (lf 918823944785068062)) (node (node (lf 10478164998020038606868) (lf 1130538762775740532) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 48933972254741) (lf 8658002029) (lf 954846689523597328))) (node (node (node (lf 1409359877) (lf 13690830894) (lf 1409359877) (lf 1409359877)) (node (lf 6936804533563976614036) (lf 81373390077966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1827027) (lf 3350935)) (node (node (lf 112160656171146) (lf 1130522263255973902) (lf 112160656171146) (lf 112160656171146)) (node (lf 516127) (lf 1062931982680129558) (lf 516127) (lf 516127)) (lf 8929278100447367282850) (lf 3375485)) (node (node (lf 118208171548823) (lf 1130504672680280102) (lf 118208171548823) (lf 118208171548823)) (node (lf 114912724082885) (lf 936849884542795832) (lf 114912724082885) (lf 114912724082885)) (lf 17248919761) (lf 112161125400622)) (node (node (lf 8191210140077751713934) (lf 7674521149379438624776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 121510330671253) (lf 3350935) (lf 116553870065680))) (node (node (node (lf 13221798021) (lf 7896125297933001785398) (lf 13221798021) (lf 13221798021)) (node (lf 7010591510958326464662) (lf 135249460641806) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 761933) (lf 3277139)) (node (node (lf 1224988445433233416) (lf 10403102742) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 117111747289221) (lf 108863999754296) (lf 117111747289221) (lf 117111747289221)) (lf 15369543845) (lf 548880)) (node (node (lf 31337759301653) (lf 1130537659237564472) (lf 31337759301653) (lf 31337759301653)) (node (lf 7449698375) (lf 972886378143219782) (lf 7449698375) (lf 7449698375)) (lf 13724904574675183108148) (lf 1597512)) (node (node (lf 10847144912192639614982) (lf 8707610875103090622472) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 119311441748167) (lf 3522835) (lf 6715425574329711493144))) (node (node (node (lf 11208417415) (lf 1130480481410842632) (lf 11208417415) (lf 11208417415)) (node (lf 499739) (lf 129752305074196) (lf 499739) (lf 499739)) (lf 1585337444088905808) (lf 3318163)) (node (node (lf 46732801155093) (lf 12349300792) (lf 46732801155093) (lf 46732801155093)) (node (lf 57729259987013) (lf 13288407110) (lf 57729259987013) (lf 57729259987013)) (lf 15503777959) (lf 89620667023388)) (node (node (lf 119309428007049) (lf 1153059506604736582) (lf 119309428007049) (lf 119309428007049)) (lf 53331750395921) (lf 16577896665) (lf 112163272884296)) (node (node (lf 59926403964965) (lf 9445624753240890982408) (lf 59926403964965) (lf 59926403964965)) (lf 9076798002144061472918) (lf 3522847) (lf 10469572636)))) (node (node (node (node (lf 1138823) (lf 376876) (lf 1138823) (lf 1138823)) (node (lf 64324987412517) (lf 118756651761676) (lf 64324987412517) (lf 64324987412517)) (lf 14564368537) (lf 3506479)) (node (node (lf 7453250302387237781643) (lf 10403020812) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094074909) (lf 135249997512726) (lf 4094074909) (lf 4094074909)) (lf 1990885) (lf 3482023)) (node (node (lf 1237015) (lf 16510050422) (lf 1237015) (lf 1237015)) (node (lf 630859) (lf 17180917864) (lf 630859) (lf 630859)) (lf 130307833233612) (lf 548908)) (node (node (lf 990878240020267148) (lf 7969624018563054534664) (lf 990878240020267148) (lf 990878240020267148)) (lf 102762974726248130400632852) (lf 8658018415) (lf 918820090991050768))) (node (node (node (lf 4630618117) (lf 117653516124206) (lf 4630618117) (lf 4630618117)) (node (lf 9002857884217955877012) (lf 7969669057857863204878) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1728715) (lf 3260741)) (node (node (lf 2080514063) (lf 16845537300) (lf 2080514063) (lf 2080514063)) (node (lf 614467) (lf 114360215797796) (lf 614467) (lf 614467)) (lf 7047258181) (lf 3473789)) (node (node (lf 100615985488019) (lf 1130522264866586662) (lf 100615985488019) (lf 100615985488019)) (node (lf 130306155323589) (lf 9076734940747651481668) (lf 130306155323589) (lf 130306155323589)) (lf 140753462198480) (lf 13087703092)) (node (node (lf 1351843) (lf 101164197019656) (lf 1351843) (lf 1351843)) (lf 9003002018649834406036) (lf 3514795) (lf 12214255632))) (node (node (node (lf 2617319431) (lf 15033172040) (lf 2617319431) (lf 2617319431)) (node (lf 9076653869361651826838) (lf 8781623034677966864398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15101305037) (lf 3424597)) (node (node (lf 1204243) (lf 1130504671606538262) (lf 1204243) (lf 1204243)) (node (lf 1026937276495052932) (lf 135252279214136) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7047274567) (lf 112163272884240)) (node (node (lf 31337759285257) (lf 1130522266879852612) (lf 31337759285257) (lf 31337759285257)) (node (lf 1504246260973486094) (lf 1153030364848783430) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 1103514964915290292) (lf 14228414548)) (node (node (lf 1035927981061849222) (lf 828737105206640648) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 135804250415303) (lf 3424537) (lf 7822239225953552613400))) (node (node (node (lf 40133315338247) (lf 10402988040) (lf 40133315338247) (lf 40133315338247)) (node (lf 1564861) (lf 7969876226739257507860) (lf 1564861) (lf 1564861)) (lf 141302345490641) (lf 3473761)) (node (node (lf 117108257235091) (lf 16845930564) (lf 117108257235091) (lf 117108257235091)) (node (lf 44535120453641) (lf 135253218738246) (lf 44535120453641) (lf 44535120453641)) (lf 1621353597059760200) (lf 13087506460)) (node (node (lf 972878684850667656) (lf 1130538760359821392) (lf 972878684850667656) (lf 972878684850667656)) (lf 1728595) (lf 16577667257) (lf 954875282128011340)) (node (node (lf 11068532865973856059428) (lf 9076734907762302648328) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 48934106603593) (lf 3260709) (lf 123155772080156)))) (node (node (node (node (lf 1204363) (lf 13690830892) (lf 1204363) (lf 1204363)) (node (lf 64325255864341) (lf 7305793435686459179020) (lf 64325255864341) (lf 64325255864341)) (lf 761931) (lf 3408183)) (node (node (lf 42333143965709) (lf 1130512367516958732) (lf 42333143965709) (lf 42333143965709)) (node (lf 499741) (lf 7305793441184017317910) (lf 499741) (lf 499741)) (lf 1990887) (lf 3342709)) (node (node (lf 47830836387863) (lf 17181925504) (lf 47830836387863) (lf 47830836387863)) (node (lf 1679437) (lf 135256305746036) (lf 1679437) (lf 1679437)) (lf 7449960495) (lf 123156241842220)) (node (node (lf 1302559) (lf 7305577260705321746440) (lf 1302559) (lf 1302559)) (lf 134704470319301) (lf 210014640652350) (lf 86866250678288))) (node (node (node (lf 9463472261) (lf 112162266251316) (lf 9463472261) (lf 9463472261)) (node (lf 31339772698647) (lf 107761669537806) (lf 31339772698647) (lf 31339772698647)) (lf 1810525) (lf 3408201)) (node (node (lf 86871016292486) (lf 1130511268542185492) (lf 86871016292486) (lf 86871016292486)) (node (lf 1663171) (lf 107763280150566) (lf 1663171) (lf 1663171)) (lf 7315693605) (lf 3383707)) (node (node (lf 118209782210711) (lf 1130537658029604902) (lf 118209782210711) (lf 118209782210711)) (node (lf 8707854109071898132676) (lf 8781623064364780814404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13651122103080490516530) (lf 954862087988478004)) (node (node (lf 1351717) (lf 118756383326216) (lf 1351717) (lf 1351717)) (lf 48934106488855) (lf 3326217) (lf 14362001424))) (node (node (node (lf 4764917767) (lf 117661971955796) (lf 4764917767) (lf 4764917767)) (node (lf 12416639157) (lf 90169885884436) (lf 12416639157) (lf 12416639157)) (lf 14832738461) (lf 3424599)) (node (node (lf 10134659219) (lf 1130522263792844822) (lf 10134659219) (lf 10134659219)) (node (lf 98531217821732469624815622) (lf 118760409858116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7986798663) (lf 10201096216)) (node (node (lf 10330428896601853558792) (lf 1153059506470518852) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1712209) (lf 1107999865462128720) (lf 1712209) (lf 1712209)) (lf 7986667575) (lf 14362632278)) (node (node (lf 1515685) (lf 882780300735184904) (lf 1515685) (lf 1515685)) (lf 118211661586583) (lf 3473693) (lf 117657945423896))) (node (node (node (lf 9739988966106397196292) (lf 1130504670667014152) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2056381) (lf 936830093333495828) (lf 2056381) (lf 2056381)) (lf 141302345441489) (lf 3195235)) (node (node (lf 117108525703317) (lf 13959913552) (lf 117108525703317) (lf 117108525703317)) (node (lf 57729796874309) (lf 129756331606096) (lf 57729796874309) (lf 57729796874309)) (lf 7315742763) (lf 89620801224734)) (node (node (lf 221203) (lf 1130537661385048152) (lf 221203) (lf 221203)) (lf 14430150867) (lf 17248755897) (lf 1008918477656555596)) (node (node (lf 11142112669538808283150) (lf 1062924286098735112) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 53332287332425) (lf 3211559) (lf 10603577374))))) (node (node (node (node (node (lf 548871) (lf 7527091324072197799966) (lf 548871) (lf 548871)) (node (lf 12148170899) (lf 82472767504396) (lf 12148170899) (lf 12148170899)) (lf 14564384981) (lf 3375405)) (node (node (lf 10268778631) (lf 137997836943368) (lf 10268778631) (lf 10268778631)) (node (lf 1466523) (lf 91269531746326) (lf 1466523) (lf 1466523)) (lf 1153045214430691536) (lf 3178857)) (node (node (lf 117110136348821) (lf 2056296) (lf 117110136348821) (lf 117110136348821)) (node (lf 57730333810761) (lf 14496366680) (lf 57730333810761) (lf 57730333810761)) (lf 7315742765) (lf 13087522846)) (node (node (lf 1269899) (lf 1130537662727225452) (lf 1269899) (lf 1269899)) (lf 1744981) (lf 140753864687800) (lf 83565970915344))) (node (node (node (lf 7158066364012550996100) (lf 98960878764078) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103916265447573) (lf 972854492306014220) (lf 103916265447573) (lf 103916265447573)) (lf 1810635) (lf 3359035)) (node (node (lf 85771370446980) (lf 16845488142) (lf 85771370446980) (lf 85771370446980)) (node (lf 516151) (lf 936831192845123606) (lf 516151) (lf 516151)) (lf 1925283) (lf 3449251)) (node (node (lf 100615582834835) (lf 1130534359360454692) (lf 100615582834835) (lf 100615582834835)) (node (lf 59928551661581) (lf 1062940778773151782) (lf 59928551661581) (lf 59928551661581)) (lf 1958125) (lf 548910)) (node (node (lf 999886538786652302) (lf 6124994647185017716744) (lf 999886538786652302) (lf 999886538786652302)) (lf 119311307415701) (lf 3195139) (lf 376848))) (node (node (node (lf 13221601413) (lf 12214403126) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730988573316399126) (lf 129751902421006) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6241820749) (lf 3408207)) (node (node (lf 9346855575561) (lf 1130534358286712852) (lf 9346855575561) (lf 9346855575561)) (node (lf 97926681115941660810297348) (lf 135251071254566) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676933) (lf 3087294480)) (node (node (lf 7896026205551422750854) (lf 1130522266074546232) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7449747527) (lf 9002947965552190685254) (lf 7449747527) (lf 7449747527)) (lf 7852679221) (lf 13087719478)) (node (node (lf 1026919682161262724) (lf 8707601867903835865096) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 12618104419557713788998) (lf 3440913) (lf 86871619387416))) (node (node (node (lf 10134610055) (lf 137999849668635) (lf 10134610055) (lf 10134610055)) (node (lf 12416622745) (lf 114359142055956) (lf 12416622745) (lf 12416622745)) (lf 12987084341976316444752) (lf 3440987)) (node (node (lf 15944596496403) (lf 11007123492) (lf 15944596496403) (lf 15944596496403)) (node (lf 1035945575395639430) (lf 140750642741316) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040911015) (lf 963853888912908312)) (node (node (lf 119307280507017) (lf 1130534361642156102) (lf 119307280507017) (lf 119307280507017)) (node (lf 5436416017) (lf 8781713147352444665944) (lf 5436416017) (lf 5436416017)) (lf 16577650871) (lf 15033172035)) (node (node (lf 3154485291) (lf 891787499989942280) (lf 3154485291) (lf 3154485291)) (lf 8191327264458147414166) (lf 3440927) (lf 7527082315773431414812)))) (node (node (node (node (lf 1204357) (lf 117658348077086) (lf 1204357) (lf 1204357)) (node (lf 31339638579237) (lf 107761535320076) (lf 31339638579237) (lf 31339638579237)) (lf 14564384921) (lf 3359023)) (node (node (lf 1006739467) (lf 1130538755527983112) (lf 1006739467) (lf 1006739467)) (node (lf 9224227824150015983770) (lf 118757322850326) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 106994141370981130044981282) (lf 3342697)) (node (node (lf 7822230218758660702340) (lf 16375513115) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 99135164195684672269221896) (lf 15838576744) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 13429720636300764741676) (lf 963857187447791646)) (node (node (lf 10478164998020038606860) (lf 76974940848136) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 64327135043605) (lf 1711438234930348092) (lf 85764994203664))) (node (node (node (lf 2483101701) (lf 14227767342) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424759972) (lf 6789068429939049660430) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1827019) (lf 3547567)) (node (node (lf 112160656171140) (lf 1130538755930636302) (lf 112160656171140) (lf 112160656171140)) (node (lf 12819292319) (lf 91270471270436) (lf 12819292319) (lf 12819292319)) (lf 1876069) (lf 3391869)) (node (node (lf 100615582834823) (lf 1130511269750145062) (lf 100615582834823) (lf 100615582834823)) (node (lf 114912724082829) (lf 7969885260326791331908) (lf 114912724082829) (lf 114912724082829)) (lf 2105581) (lf 123156241842222)) (node (node (lf 303139) (lf 675614717875765256) (lf 303139) (lf 303139)) (lf 134704470204565) (lf 3416479) (lf 12080021520))) (node (node (node (lf 1105927) (lf 13690830920) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925158) (lf 7969876223440722624526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241755165) (lf 3293523)) (node (node (lf 1225023080250851340) (lf 16845553686) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1026937276964839618) (lf 114361557975096) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1892455) (lf 1597456)) (node (node (lf 48929945346069) (lf 1130538758749208632) (lf 48929945346069) (lf 48929945346069)) (node (lf 7449698319) (lf 8707836089169320017990) (lf 7449698319) (lf 7449698319)) (lf 16443662549) (lf 13691543628)) (node (node (lf 88859811120685952352403462) (lf 7231952413996934955016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 119311441748119) (lf 3277077) (lf 810731500642664472))) (node (node (node (lf 13355901063) (lf 1130481580922486792) (lf 13355901063) (lf 13355901063)) (node (lf 516123) (lf 134150351650836) (lf 516123) (lf 516123)) (lf 1585337444088873040) (lf 3375457)) (node (node (lf 46732801187861) (lf 16845832248) (lf 46732801187861) (lf 46732801187861)) (node (lf 40136939708425) (lf 129755660517446) (lf 40136939708425) (lf 40136939708425)) (lf 1108016365720617126) (lf 85766403637276)) (node (node (lf 828746454143238280) (lf 1130522267685158992) (lf 828746454143238280) (lf 828746454143238280)) (lf 53331750363153) (lf 16577896633) (lf 116559171977288)) (node (node (lf 59927477723173) (lf 7969930263337716285448) (lf 59927477723173) (lf 59927477723173)) (lf 9076798001593970114710) (lf 3178789) (lf 112160655638556)))) (node (node (node (node (lf 1204359) (lf 12080021548) (lf 1204359) (lf 1204359)) (node (lf 64324987412501) (lf 9396092940) (lf 64324987412501) (lf 64324987412501)) (lf 15101272217) (lf 3375413)) (node (node (lf 1155085) (lf 16845471756) (lf 1155085) (lf 1155085)) (node (lf 499765) (lf 7305658333195195957270) (lf 499765) (lf 499765)) (lf 1876163) (lf 3424627)) (node (node (lf 17044108140563) (lf 16846340214) (lf 17044108140563) (lf 17044108140563)) (node (lf 15772262603) (lf 134156257230956) (lf 15772262603) (lf 15772262603)) (lf 1957999) (lf 10939334700)) (node (node (lf 990895282651873428) (lf 630578721601978376) (lf 990895282651873428) (lf 990895282651873428)) (lf 102762974726246480931749908) (lf 210015311806574) (lf 954848888546885648))) (node (node (node (lf 2483200005) (lf 819754093060210740) (lf 2483200005) (lf 2483200005)) (node (lf 9002857885867424645268) (lf 90169483231246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2056403) (lf 3293509)) (node (node (lf 3154255887) (lf 1130493676355878932) (lf 3154255887) (lf 3154255887)) (node (lf 680003) (lf 134151425392676) (lf 680003) (lf 680003)) (lf 7047258149) (lf 3506557)) (node (node (lf 118208171532435) (lf 137999850209318) (lf 118208171532435) (lf 118208171532435)) (node (lf 114912724033677) (lf 9445669822222513602628) (lf 114912724033677) (lf 114912724033677)) (lf 7986913395) (lf 98966985834548)) (node (node (lf 1368227) (lf 107761266884616) (lf 1368227) (lf 1368227)) (lf 9003002017000365523092) (lf 3178761) (lf 589840))) (node (node (node (lf 4764803079) (lf 116561923440716) (lf 4764803079) (lf 4764803079)) (node (lf 1515577) (lf 1062927584633618446) (lf 1515577) (lf 1515577)) (lf 15101304989) (lf 3539285)) (node (node (lf 1543675923) (lf 1130511268676403222) (lf 1543675923) (lf 1543675923)) (node (lf 8412670172895966150788) (lf 140749837434936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047274535) (lf 117653516083216)) (node (node (lf 48929945329673) (lf 138001863475268) (lf 48929945329673) (lf 48929945329673)) (node (lf 1504262754050588686) (lf 972891875701358672) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 2023543) (lf 14227767363)) (node (node (lf 1368229) (lf 7305793433487435923464) (lf 1368229) (lf 1368229)) (lf 119311441649815) (lf 3375389) (lf 10201137176))) (node (node (node (lf 40133852209159) (lf 16845438984) (lf 40133852209159) (lf 40133852209159)) (node (lf 1548467) (lf 7674737328758622568468) (lf 1548467) (lf 1548467)) (lf 123709890961617) (lf 3490145)) (node (node (lf 99516339626131) (lf 13288128539) (lf 99516339626131) (lf 99516339626131)) (node (lf 57730333745223) (lf 140750776959046) (lf 57730333745223) (lf 57730333745223)) (lf 197919140266056) (lf 85766739353628)) (node (node (lf 972878684850651272) (lf 138003205652568) (lf 972878684850651272) (lf 972878684850651272)) (lf 5839167571) (lf 17248985305) (lf 954875284275494988)) (node (node (lf 11068532865973856059404) (lf 9445669789237164769288) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 48934106603545) (lf 3309861) (lf 7822338307344378200092)))) (node (node (node (node (lf 1335435) (lf 14227767340) (lf 1335435) (lf 1335435)) (node (lf 64325524299813) (lf 7969876222341210996748) (lf 64325524299813) (lf 64325524299813)) (lf 680011) (lf 3424567)) (node (node (lf 42334217707533) (lf 1130537656284774412) (lf 42334217707533) (lf 42334217707533)) (node (lf 12685058205) (lf 7674728322658879438870) (lf 12685058205) (lf 12685058205)) (lf 1892547) (lf 3162487)) (node (node (lf 47832447000599) (lf 1130504672546062372) (lf 47832447000599) (lf 47832447000599)) (node (lf 59928820162629) (lf 140753998184566) (lf 59928820162629) (lf 59928820162629)) (lf 909415) (lf 123158389325868)) (node (node (lf 1288063580369010710) (lf 7674512142180183867400) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 117112149942421) (lf 2105473) (lf 3087368208))) (node (node (node (lf 10000343173) (lf 123157382692916) (lf 10000343173) (lf 10000343173)) (node (lf 65424767508519) (lf 108861181181966) (lf 65424767508519) (lf 65424767508519)) (lf 6510321749) (lf 3457353)) (node (node (lf 86871016292486) (lf 1130512368053829652) (lf 86871016292486) (lf 86871016292486)) (node (lf 1728707) (lf 108862791794726) (lf 1728707) (lf 1728707)) (lf 7852564549) (lf 3408255)) (node (node (lf 7895918115861830975622) (lf 1130538757541249062) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8117504253868195217548) (lf 1062957271447568452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443662547) (lf 963869282075697204)) (node (node (lf 10773348923200854310916) (lf 9127657480) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 65426915254295) (lf 3211535) (lf 15033171984))) (node (node (node (lf 4765048839) (lf 123159530176596) (lf 4765048839) (lf 4765048839)) (node (lf 1515703) (lf 91269397528596) (lf 1515703) (lf 1515703)) (lf 15101321431) (lf 3490135)) (node (node (lf 14161191059) (lf 137998776467478) (lf 14161191059) (lf 14161191059)) (node (lf 126458200121538) (lf 13154189380) (lf 126458200121538) (lf 126458200121538)) (lf 7986798631) (lf 13087473688)) (node (node (lf 10330573011789929414664) (lf 1130517868967493702) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5436448841) (lf 1153035862406922320) (lf 5436448841) (lf 5436448841)) (lf 13798700558169410289718) (lf 14362001475)) (node (node (lf 1351817) (lf 8707745983091911983112) (lf 1351817) (lf 1351817)) (lf 135804116164759) (lf 3490077) (lf 123155503644696))) (node (node (node (lf 9740205138888510980100) (lf 1130511267736879112) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1564851) (lf 8707800032884510294036) (lf 1564851) (lf 1564851)) (lf 9445746397716005191888) (lf 3228003)) (node (node (lf 99516071190661) (lf 16846028880) (lf 99516071190661) (lf 99516071190661)) (node (lf 44535120437257) (lf 130855843250256) (lf 44535120437257) (lf 44535120437257)) (lf 16040943819) (lf 89620801241118)) (node (node (lf 221195) (lf 1130538760896692312) (lf 221195) (lf 221195)) (lf 16309199059) (lf 140753999134936) (lf 1008918479804039244)) (node (node (lf 11142328850567594852366) (lf 1107960283043528712) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 53332287332377) (lf 3227943) (lf 963857187447619614))))))
set_option maxRecDepth 524288 in
private def p18164 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f7e2598bea8b7b16f45ef84f298732f7c2de4c3781ae053c09143db87c20f6a1cdc39b08752fe602d8bf8986b11641da42e3857601941714c2980aa137c6144c33897e0e3c2a64c31847e1884042469d8c0a1534316869c98330e9c60c46278d7a189c1394c2f847a305a616c169185700fc0454c29810a14dc352c55f0d4a1812613c56704a5308e02f8c2285ab0ae416a46a988b606522e8c6a90ba1309611e81cc9847305419c808583620212607c4fb0a1d18ee06b81228673303c31d433186720cc421d43db87b610ea355c05718291a9631686a48cfb1aac33e848e8d3f1aa434f4bd783620154042c4df17ad020e0418001010930861588031058d306615c8c18983f172c2f24c1d80620e2a60dc1b109be090c0e64c1980960b5260bc1b109c2073260ac2b309ba0eec16e468f8d1e1812350c23d043a18843504c1389ae08f43508bc9094530461d3810a981f19b43014c0d867602aa251c4b109e90f4e2718569094614921e7c3d3079e10ea1f6cb810d0d0e2e15884bf07160b1a1f5c3eb085a0fb25d0c0711741302e2048c0986fa0fa2603c38d058d2ece26483a517652dfe15c8b7e980b014c09180030101300e12186a08d1f18b434784f098032fac02b85bb8d1a0204172c66d0b750956274806505c9094e129827f04a92ffe01e8bd8950f06bc54346a183622fea2ffc1b1047e07345e484f68b8302ec2ff86a10b812ff6005813e97f7135c02d81cc85bf0aec16f4bf98362035c0a6823d039a048c5fbc6010ba71a4c2e9423780d60b8a119c23704ee08ca5fac12d08c60fa25f9c0fd08b60ed20a2c3d505bd05060a2801702812fc64cd89c3044226ca5f7c01d01462e125f6c6b50c171a543054beb89aa13d25f4c1e703fd2f9e26681c6873f0e7c21d4be58122029a16bc2b9099a071c07b8107004e028c16b4be381ba04fa5f0c5a309092de65bc81fe97bf18b434741bf835e00cc0f881be97bb02440604bdb812202f25ecc0910155121e0db81d589d60752242c4870846121230fc6a70c3d06660c081988a870dfc2a146998d561a625ebc23f03992f56159805f05b92f4e2fa869b8d261a6a5e8c04b02152f3e0db84e709592f3633d85b6979703841e783848be317c435585b8979319ec3434bc78c721aa42db4bc5802e2f0e00e80be97830c2c1798880976f253410c88c8976b0e4435986558d4e19525d9c2b900820b52357c4ad0b12150421d45af8d5e16bc338846a858b0ac41624b818d5218e2561c1af037d2b06031808a8a7f162429f4abf856212d417e82c48a7f14fc21d4a87843212dc01b81c0946312d418084f48c43096c2fd86a90c4102be06e810a815b02b400680ae8bab0abc5c045ad82f60a9408d819e8b5305ec15480b9034106a614d850d0b21044e0c181a8821b043400781128b4f012c168432f801216a42d3409381260cbc055400780de001a276c46d05cf166c03ac6bb0cdd013e35385d4800f0aec1f184e905cd0016029805500ae01d4065800715d22a3455f804f099e0012062c4b7037d001657680050002075c5db404f809e2bb40db8005000207540eb824b15662bd425b84d31769001e029805500a2013c15d8007119a28c454384ed018a0b9c31a8463055e06a21d5c2bb0b59001e15d80cb00aa0144027800714822b042768bb30c69001e003805500a2013c1d58ac3159f13945d243ab809e2f04124c52b1491001e065807500aa013c002800107562b0431a8afb0492092c0eb84d1159e2ad425b800709ea2b6c34485a90be207040df820d0432086c0f88a6716022bf406e804b075e043c29781650b092f0631a84ed05762ece062813d05cd0eae02a804f17662e942748ac70b2a14cc564439d873a0eac21d4bbf89a213da5dec205049d2eee025810e8c472eac3114bb98d521a1a5d4c181175118963498624976f2acc25b8bb589ea1a242d485f1037e07c42988aee8bf30aec2fc4bb3809e2e825d8c4f5175f2eac3444bad899a01341694bab8d5617c22fcc3d705c116b61eb82e4800f134425a80050002001c27a809f0d1e06fc2d685f8812b061c04a46618d2619825d4c43b04fa066a5d3c2bb05c12e9615d82e297430aec5d245e39742178a5bec5b30bd119265be8648974b13b41714ba3836e07525d0c6bd0cdd065e22d8196973f0aec1734645857613b41734635836e13b40ea400789a2001a2e7c6bd0c8903c607886350d26173a348c6a10d210cfe22a833e8c671aac31946598d7a19625cec5cb0ce116ce2d986488c131ac43044b9b96e619c232fc6790cbd16c62d8865c8c6f18dc33685f69733186435385da800f001c00084b5058a2e5e27a8b958c661aac3444b938c321a9c3594b6d96da1ada5c8c6bb0d59176605281988b971ac42ec45b58b6a172a5c7c2bd057e10ea5c6c37707952e2e072854507692e260bc845103192e1e14f80fb0a012e160cc8195053e043a5c1c4510b1d2e060c1812b03512dfe26482d48cf71aa42fd40c38186005406245a58b4a19ec2474b7996f2166a5bec6950d85021e043812f02e92dee0ff8b798d86184e34a86128c1f1af43074b7781ba009a0d5c18303552dd61be83b496e71ac43574b718d7a178a5b7c6c50bd719e42f546bb8d7a1aea5b6c5b50bbd171606785d90d6217120cbc18101fa065a280c181032d0a2e280828b0875) (ReplayFast.packedGroup 6 0xeca67ac457170d33ce29181fe99e3168c2404b7b8a462dec2ce4ced8a960892359c2ad0aba33b232ac6550d6533be156859a832703ec0c94ced824216745b781a299d707fc2f58614996f114c65b4ce987e21212673c5230b393396286844d0b25338e22681a886570c541954ce1882e120232ac6550729337e14b854b0b1d197e32f83ca99bb0c543154cdb85820ec266cc2050461335e217834099ab131c16a4cd383a20932668c10107690e0626482d281c70e0407146578bc2195a667c37d07cd333622f840d0901332e35b866b08cd2df65be8356999311842ea4cc796de0682325c4e905bd17b605c852306ae191c32585b30c5217b436181a307861672662c5230b35330e074818c9983307c0c64b9397260892324c59b0c920d5a65fc1070a010e4632a8390997b15742cc4cb788be32da65accb5065132ee2088cb988a6120265bc405090132d632085dc8cbf197c36242e389d20b8a5e3c6430d6d2a5e18d843a8d6b1ad4320832a939301bc5d349a78b9217a202eca971392017c02e89a693932a5c4e4805b13552a5e029805500ae2a5a5e1c05505f213840408bc705b918de642821b0c450e2e01d8c850c6e0e2a5bbc06716ed051e0338bc3028d020e25b802f0b7216dc5d5867b018a0704631829303ce32ca002c081000a020a659c4d700aa318c6218201054616ac30881fe996301ac5674c47871e311a657c0310d0532b626686769957189c30b822499530b943468ca789ae13d2652c3b905bd181e313860703ed0e360168303071932562668c948c5b130c3164ca38c4a096a650c04705a1327e2598c9d805a326e0aa8682993300ac62a807e992f00c40404c5585ca3152620c02b00a23102322c3d70c89325602682d4992700ac26880cb192316f403f43d187a20f3421d4c8f83f6318a16bc2d7014d32360a5808099170e9c2d34b9580962e5233bc0470ced3226195864d8c821932642c21b1909321e26182c4990b13040e046238c46096a641c4db03952b060b38ac099032e5c1624c7f80b608f46214c7d87ae2e1263ac03b05da31d40e04c7b98de1a2263cc42307d131de2488ba498eb2eac3448bea871b0e341634c7389ae31c654384b7176131be5d581c098db2a1c5d5868909e131ae11e8c5298d303ec14f8c6788ba14025ffc03b096e13cc3448633058a0c745ff4c65896e13d2316c03b058e07041c3862c98c7135c0e54c618b5618741224c5f80aa30fa628c67b0182305c00e8c50957f009c09a80bc8d7b1af419043a38d1218cc1b18abe87370e8c1cd4c3d80ba30f262ec46b0c5219c262dc0dd177531661df855e98af05a462b431f863e2afa62bc3870215309602d8c2498ab1a342444c53896a0732628c2390285313e25984f4864300d41904c47897e0b1a61bc11f05b930c6343867b188530be21784829853081c0714c0188ba065227cc26104a513de16982d109920ed2244c4f9091213da5efc461034d2e561d78b7e970b01945d3409586320252490c921124610ea35ecb950d4d1ac635384b500721a2431982c68d4f12d4279432186422afa351c2af0d2f11840d5469588ae0652349c4b517d51a1625884f08a7f2e3c29f468385f6300216bc1b505ad1a060c08b848cff135c623467980aa30c2145c58b051519de15c8c368cdb0bdc5ef462f847e30a20d7c05f185d03160d780c4831b05e40c641a182f606822ecc45d0bb107060d781c0831f05e40c7419182f206420c5c17903150b2615882c8834705ec0d1419f82f6067a0e7c1b1039d0b7615982dc839706c40e540db8c5e036a2f6c62f0bd9178631785e08cd719e433b46438cf2190a1bdc66d06f5002633680088c831a54320463f8d2a18fa2e4c6950b9114f6353853c8c331a9c30c46298d6218a22d5c6b10b5518ae35e862a8c371af430d45cd8d261732334c6930d4514f634b853c891f1a1424746678d06123a332c681091d198e33f848e884319ac210464f8cce1082326c669084118ae33184208c531994210437b8c9e0dea2e6c64d06f509ce31582728b5718a413940db8b9a036a004c5ab00111aa60c086a8989b139416f4c1780be305a12ac2bb04a91aae17c86aa846f0aec11b4be7836a2f9a2a1c5890a8506fe25e81be97970afc5e545a78572169a1d5c06f0bf107ae03783aa81c7061407141b9837207aa18dc2bd0635064e0c08192832b06040ca419b8302066a0e3c1b5038d0b4615c82d0870b0afc1c241a78306069a0d6c183035906960c181a497070a745c142d385720b4a167c2b9059d18d60388634975b0ae45d64c4b89ae2fea61bc33705a5301e092802697f70c0460341cd89ae06c45e481cc97ef016c0d88c3717ee2fea170c2bb07720b825dcc109003a029a31cc065159d17ee26a85fb17722faa2efc5df04e619e4315462d841a043a302c62d0c0917ee0d882b30bf618e40e682dd04720ee40a14c4986320d02603c03914622e54603465d884219741e54c47810a2f265e484f4988b00340604bef88ba2fba0a2c4e90289194e3588652980f0ac425a8c069873015427a8c39187d30f61598c3c8bff135c2ff453f8a7e10ec0708384875b01c4322439f875a0e7a163c2b1058d310e0d881cc984b06c426b8c249883031c03f41d580da06dc12581d4987f00b40ab8080987b0ef416e4c3b8842197632e86a70ccd)) (q (ReplayFast.packedGroup 6 0x175a111c2010445374e1d983b50aa20b4a6e8cdcf16da311a6e0c4930a4933ce20785670b090d5e18a836306ad2ee6104825084270abc6e0418b8bbe062a0f9c21303e52e263088cf28a87010c5dc4271853a2e22107c271041e07ca0afc07b02bd082e105854f0a852e262e58b73171208745c14ced81de33b26e7c295089603bc0c64d7b854a35ea6e6c03f002e04226e5c5510959372600f80110151371e15f82b907613716075899a9aab355411a4da78016042a6d1c015001602aa6cec2ad033d361e15681a09a1b33ac42d4cc799de0ab46634cd38aba16724d3c139026a009a3bfc043008a08ca0fec00b018106ce13281b28207117414f81028347068c0fe8115039209322ecccbf053e060422e8c690bb22fbc6c38d748efb1df43bf8026851f154c22d828e836706cc2cf88330c2b2de441141b3836620cc155882303ce02dc5bd85570b0107de0378142836720cc41185450366079c67986150b6a07dc6d188548c4f0abc66941b3836620cc41181e717da3432147c10703fd06e60dc828e8c171ab4290cb7104070ab46be40cd934e03320d9c1b30fe903fe07f8d9c836705e4106883310460a7404d8d79016e06ca0ffc40716e907de6d387de83670aac0f385d70bba183c31385c90c1607fc0fe81b3019a07dc0f985210a36015425e802f038217bc33d8c4304061d9c2d24dc383ce33ce15580b719e52fb614d8ce517da35da6e0c463027a06b26c5cd8b1af1033e1b180b7019d36fe22580eb031936f60098025021536ee14e8d5e9b6336c42f34db9823a269256bc29d17112b26564823f15ad36de20783ea9b6b0bb44f14db3840a09326d8c04f02c136be35686bb197936b65ee81a49b5700f40454da98bd61b146734da780f621526d2c0630285334e09c8cd2971b0fdc5c64da3816e36861b380d09adf02d46b74bd397a615326cfc553020208ca60fcc1f1abd36760e182329b37018403381709b332dc46be4435884a10d41a14d9786ce034a103c1bb040d36565b6818e99af108c66b4c078aae160a094c129180d049609280e29b270d9c16d83549b230d9c6b74d8f88120df45f94d0d98d2216a123c1fd04e2091a675cce3178f2f1c6754103820634326c6c0b3055206826c5cb6d170536265ed800b17b135fe07b8103004d33ae226850d1afd0a161bb8d6684f30a1413c822e8e3f1c7438f84ac840f081c01346438b520aa4675432b83ce0a6c226850d013e35dc30686430655361e07b802683730c5c18c81b89b0b0664280804317b1360e09081a29b031a442f941ab822606ac03380c09aff027c195c363065535de2868d769afb02d40d04cbf853e32fa6bdc121033d35e62288d069aef027c0fb4d75853e140216bc04d05ad35661768d588673138419c4d3789ae128a67cc2bd19f134d602a8d349a5b0be469b4c75806634b2261c4c318e9314e1808c5297df00345f74d478aa6351a6a2c4b31a7934fe2608d4499ef0df467b4d31805a34c2661c29519850016015800498bf0c3462f4c8f80aa323a606c0471819036e0be80da86f70adc1bd45cd856e1732350c14d0d4134ae14c8d2a997b0a9c65e418f853a063a643c03b190d337e0378d3e988f112466f4c1d8606307201cc039188d339614d8ce4997f116c65f464580de19120a2c2bb028917660c085d897cf01345f34d739ae6067c2ab811507d134ae2278d2a9a8f08140838d469ae70ab42cc4d71889203ac14e818c88ff11541b8847e9abf113c6af4d6f8342269c0684d6d823a067a6b5c46b1ad301d42cc4d67862a111c2104cd18aa633426b2c12b055e09320c7c451031d358e3f6809d109d121e03484869ac311740cc4d5f813a063a6aec3c10c51356e29188349ab300c425a868309aa12d45f580310d121a1c3198b81058e0fdc6a14d57805e12dc3414c6380aa318a316c633175618b219ccc3d067231fa6a2c2210381131e2638d449aab07741184ac39792072a481c23d03991e46479890305d623e23c4c03b09862b0a3c2c7850f1203ac3c8478581de03b43c245d18bde17440914d53896a329a6a0c4b505890cd619a8bac9823012c60846bd875e35022f8c5f1150d136e26d82fd0d79354620682de9a9f114414e859099270c2c25b8c92982306140c08c109787054c1de8bc29a73131c0208d388d270bb43494d4d81d622ca6a5c185030e0ae402080269a9323cc17788f89a8f09741184d21809234826a2c335074a0b3a6a1c05705b9350611581109a7f06140c183d7027d34f626984f49a77131c69cc33505a534de02b8d3582b60202699c49b0a2934b669681be9a63014c0a5807c9a5f0c9c18282c49a5b17dc17280048c77014c0a5863a9a5702840c745138a22144c2564d2988c6159c09e83e889ff162c27f843a9a4f11146614d25826e04ec0134d2382f211143144d21845633f268fc2b9057a0cf25bcc1e7016e2de268ec2af08c604f40894d1b855e04ac0d24d1988c604b40d34d1788c604b40894b798556148c5bc4d15855e04e40d24d13888a341c5ce846a9a230da4687c4451a0e2e742364d0d814a066a685c1a11a13178c2354cf7881233da683c2990136063a682c1d104a5340e1bb83f707291ad622686b519c934064288cff8822121267ec4cb038d33ee07e86a883270a7c0c941a98882332c0d44cf9804e129c18d4cf781fa) (ReplayFast.packedGroup 6 0x2fe212dc93702a22f9c1068678835f00a40d784d300ba096c24484f106160c1425883350b2a0fb44a9853312b90fb664a8be7041a19e40a888b0866b24cc49783351271096e343868b0d1a19ec31282e517ae234c029824102a2096c11e820d17ce24ba0d7c02909a601742ab8289050609340d788d31276014c0a8852b0a52149c4998939061612c427985810d1a348417288b9005a02020d7c4d300aa2f5c2ff867b06160c3418282fb0d0e06bc27884af07da083433c815111c214ac46d43ed8b1616240da83ed17ce37a4272895887db155c218843707de254464a8387074e0e9434e41af92c225544bd84e51c4101760ef888710f621cc601867b0d0e1804334823f09ae077c278848b096a12cc2af887f111a0efc64a83a5110900a61448283049a077c2c4802900ba221c43d8873111e135c61284e90cf638842b4868710fe0f54518888480bb0aec2c584390b120a342188429036a017449b88d3127e014c0a884e90d5e38842b484cb125e0f5449e823d126a06bc2dc405d80aa017426784e9130a239461281510c0619ec1728687047a256c270830d192a25fc1d383a5107108f61828c9680bb015415d858b0b1206d471084ad095e132c02e823d0b6e15a41ea83ec8b6f240c47243ed89ae015448184f511ae238c46e81af0d1108f602e858911be26144ab898302a215a4018808107aa16e44bb81af8c66307202ec58900ba26144ab856906060f544bb405d8b120c34182895b12aa0f542b4402985120a0c12681df0b1200a4710805d1c5a38ac70e88c90ad2387c1dc81af05f60c144a841af83be2efc440405d80ba08f40d7888710f631ac43f41af847a06bc2db423d8b12237c47288d911ae387c2b483b905ba0fb434941af847a054443281af184a258a432c5890c02180c2e982e5180a02041dc80310ad2256a2dbc93711a624c44978151096a32ba014c1df00ba133c014893710f6234c498893f05f6138c49d88650b6e0b945c0868d187a313c49a856d127921960a882fb000a020444c8031125e0d1c65689328053133c0ef805d0052138c4c2888f11ca25ac17d8c2502a2180c33d82e50d0e13860408c4f005a263469088ca8053077c02e84ef005208f4439886511be236447082fb06a2229471886890d0e1a343198b8105ca13841a3834d11b62e3446b804d192a22c4002889301220cdc05548b182b6055446e83a711612e3617d84b50062385c16382c506ee2e342238c3a977f077c443887305da2fe443f8e2710e100a62678c430cf61a1c01481df12c6259c5df888117820c14186895f12a225840268d3b0ae215b44b2896d92da16344b44029899e310c33d86870c060b9430086250922077c71880291c66221c34982f309e221fc44184b1009a34ec4444e3383be054417d825b1c3a08345f3402983be1224443815104b602041068029038d38c643988df11c20bec5df4e2f92ee0bec4424e2d911e25ac177895a9c5721ec49882ef125d2326464888512c20bbc4aa48c9919221fc17c895091930bac18188809073232c350898c8d3b387c34e88d3126222e449e8241078a087441c469d847e232447188b111b212cc10e85370d3a305a464cc250c0219a446483c512d21a8445f48c9847e2fe441c855f0a8e2322714c905060e23fa713c4cd1831389625984f09c4713a41f185689c43162c2c481b5057213342564e1f89aa135c4984e1d92c6255c17788869c3711dc1e84e1989922dd227dc4fb03e2143a561c4d7158536a61558da90b51385e01884d50b761a9a70ac287050209321f0c3e10c951236246854c8c43188460b4e1380c2022a5eac02f00fd13862708bd49c23117c6674e0f88b20ec26d3c0171b4d3306228829d19812dd6229840516e91956623854b0ca9360e1558d6a9a5b00bc6964bef83022fba131c2a51b0503fe13180fe824b03d40924cc5855633126a3c29f1a8d34fe01b8d3e9a4f0a546934e0d805e2ad22fdc05f0bf531460338c508bdb0ab42f64abf80ce2afa705c2a710510b9e173846a9c1308bc5ca822c9c0f0a6c2c74e0584ea0942402ccbd1009380e27485689b3f099c6cf4e01874a08c26ffcb6d19c537f6072816e9bf7338c3d14df98ce211b26f9c0150016029a597c04705a5276e59789db1be627e26b4cd6908d909fe13f8275045d37de04f86b49beb037c0854b2f965e2ce41778b4c9be70bb44f24b2f85f60c145974d7f888210fc42b477f8efe2f623edcd7f0fb60fec42e4d7f87fe0fcc3ee4207853e081c118822f036a35fa19ec45d067934ce0da81b703c93426169801109592d0e2488d32817b003400580bc93df2d0c5ab82fb13dd067e684819e9be3016c4814def893a0e126d9c06700d236ca6f6c09d0fc5068623685e3034137ae200807b06de0c3a6e5c29b10291ad6286829b0d69044600b800b0221153e2a78dca99ef116c67b4de9895a004c0e34de780ce04fa6f1c45b076507f600681fc9bb702dc6ed40f988ba03e46f14131826201840ba4cd3854e334a6f2c4631811378e052819489ff04ac0b9428b89fe0a2a5c9cb931af937866d18daa8d5f13a43574ddf81da340a6e0c4911b8137760f382930b55376e29183569afb0a5c2c941f58c1216ac10a81f4983f307c6be4dd9803e006405e4dd7803a005c0604ced84b209125ccc2951b9e2e646764dd58a42))) (q (q (ReplayFast.packedGroup 6 0x135c25a8039110201340008007111e08fc27881df111e12d426b85890d121a1c319869f13920ee41eb855f110a14dc1808bfb111a0b1c43884cb020d017e0228bd8809b077c01c888109ae162402686870cf60214621888f0472388a026c4b509ae13c201cc1df0d2612d4176805f0cfe223c15884d70362218c08a86890d0e1a34319867b1702072c62182dd047208ec1dc83d311160d441a6851d10de19f40338bdd01820de4436808d006a002416382c5088e359c32780db007214f2024c00511de00a408a80490566135402b82fb11ea00c425a8d590d261a24343868d0c6619ec5c08c21058a0b742238377062a013432785b107962f5c475404d82fa05fc43381b10011012600288ef00520124497895100aa01342ff830d07562552026c951000e256a024c8ef005212d41828101028e0124319868909ea329c0d58e1e809300a44778101028e0c1425a804905ca1a3465381ae809300a44778101028e0c14024804d038624f401c88b883870c1425a858900aa073411e823902aa08c445f83d91c05012625a8031060a30841c3802911de04040a381b5009203740d78055038e073411e82390292043c0e288fb0b1610e4146843108520aec0fb86af07ae25fa0d7c9310357001c49f4147860a12d414182890aae134c12784f50d121a1c319867b17ae24c449e806f183a00e449a88b907ae03740b2814282030c1425a80310b161624265810109a613d434486870d1a18cc33d82e518420b145eb8387063a15540e1822b0a2a22e449c8155035e020444c805117b222a2080c4cb060a12d42c584390b120a342188429036a040415d84ad0d5e133c27a86890d1a18cc1728c21009a041e1c3822b0aa9040618284b5006224c44b58ca70d1a0b940e3856d12c1013649f88cb00aa055411e400591de00140a381ab020200a416b80dd05f60cd4026802b020e12cc4be8c551a69041e01582fb194e1a0c346814902b60b942fd8c4100ce22b2080c2d7075e3252026c04d1c4212c4259889f130e0cec5a1404d91de00140a381ab05ae0cd417d80290b0e2f9c06e84cd009a10e4214852f0a6632541698101020e0d046f985fa866b388449a8335005622645f38d21127a19b43438b810d5624fc271893b06a20d1c4548933066e1dfa19ac93502b61a0c2598d2112790b5e17d805705ae24d445c8c55187d0b5e11882fb00ae388419a82d705f600b446188c11846232c2718347118d0cd611882fb1c42013419a802d07da230c19b8c2317b2232c45184e306a2231a19ac2fb00ae0b5a118c15b02aa230a0d5c005028e0bec02b84cd11de16240d5823107de24f41d2855504560cd445c43ef9c42138c49f84cf0966313c29b86890d3232541c383a70a9a087445c423185b23884277893b0ada24f42598347126632b464a8899074e00ac64d88b8835708c42b681aa87db00ac016889084b7262464f88c6846300140a382fb00ae0b6471084cf11de00a413e828909de096c1f6898d189e1a1c5c082dd077214ac4ba834917ce22bc118816518a10fb62668589074a155411588cb066b00b40aa82d78b76122212dc2fb00ae17fa0a3c00503be23bc014887b05ae051a0d5c27d051232541d3825a828f017c0ef8e21099e09f421882830852221417b8c23111e138c4458351091221bc34380670cf62e0460b82dd04720ee41a38bdd028e220c0d5819918a200740bb83350a66161a19ac04d0d79001626682b903be23bc2c58439051a10c421481b5000a21ec44086af111e08fc19a82d7110a160c71084cf03be14bc5f38d2111120834438868502b2328c3454335886213340da82b90852162c21c828d0d5e16042c282e1874a3252002ce21000a0b84498896500aa2d0c298833b12be227418580cb19310b8600288ef099a0ae42c58439051a10c421481b50d5e0b5c170852f0b090b8649c8b1912f2015418685fe85af09f41448e27192a0e9412dcd5517cd0016477802905c201bc2fc8e2109ca10c426681b5057210a42c58439051a1abc03784b1099e001412d88ea800b12c471084cf127e262c4bf8055061a056c2518ac30d1a07ec17288af18be001446582d711410b8625888ef1c42133c014893104b625ac271896705c21a1c346867b05ca323c4558067066a2584186815b18be001445f889d05af024416b43358ada15c44b642e19c42133c342425b8d1e2f5a0e3c30d1a6900a60ef858905060a24126802910fa24b44a488d500aa135c0e3894f04b60b844a086a70d1a0cd41728943047a13a40a9856907aa251a19ac4d700aa1a1c346867b17020b9460b82dd023e08f2170c1df10fa252412d84d700aa162c21c828d086210a40da82b9099a388435784e31286252c17086870d1a19ec5c082e5182e0b7408f8347000a2514656889a85c3077c43e894904b60cd4170894c866b135c62742e1886206d415c84290b1610e414684cd0d5e250c69088bb005a2f0c2b6894684b70c1417d8941128613a471041c783be00a443e892d00aa23544a4827d0512300c301867b05ca1a1c0e3830d060a251c4a08e2717ce380464a41c79a8a253469088bb005a32320d7c02b096234ba02ec327058900a60ef802900ba06bc49b88df00aa137c5eb81510c060b9412d89570062020470e8679041a0b8467e81c713061244652862e85c3002c02488c505c2) (ReplayFast.packedGroup 6 0x9ba012cb8f030204241f78271004a1dc40b38d4d0dc500d626682b907e200d436f86f507f60ffc3b08759051e12fc39a8545052e110c2c786b70cd611cc23642b9806a119400d801305721b7c37a86cf08e60aec22d845d01161d3419a807b06e6276215dc6cf0dbe0aec00d80130a3a022c3a684a900f626e228ec44308d619bc5b880350dea060436782bb0036004c15c851d171e022c080874c8a3b118c10187068a2f1aec66244ef885210c424144e7958e2c6c0fd8a4c89cb168467144e3855a35b2265c5a10ed112ee2d78590892f110c1a8c36908d90d261558523016e192219ec2f30616275a137c33d04de0aec5748a3f06962bc219ec26f067a0d241a38a48867b2904137835115fd09c615d82b90202125c5c740258592009400984170822042a137c26f0ed209c422b818109962e3c19e84bb0e9913862d18482899b03c43b444cb899609bc3b4845f067a009400d8461027e0b2423882bb05721d3438386df0952047454e8aa305fa2a92265c26f0ed2117c3b044bb8576006c00982b90116040215ec2af022509c615e826f0ed20dc4293827087df104416442bd84de1da400980210ea61bd405486cf013a0af41b5874c86af36f415d86fb0ef61db41f782db14c90cf6137876905af105c16442bd8592284c23b8471112a0b5a137c443057a168428b84bb0d9e13b423684cb0ea60cf4337826f0426173c0588356899713b41568706866b0cd43a644bb857a0da41b086d4867b0a9c3a3426f8a2e19bc33886bb0b9e166c2cb826f0ea61d8418a8d5d06a50af62d0852b0a520af429382b9063a0aec59b8b61169612ec5af84cb09aa3204018803b13ee077c55a42bd857a0ae41ae8527067a168401a83650df1132e15d82b9166e2d2c1768b5e892f0aec15c8496897f116c6e344a98ec20b6c3a644a585760ae4251cae915b60bbc4dd449f86c211b224bcd4910e9123e01a86f488e70da4367433b81fa105423942bf85760afc20784630675122e6e78657072912262a58a6e88f3079c05c864288eb140c1a1447385720afc6f1444786c206a21f7c77701d61b921f6c3570b9e175a193c36d08d90646193838f032101d603a846687b30c541b185ec85930b243a643d3862a37da1bcc45f07cd0cee09683e685bb118422b848085930b2416e82bb06760c04576433b85760ae456c42dd85720bac17b8ade85930ae416e82c907a60cec52882dd0a560de21e9c2dd05da0ae419d8a4f0a560d4459e437986a22d9219dc01b0042030219ac75305861d6216ec2bb15d50b261648b3305da2d5a164c2f305d22ce2162c2f9061a0c0c598423b85d60bdc4ee416d881e2fd2078c0f1006a05b422b86f882db05b42d18b0505762bdc11d803501e2059c15e82bf087611843858349068e331a138c4551a3d08ee2d1891c82db03c41b8876d0da633ac38c416783021be2078c2bb057203c201ac2bb05721d3401a80f181e205b40b3879111f20ba4162416d857623ec176890682cf059c15e82bf02da08ec2398479087508ee15d81ae82db0af415f847508f610ea0b3c0f105762bdc1e982eb058a2c32078c23b05760ae447a8ae715b223cc178837915b900d615c803505762b643a683d915be0bdc078846f0ce2172c56b82fb136e2b745b98b83021205b4565816715161a840ed8abc8213006c009808a81e30cec01a82b905762b643a68adf05ee2b7417d89b7031208346e88783021203c45314109804a004c0b4810881e303a420a86e8806b1d341ec801b07da0bbc17582ed160e26fc1f78ad3006a025c0c78c2d0b96178453586710d7211bc5c1821d067500d63a683ed05da0f6457d82eb160e0bbc4df83ef15a62c54012801b0026008450b8035088e30b4560808b14d62a440a480d701e219c4237833b0db21df46e883350f0503c616e827101e22dcc16e8b83097e0b22223c3270a5a2c3a1f7c01b002605b404543ed8e9a0aec5768af7060a26e41808aeb057615c42be857715ea2b345798537096a062415d83ed03be2aca1f6c2bb004a004c01d821b190a17d434d8c330a9a315c53243d98e9a0aec15c83d915b20bcc56f43d985d20bf457643d385760ae457382e915ed0ede1828db4866b129424f849709520cd42a28d8b0e3d0cd615e82b9057e11641db834301ca140c19a8ad6879737fc69543af875e36ea162c2c511fa23fc1bc8b04875f027465a423b875e08ec15c847508f623d44798b8e875f0ae456d437988f211cc5c7433b8db206cc3a0433596da353a16ec5cb16e62b5c1c78b8285af225c5c742c588fa246c23e847108ee24745c7423f9b2a353a11dc2b915cd041e18284b5020d08c619082fd172d01f6063807c84570144064830b00fd071e33d8b81186e310a0e2c4610901017625d805c835f06bc5838af905e62baa0e1c26102e506be0d78afb05ee2ba20d7c30705e22bb20d5c03b058d05fe61e88d482fb019463b414789ce149202ec03500b9041e34486870d1a18cc5c082e509aa00c461080671a860b141bb8315088e1972016c057005a0554040410191f621dc17788f481b72f0444182fb12bd01c60388ace811b06c429b8243091e18140e7406780a6054411e404d8a4620c2024c3d9007100160eb800480731624275824b0ad100160ee80048053220c1838884800b241c477802903be0014024887b10fe)) (q (ReplayFast.packedGroup 6 0x31ec653421d896e16f20fbc4d7096e2f220f4cba509360c6a041c055010607a20d5c4b3091a313a0bfc0dd02ca0f5c0fb806f17c60abc322804904ba2ef206dc4d31c490216162823b137101261d3816518b500a61d38bba8003021406d8029120e0124000891d0a6623ac2bb88ef122205fc47f806b061621dc63e8c2d119e1a8445a40858052241c0248001123a15dc15f857111d623bc453891709ae0164347808481b7012400089070052247406d800511d623a447788a7096e016433f81aa81b700a4024800501b607920d5c571122d051e22184ba81b701840148001000a09f41448c2d045a23a447788b5043220ea024c1db005206ac06d891d120e00045d08577000a0a2413e822d043a209c1178049028d08be002828904fa08b40b788cf0f9e21dc0a588b4828f00140a38943124625a44b588bf057235120a3c2bf000a2fac3448bab028e21e443e8a8710e1051e291814704b6252a0d5c91d00520004002827d0512076c0d58577045d06ae48e8029120e00040d585771742001447d88e911ea0b5c26141ab97420a0c144804b074e0b5424881ab1776005c06e8ba30ae209420d5c005029223ec4748d5710ed036e48e89071742076c29980da828f162c0a3417f91f60bcc47f403d8892195201cc04105a1000601e8ba1002606ac0bf82bb007a06dc4838029000a162c21c8589086210a421b80011242135401c84eb095a12bc5f58687170230f40ea88d08073004c21b8439000a10c421489210072162c2c483e50b0613245e78d5b124d09be0ea83e6807300141dc83bb077a24ac01c88d08003004c0148907007a05fc15d81b7000a162c2c4827d08620a2421b84b7052613245ca84ad045a133c27584f507ca1a245d58001108207040e98037106e157446540018026241c25b8029007a0aec2c4858b036e05fc14984c9095a133c27a868b0cc21a1c5c0868917560014144827d172a08b42aa8387086e10c427583e50a8a06ac137831f182a0eec0008403018a110c70388350a2e1ab218fc943043222fa137c26f129d0a4e0148907096e00f40d5817f05760c7c149821d09aa2fac02586870d1a2e041728c3d11de086c69688e3111a01b4138431f800a0a2413e8029045e0aec41d41ab82fe0aec01e8907005200144928947096e0d044b08beb0d122eac54388c3172a25f4642802f03b622120bfc2bb007a241c014891d02fe25545d08005124a00ec25b858912c2130c5f5820d06761a2431981ab070e15542628979063e14cc4b7417f857600f44838029123a0d041af84b702fe25044a88beb0d1a0b9469681db10fd05fe1c5894309aa12dc6ac8beb17f621f4344868711760fbc5c0817e871712dc1c581db091e35644b48473007612dc2c48633175606ac0e08387041a15542628965063e14cc4af448f896e1624440888d09862fac10686890c662eac0d58c870f120e1c2aa84c50a1a2222239c6891a7a15ac4b543ef81ba058c01f862c86bf00144744341974200f215dc907007a0aec5d0834086af13445d78684868325840ed8e2e85770c3417b8ba103b6220215ccbaf150d00f6014800503ca10a421c891d0a6614bc2398029120e0fbc15c803d06820d5c15d835e86af01041af403d84fa10a401e850117c90ae615c835688e7247448383ef0a52001447488eb121a229c25b82c887df14cc714435f920a23ac45a8c4b11e90d5e46788eb11de304c485433b928e086c4be42d791de086c488429392d2086c4a1421d800a0a4c48f8929043a22da149cbb70436088445d426f800a24ac10c88ca848b05343e687c502421f420f4c05517a900a648e8533123a241c0148579057d00a616b891d03b200a4483833b11d6015412b800503d2329c34486870d1a2eac33d82e518c60a8c2b9892b10d600bc0e080c5010208046ee861d048a054c2be897e83d3241c0ec802911d609bc1ab8293120e076447584d703622eac0f4867c86af00a43a542938ab20cea0f4c91d03b214a4014890705ae23ac26b800509ea1a1c346867b05ca318c28d81e912e6249c434802f03820314115829319650cee16b8907005224740ec8529000a0cec493893b096e01540e6433b85ae241c014891d000a0d7c02a8357067615cc495435f83b223aa1abc4d1000a0154621867b0d0e351419d857912510cee25b81cc85af078c4838029123a07642948005110621ec4458879096e0d1c44082c910de001443c84d718ca1a245d582d7066b01ac5ee42d7800a21e443681bf0a5e2222164c1fb00b22b0a014c91d005215f44b889770612078c4434029923a15f40f18028857f001425b84b3125100a6014830b061a25ba15dc429086e13da15cc03f00c609c60b1808a84df1a24653416786fa10141d84109951226d40a58a60806b1f6c01a40f1801e2ff201ac85f10c20fdc3ef4025998a2dbc2d4401b869e3172009c01b002600943b0840f059100963678025006a1d640848707055a03c43b4843f07e6342c05987288213004c15f876101e21da4012843f07e611ac33786710d762dcc65e87470baa108c5c38c470e6900d619d8012804b006c247402188da1484337401b80260b5c2654013806a132c00d8013004210a4218808b04e21d32010c2c90036004c010802508a6115423b845708161d34045835706be1292010c2c9003600842388461017e) (ReplayFast.packedGroup 6 0xd5c0f88a190cee0cdc2488ca11b46024c1d083d1173d0d5e69d8b19162629c401b81c9018a17bc2f9867b0d22072c2958b1b09ce12c411b831d09220b4a16bc06516060bcc57a41d983c62712063c0c715aa0ce458980c715aa0d1c58582d7138a0c3453884b703b230e456341d9818e076456a42bf857e32421a3c4d7066b076456340c7866a2bd45898b0b05ae27141868a71068e2ae40fb80c7158e08e431a434796262c2c16b89c5061a29c40eb8ac718aa317a19aca7116160b5c4e28b13061a0cd456a8c5500590cd65898a7116160b5c4e283350673077455c433582ae355a16bcb0b03be2ae416b8b1314e2076c0f18ac718e62b52191cba1158d0b5e5898a7105ee0c1c57a8b031a7218e458c8b1b03c62b541ab8a8681971a241f440838106286402380cb138a0c8c1838b0b03c62ecc56082d7099a2b52191c061008e135c25b84f30d121a1c5d5867b0116078c56a8a8718fe134a065c083143202446068b19096e02c4489802f061634dc3448687175619ec06281c103de07b46598347066a2bd2041c0b112260c8c4e280550616032c6498082864701841918af505e6010404581e315aa0ce45858bb3158230b4266cb1d152a1a84538433989ae0ce463884d28647010403084d7096e32c458d808b0646078c58c8ad519aa1334585830718e237c4269ca7102c62a52266c40900f9132e0ab815314e2004c54a44c5889a0c5421044c380162e9a25fc37117c112f616982d506660cb41cc843a883310ec1e884710831050e007800b02850c8e19184bd037e360427d44b18962303a1dbc2fd076d0fa6268868480b3098402c426b88c60fa2103c00f040d059e2298166848f0a8c123420f84d6083a25dc29b1aed12b61558b7a894b1054668448984c233ca23fc2951abd0c461c28a9684e30e645e5425580f60c4211ac2350af608b2126c5a308fd08a61ff8228846719ac1a842198886168470341bb86ee0d02066c0cd0d9506be2d182dc819b126400880cd02b2104416a8023021e12ac2aa8019011606bc0dd807b0db506ee0da89b713362fc44e1838f0e7906be0088023021e126425585550dc21cdc3b780ed0911056600880190116168c25384a1093212ac2428371017e0aec042876b0032007c298871701821cac28680b7148d021604289da8267006400f80c117bd033613486cb082e128424c84ab0b46161c2c28555196e00cc2b440bf894200645d240998aba129202cc133184d00ce0db8011003206ec0da825f00b2151405f80cd049a00cc1388232806706dc12f81bb02b202fc03980330022006404c8d65011503360ac80bf00e601642a2825f006606d4157827f01331c0404c8721019a36320acc25f037606dc02c80bf002200640458d65036a37640ac80b7016a1bfa0acca3b043628da05fc25f1a65016612f81b7036a079411c803304be016405f8275094212640db8011003212ac00f808b04aa05640b98c27172a2e7c0d78219014e03ec2aa42199416283450a8a11140e285c50783010671056600880190116052411c803304be02fc1578275094206ec0da8163026608b45cf8159095228345028a111412086431044a98022007c0538c67015505666ec81b7036a2aec5578a3902b2297a12ac1b7002215b45608252835f06dc0088019003e022c0cb8163014e281c5058a15141e016c6298a1682b3086404c40bf817e0162063c219150e056431140bf836e097c0dd824f0066159c2b68d3300e606dc0dd824d022a093c0088019011609546b28749035e0d7406985c316e2367438140598022097c00c81b7037608e402c8d65017d01660db8ac5036a2adc6ec8a4b00b22c4425b84d7186213c204cc70101661c82019c4a9033a3764019809b013e026404b80110032097c51d80c7016626d439686ed095a022a254c0330136027c04b8019003e12a406087030d2e1c943b285a116f112a613a82af0dd63584386403384be02643888033055e1bf46ec80b3147500ce0db8099157606d455881bb0472093c12680330bde19ec60b8007159900ce01980c515a50266389809904ae004400c80bf811634ca04cc09b0de2095c254809719f6064c12b81b7037635940a48099013e00640da801f047218dc25d84ad1366031c05f8a3689771cec2a58774895b06dc0dd845d180206640b18275049912a604b8193093212ac67d8555094e06dc0dd81b5156e07c458b851508ba30042988199160209d4065824d02c6270a252c20119d9123e24789ad1536055452d448f891e267c0a88a72891f05340a589d28153005400580a8891b112431443ed87da357a245c11d07f6067a239c2030bc60d4221fc3fb08d5100e22683d982f60f621f4c383026e0fa2103c01d002e081a0fac1f51af90fbe21f85a10b5e311a1dec26702e50e2e29184ec86bf172c5b98ad71716163a1a0c44b01de122a122c21904890cee2b381331b6d0c7e25a8055195208f2009c0910086004a16bc06118590b1601b84f30d621a240768c6e80fb01ac5d3405180a200ac03e42bf9606293406489c4845310fc2354045808a08a467e401380262dda15dc0131a11081e00982068573004c2a742938026269a094c01302510a0e00985d884b7004c692423b8026144a117c013157d087600984ac804f004c01341f789ae015425b802f03ee310c10e808104b2)))) (q (q (q (ReplayFast.packedGroup 6 0xf22083c463199d040605f841d0691029e0538b9d08fd035e22685a1064d033615a82b70c51031e62386b70cd608a2062c46100fe044a05fc2ab06d20e2a053c441064d024e20b81c48103088404040838a6e3162040cbd30381004600882b880ff00441494071802204a2033c0110505017e0088d4a80bb004412d4057802208ea02ac011045d010e008821c804f0044013403380b6306a018c52308f1008e22f840b0499007e2218ccb188d006610085aa802300642d080230032110c36581b70e4a1c4c01987430022007c3988cbf00621d5436d83ff1b060994564401f85460a6c0f3891908860804119827280231c4c008801f00861bc200cc0190ec9008e00c80230b3e1b2c38e8b790e5d008e36585330a520da457f85230e49006602e86cb00ce015438186db00220064011840b01161d243ae813f00f636e202ac06700be115c02e846109c2118422b8181094e128424c80110032008c2558371017e015409980570576022c3a4810108760f3c1cd838480cf01740ac86ca80bf017436586f10db6004400c802302b2022c3a4841100f6042c6e2875480bb033467a86f10d96126400881b50b46105c6cf84850eaa0b543a48371017e1d3c6e482c3013a287c51082f71439015e008801f01561a5202ac0110032008c00f837119f1010e053809b143500ee5e5843a80630a7c07d84a9032500b6230837109c1004e589802d15ca004c18289c5010200c456a8013005a2b9458982ed15ea020c18289c500ca0c045858ba1158e30b45388a870bde19ec63f81c880632c4c0168ae500260c140ec4013818a015c57a8013005a2b9401d89c500622c4c344868d0c660b946a0831d00ba28640338b03045629346588b1b09a200b45728b13096a015402f8bd9047a2ae402182c514e1019e01d89c500ae2bd4589802d15ca00c434486331a820c7402e8a190d1a0b940098055047a019c343867b0a562e840384067922a245c0358237012212845d3837303d2132c70d8b0a80bb2c4c0168ae50d1218cc02e8321163214c45814057802600b4572803b138a00c458980571ab21a4c585868d05ca01fc1d18b030afa15ec58f8b1d0b1a14c458c401380762714589802d15ca244c56a806700262bd46ac81070d25019e62a8b128027024c5818ad5005a2b9401d89c500622c4c25a822b00ce293454a8cb11636134427a82310d12286431980c716160e3469a8a71158e06dc00940c780762714589802d15ca0f5c0f583ad09422b1c009831f02aa29c2049cad5005a2b9401d89c500622c4c48980c50d121a34049863315ea350418e82e500ce2a541b983ab0b461612062c02d15ca2c4c25a8beb09ea020c57a40939ab2041a041cb1309ae0c8a02ac055066900ee063803b0103077c55c403b962600ec344808080772c4c0168ae500762eac06286331a82020c2868b1881072c4c26b802d15ca12d4293853116362c0c26d82c914322ffc5264081805a354c5724071958e2c6c2738c82805b00b4589402f80960b4a016c02d00962e5458e84b30102020c04989c501ae2ae40178c8517561a240b48cd516320fa458d816b17d601c20b5c2fb00e301c457a416981ae2ae4040802d172a2c7404989c5005e32145d586890bea1a6c10d8387074e06ac1868b0a81af00b45ca808104ae32541d385828127076c041c02d172a2c7404084b3158e024c1d38c951572035c6f881f7152a27140b1808281af00b404983a7192a2ae45638081172a2c7406b89c505f600bc57a8c8502fe17bc54a867b1849035e563802d01260e9c040816901062a5461285fd1756035a041c04b05aa126406e80630106009a06bc02d012605a41d38c951572012c66a8b190b4e06fc50c808b066e0b5a049c08104ae00b45ca858281032b5419c8ad501020cd2041c04b0b4e2fbc057408195aa035c0168b95163a12cc48984d703c62714017805501062c2c65381cd0d121a1c3468bab0cf60b9406281c10396020410a821f0546079c0a98c608107078c4e2805509ae035c016804b122a245c0b583a70b4e335458c808301260cdc196833301be037450c8419152a06fc63a8af5038e17ba06bc02d122a245c0f189c5061a0bec1858b0b15ea2c0c0b583a70126169c06f832d06661062041c9c500aa135c017802d172a2c742598b0301060afa049c04b074e00a42d3810b044e0cdc1998198805b035c57a81d7152a07740498ad5162629c40168b1d193a1a844e280c783b62b1a016c0d715ea024c56a80c7162629c45d983a5138a325417d802d0be22ae20ebc1d703bb031c58984b709662ae41708b1c83af024c56a8b1314e2035c57a80c7193a27140208ac081af024c56a80c7162629c406b8ab903ae325456383a5163a1a840e4c3ab1529035e06b809315aa2c4c53884b718d9035e0498ad5018e2c4c53884d509ae2bd456381d70c8a0eb40ed8ab9152a0ee44e28635150e014c0a580d704721742049cb13068e0cd453881dd1572024c0f189c5039200340058047143207c458e8d3f0bee0b9462080c1149907c62bd80c68393077455c8b13012612dc53881c9163a2ec469f41c9818e13241d282d48127077455c81d91626072402a82fb06162bd45818093001a002c0238acf143207c42f7867b0396030427341f1818e29c469f81bf163a131c58c4093818e245448b8d3b1632) (ReplayFast.packedGroup 6 0xa0e40a809f105909ce0808815043a20b2136c3610f7109562b9857d07d506b6200825481170df413681ad011509b6020803f076506b60318065199d007600e800f1bae06b212dc0b70959043e0a8899a815302a46d540bd978a02f40874257816a02dc3fe4249998a1e3a037c37d07ca01bc604423f862a0d841aa423d83b61f8211dc37d080e34a2008c4071bca101c2b28010832704b4231819284671e143cb878d01d21eca02cc33b17420162118c7bb188e1eba115c22b19ed08be2128c7884570e046c74107880e041a114c317068504be1558e0a80230df4008812f0596383a113c1f3188a043a110c08b158201840d3421b86fa116425241f3802e002c08741df83be1a1a070c1f31bb9035e2a080e1070901366dd8b9d01ad000e05f80030f7a086c3f9829d1062168c02680b707da216422a8093101e00c4410421b817e000c22b87bd082e168c04984850186086c0268248843f2e44623421d888611b45cd8ce2843702d405b87fe842b143c3488214811b01ec6d0406b80d6023210ac06b0cc507de035866683e301ac33e41df80d61692004c06b00110776035832e8007000c3ee415f81d203ac42240e78892152c6be400383be02fc3de87f30006167c073885906e21214208885d10a635c403d85dd0b92214c3f987bd1042026c6cb40e78f7a1fcc0f8883081b3079c25d40038006203c01288308007000c3f98461038621746b885d70d76331441840038fe61ef442c806b1b76178435c8b830a8a027411f85050a12176c02785dd0c82175c2e786bb08a205e43ad8363062a13140ee832906ea14e433285a505820e24318885d0b9a114c1d8800301ce03641f8815f058d07c605b809d06c617140c741df83be203c3de82ad016a214c03d8d9083d732842d3869483bf02fc3de883103be167c0b4837110b20cac41041df96f2208205fc0bf10c1077628f859709ba0d4a05fc7bd0b42110c05f883082030da408041db86d20086221802083b30abc06280910d2d075e18a85a90172148c5be41cb88ae075a0e1c411049906be2218ce31736127a085c4c9059d01ae08581af00d6111415b82b51a4619c4236835106ca1b42097c5650ac2010a066c12f035501ae066806b0ecd06b6231805d035901ae22185a100d6070c1b286f6838711b433786bb00d6331437741ab814602940134129832e09d468b406b825201ac3af83f90e950306337849680d706ac2d08443056e0ad403581971b1e09d414885451a2e163c356862b02f61c12035c1ab0b4204a41f88757038604b468b8d1904ea0a8409b81cb00d603040488199084a2fd42ab85990d7e1b145b9866b188e125c36441cb8b420adc15982b507d6155c2cc86bf11ee12320e1c3fd07e2070c5c38423084a1c242d08443056e0ad40bd82ad0c521afc2f28d728387070c0bd87088387168422182b7056a18ac3568c470e7106ae09486dd08021d2a094c1290de6042c0d581c30dba168422182b7056a317420789008387110c2d082b1056611ac33a863f0e9637ac36641ab8b4206ac3bc8443056e0ad462e826d028e143438d41ab88860ac415981ab0dce1b5c23586750c7e37ac3b941ab83861c3c634873f035604943c041c38886070a09bc12d081e03ec1de40f7870604dc07b8c2882531bcc094810b0d9a1d441b685a103521c52099c363065104a6099810b02521b340bd82b5056e110c314867108d20dbc3a5412982521c14092c0fd032e03e409241298eae31a407c82b10e6604a42a588f116fe243a092ccfb04ee028c0928071004e09d420a8d9b034906ae22481aa82530ac415b82b50892152c094413382661b720e1c2b7056a05ec62e41338772042c099811d023e04543828745055e06942d08443056e0acc15a8c5d00fa23da099c133035f1684085413382160acc15b83c90b6219cc221846a82171d9c066c1cb0ebe042c36e80cd0e0a33243a281330e960fd415b82b30aba0f1c2d886c119a6148c39340cd82161b740ec817b03961d7c099874b07ea0ac415b82b3056a076c31480cd038618f40d741db889204ca0ecc74b06ce1b320d7c115024219441878745072601cc1308dfc8217072c3af810b0de605e4099844b01d60ac43a583f5056e0e4c0d7865083870adc0d7c2b50c55042e09981cb0ebe1d2c1fa82b1056e06bc085865b0ca611241c9410b83961d7c099874b07ea0adc159810b07921c1408a811f08c207620d7c457026603940768d750e6504ce0e187570de6072c3af84110e960ad40d7870502f6168c3668485016a364c1b881330c8d06be20881ae8387070c3ab41d9857a1d120ebc5a30125070e0bc82b5056e070c3a8844f084217846dd86cc838710440eb8705055a072c3af8179056e0ad4228829d0c5210842f285e11ada1b746bd8d9d031a1d1408a80e50385075e20884610499072e20581ca839b33bc1a58d868397117c0e6845f19e211343a584570de61b341b581ca839b09343a841cb85620ad41d741c984862fda0e3c45719e1033615b82b301990716000843a837f0b7c5d3849100160b4a0dbc2d302cd06d616882cf001631da0d5c2b1056e311c2a58bb483272fd41f38565046d05fe0208065011505ae26182d0819b033432d83c8805b1154016416988c2115c24141598c9a0ca2099c751089a0332094c3910c9d042e15b82b3023a)) (q (ReplayFast.packedGroup 6 0x2061bb830e806f03ec67d402188920b1a00fc0370101006e00d8103003e0234010881d0ff6205c220817b0f460db4236866f0ce22dcc14b8c470b1e207c2a2841517e60dd466e4021835e006c00f802080c303f467b86a9008e08aa00dc01b0f46030400f801b0ff60ab46cc87a28037040c046801f0036125c00d866f16e2080c3388b730cde1aec22e88030886311c703880d0a8a03f420a8d8f076a20244078375100a098416d83f90cde196460383c680371e6c221801b0d5a1adc335806108d9006e22182311c0e15143db8d8f0036000a071c12701c5040e081801f054604b4222812908da19c42e5816d031904b63c987e10fde11042394103803e04b4094810302db11142394103803e04a4222808d0f5e05b46e787bb08b210540b78365020505be156844502f213b423681a10cde19c41a782b705c105b62eb85cb00c237e2096c23d0f2504a63fd8d110f350496155826e80370fe400d406196e21aec0e6401f803e01840018463025a302c094812506d2110c2ab85671ad20a9c0c98818824b04941518125003e01840018463025a302c2ab840906fa0f9c16c8d190162345c15085990d8616cc1ac8523047e1eaa092c01f00c201c400140a78b160c5c1ed4071825a060c22c837d08c6004428883170515018603080a7024a0da400f80fd082a01c4221829108d904960538061003e03f420a80710f7237ec6d787b481f7105407e845b17e60ecc2a88b2e814f007c0928061814e018407d836906c21e9207dc0fb1a220184053826c81f701841b480a700c20d843ca406182da03ec05380610f4505b63f180fb81f6343c22280a708da19c42e5818c81f7029c07d821d0fdd03ee053879509ca1ab435d8248814f029c07d8101102903ee0538369014e343c0cb40a78f46007c15d844308da19bc33886bb0b962dcc65e87930f6a03ec70385d501ca1514216841518690186046881d014e205a01ec3150d69007e030801f0079018600f87ba807b20bc5bc881e803f00f400f80030352346468b82751b0a109468e812f009a05b42ab821f0b31007e030836907e6007c026406184da0182038c26109fd01861f9801f011a1e8422387b0807b06a422e803d1a32345c6eb8275033206ac0308269063900f60d48003009a0fcc1bb803d01ca03e422e8c010a02028c13a8071034a36b4030826902dd04c66eb8275033206ac1348130835306b40d481b903521eea0dccd11103d06b63f881a9832e374402641978f261f8c5bc87e4832734443f5418d857a1ee200dc17b08d619bc5b882ad05ce35ac6c3801b1b3904ee5e28de6811b0834046413785ea2d32087c14d021d040e1b487b681f70a64222818c81ef17040e740958c6a06b2046c5a100ce009404640918122009a046c5a1009a019c080879a80cf1684033844308e61e9a033c04d0ff9006e1e1801a80bb0d94415404d80ba019c41287a7011a20b440a8095009a1f9204ac7a7011a20b41b6829f032e04dc41780030b420fcc0d4408d98d21e9c3f285a11a22205202ec067104a09cc3d387cb08ca110c2d0805d017e0fec164843f105219c43298b7304ba081415785a10886060c40a8dcb1a2608640a387e50a8a140c14f845d1a8e081c66c81b9105e03941bb839305820d0c19381aa80bb1e9c3e588151b96118c2d084431a220d443f286710cea2dcc2e482190b221514281808d016201740d3408d811a20aa02ec0f7051e1174081813b00ba06ac18c80950686099464a827880cf019c07d87ae81ff07f4709406980d2345207dc5a10201019e03380fb0b4203fc001844502023314362866b0f6e0d941fc846681ff099c0c4840f02021e8c66286bf16e6353c27282190a061ee42a2821b01fe345c68c827f17ca325421a819281f7168407d879316f21f8a07dcc69026e000c07d8d7508461754148829f032e31a46bf813700060a8c23383f307f22142148c66f0ce21aec5b98cbd05222122033c3250b42019c3c58b790f91019e1948067051e110c08087bb07fe3314362866b08ce0aee1b287b680cf09cc00183fb020232fc03387bb06ee0aec3da82af04ba0c9a194c1010f250c9e6d98d14837310e40dc43258b420404291878b0556111417384010f6d085625c82148417158c10541f18a32147c0f841f5852e2dcc0fa43238a06335a189c313058211d2190cb091382055c536431f94d229640a9899a81eb27c44f782f713c5037606e8bd081c7082407a80e2863b04b42078174858b0b146bd430f8a960d02170c29d06bd0b5e3ec87cb0f920cac3c54019852e0062040c4c10101047e08f811d100d03ae07587e701da1fda075c0e901d6210a164c3fb054e157415d841b1ad50aee65e811f05750b1e2a58dde858b17ac3628cd2857f047c08e879882bf057c3f480ed0ff107de29d81f6841f083c6ee42bd8f4634ac3c942bb8aba197a15cc2ad0915008640587b90546008215bc3750c5508761b6821c80eb01d42cb42b582f2177c68342b38b2a004a137c52306ca13b20d6c26f07c901ae1b781ac80b7016c03542b188ae3382062c2af01890266153809883230c940c8406b89be01aa04cc11f0131051e2d0814684e709cc151c36106ca213a14dc5a100490a46671881884e7110c1398291105909ce2d08273043a1e8a149c3ff07dd07de1bd81f685230aac29185a109d9) (ReplayFast.packedGroup 6 0x5ec03a835d068a123468041a98322000c40487b7031a06940c9859f0bce16c42f485b300ea021c3eb811d016a0d641ad835d083e33a41e441a58566064e3db818d0bce16c42f2880900ea021c3eb81910006047405a817b0316331c0c9885107ee0ddc246834d0791064e2d1837119fd064603a80230315063610188088317213c3db882b0656206a0a7c84f050a214a096c2df093a126c5d38015002e0c42087c14f05ad0426084810f025905662178480826f0b4c70c82d0813b0a740bc8449013a0c542628363191205642f08190824310340b840b7809a0a54066401b816a02dc00d40cf816e032a05fc1790136079c0c5406180c2116c07c805500ce013401880e701da10f405f80fd052e117407081250a1a036a05fc05500ce0134030845b01f200c42a5845d01c2033c05f8d1d01e6036c3058ce4819f019c026845b01f2039c22e80e10042064c328406180aa063407e8067009a033409b859f087a018405f848901ce330c2eb8b710241018602a8067019a0a7403080f908b2033c07041938b9e376c0654061809a01840664121824201520c6c18d019a109402a8067009a08040c980f91732373c2eb86bb04b2039c0d280bf081e2fd42ab82a70b3a148c06541a581f20134030c06100e9064e22c80e1019a015414e80cf9abe17742e4809d019e032a0c6c05501e60a94066829d031a116460f80e0831b019c02680cd01f205ce6ea8dce82670c540994137826e033402a817308b203841e580da82e7019c0c9413788ba02e402a40f581ea05cc09b818d13c9056e546814b14c9047e0ad811f1099068e086839b19710686033804c82cf059c0db4129832e04a404d87ee82cf059c0258b74833f0aac0654197813a027c3f14193809a03346e880f8831b05cc17989f882e703d409b830705e2279a09bc30b061204da07ac0f513de0c3417c8b4481bb0e9c06e4147828e128c1db833c82db2a4c0b689c082df337c095416d829629b20b0ca91029629aa0adc11f0236204a0abc15b151d053e18f814f0296055c547414f937a053c4d241478946051c17f82e913cd051e4ee82f5166104c62138c2e80ff01fc5dc8026825b04244d2815514b104ae459887502962332092c2590402152c5c941219a3a080c0794101855e084c00e82268037006c40040fd8036212a07cc01b10bd03ce00d881081cf006c3ef40e380361d8a070c01b10b5036e00d8822819b006c3fa40cb803620ca043c457170e00c2030c54b07ea06ea018c0370006103c043806108ba00dc001840f006234640988d1680c300dc001840f010e006c01b8003104620fc42d80cb00c2217a065c50d178e039a018c01b1022208c00d80311065031e00d882310b60cac41940b98036343441140b1866e3282043c45f038d01d600d885480d7006c4198da91021009600d8833004a2042034c3d3109d016e1348586806f016c67a8037104a01a402d803719ea105c40b832b097e20f2034c05b19ea00dc3d74067803606ca02ecdaf0b1d016e00d8037009a06cc02ac01b0f7d013600d883e806f00dc0e5801b1066006c3df804d1096157441181e704b5013600d8037055e04ac68d85d504c202c4211882303ce12b42ab812d04a201a413b8bdd033100f600d8614806f01342d1841705621214061842d06e200dc0f5805b00ba095c01e8055105d00f61ae854b00ce205441682830079019e22483d9109e148c1fa852b14a901763d387b70f721eec1fa82c30172293a02dc0c30f362024405880d04ae016a02ac40310ad013600d88110f7e20cc0bd80b30552208c0f38067109609840268cfb10be0ddc2a58bed10b61174600819901ca09dc13a80550892152c32981f5091a0c4c1cb404d8036204441987bf0166019c425826100d6013442f80fd082a038c0668172809b006c05180f908ba025c41987bf0166208c033884b04c2079c1bb854b0892013407280f303562e24329839507e2021a026c1e7055205ec280827704ea013402ac5e50c22068a026c4490a96194c02e804d072a28bc1f8805502e501ae00d80971066208c0f387bf10220aa4059817b052e216c6c4850d17da181c2a58211042e217c07e8a2e80cf0aa40bd8297024208042ae82630d6617942f485e70b56184c30f81f9048d01760f382970c12038202dc2c307ea293a026c609041d006e02d801b0202019c02685a10fca111469385cb0ce20174236405b80d6006c139845d02920404033804d0b4220c4063846306fa110c14b805d0f4e205423684070cde19c43398d29011620ac35d8b73009e04bc4148095080201ec2cc858f0b2209644e581610a92141c02d406b80360fec033804d0b420404391805d0f4e20546e5846f0886051c33886750a16141c5b9863f0b1e20ac2a382db00d6032c03a855b03be036a065c1f10195006e080801b0f9504062d081010b42110c09287b6825b04ac27c4067825a019c3fe412d8b42040403385a1088604943ce4067825a168414d81db0036019c1c3817b0b421b1c3c3879f02da110c14b82ad0f5210040a38d0b033e35ac17385070a16045c26c834f03ee31720b6c5a10f0e110c15c412d8b42076c00d829b00ce1eb41498786818f019c2d087cb018e20ba00dc5a1003504a66f6881c824f16b408d8db0820737cc6d540fb8402079c15a40c180c604fa046c2771c09))) (q (q (ReplayFast.packedGroup 6 0x44073807b0206171c017c0cf01a1004600e800306fa101c2318201052e116c11c8619002203941da83b30a8a088c0de80c7059a022c04a81e50ade09ac037802703560c645d440118c32013c00e800306fa101c231829708b6060c07382250a8a07fc1d8810500220dcc073807b0206022c0178883012e124412380588023101c22d818300f6057408a80111bca029c083403d831200f40d0408180e6054c0a8815680ff04445d240598b4e0b4c10a839e80af369c6164045881a0732021c0fd024e03ca01bca8d006b2a440b88a8a8043008402280870099008606d803501ce0154065802101c2027c06c860d0b6a034a010c0cb033e00dc2cf8020806f032c00e80370aae02cc30986c319cd00de12f845b041616042c28551074a0ea402182770412066c05281ab014604e401b4043855e189c127825103a604d40218057035608a2022c035007b033406d80e7016a015201bcd0500fd00d600e823b0406033402a80350136036a01ac18f0bae183c02c80ca804300f402a401d810e013401b8087004201141578061006a097c0408003027a084c2b38c27003a04040fe808d03a202440cd408181f2112401b80e701da152c68186510c1e02ca01ac0f9019a34740018035010102ce065805500b3370c06d4045852e021c01b821700aa03e407e80e70a960a9c10080ed044a185c30780cb019e148c5f480da806f021c026808700aa00c401b819f016e033407c80cb01fa03bc10080bf01b500de04380550062033402680f900b206a40014021810e01540b980f9009a015401880e701da03cc010800300c20a5c2a580370a0229bc0ca827704ea011452e80bd0ace097c12781d101962f6c0598a2c817b01342a5844901ce03b40bd821701fa07b409240378196015401881f301ce03cc05980bd00f630ac4cc402184b600dc02680f901e6039c27185e50ca6008212dc05502e7033402680f902e603ca12cc455189107c626f81f084af0f6c32541c58b3e11ec0e24255805e0e7c124c491042a091e00a8ba4847f26dc0d789be847b26840c6899c8463299c5358147133508be118822f036606bc4ea42319652274c0dd8b2c845f273c0a38b2a845706cc56f4227954e06cc550407580ea2b6a10fcb5b036627f210ec1af037627ca10dcbcd00a106760ce821b032606944fd421b93d205245a7419d93fa2d8c0ce8b508387070c4fd89df037227f20e1c1c31676052459f41c38376070c5b142199422284c0c8898e842b124c165831a83f307e44dd414f842a086456f814f15d908660d7818d15b107be5668acb02e22b4a0f6c0fd01b60a9410081ed03de32aa10bc20501cd081e10387c8842b2ba456d817115f508465c18d4f1af20852107c7c10faa02043e642078f86026c3c5420581fa096402641a9835202020b2c205144e28940b28a20840b081450f8171144508160c981b91439080e01b800283f32bec0dd8ada8317062c4db89bf02e226e20fbcae315e605c458841f5934a0f144dc418b83ea2b7c0c58aec83eb06940dd8ad882d7103c0b541f18066090c35241eb80160b520a9c9b515a2054c54440b5813602d20f3c457006e333400140d380f606dc06941df845e33320edc1db15da2c1c0b28ade83b7076c0c981b915b1076e575817115b907366668425045e0b8c1bc41cb81d228fa0e3c45f07ce0954212848082b3114c6e94079884e0562034c07900d1070e181806883770c1403441b9860201a20dbc36b00d106ce17f8068835f0bf4034407780ee01a20d6c30900d106a61fa8068834b0bec034419d85f201a20c9c2f700d1064617a8068831b0bcc034418b85de01a20b8c2ed00d105961758068829f0ba40344149861a01a20a3c30b00d104ee1838068813b081404e407f855e01fa06ec16501b9035e1ef80d682671144170410f88ae1a5401f868080f701ec034410386ce01a2031c0631b4a1a8c09f40f582e2043a074c2db00d102d6034807b00ce06240a480e9016a266c2a1898e816b040c5028dcd1855027612e8e08812f03d40344093828e01a2042c08500d1021e033805480eb0b0c034c07500d21044049854500d21edc03a80870fda025c0e1842d08c230d40c680e51981025e04387ed08a2024c2a2807500d2114c3db8179109e358c6dd83150bba1784210864106ea336c09940938316021c3f68451053a01a43db807503860dc4230818d0bca172c5b9818f0b26025c19140698f6e01d404387ed10a2112c05a88090322214c09d829d029e3324423809d00ba167c049848508aa0d74034881a813b01d405a88090276118404e824d109d0276428819110a60ddc3db8087013a1fb20a7c0870fda0a7409d819100ea02d4404846110a205e43eb8dbf0bc209340a7413b832202d440480870fda214403a817902761f5c0168d710bc2053a09dc41700e902d63db819d016a17940c640b590a2021c3f687b70896172c683881a810f01d40c5802d1012021c2ab8da91055021e3db818d0bd61b142f28809055a01d404387d70322000c08e80b502f606942ce81a907820eec09d8193068a12344288411018628d20c9c13b0322000c40487b700ea021c3eb811d016a062c1b880c3146504ee03a87b7010e064409d8809016a064c0c583711481064e40482ad0f6e06342f586c5034a16740c8800303520f040c9859f0bca) (ReplayFast.packedGroup 6 0xe12019caef034a2c3a018c009033a00244f4807100610036027809105a20b3c0068495092609c418d80da806303a4001402b8096037c3408df48013242400482c1038600ac0488055009e00c4444806700e2026c096403183762c3a015c009043a087a004c05300122604018807717422c9c484804d01160eac0a28aad1632090c01985fd0c022eac2e98069077202541e6808d0c760cc464a8a8514562c8460c802b095e12440e08ba5041a07ca034c04d028a2c645d08b2707562ab4019860305ca24240758b5b014201f41d38a57150a0324698404d97422c9c026890916c606b45ad832d00d22c6404189c900060efc556408389be24241dc809508760f745568243006618042e986690c76020c5428b9516d501de0048b3e80a700244c0890915c201460df809500a2030c006800b174a07a424882cf073a02fa018c9fd0013242400489df111200a44fd813b13e600c45018b95134601dc026832d00d22e8458c89cd00a60ee404a843b07ba07244d840778992042c169800d001606fc0f480ca806300a44fd813b13e62224484803116320f8403484e90c9601445d2800b018501a6026832d04ad00c601489fb027627cc44489090a6e00c4026832d1742273402983b9012a10ec1ee80bb1361014e00189c9077e26c2018c88912122eb44e381b5070e007c4d181bf012a0142014c07101f500260a38ae10052002401881bf121203ac05083a714fe052c1d58aa8806300a40a3890907ae00c40758afc8063322c0b6400995c20524014807b00ee01a40a38b59001202544bc890917422c94018832100a309542d34031812a0ee40a4814716b225e4484804d065a10ec1ed83dd16322aac0f8814b0a6e2a0c5ca8b6880130eb459284d7139206fc03e8c4d15560cdc5298b67145207ec04780088053051c0a4802916b200c41d68b251392192c0df807d15562c6419b8a530066086c51440318292051c0148b5912f2242404a803100de0df421d832d04920b4c006800b03d100c60da8ba1164a02c45148095077225e4484804d065a10ec1ed83dd16322aac12180330c02180c2e982e50c7601445418a53009600c411b4029828e242407c80eb011603ec1dc808d07aa0f5c64a8b1915522ad47068ba100a612dc5918243006617f43008bab0ba6070431d8123041a29fc06a802881f700f4050cba701f60b7a045c087011602845d380fb892207aa07cc2d7011605aa075c04f01220cb407580db079a2e9c16f80171bdd03de11e899e804b00944f58147169103ce0d2818d133d03be5aa814713d903b612f87c70fba0b143e940bb8a6e07c2004c009022e046407b4009836200240ee86030b7e073c08d80ba81d701bc048839901b5039e5e580da81cb29ac532817114c5038e12f814281b7036c21d8059000b09f400240d382de0b5a052c9ad135206bc4d74089972a05da022c095010e02940698089010e0b4c168817d0089034e13480870032034c2c283e303b5033e00c8060819702541ce4045819e0df40b180ca8023011400840e184b2004206dc1c500210366090801081a7073400840d1838e0042067ce11002103360ef80108197056400840c7821e0042031c0630021008e0118010818b0cfc008407980f20042061c137002102fe0b38010817b068c00840b98262004205bc2b1002102d60ec8010816705a400840a7818a0042016c02d00210296126801081470b7400840a19aa2004204fc6970021026e65d801081332f7c00840978d2a004204ac45f002102462388010811b1014008408b88260042043c40d002101c6205801080df114c008406b88c20042033c37100210186242801080bb120c00840598902004202ac47d0021013e23b8010809b11540084043882e004201ec411002100be017803d13ea06bc4ff403d837606cc5ae403189220b52017cb4113c2051c59a4025831a06944fa402181421e4a00ec011086210a4002848108720a3421b81c4800b007400280250042004420b8411021a102c1b88039170a08cc46288bd02e222fa010c011004a001400e8417082204341b882d7015222d401080ea804b0044012841706e20b5c03d8876804b0044002801d082e10440868233116900860cb8896800b00740028289046a004420b84111b4e0044616840b06e2322c010401d802210a40cc801d19ea32fc20580b106e2368c6f08021974e062a00dc01b002100760088411002210a4280847d03ce07cc2058ba7002210a40cc80b10a0211f40f381f3185a062a00dc37105ad000600880010b3e13ba00cc5a30023015403380110036167c01240118036167c00e8011003201c405c40198036167c0088031019a11440bc8269003a105401080fd054e013414b80e300c2000c65e805d0d7e15142a385cb16e600642c18d4f09fa04cc6af837f0422133c2b440118042004200dc02f00360084033801181fa0044026401b807a097c00d85850aae01aa00dc01d005e039c203807b0006030c00d8999170a072a01ec02f010e039c102803d07e201ec021403d805e039c061801b1486291403d81b90326266451e817f147d00be00e841500b6154c01880b7019a09a42c2802f004204bc228804d01fa032c07d80da805f030c00d8a451486064c0a48a3f05c62662008c0110b86039c03d8103005d004630d803d019a08e410b80e70132)) (q (ReplayFast.packedGroup 5 0x2acc00f8ad8801f00340008575002601c4021800303ea006c0ad81a502c100360388043007a003c0c5800d009e02440a1814105aa0b440c18495065a039a006c25f00030004033800c802b07cc616400d801a005404983ab010600cc038800d002a010c0418093075a08bc325802f04a609043e94015802a019402a4015808636ac000800d018a006405c4001801a01c402182d7002a00dc00b8001009e2e14019c22f02a208fc4dd4001802a01c45c280330122000401b8017002a010c16b8071007a04b4476815110e900ce00c8033006e005c038801500860b5c006803d0c960eb4129811f0006047415f880d036e01d2000c005000100de1d58014802f00540068071007a005c0418091009e0014466812c802f00540388b84802b017402182d7001a062c0f7801501ca053401b4015808600f46168057007e005400b80ab018d0176006818b001f01c40218ac1001e03fc0314055801a053a026c143028202cc057403b811e26aa016c077154a051c551400d80ba01c4021803d005a00ac006803b00ce0b5c01c810880770014027809101e20b541688495065a00ea006c02d000a013c048805500ba01c401e804d055e044c006832d01190136021802d012201340208220809b00b402a803d192a01c402181e5009a02640a181d50139013602a803d090e16040fe8b7e805b010c038804d00be01ac016814303fa069a016c03d005a013202fc04d007a017c15781fd013d017e66a82d1014e02d4070404d803200f4026806d008f011c0258096809b006402f80430052022c02380410096086402682068117006401e806d85aa335424884930a4a14d202fc071008603c401e8c9500e2010c0528ac103c9017601e8c9500e2010c608805d0306050413d8287045a233445988e7048a23b202ec185030600f464a807100860174060813f00da079202ec043182210cc140842b050e00f470a82510ae213ac045805f00ba04ac00d408b80160b5466a82d1092614940338534803f0e3c00f404d809a022a052c0f10282092c04ecb7f0b010136026848f029605540c88a98811f26bc0c689ac809b022c026848f029a26bc0c689aa811703dc0458a7b032229f2024cc9501ba012414f809c811b10ec29f80d70b01022e07b80f3028e29da012c02516ba27fc0c88b52805b00b41684083814a089c0dd8147153d01f60fc8147045501de0c881a5154d01a64df818d1371014e03480ef00a60644500406996be2d2c0d289f680a70634077404d93a627440c689d4806701ac02e4031878a278a004c009006600c2015c005009e0244645804b074e0cdc19684bd01b6125401580df010e) (q (ReplayFast.packedGroup 4 0x40048019000609a42c285870c960224042400384d2006400180670b0e003c0208380801f00245c281da801b04a43dc80210f45002e00c8585000e02145d681d503c9002602280090046006404380950136016c134810b0b0a001c04240098032004404381750032099c04a80b7010e026c06880cd01b2159403f400580020182001c0cf0003000c002800103c6003a001c00103c6000c01480690322051c5764003800215f400281e30aea01c4004802900a600942ca80030aba010c0388005000215f401e83f104ca097c07680b3041d002601e80010afa00140f180710086002c0258cd505aa0024248801505be0014009800c802b01240264013800a00042be80530aea004c03880030af60f142c68b46801700141188005000215f42ba8071007a002c29a8003002a007c6e082d4802b028400b400b807a335400f800b000a00042ba8071002a006c0af8ba7002d007e00080710086038a00dc03d008e335200bc013001a052c018401584ca0002007c1f900fa08fa006c02d007500160388043007a02440278005001a2e140338ba7001604b40c38181030a034c6d38026801b010c006800f03163044015400f8002010c01e8265002900360008575002615ec038803d001a003c0f0800300ce00e40fb80e50a6e005c1e28034802f) (ReplayFast.packedGroup 3 0x19000a0004033800d000e000c16b807304ca002c0404007801201ac008800f0006019c16b800d00f601cc0c18019013601e405e823301ea004c003810b150206ec53a4013829229aa003c019150215fc0d2800714f10036006800f8002002400c80a2801b14cc00781e30002000c03380a9001201ac02c806f00721614171800d02c9003e0008067001a019c0048183015a003a008c27d0039003e4cb899510da064c0dc899300a22642004c01100ce00240074011801e0ab4001806705ae01ec1ae8d6e801f1e6c03387b906ba075c3d3400990161fec19587fc8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18164 : (runProg 6 (evenMask 217) (s18164,get4 s18164 0) p18164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h32 h39 h62 h63 h72 h80 h84 h88 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u84 Z1234 84) 88) 120)
  have u86 := (R u120 (R u88 (R u84 Z1240 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1245 84) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s18164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5230 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1255 29),(R Z6873 u116 116),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2260,Z3503⟩,⟨⟨(R Z165 u20 20),Z5996,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1491 93),(R Z7272 u116 116),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R Z2484 u80 80),Z3771⟩,⟨⟨Z501,(R (R Z6321 u16 16) u80 80),Z501,Z501⟩,⟨Z1832,(R (R Z7465 u16 16) u80 80),Z1832,Z1832⟩,Z2731,Z4202⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z6656 u116 116),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u109 Z2116 109),(R u124 (R Z3100 u116 116) 124),Z4651⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5458 u32 32) u86 86) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1327,(R Z6995 u116 116),Z1327,Z1327⟩,(R (R (R u45 Z2312 45) u47 47) u61 61),Z3581⟩,⟨⟨Z267,Z6096,Z267,Z267⟩,⟨Z1553,(R Z7356 u116 116),Z1553,Z1553⟩,(R u113 Z2514 113),Z3854⟩,⟨⟨Z531,Z6366,Z531,Z531⟩,⟨Z1937,(R Z7552 u116 116),Z1937,Z1937⟩,(R u63 Z2805 63),(R Z4370 u87 87)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z6758 u116 116),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z2173,(R u63 (R u62 Z3267 62) 63),(R (R Z4800 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5611 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1370,(R (R Z7074 u16 16) u80 80),Z1370,Z1370⟩,(R u45 Z2331 45),Z3675⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),Z6204,(R (R (R Z349 u72 72) u87 87) u103 103),(R (R (R Z349 u72 72) u87 87) u103 103)⟩,⟨Z1712,(R (R Z7415 u16 16) u80 80),Z1712,Z1712⟩,(R u49 Z2531 49),Z3883⟩,⟨⟨Z561,Z6496,Z561,Z561⟩,⟨Z1974,(R Z7757 u116 116),Z1974,Z1974⟩,(R u113 Z2933 113),Z4452⟩,⟨⟨(R Z907 u20 20),(R (R Z6788 u16 16) u80 80),(R Z907 u20 20),(R Z907 u20 20)⟩,Z2203,Z3385,Z4909⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5738 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u124 Z1449 124),(R (R Z7191 u16 16) u80 80),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u109 Z2412 109),Z3729⟩,⟨⟨(R u65 Z447 65),Z6280,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z7448 u16 16) u80 80),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u49 Z2591 49),(R Z4082 u100 100)⟩,⟨⟨(R Z590 u16 16),Z6576,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u39 Z2032 39),Z7811,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3028 124),(R (R Z4532 u32 32) u96 96)⟩,⟨⟨(R u84 Z1029 84),Z6846,(R u84 Z1029 84),(R u84 Z1029 84)⟩,Z2232,Z3458,(R (R Z5062 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5258 u32 32) u96 96) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1292 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2272,Z3528⟩,⟨⟨(R u84 Z181 84),Z6012,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1495 93),(R (R Z7296 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2490 49),Z3794⟩,⟨⟨Z506,(R (R Z6330 u16 16) u80 80),Z506,Z506⟩,⟨Z1836,(R (R Z7469 u16 16) u80 80),Z1836,Z1836⟩,(R u62 Z2751 62),(R Z4215 u100 100)⟩,⟨⟨Z671,Z6692,Z671,Z671⟩,Z2144,(R u109 (R u93 Z3150 93) 109),(R Z4738 u72 72)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5521 u32 32) u87 87) u96 96),Z35,Z35⟩,⟨Z1351,Z7017,Z1351,Z1351⟩,(R u109 Z2316 109),Z3591⟩,⟨⟨(R Z295 u72 72),Z6120,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1567 29),Z7372,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2518 113),Z3866⟩,⟨⟨Z543,Z6392,Z543,Z543⟩,⟨Z1946,Z7689,Z1946,Z1946⟩,(R u120 (R u88 Z2875 88) 120),(R (R (R Z4380 u32 32) u87 87) u96 96)⟩,⟨⟨(R Z773 u80 80),Z6769,(R Z773 u80 80),(R Z773 u80 80)⟩,Z2178,Z3320,(R (R (R Z4816 u72 72) u87 87) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5654 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1394,(R (R Z7078 u16 16) u80 80),Z1394,Z1394⟩,(R u62 (R u45 Z2335 45) 62),Z3684⟩,⟨⟨Z360,Z6224,Z360,Z360⟩,⟨Z1737,(R (R Z7422 u16 16) u80 80),Z1737,Z1737⟩,(R u113 Z2556 113),(R Z3999 u72 72)⟩,⟨⟨Z565,(R Z6512 u116 116),Z565,Z565⟩,⟨(R u39 Z1984 39),Z7774,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u62 Z2964 62),(R (R (R Z4514 u32 32) u96 96) u100 100)⟩,⟨⟨Z936,Z6809,Z936,Z936⟩,(R Z2211 u47 47),Z3395,(R (R (R Z4955 u32 32) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5938,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z7195 u16 16) u80 80),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R (R Z2457 u16 16) u47 47),Z3738⟩,⟨⟨Z471,(R (R Z6296 u16 16) u80 80),Z471,Z471⟩,⟨Z1819,(R (R Z7453 u16 16) u80 80),Z1819,Z1819⟩,(R u113 Z2615 113),Z4104⟩,⟨⟨Z606,Z6592,Z606,Z606⟩,⟨(R u39 Z2039 39),Z7824,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R Z3051 u127 127),(R (R Z4536 u32 32) u96 96)⟩,⟨⟨(R u29 Z1057 29),Z6851,(R u29 Z1057 29),(R u29 Z1057 29)⟩,Z2238,Z3464,Z5121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5263 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1311,(R (R Z6937 u16 16) u80 80),Z1311,Z1311⟩,(R u124 Z2280 124),Z3538⟩,⟨⟨(R u65 Z221 65),Z6036,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1500,(R (R (R Z7301 u16 16) u80 80) u116 116),Z1500,Z1500⟩,(R u113 Z2506 113),Z3813⟩,⟨⟨Z510,(R (R Z6340 u16 16) u80 80),Z510,Z510⟩,⟨Z1843,(R (R (R Z7476 u16 16) u80 80) u116 116),Z1843,Z1843⟩,(R u120 Z2763 120),(R (R Z4314 u86 86) u87 87)⟩,⟨⟨Z696,Z6721,Z696,Z696⟩,Z2157,(R u62 (R Z3182 u61 61) 62),(R Z4755 u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5536 u32 32) u87 87) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1356,(R (R Z7053 u16 16) u80 80),Z1356,Z1356⟩,(R u109 Z2320 109),Z3632⟩,⟨⟨Z300,Z6172,Z300,Z300⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7400 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2523 49),Z3875⟩,⟨⟨Z547,Z6416,Z547,Z547⟩,⟨Z1957,(R Z7735 u116 116),Z1957,Z1957⟩,(R u120 (R u88 Z2882 88) 120),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6774,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2183,Z3333,(R Z4829 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5710 u32 32) u96 96) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1409,(R Z7152 u116 116),Z1409,Z1409⟩,(R u62 (R u45 Z2339 45) 62),Z3707⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6240,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1760 u100 100),(R (R Z7437 u16 16) u80 80),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u49 Z2576 49),(R (R Z4011 u72 72) u100 100)⟩,⟨⟨Z573,Z6536,Z573,Z573⟩,⟨(R u39 Z1996 39),(R Z7782 u116 116),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z2986 124),(R (R Z4519 u32 32) u96 96)⟩,⟨⟨(R u84 Z970 84),Z6830,(R u84 Z970 84),(R u84 Z970 84)⟩,Z2220,Z3422,Z4985⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5964,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1477 29),(R (R Z7200 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2466,Z3759⟩,⟨⟨Z483,(R (R Z6309 u16 16) u80 80),Z483,Z483⟩,⟨Z1823,(R (R Z7457 u16 16) u80 80),Z1823,Z1823⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z4146 u32 32) u96 96)⟩,⟨⟨(R Z613 u80 80),(R Z6608 u116 116),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u120 Z2070 120),(R u124 Z3084 124),(R Z4564 u100 100)⟩,⟨⟨Z1114,(R Z6857 u116 116),Z1114,Z1114⟩,Z2242,Z3489,(R (R Z5141 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5443 u32 32) u86 86) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1321,(R (R Z6944 u16 16) u80 80),Z1321,Z1321⟩,(R Z2290 u100 100),Z3566⟩,⟨⟨Z259,Z6052,Z259,Z259⟩,⟨(R u29 Z1508 29),Z7344,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2510 113),Z3843⟩,⟨⟨Z515,(R (R Z6345 u16 16) u80 80),Z515,Z515⟩,⟨(R u109 Z1906 109),(R (R Z7481 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u63 (R u39 Z2801 39) 63),(R (R Z4332 u86 86) u100 100)⟩,⟨⟨(R Z721 u80 80),(R (R Z6733 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,Z2164,(R u63 (R (R Z3234 u47 47) u61 61) 63),(R Z4772 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5592,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1360,(R (R Z7069 u16 16) u80 80),Z1360,Z1360⟩,(R u109 Z2325 109),Z3642⟩,⟨⟨(R u39 Z320 39),Z6184,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7409 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2527 49),Z3879⟩,⟨⟨Z555,Z6432,Z555,Z555⟩,⟨Z1968,(R Z7748 u116 116),Z1968,Z1968⟩,(R u49 Z2901 49),(R Z4431 u100 100)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z6784 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2189,Z3352,(R (R (R Z4850 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5719 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1416,(R (R Z7173 u16 16) u80 80),Z1416,Z1416⟩,(R u109 Z2360 109),Z3716⟩,⟨⟨(R u1 Z421 1),Z6260,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1765,(R (R Z7444 u16 16) u80 80),Z1765,Z1765⟩,(R u49 Z2586 49),(R Z4032 u72 72)⟩,⟨⟨Z581,Z6556,Z581,Z581⟩,⟨(R (R u39 Z2002 39) u47 47),Z7798,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,(R u63 Z3012 63),(R (R Z4528 u32 32) u96 96)⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z6840,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,Z2225,Z3452,(R (R Z5003 u32 32) u96 96)⟩⟩,⟨⟨⟨Z156,Z5976,Z156,Z156⟩,⟨(R u93 Z1486 93),Z7258,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2473,Z3763⟩,⟨⟨Z496,(R (R Z6314 u16 16) u80 80),Z496,Z496⟩,⟨Z1827,(R (R Z7461 u16 16) u80 80),Z1827,Z1827⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z4152 u100 100)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6636,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u45 Z2095 45),(R u124 Z3091 124),Z4599⟩,⟨⟨Z1161,(R Z6863 u116 116),Z1161,Z1161⟩,Z2247,Z3496,Z5172⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5236 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1267 29),Z6875,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R Z2263 u60 60),Z3505⟩,⟨⟨(R Z166 u20 20),Z6000,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1492 93),Z7273,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R Z2485 u80 80),Z3773⟩,⟨⟨Z502,(R (R Z6322 u16 16) u80 80),Z502,Z502⟩,⟨Z1833,(R (R Z7466 u16 16) u80 80),Z1833,Z1833⟩,Z2734,(R (R Z4210 u32 32) u96 96)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6664 u116 116),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u109 Z2122 109),(R u124 (R Z3102 u116 116) 124),Z4656⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5459 u32 32) u86 86) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1329,Z7002,Z1329,Z1329⟩,(R u109 Z2313 109),Z3582⟩,⟨⟨Z282,Z6104,Z282,Z282⟩,⟨(R u29 Z1564 29),Z7362,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2515 113),Z3855⟩,⟨⟨Z536,Z6368,Z536,Z536⟩,⟨Z1940,Z7607,Z1940,Z1940⟩,(R u63 (R u39 Z2807 39) 63),(R (R (R Z4377 u32 32) u87 87) u96 96)⟩,⟨⟨(R Z750 u47 47),Z6759,(R Z750 u47 47),(R Z750 u47 47)⟩,Z2175,(R u124 (R u120 Z3307 120) 124),(R (R (R (R Z4802 u32 32) u72 72) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5618,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1380,(R (R Z7075 u16 16) u80 80),Z1380,Z1380⟩,(R u62 (R u45 Z2332 45) 62),Z3677⟩,⟨⟨(R (R (R Z350 u72 72) u87 87) u103 103),Z6208,(R (R (R Z350 u72 72) u87 87) u103 103),(R (R (R Z350 u72 72) u87 87) u103 103)⟩,⟨Z1723,(R (R Z7419 u16 16) u80 80),Z1723,Z1723⟩,(R u49 Z2532 49),Z3884⟩,⟨⟨Z562,Z6500,Z562,Z562⟩,⟨Z1975,Z7769,Z1975,Z1975⟩,Z2942,(R (R Z4470 u32 32) u96 96)⟩,⟨⟨(R u84 Z923 84),(R (R Z6790 u16 16) u80 80),(R u84 Z923 84),(R u84 Z923 84)⟩,Z2205,Z3392,(R (R Z4910 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1453 84),(R (R Z7192 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u109 Z2421 109),Z3733⟩,⟨⟨Z455,Z6284,Z455,Z455⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z7450 u16 16) u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u113 Z2612 113),(R Z4084 u100 100)⟩,⟨⟨Z593,(R Z6580 u116 116),Z593,Z593⟩,⟨(R u39 Z2034 39),(R Z7818 u116 116),(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z3029 124),(R (R Z4533 u32 32) u96 96)⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z6848,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,Z2235,Z3460,(R (R (R Z5091 u32 32) u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5259 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1293 93),(R (R Z6933 u16 16) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u124 Z2274 124),Z3531⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z6016,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u93 Z1496 93),(R (R Z7297 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2492 49),Z3797⟩,⟨⟨Z507,(R (R Z6332 u16 16) u80 80),Z507,Z507⟩,⟨Z1837,(R (R Z7472 u16 16) u80 80),Z1837,Z1837⟩,(R u62 Z2752 62),(R Z4216 u100 100)⟩,⟨⟨(R Z692 u16 16),Z6696,(R Z692 u16 16),(R Z692 u16 16)⟩,Z2150,(R u109 (R u93 Z3151 93) 109),(R (R (R Z4740 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5532 u32 32) u87 87) u96 96) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1353,(R Z7022 u116 116),Z1353,Z1353⟩,(R u109 Z2317 109),Z3595⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z6136,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z7378,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u113 Z2519 113),Z3868⟩,⟨⟨Z544,Z6396,Z544,Z544⟩,⟨Z1948,(R Z7691 u116 116),Z1948,Z1948⟩,(R u120 (R u88 Z2876 88) 120),(R (R Z4382 u87 87) u100 100)⟩,⟨⟨(R Z774 u80 80),Z6770,(R Z774 u80 80),(R Z774 u80 80)⟩,Z2179,Z3325,(R (R Z4817 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5658 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1406,(R (R Z7079 u16 16) u80 80),Z1406,Z1406⟩,(R u45 Z2336 45),Z3688⟩,⟨⟨Z366,Z6228,Z366,Z366⟩,⟨Z1755,(R (R Z7434 u16 16) u80 80),Z1755,Z1755⟩,(R u113 Z2557 113),(R (R (R Z4006 u32 32) u72 72) u96 96)⟩,⟨⟨Z567,Z6520,Z567,Z567⟩,⟨(R u39 Z1987 39),Z7775,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u62 Z2965 62),(R (R (R Z4515 u32 32) u96 96) u100 100)⟩,⟨⟨(R Z959 u20 20),Z6811,(R Z959 u20 20),(R Z959 u20 20)⟩,(R Z2212 u47 47),Z3397,(R (R (R Z4968 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5946,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1469 29),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R (R Z2458 u16 16) u47 47),Z3741⟩,⟨⟨Z472,(R (R Z6300 u16 16) u80 80),Z472,Z472⟩,⟨Z1820,(R (R Z7454 u16 16) u80 80),Z1820,Z1820⟩,(R u113 Z2616 113),Z4122⟩,⟨⟨Z607,Z6596,Z607,Z607⟩,⟨Z2043,(R Z7834 u116 116),Z2043,Z2043⟩,(R u124 Z3079 124),(R Z4554 u100 100)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z6854,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,Z2239,Z3465,(R (R Z5127 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5279,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1315,(R (R Z6938 u16 16) u80 80),Z1315,Z1315⟩,Z2281,Z3540⟩,⟨⟨(R u65 Z227 65),Z6040,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1505 29),(R (R Z7302 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2507 113),Z3823⟩,⟨⟨Z511,(R (R Z6341 u16 16) u80 80),Z511,Z511⟩,⟨Z1871,(R (R (R Z7477 u16 16) u80 80) u116 116),Z1871,Z1871⟩,(R u120 Z2772 120),(R (R (R Z4326 u32 32) u86 86) u96 96)⟩,⟨⟨(R Z718 u80 80),Z6722,(R Z718 u80 80),(R Z718 u80 80)⟩,Z2158,(R u62 (R Z3183 u61 61) 62),(R (R (R Z4757 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5537 u32 32) u87 87) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1357,Z7060,Z1357,Z1357⟩,(R u109 Z2321 109),Z3633⟩,⟨⟨Z308,(R (R Z6174 u16 16) u80 80),Z308,Z308⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7402 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2524 49),Z3876⟩,⟨⟨Z548,Z6420,Z548,Z548⟩,⟨Z1961,Z7741,Z1961,Z1961⟩,(R u120 (R u88 Z2886 88) 120),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z6779 u16 16) u80 80),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2184,Z3335,(R Z4831 u72 72)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5711 u32 32) u96 96) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1410,Z7153,Z1410,Z1410⟩,(R u109 Z2356 109),Z3708⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z6244,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1761 u100 100),(R (R (R Z7438 u16 16) u80 80) u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u49 Z2577 49),(R (R Z4012 u72 72) u100 100)⟩,⟨⟨Z574,Z6540,Z574,Z574⟩,⟨(R (R u39 Z1998 39) u47 47),(R Z7785 u116 116),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R u124 Z2988 124),(R (R Z4520 u32 32) u96 96)⟩,⟨⟨(R u84 Z971 84),Z6831,(R u84 Z971 84),(R u84 Z971 84)⟩,Z2222,Z3427,(R (R Z4991 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,Z5968,Z141,Z141⟩,⟨(R (R u29 Z1483 29) u61 61),Z7240,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,Z2467,Z3760⟩,⟨⟨Z486,(R (R Z6310 u16 16) u80 80),Z486,Z486⟩,⟨Z1824,(R (R Z7458 u16 16) u80 80),Z1824,Z1824⟩,(R (R Z2651 u20 20) u56 56),(R (R Z4147 u32 32) u96 96)⟩,⟨⟨(R Z614 u80 80),Z6616,(R Z614 u80 80),(R Z614 u80 80)⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),(R u124 Z3085 124),(R Z4567 u100 100)⟩,⟨⟨(R Z1116 u24 24),Z6858,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z2243,Z3491,(R (R Z5142 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5454 u32 32) u86 86) u96 96) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1322,(R (R Z6945 u16 16) u80 80),Z1322,Z1322⟩,(R u45 Z2298 45),Z3572⟩,⟨⟨Z261,Z6060,Z261,Z261⟩,⟨(R u62 (R u29 Z1509 29) 62),Z7345,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2511 113),Z3847⟩,⟨⟨Z518,(R (R Z6346 u16 16) u80 80),Z518,Z518⟩,⟨(R Z1920 u103 103),(R (R Z7484 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u63 Z2802 63),(R Z4347 u86 86)⟩,⟨⟨Z722,(R (R Z6749 u16 16) u80 80),Z722,Z722⟩,Z2166,(R u63 (R (R Z3235 u47 47) u61 61) 63),(R (R (R Z4773 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5598 u32 32) u96 96) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1362,(R (R Z7071 u16 16) u80 80),Z1362,Z1362⟩,(R u109 Z2328 109),Z3649⟩,⟨⟨Z321,Z6192,Z321,Z321⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7412 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2528 49),Z3880⟩,⟨⟨Z556,Z6436,Z556,Z556⟩,⟨Z1969,Z7749,Z1969,Z1969⟩,(R u49 Z2907 49),Z4434⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6785 u16 16) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2197,Z3357,(R (R (R Z4852 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5720 u32 32) u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1437 u20 20) u60 60),Z7180,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2362 109),Z3718⟩,⟨⟨Z429,Z6264,Z429,Z429⟩,⟨(R u39 Z1770 39),(R (R Z7445 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u49 Z2588 49),(R (R Z4078 u32 32) u96 96)⟩,⟨⟨Z585,Z6564,Z585,Z585⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z7803 u116 116),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,(R u63 Z3016 63),(R (R Z4529 u32 32) u96 96)⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z6841,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,Z2229,Z3454,(R (R Z5005 u32 32) u96 96)⟩⟩,⟨⟨⟨Z159,Z5980,Z159,Z159⟩,⟨(R u93 Z1487 93),(R Z7259 u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2475,Z3765⟩,⟨⟨Z497,(R (R Z6316 u16 16) u80 80),Z497,Z497⟩,⟨Z1828,(R (R (R Z7462 u16 16) u80 80) u116 116),Z1828,Z1828⟩,(R u49 Z2682 49),Z4156⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6640,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z2107,(R u124 Z3094 124),Z4600⟩,⟨⟨Z1167,Z6864,Z1167,Z1167⟩,Z2249,Z3498,(R (R (R Z5211 u32 32) u86 86) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5247 u32 32) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u93 Z1281 93),(R (R Z6902 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2269,Z3506⟩,⟨⟨(R Z167 u20 20),Z6004,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1493 93),(R Z7278 u116 116),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2486 u80 80),Z3774⟩,⟨⟨Z503,(R (R Z6324 u16 16) u80 80),Z503,Z503⟩,⟨Z1834,(R (R Z7467 u16 16) u80 80),Z1834,Z1834⟩,(R u62 Z2742 62),(R (R Z4211 u32 32) u96 96)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6668 u116 116),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z2133,(R u124 (R Z3103 u116 116) 124),(R Z4733 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5510 u32 32) u87 87) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1330,(R Z7003 u116 116),Z1330,Z1330⟩,(R u109 Z2314 109),Z3585⟩,⟨⟨Z291,Z6108,Z291,Z291⟩,⟨(R u29 Z1565 29),(R Z7364 u116 116),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2516 113),Z3857⟩,⟨⟨Z539,Z6376,Z539,Z539⟩,⟨Z1941,Z7613,Z1941,Z1941⟩,(R (R (R Z2839 u87 87) u103 103) u127 127),(R (R (R Z4378 u32 32) u87 87) u96 96)⟩,⟨⟨(R Z771 u80 80),(R (R Z6764 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,Z2176,Z3318,(R (R Z4804 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1383,(R (R (R Z7076 u16 16) u80 80) u116 116),Z1383,Z1383⟩,(R u45 Z2333 45),Z3680⟩,⟨⟨(R (R (R Z351 u72 72) u87 87) u103 103),(R Z6212 u116 116),(R (R (R Z351 u72 72) u87 87) u103 103),(R (R (R Z351 u72 72) u87 87) u103 103)⟩,⟨Z1735,(R (R Z7420 u16 16) u80 80),Z1735,Z1735⟩,(R u113 Z2553 113),Z3885⟩,⟨⟨Z563,Z6504,Z563,Z563⟩,⟨(R u39 Z1978 39),(R Z7770 u116 116),(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z2946,(R (R Z4471 u32 32) u96 96)⟩,⟨⟨(R u84 Z924 84),(R (R Z6791 u16 16) u80 80),(R u84 Z924 84),(R u84 Z924 84)⟩,Z2209,Z3393,Z4924⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5890,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z7193 u16 16) u80 80),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,Z2435,Z3735⟩,⟨⟨Z459,Z6288,Z459,Z459⟩,⟨(R Z1815 u100 100),(R (R Z7451 u16 16) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2613 113),Z4088⟩,⟨⟨Z595,Z6584,Z595,Z595⟩,⟨(R u39 Z2035 39),(R Z7819 u116 116),(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u124 Z3033 124),(R (R Z4534 u32 32) u96 96)⟩,⟨⟨(R (R u84 Z1039 84) u116 116),Z6849,(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,Z2236,Z3462,(R (R (R Z5104 u32 32) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5261 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1307,(R (R Z6935 u16 16) u80 80),Z1307,Z1307⟩,Z2275,Z3533⟩,⟨⟨Z194,Z6020,Z194,Z194⟩,⟨(R u93 Z1498 93),(R (R Z7298 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2496 49),Z3799⟩,⟨⟨Z508,(R (R Z6336 u16 16) u80 80),Z508,Z508⟩,⟨Z1838,(R (R Z7473 u16 16) u80 80),Z1838,Z1838⟩,(R u62 Z2754 62),Z4218⟩,⟨⟨(R Z694 u16 16),Z6704,(R Z694 u16 16),(R Z694 u16 16)⟩,Z2151,(R u62 Z3169 62),(R Z4744 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5533 u32 32) u87 87) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1354,(R (R Z7038 u16 16) u80 80),Z1354,Z1354⟩,(R u109 Z2318 109),Z3613⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z6144,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z7383 u116 116),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u113 Z2521 113),Z3873⟩,⟨⟨Z545,Z6408,Z545,Z545⟩,⟨Z1951,(R Z7706 u116 116),Z1951,Z1951⟩,(R u120 Z2880 120),(R Z4386 u87 87)⟩,⟨⟨Z776,Z6771,Z776,Z776⟩,Z2180,Z3328,(R (R Z4819 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5674,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1407,(R (R Z7080 u16 16) u80 80),Z1407,Z1407⟩,(R u62 (R u45 Z2337 45) 62),Z3703⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z6234 u16 16) u80 80),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1756,(R (R Z7435 u16 16) u80 80),Z1756,Z1756⟩,(R u113 Z2558 113),(R (R (R Z4007 u32 32) u72 72) u96 96)⟩,⟨⟨Z568,Z6524,Z568,Z568⟩,⟨(R u39 Z1989 39),(R Z7776 u116 116),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R Z2970 u60 60),(R (R (R Z4516 u32 32) u96 96) u100 100)⟩,⟨⟨(R Z960 u20 20),Z6813,(R Z960 u20 20),(R Z960 u20 20)⟩,Z2217,Z3410,Z4979⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5956,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1471 29),(R (R Z7197 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R (R Z2459 u16 16) u47 47),Z3756⟩,⟨⟨Z475,(R (R Z6306 u16 16) u80 80),Z475,Z475⟩,⟨Z1821,(R (R (R Z7455 u16 16) u80 80) u116 116),Z1821,Z1821⟩,(R u113 Z2617 113),(R Z4134 u87 87)⟩,⟨⟨Z611,Z6600,Z611,Z611⟩,Z2045,(R u124 Z3081 124),(R Z4556 u100 100)⟩,⟨⟨Z1102,Z6855,Z1102,Z1102⟩,Z2240,Z3467,(R (R (R Z5138 u32 32) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5420 u32 32) u86 86) u87 87) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1316,(R (R Z6939 u16 16) u80 80),Z1316,Z1316⟩,(R u124 Z2284 124),Z3542⟩,⟨⟨Z244,(R (R Z6042 u16 16) u80 80),Z244,Z244⟩,⟨(R u29 Z1506 29),(R (R Z7305 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2508 113),Z3830⟩,⟨⟨Z512,(R (R Z6342 u16 16) u80 80),Z512,Z512⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z7478 u16 16) u80 80) u116 116),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R (R Z2785 u86 86) u126 126),(R (R (R Z4327 u32 32) u86 86) u96 96)⟩,⟨⟨(R Z719 u80 80),Z6724,(R Z719 u80 80),(R Z719 u80 80)⟩,Z2159,(R u63 Z3216 63),(R Z4759 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5545 u87 87) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1358,Z7061,Z1358,Z1358⟩,(R u109 Z2322 109),Z3637⟩,⟨⟨(R u39 Z309 39),(R (R Z6176 u16 16) u80 80),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7403 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2525 49),Z3877⟩,⟨⟨Z550,Z6424,Z550,Z550⟩,⟨Z1962,Z7746,Z1962,Z1962⟩,(R u120 (R Z2887 u116 116) 120),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6782 u16 16) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2185,Z3337,(R (R (R Z4838 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5712 u32 32) u96 96) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1411,Z7154,Z1411,Z1411⟩,(R u109 Z2357 109),Z3710⟩,⟨⟨Z406,Z6252,Z406,Z406⟩,⟨(R Z1762 u100 100),(R (R Z7442 u16 16) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u49 Z2578 49),(R Z4016 u72 72)⟩,⟨⟨Z579,Z6544,Z579,Z579⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z7786 u116 116),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R Z2997 u126 126),(R (R Z4526 u32 32) u96 96)⟩,⟨⟨(R Z988 u87 87),(R Z6833 u116 116),(R Z988 u87 87),(R Z988 u87 87)⟩,Z2223,Z3434,Z4995⟩⟩,⟨⟨⟨Z148,(R (R Z5970 u16 16) u80 80),Z148,Z148⟩,⟨(R u93 Z1484 93),Z7250,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2469,Z3761⟩,⟨⟨Z489,(R (R Z6312 u16 16) u80 80),Z489,Z489⟩,⟨Z1825,(R (R Z7459 u16 16) u80 80),Z1825,Z1825⟩,(R (R Z2652 u20 20) u60 60),(R (R Z4148 u32 32) u96 96)⟩,⟨⟨(R Z616 u80 80),Z6624,(R Z616 u80 80),(R Z616 u80 80)⟩,Z2083,(R u124 Z3088 124),Z4594⟩,⟨⟨(R Z1117 u24 24),Z6861,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z2244,Z3493,(R (R Z5143 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5455 u32 32) u86 86) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1323,Z6992,Z1323,Z1323⟩,(R u45 Z2299 45),Z3574⟩,⟨⟨Z262,Z6068,Z262,Z262⟩,⟨(R u62 (R u29 Z1510 29) 62),Z7353,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2512 113),Z3849⟩,⟨⟨Z519,(R (R Z6348 u16 16) u80 80),Z519,Z519⟩,⟨Z1924,(R (R Z7486 u16 16) u80 80),Z1924,Z1924⟩,(R u39 Z2803 39),(R Z4350 u86 86)⟩,⟨⟨Z724,Z6755,Z724,Z724⟩,Z2170,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z4774 u72 72) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5599 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1368,(R (R Z7072 u16 16) u80 80),Z1368,Z1368⟩,Z2329,Z3653⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z6196,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7413 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2529 49),Z3881⟩,⟨⟨Z557,Z6440,Z557,Z557⟩,⟨Z1971,Z7750,Z1971,Z1971⟩,(R Z2916 u61 61),Z4442⟩,⟨⟨Z883,(R (R Z6786 u16 16) u80 80),Z883,Z883⟩,Z2198,Z3359,(R (R (R Z4853 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5732 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u124 Z1443 124),(R (R Z7188 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2364 109),Z3719⟩,⟨⟨(R u65 Z434 65),Z6268,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1789,(R (R Z7446 u16 16) u80 80),Z1789,Z1789⟩,(R u49 Z2589 49),(R (R Z4079 u32 32) u96 96)⟩,⟨⟨(R Z586 u16 16),Z6568,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z2030,(R Z7806 u116 116),Z2030,Z2030⟩,(R u63 Z3018 63),(R (R Z4530 u32 32) u96 96)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R Z6842 u116 116),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,Z2230,Z3455,(R (R Z5006 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5988,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u93 Z1488 93),(R Z7266 u116 116),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2478,Z3767⟩,⟨⟨Z498,(R (R Z6318 u16 16) u80 80),Z498,Z498⟩,⟨Z1830,(R (R Z7463 u16 16) u80 80),Z1830,Z1830⟩,(R u49 Z2688 49),(R Z4194 u86 86)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6644,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R u109 Z2110 109),(R u124 Z3097 124),Z4602⟩,⟨⟨(R Z1169 u24 24),(R Z6869 u116 116),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2253,Z3500,(R (R (R Z5224 u32 32) u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5249,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1286 93),(R (R Z6917 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u124 Z2271 124),Z3527⟩,⟨⟨(R u84 Z175 84),(R Z6008 u116 116),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1494 93),(R (R Z7294 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R Z2487 u80 80),Z3793⟩,⟨⟨Z504,(R (R (R Z6328 u16 16) u80 80) u116 116),Z504,Z504⟩,⟨Z1835,(R (R (R Z7468 u16 16) u80 80) u116 116),Z1835,Z1835⟩,(R u62 Z2743 62),(R (R Z4212 u32 32) u96 96)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6680,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z2136,(R u124 (R Z3104 u116 116) 124),(R (R Z4737 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5511 u87 87) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1345,(R Z7016 u116 116),Z1345,Z1345⟩,(R u109 Z2315 109),Z3589⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z6112 u16 16) u80 80),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z7371 u116 116),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,(R u113 Z2517 113),Z3861⟩,⟨⟨Z541,Z6388,Z541,Z541⟩,⟨Z1943,(R Z7618 u116 116),Z1943,Z1943⟩,(R u120 (R u88 Z2870 88) 120),(R (R (R Z4379 u32 32) u87 87) u96 96)⟩,⟨⟨(R Z772 u80 80),Z6766,(R Z772 u80 80),(R Z772 u80 80)⟩,Z2177,Z3319,(R (R (R (R Z4815 u32 32) u72 72) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5653 u32 32) u96 96) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1386,(R (R Z7077 u16 16) u80 80),Z1386,Z1386⟩,(R u45 Z2334 45),Z3682⟩,⟨⟨Z354,Z6220,Z354,Z354⟩,⟨Z1736,(R (R Z7421 u16 16) u80 80),Z1736,Z1736⟩,(R u113 Z2554 113),(R (R Z3993 u72 72) u87 87)⟩,⟨⟨Z564,Z6508,Z564,Z564⟩,⟨(R u39 Z1983 39),Z7773,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u62 Z2953 62),(R (R Z4472 u32 32) u96 96)⟩,⟨⟨(R Z934 u86 86),Z6801,(R Z934 u86 86),(R Z934 u86 86)⟩,(R Z2210 u47 47),Z3394,(R (R Z4926 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5902,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u124 Z1455 124),(R (R Z7194 u16 16) u80 80),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R Z2456 u47 47),Z3737⟩,⟨⟨Z460,(R (R Z6294 u16 16) u80 80),Z460,Z460⟩,⟨(R Z1817 u103 103),(R (R Z7452 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2614 113),Z4099⟩,⟨⟨Z600,Z6588,Z600,Z600⟩,⟨(R u39 Z2037 39),Z7823,(R u39 Z2037 39),(R u39 Z2037 39)⟩,(R u124 Z3035 124),(R (R Z4535 u32 32) u96 96)⟩,⟨⟨(R u29 Z1044 29),(R Z6850 u116 116),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2237,Z3463,Z5118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5262 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1309,(R (R Z6936 u16 16) u80 80),Z1309,Z1309⟩,(R u124 Z2278 124),Z3536⟩,⟨⟨(R u1 Z195 1),Z6024,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1499 93),(R (R Z7300 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2505 49),Z3800⟩,⟨⟨Z509,(R (R Z6337 u16 16) u80 80),Z509,Z509⟩,⟨Z1840,(R (R (R Z7474 u16 16) u80 80) u116 116),Z1840,Z1840⟩,(R Z2757 u56 56),Z4231⟩,⟨⟨(R Z695 u16 16),(R (R Z6716 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,Z2156,(R u62 (R Z3181 u61 61) 62),(R (R Z4754 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5535 u32 32) u87 87) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1355,Z7042,Z1355,Z1355⟩,(R u109 Z2319 109),Z3620⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z6164,(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨(R u93 Z1591 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2522,Z3874⟩,⟨⟨Z546,Z6412,Z546,Z546⟩,⟨Z1954,Z7734,Z1954,Z1954⟩,(R u120 (R u88 Z2881 88) 120),(R Z4402 u87 87)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6773 u116 116),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2182,Z3331,(R (R (R Z4827 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5708 u32 32) u96 96) u100 100),Z88,Z88⟩,⟨Z1408,Z7130,Z1408,Z1408⟩,(R u45 Z2338 45),Z3704⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z6236 u16 16) u80 80),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1759 u100 100),(R (R Z7436 u16 16) u80 80),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2575,(R (R (R Z4008 u32 32) u72 72) u96 96)⟩,⟨⟨Z569,Z6528,Z569,Z569⟩,⟨(R u39 Z1993 39),Z7777,(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u124 Z2975 124),(R (R Z4518 u32 32) u96 96)⟩,⟨⟨Z962,Z6829,Z962,Z962⟩,Z2219,Z3417,(R Z4981 u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5960,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1475 29),(R (R Z7199 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R (R Z2460 u16 16) u47 47),Z3758⟩,⟨⟨Z478,(R (R Z6308 u16 16) u80 80),Z478,Z478⟩,⟨Z1822,(R (R Z7456 u16 16) u80 80),Z1822,Z1822⟩,(R Z2626 u116 116),(R Z4135 u87 87)⟩,⟨⟨(R Z612 u80 80),Z6604,(R Z612 u80 80),(R Z612 u80 80)⟩,Z2048,(R u124 Z3082 124),(R Z4562 u100 100)⟩,⟨⟨Z1113,Z6856,Z1113,Z1113⟩,Z2241,Z3488,(R (R Z5139 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5432 u32 32) u86 86) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1317,(R (R (R Z6940 u16 16) u80 80) u116 116),Z1317,Z1317⟩,(R u124 Z2287 124),Z3563⟩,⟨⟨Z247,(R (R Z6044 u16 16) u80 80),Z247,Z247⟩,⟨(R u62 (R u29 Z1507 29) 62),Z7323,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u113 Z2509 113),Z3837⟩,⟨⟨Z513,(R (R Z6344 u16 16) u80 80),Z513,Z513⟩,⟨(R u109 Z1905 109),(R (R Z7480 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2787,(R (R Z4330 u86 86) u100 100)⟩,⟨⟨(R Z720 u80 80),(R Z6725 u116 116),(R Z720 u80 80),(R Z720 u80 80)⟩,Z2161,(R u63 (R (R Z3232 u47 47) u61 61) 63),(R Z4761 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5588 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1359,(R (R Z7068 u16 16) u80 80),Z1359,Z1359⟩,(R u109 Z2323 109),Z3639⟩,⟨⟨(R u39 Z310 39),Z6180,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7408 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2526 49),Z3878⟩,⟨⟨Z551,(R Z6428 u116 116),Z551,Z551⟩,⟨Z1963,Z7747,Z1963,Z1963⟩,(R u49 Z2895 49),(R Z4430 u100 100)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6783 u16 16) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2187,Z3351,(R (R (R (R Z4849 u32 32) u72 72) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5718 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1413,(R Z7158 u116 116),Z1413,Z1413⟩,(R u109 Z2359 109),Z3715⟩,⟨⟨(R u1 Z408 1),Z6256,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1763,(R (R Z7443 u16 16) u80 80),Z1763,Z1763⟩,(R u49 Z2579 49),(R Z4027 u72 72)⟩,⟨⟨Z580,(R Z6548 u116 116),Z580,Z580⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z7797 u116 116),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,Z2999,(R (R Z4527 u32 32) u96 96)⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z6839,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,Z2224,Z3451,(R (R (R Z5002 u32 32) u96 96) u100 100)⟩⟩,⟨⟨⟨Z150,(R (R Z5972 u16 16) u80 80),Z150,Z150⟩,⟨(R u93 Z1485 93),Z7257,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2472,Z3762⟩,⟨⟨Z491,(R (R Z6313 u16 16) u80 80),Z491,Z491⟩,⟨Z1826,(R (R Z7460 u16 16) u80 80),Z1826,Z1826⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z4151 u100 100)⟩,⟨⟨(R Z617 u80 80),(R Z6632 u116 116),(R Z617 u80 80),(R Z617 u80 80)⟩,(R u45 Z2084 45),(R u124 Z3090 124),Z4596⟩,⟨⟨(R Z1119 u24 24),Z6862,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2246,Z3495,Z5158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5457 u32 32) u86 86) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1325,Z6994,Z1325,Z1325⟩,(R u45 Z2306 45),Z3575⟩,⟨⟨Z263,Z6092,Z263,Z263⟩,⟨(R u93 Z1532 93),Z7354,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2513 113),Z3850⟩,⟨⟨Z522,Z6360,Z522,Z522⟩,⟨Z1936,(R (R Z7488 u16 16) u80 80),Z1936,Z1936⟩,(R u63 (R u39 Z2804 39) 63),(R Z4352 u86 86)⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z6756,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,Z2171,Z3264,(R (R (R Z4799 u72 72) u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5603 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1369,(R (R Z7073 u16 16) u80 80),Z1369,Z1369⟩,(R u45 Z2330 45),Z3656⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z6200,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7414 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2530 49),Z3882⟩,⟨⟨Z560,Z6444,Z560,Z560⟩,⟨Z1972,(R Z7754 u116 116),Z1972,Z1972⟩,(R u113 Z2927 113),Z4447⟩,⟨⟨(R Z906 u20 20),(R (R (R Z6787 u16 16) u80 80) u116 116),(R Z906 u20 20),(R Z906 u20 20)⟩,Z2199,Z3384,(R (R (R Z4854 u32 32) u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5733 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z7189 u16 16) u80 80),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u109 Z2409 109),Z3722⟩,⟨⟨(R u65 Z441 65),(R Z6272 u116 116),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R (R Z7447 u16 16) u80 80) u116 116),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,(R u49 Z2590 49),(R (R Z4080 u32 32) u96 96)⟩,⟨⟨(R Z587 u16 16),Z6572,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u39 Z2031 39),(R Z7807 u116 116),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R Z3023 u60 60),(R (R Z4531 u32 32) u96 96)⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z6843,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,Z2231,Z3456,(R (R Z5007 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5992,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1489 93),Z7267,(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2482,Z3769⟩,⟨⟨Z499,(R (R Z6320 u16 16) u80 80),Z499,Z499⟩,⟨Z1831,(R (R Z7464 u16 16) u80 80),Z1831,Z1831⟩,(R u113 Z2719 113),(R Z4198 u87 87)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6648,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,(R u109 Z2115 109),(R u124 (R Z3099 u116 116) 124),Z4604⟩,⟨⟨(R Z1172 u24 24),(R Z6872 u116 116),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2255,Z3501,(R Z5229 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18164 ok18164)
