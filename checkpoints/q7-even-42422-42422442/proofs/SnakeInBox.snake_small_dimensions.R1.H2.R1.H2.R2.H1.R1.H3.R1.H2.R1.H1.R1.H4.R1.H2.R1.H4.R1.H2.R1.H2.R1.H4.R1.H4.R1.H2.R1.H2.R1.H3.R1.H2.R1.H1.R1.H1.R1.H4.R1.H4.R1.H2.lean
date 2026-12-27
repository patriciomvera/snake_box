import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s27691 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277173) (lf 57349) (lf 57349)) (node (lf 8781505959783715651750) (lf 14227767374) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579145) (lf 1071965570347876360) (lf 132505178579145) (lf 132505178579145)) (lf 16175194345)) (node (node (lf 24740152582155) (lf 16644595832) (lf 24740152582155) (lf 24740152582155)) (node (lf 35737953558581) (lf 7822239236948668891180) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 8781541969884674048014) (lf 680011) (lf 680011)) (lf 16712130803)) (node (node (lf 1499271) (lf 711647911196475408) (lf 1499271) (lf 1499271)) (node (lf 1581247) (lf 9150485886046581620800) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 9076689888258703278118) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 15637815461) (lf 11543363628) (lf 15637815461) (lf 15637815461)) (node (lf 127557309112518) (lf 1062939682415673380) (lf 127557309112518) (lf 127557309112518)) (node (lf 16040960235) (lf 9002947965552190685254) (lf 16040960235) (lf 16040960235)) (lf 3506497))) (node (node (node (lf 1335435) (lf 3506557) (lf 1335435) (lf 1335435)) (node (lf 16174686381) (lf 136354475212896) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 882802293383659532) (lf 14430134419) (lf 14430134419)) (lf 8892402629997261095088)) (node (node (lf 918828891648401546) (lf 819754099167117364) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 417835) (lf 9150593961442522431532) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 108863462883348) (lf 6241820749) (lf 6241820749)) (lf 8121147497)) (node (node (lf 1288081172555055118) (lf 7822230214356251344912) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 117111747322053) (lf 918844280381472840) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 1044942877501489220) (lf 15906676933) (lf 15906676933)) (lf 3178765)) (node (node (lf 15772016811) (lf 131953073193006) (lf 15772016811) (lf 15772016811)) (node (lf 100344237589254090412032012) (lf 114359611818040) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 110016824868412175078228012) (lf 3490125))) (node (node (node (lf 13221601413) (lf 12080930868) (lf 13221601413) (lf 13221601413)) (node (lf 16308920467) (lf 7379562407478526738462) (lf 16308920467) (lf 16308920467)) (node (lf 134155184283844) (lf 7674584203072756809742) (lf 134155184283844) (lf 134155184283844)) (lf 68727329300533)) (node (node (lf 783713206245908614) (lf 1117009268907638868) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8389140541) (lf 9150666020136072118318) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 1107982276363206692) (lf 1843423) (lf 1843423)) (lf 14020088513050675347548)) (node (node (lf 1368227) (lf 918813494055895056) (lf 1368227) (lf 1368227)) (node (lf 118210990497927) (lf 1080981565829988430) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 1062977067220303976) (lf 16040927463) (lf 16040927463)) (lf 3326245)) (node (node (lf 103915728511141) (lf 112162400469046) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707800064226900869260) (lf 96766418583560) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8855504637150434525356) (lf 3391835))) (node (node (node (lf 40133315338247) (lf 1597518) (lf 40133315338247) (lf 40133315338247)) (node (lf 134153036538020) (lf 1080950779504345118) (lf 134153036538020) (lf 134153036538020)) (node (lf 8120967255) (lf 1062946278613024782) (lf 8120967255) (lf 8120967255)) (lf 134705544077493)) (node (node (lf 14026940557) (lf 100065222246416) (lf 14026940557) (lf 14026940557)) (node (lf 4228243487) (lf 9150593965840568942644) (lf 4228243487) (lf 4228243487)) (node (lf 106994141370981130044981282) (lf 936845490657034278) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2072769)) (node (node (lf 1368103) (lf 105563719991326) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 11812429832) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860044872) (lf 1071984262045827128) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3359031)) (node (node (lf 34637770711055) (lf 138551351017536) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434573) (lf 127555160834056) (lf 62127843434573) (lf 62127843434573)) (lf 16040943791) (lf 3309929)))) (node (node (node (node (lf 548871) (lf 3252619) (lf 548871) (lf 548871)) (node (lf 8781505959233624260750) (lf 16643981390) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1080987069898653896) (lf 1062963868517138440) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16175194289)) (node (node (lf 9887797105876965343236) (lf 774708756708950046) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1405189058262908980) (lf 7822284272944942678060) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1810635) (lf 9002947934765865107470) (lf 1810635) (lf 1810635)) (lf 16712130743)) (node (node (lf 14429905043) (lf 6641602564839673528336) (lf 14429905043) (lf 14429905043)) (node (lf 581699) (lf 9298077853035035983936) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 9002947947960004640806) (lf 7047258149) (lf 7047258149)) (lf 3350935)) (node (node (lf 15570616484) (lf 131952938975276) (lf 15570616484) (lf 15570616484)) (node (lf 7181295691) (lf 1062940781927301158) (lf 7181295691) (lf 7181295691)) (node (lf 16040943787) (lf 9076861042636729712710) (lf 16040943787) (lf 16040943787)) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 9664225296) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174817457) (lf 138555109113976) (lf 16174817457) (lf 16174817457)) (node (lf 5704933445) (lf 936825693676175372) (lf 5704933445) (lf 5704933445)) (lf 16577896691)) (node (node (lf 25840603766799) (lf 1135006073083625524) (lf 25840603766799) (lf 25840603766799)) (node (lf 1548459) (lf 9150404811357684154414) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 130853695766548) (lf 15101305037) (lf 15101305037)) (lf 66528306077753)) (node (node (lf 1302671) (lf 7527091316375616405520) (lf 1302671) (lf 1302671)) (node (lf 117111478853765) (lf 9150548940839411433544) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 1107993272284790852) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195157)) (node (node (lf 59926403964965) (lf 105565196386356) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 1062957274601717828) (lf 112713566560397) (lf 112713566560397)) (lf 139104127639725) (lf 3440975))) (node (node (node (lf 1006706695) (lf 12214362166) (lf 1006706695) (lf 1006706695)) (node (lf 64324987412517) (lf 9150449838557864919070) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164807) (lf 7231871352502177021966) (lf 135804116164807) (lf 135804116164807)) (lf 136905641320629)) (node (node (lf 44531361898509) (lf 1117010368419266646) (lf 44531361898509) (lf 44531361898509)) (node (lf 12953559221) (lf 7379562419573154644020) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 8707745998485074772004) (lf 1843297) (lf 1843297)) (lf 114852565098911132447113276)) (node (node (lf 10773132750418740527108) (lf 1080943082922950672) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486466154191170060422) (lf 1117024657037197390) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 1108015262517346412) (lf 16577847527) (lf 16577847527)) (lf 3326247)) (node (node (lf 130304812916909) (lf 123157516910646) (lf 130304812916909) (lf 130304812916909)) (node (lf 61028331806791) (lf 96766552817672) (lf 61028331806791) (lf 61028331806791)) (lf 1957999) (lf 3408225))) (node (node (node (lf 1188989884648439812) (lf 14362632278) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 65424767508519) (lf 8855446048566051340318) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120868937) (lf 882783596854050830) (lf 8120868937) (lf 8120868937)) (lf 9150688575524852891828)) (node (node (lf 1466515) (lf 9664315408) (lf 1466515) (lf 1466515)) (node (lf 12819292319) (lf 8265006136212335362102) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 891803990382542886) (lf 1876163) (lf 1876163)) (lf 1974497)) (node (node (lf 10847144907794593103878) (lf 116558836432926) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 129752774836232) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 7674737355146901635140) (lf 15638257865) (lf 15638257865)) (lf 3178809)) (node (node (lf 11142328850567594852366) (lf 117661166649416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535523123217) (lf 107756703383560) (lf 44535523123217) (lf 44535523123217)) (lf 62129856946281) (lf 3244397)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 132503030849709) (lf 131955623329876) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080987069898621072) (lf 1099008059235991560) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 132507057856689)) (node (node (lf 112711552835723) (lf 918828892922937388) (lf 112711552835723) (lf 112711552835723)) (node (lf 499763) (lf 9150449846254446313516) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 9076861011850404134926) (lf 1728715) (lf 1728715)) (lf 16577880247)) (node (node (lf 963870386419810438) (lf 8855211853688846254096) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 1630403) (lf 1080969471202017344) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 108863462883384) (lf 7852564549) (lf 7852564549)) (lf 3514795)) (node (node (lf 3154485291) (lf 100067235512366) (lf 3154485291) (lf 3154485291)) (node (lf 1053954476615417994) (lf 107763951951940) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129722712109) (lf 9076861048134287851600) (lf 62129722712109) (lf 62129722712109)) (lf 3342661))) (node (node (node (lf 2483101701) (lf 10603749406) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 9150359766565317345310) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 96766552866830) (lf 64327135043605) (lf 64327135043605)) (lf 16577880243)) (node (node (lf 96216999387275) (lf 954870336271843392) (lf 96216999387275) (lf 96216999387275)) (node (lf 1564827) (lf 1008901980485697582) (lf 1564827) (lf 1564827)) (node (lf 1135030266232471756) (lf 7674593222366639472676) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 16712130805)) (node (node (lf 1843359) (lf 9297978747454954586128) (lf 1843359) (lf 1843359)) (node (lf 8412634141899923931268) (lf 1117004865827618892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 1071965574777389126) (lf 7047274567) (lf 7047274567)) (lf 3440927)) (node (node (lf 11068532865973856059428) (lf 116560312827956) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912724033677) (lf 1044949473161969744) (lf 114912724033677) (lf 114912724033677)) (lf 139104396091565) (lf 3424599))) (node (node (node (lf 4764852231) (lf 13087801408) (lf 4764852231) (lf 4764852231)) (node (lf 93091568025198314593337380) (lf 7896125284738862252062) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967038151) (lf 8707610878401625505806) (lf 14967038151) (lf 14967038151)) (lf 139104933028053)) (node (node (lf 1225023080250851336) (lf 1135030262339436640) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16980091053) (lf 9150485879449511854132) (lf 16980091053) (lf 16980091053)) (node (lf 15101305041) (lf 8707800041680603316260) (lf 15101305041) (lf 15101305041)) (lf 2023663)) (node (node (lf 11611185285) (lf 9298113855443775946768) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 9298167936022699835476) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 936857579513495608) (lf 16577781927) (lf 16577781927)) (lf 3522861)) (node (node (lf 6936768500368374268044) (lf 109964048269376) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 61028197523471) (lf 891802890870751240) (lf 61028197523471) (lf 61028197523471)) (lf 62129856897071) (lf 3539297))) (node (node (node (lf 9597722763) (lf 15033720928) (lf 9597722763) (lf 9597722763)) (node (lf 11437512781245968695334) (lf 9298275992726942973982) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1549304248956272712) (lf 1107963581578018830) (lf 1549304248956272712) (lf 1549304248956272712)) (lf 66528440377399)) (node (node (lf 10182981059645083369476) (lf 131951059927056) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564831) (lf 1008906378532208694) (lf 1564831) (lf 1564831)) (node (lf 1892547) (lf 8560172046994641551398) (lf 1892547) (lf 1892547)) (lf 16980582625)) (node (node (lf 15503581351) (lf 136350046027806) (lf 15503581351) (lf 15503581351)) (node (lf 7047028745) (lf 96767426281486) (lf 7047028745) (lf 7047028745)) (node (lf 15638241481) (lf 9076689904751377694788) (lf 15638241481) (lf 15638241481)) (lf 3359035)) (node (node (lf 105015240155279) (lf 138551887888456) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192781) (lf 891820483057057800) (lf 62128917192781) (lf 62128917192781)) (lf 13577312605488510992464) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 132504104607919) (lf 131955757547606) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 639588116658765836) (lf 14430150867) (lf 14430150867)) (lf 16175145169)) (node (node (lf 112711552835717) (lf 1008900885470511148) (lf 112711552835717) (lf 112711552835717)) (node (lf 516147) (lf 8265096202707324796972) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 936838887815544852) (lf 1810525) (lf 1810525)) (lf 9150697582724241866934)) (node (node (lf 1269907) (lf 9150368766067990708240) (lf 1269907) (lf 1269907)) (node (lf 97926090784102505085681668) (lf 9150548936441364922432) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 130853695766584) (lf 16443580645) (lf 16443580645)) (lf 3211529)) (node (node (lf 11745468587) (lf 11677581358) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 129754184507500) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 9076897092324469669996) (lf 62129722466349) (lf 62129722466349)) (lf 3293511))) (node (node (node (lf 2483200005) (lf 13087637548) (lf 2483200005) (lf 2483200005)) (node (lf 12148170899) (lf 8264952079822667284510) (lf 12148170899) (lf 12148170899)) (node (lf 120960574963908) (lf 1044913185855012878) (lf 120960574963908) (lf 120960574963908)) (lf 68727329415221)) (node (node (lf 6420178585566483398790) (lf 123158389325902) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 855787295240175770) (lf 9150539919346505515054) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6376054863) (lf 936845490522816548) (lf 6376054863) (lf 6376054863)) (lf 136905708437736)) (node (node (lf 123158188507280) (lf 9150449830861283524624) (lf 123158188507280) (lf 123158188507280)) (node (lf 47834058006599) (lf 1008922871206674510) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 1062963873080770640) (lf 7449927719) (lf 7449927719)) (lf 3195173)) (node (node (lf 97318390292645) (lf 136351522422836) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 1099008061853302892) (lf 121509793800333) (lf 121509793800333)) (lf 130307497500845) (lf 3277145))) (node (node (node (lf 13355835527) (lf 13690830915) (lf 13355835527) (lf 13355835527)) (node (lf 103366241173668) (lf 9298077834343338311710) (lf 103366241173668) (lf 103366241173668)) (node (lf 6510272597) (lf 882802293517877262) (lf 6510272597) (lf 6510272597)) (lf 136905641074869)) (node (node (lf 11879456911) (lf 86871082516496) (lf 11879456911) (lf 11879456911)) (node (lf 4362592303) (lf 1116991671688085556) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 9076861023945032040484) (lf 942181) (lf 942181)) (lf 135255903944894)) (node (node (lf 15369281669) (lf 94568603549726) (lf 15369281669) (lf 15369281669)) (node (lf 7047028807) (lf 9298276029010826690656) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642341) (lf 1071971067906097208) (lf 66528037642341) (lf 66528037642341)) (lf 3522863)) (node (node (lf 8707709974640019669132) (lf 117660629778496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929432590) (lf 11811618824) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 13503516619794991923246) (lf 3342691))) (node (node (node (lf 13624270987) (lf 16107044931) (lf 13624270987) (lf 13624270987)) (node (lf 16577388723) (lf 8264952087519248678956) (lf 16577388723) (lf 16577388723)) (node (lf 761931) (lf 9076680867865308987406) (lf 761931) (lf 761931)) (lf 65427854778423)) (node (node (lf 1761427) (lf 6641539514444890226704) (lf 1761427) (lf 1761427)) (node (lf 1441187619047702584) (lf 9298276005921082507318) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 7674737338654227218470) (lf 1925283) (lf 1925283)) (lf 1135043461647171776)) (node (node (lf 8486322024707295297670) (lf 100067101294636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035269) (lf 129752774836244) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712016073) (lf 9003074065242245660740) (lf 16712016073) (lf 16712016073)) (lf 3375425)) (node (node (lf 131403384971407) (lf 123158993305676) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750363153) (lf 1098986069003108360) (lf 53331750363153) (lf 53331750363153)) (lf 1657386792527921232) (lf 3482023))))) (node (node (node (node (node (lf 90119) (lf 3309941) (lf 90119) (lf 90119)) (node (lf 8781442908838841073806) (lf 14362001486) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724066449) (lf 1098987168514752520) (lf 114912724066449) (lf 114912724066449)) (lf 132507192074449)) (node (node (lf 24740152582149) (lf 16912769148) (lf 24740152582149) (lf 24740152582149)) (node (lf 66524279136309) (lf 7379562415175108132908) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608356753915930) (lf 9076689875064563744782) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905775538391)) (node (node (lf 1761415) (lf 9150296708473952649232) (lf 1761415) (lf 1761415)) (node (lf 1581245) (lf 918839882334961728) (lf 1581245) (lf 1581245)) (node (lf 7315726437) (lf 8560226090190170095654) (lf 7315726437) (lf 7315726437)) (lf 3285391)) (node (node (lf 11812520100) (lf 116559775957036) (lf 11812520100) (lf 11812520100)) (node (lf 127557309112516) (lf 96768164585510) (lf 127557309112516) (lf 127557309112516)) (node (lf 15906726091) (lf 9076734941847163109446) (lf 15906726091) (lf 15906726091)) (lf 3522881))) (node (node (node (lf 1597579) (lf 3539325) (lf 1597579) (lf 1597579)) (node (lf 106114751766673) (lf 138553498501216) (lf 106114751766673) (lf 106114751766673)) (node (lf 16309182611) (lf 936845488912203788) (lf 16309182611) (lf 16309182611)) (lf 1990771)) (node (node (lf 918828891447050372) (lf 864790095440904244) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 94905178124558540946620442) (lf 9298167914032467279916) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369941) (lf 114361021104148) (lf 8389369941) (lf 8389369941)) (lf 66528440295481)) (node (node (lf 1288081174635470874) (lf 8855247882485865283600) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 125907840344261) (lf 1080973869248528456) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 1062957276011003972) (lf 15906676901) (lf 15906676901)) (lf 3195149)) (node (node (lf 15771984011) (lf 136351119769646) (lf 15771984011) (lf 15771984011)) (node (lf 100344827939109294114947084) (lf 129752774836280) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057873101) (lf 3539277))) (node (node (node (lf 13221798021) (lf 12080144436) (lf 13221798021) (lf 13221798021)) (node (lf 8929043885775664726162) (lf 7527136360068471586846) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1761367) (lf 8560027918612425900046) (lf 1761367) (lf 1761367)) (lf 68727329169461)) (node (node (lf 783713206178758790) (lf 1135023667417153620) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4094074925) (lf 9298276001523035996206) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 936838887815708708) (lf 1827031) (lf 1827031)) (lf 14020088513050675347516)) (node (node (lf 1400995) (lf 8855355968876922372112) (lf 1400995) (lf 1400995)) (node (lf 1035945575462789314) (lf 1117010363385823310) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577798375) (lf 1071984266475061352) (lf 16577798375) (lf 16577798375)) (lf 3162407)) (node (node (lf 97318390243469) (lf 12214452278) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 76969572139016) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298240007368015970476) (lf 3473755))) (node (node (node (lf 1188959098322862084) (lf 14228414548) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1499191) (lf 1116979577060179998) (lf 1499191) (lf 1499191)) (node (lf 8120885321) (lf 1071953477867782158) (lf 8120885321) (lf 8120885321)) (lf 9298276040563618513108)) (node (node (lf 14027202705) (lf 105562780467216) (lf 14027202705) (lf 14027202705)) (node (lf 12953575599) (lf 9298167918430513791028) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1044931881714122790) (lf 1892581) (lf 1892581)) (lf 2040049)) (node (node (lf 30239724199943) (lf 109961766567966) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120437257) (lf 108862053597192) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282196226605860028488) (lf 1071986461069115448) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3408183)) (node (node (lf 61026049777679) (lf 112163608428616) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523155985) (lf 129754184122376) (lf 44535523155985) (lf 44535523155985)) (lf 16040911023) (lf 3342697)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277175) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702701) (lf 16912449614) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229187940496) (lf 1071971067906097160) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 132507191877809)) (node (node (lf 9887797121270128132100) (lf 783715955963707422) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1405189058732695606) (lf 7896071249239915102252) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1810587) (lf 9076734911060837531662) (lf 1810587) (lf 1810587)) (lf 136905775440087)) (node (node (lf 14429708423) (lf 7084324422609508073488) (lf 14429708423) (lf 14429708423)) (node (lf 614467) (lf 954868679756595264) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 9076734924254977064998) (lf 7852630117) (lf 7852630117)) (lf 3416479)) (node (node (lf 15570698406) (lf 136350985551916) (lf 15570698406) (lf 15570698406)) (node (lf 15772262603) (lf 11811618843) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 8707908152260916215888) (lf 15772246187) (lf 15772246187)) (lf 3227973))) (node (node (node (lf 1089541) (lf 13087408144) (lf 1089541) (lf 1089541)) (node (lf 16174686353) (lf 7527046288075924013086) (lf 16174686353) (lf 16174686353)) (node (lf 7852433477) (lf 1062926485121597452) (lf 7852433477) (lf 7852433477)) (lf 16443662547)) (node (node (lf 43432789811215) (lf 954870335600754742) (lf 43432789811215) (lf 43432789811215)) (node (lf 1548443) (lf 8265042160611307880494) (lf 1548443) (lf 1548443)) (node (lf 14832804045) (lf 135251742343188) (lf 14832804045) (lf 14832804045)) (lf 8121131065)) (node (node (lf 12819095695) (lf 819734302253563920) (lf 12819095695) (lf 12819095695)) (node (lf 125908377247941) (lf 9298122893429356281928) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 936857585956028486) (lf 1892455) (lf 1892455)) (lf 3277077)) (node (node (lf 59926403964941) (lf 109963242962996) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 936857584546742342) (lf 130305886871693) (lf 130305886871693)) (lf 130307900154029) (lf 3457359))) (node (node (node (lf 2617319431) (lf 13087719478) (lf 2617319431) (lf 2617319431)) (node (lf 31339638464533) (lf 9298023791147809767454) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134471) (lf 7305658328797149446158) (lf 14430134471) (lf 14430134471)) (lf 139104664576213)) (node (node (lf 44531361898505) (lf 1135024766928781398) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953559213) (lf 8265006135112823734324) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348688) (lf 7674737337554715590692) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 16980549869)) (node (node (lf 10773348923200854310916) (lf 1116971880478785552) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035945575395639430) (lf 1135043453861691470) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1108016362028974190) (lf 16040911047) (lf 16040911047)) (lf 3375405)) (node (node (lf 130304007577741) (lf 131953610063926) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523106831) (lf 78069083783176) (lf 44535523106831) (lf 44535523106831)) (lf 62129856929871) (lf 3473761))) (node (node (node (lf 1188989885118226438) (lf 14362001475) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 11437260579666835947558) (lf 9150593953745941037086) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 8120967241) (lf 891790796243009550) (lf 8120967241) (lf 8120967241)) (lf 9298262528114529304756)) (node (node (lf 1728659) (lf 116557896908816) (lf 1728659) (lf 1728659)) (node (lf 1564855) (lf 9150449851752004452406) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 936839987327336486) (lf 1876131) (lf 1876131)) (lf 1974465)) (node (node (lf 10847144912192639614982) (lf 117658348077086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047094345) (lf 96767426265100) (lf 7047094345) (lf 7047094345)) (node (lf 16175145189) (lf 8560181070686570725444) (lf 16175145189) (lf 16175145189)) (lf 3211577)) (node (node (lf 97318524510351) (lf 123158724870216) (lf 97318524510351) (lf 97318524510351)) (node (lf 62128917192783) (lf 108856349229064) (lf 62128917192783) (lf 62128917192783)) (lf 62129856946257) (lf 3162479)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 12953460911) (lf 136353669906516) (lf 12953460911) (lf 12953460911)) (node (lf 8855446076609772716176) (lf 1108015258624950280) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16175177937)) (node (node (lf 95117487743109) (lf 918841537910636588) (lf 95117487743109) (lf 95117487743109)) (node (lf 499755) (lf 9298059827641410191404) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 9076870019049658892302) (lf 1728667) (lf 1728667)) (lf 16577781975)) (node (node (lf 1269787) (lf 9150359758868735950864) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 1116998268757852224) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 114361021104184) (lf 7852564517) (lf 7852564517)) (lf 3547567)) (node (node (lf 7181017131) (lf 105564793733166) (lf 7181017131) (lf 7181017131)) (node (lf 1679437) (lf 108863463579718) (lf 1679437) (lf 1679437)) (node (lf 62129722662957) (lf 9076897076931306881104) (lf 62129722662957) (lf 62129722662957)) (lf 3162439))) (node (node (node (lf 4630585349) (lf 13087522846) (lf 4630585349) (lf 4630585349)) (node (lf 3691405331) (lf 8264925058224903012382) (lf 3691405331) (lf 3691405331)) (node (lf 134704470319301) (lf 882783596853755918) (lf 134704470319301) (lf 134704470319301)) (lf 16309182643)) (node (node (lf 96216999387271) (lf 963880284506996808) (lf 96216999387271) (lf 96216999387271)) (node (lf 1466539) (lf 1080959575597367342) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 96768029556772) (lf 6510338135) (lf 6510338135)) (lf 136905775554793)) (node (node (lf 1581201) (lf 7379562399781945344016) (lf 1581201) (lf 1581201)) (node (lf 8412670170696942895236) (lf 8855446073854818779212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 1098987172541661254) (lf 7047274535) (lf 7047274535)) (lf 3473695)) (node (node (lf 11068532857727317475340) (lf 117659824472116) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 130306960662733) (lf 1062963871671484496) (lf 130306960662733) (lf 130306960662733)) (lf 132507057627309) (lf 3490135))) (node (node (node (lf 4765048839) (lf 13423108168) (lf 4765048839) (lf 4765048839)) (node (lf 93091568025198314593337364) (lf 8265060166213724373022) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577716439) (lf 8781397854696597929998) (lf 16577716439) (lf 16577716439)) (lf 139104933028021)) (node (node (lf 9731956877) (lf 1135030264486920288) (lf 9731956877) (lf 9731956877)) (node (lf 1135012671898681516) (lf 8265060178308352278580) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1843421) (lf 8781587017975575740452) (lf 1843421) (lf 1843421)) (lf 2023615)) (node (node (lf 15369347237) (lf 9150666003643397701648) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 9150666041026793046100) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1062958370958917688) (lf 15503777959) (lf 15503777959)) (lf 3359023)) (node (node (lf 8707709976289488486564) (lf 112163071557696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929465414) (lf 936838887815544840) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 62129856700463) (lf 3162467))) (node (node (node (lf 11476770955) (lf 15033172035) (lf 11476770955) (lf 11476770955)) (node (lf 11437512784544503578662) (lf 6715398563727063498796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1549304248956256328) (lf 7305793436785970806798) (lf 1549304248956256328) (lf 1549304248956256328)) (lf 66528440279095)) (node (node (lf 1243039680132456452) (lf 136349106503696) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1581121) (lf 1116992771199713334) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 8707745999584586399782) (lf 1892515) (lf 1892515)) (lf 16980582593)) (node (node (lf 12282290311) (lf 138549069316126) (lf 12282290311) (lf 12282290311)) (node (lf 114912455614661) (lf 936833944174329870) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803273) (lf 8560226106682844512324) (lf 136905372803273) (lf 136905372803273)) (lf 3391803)) (node (node (lf 131403519221903) (lf 13690847308) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750395921) (lf 936856480001851400) (lf 53331750395921) (lf 53331750395921)) (lf 1657386792662171752) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 132503030849681) (lf 136353804124246) (lf 132503030849681) (lf 132503030849681)) (node (lf 16309199059) (lf 792723703766220812) (lf 16309199059) (lf 16309199059)) (lf 16175145137)) (node (node (lf 774698310208405636) (lf 1008913530458210348) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 516139) (lf 9298113870836938735660) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 96768163627028) (lf 6510321749) (lf 6510321749)) (lf 2039929)) (node (node (lf 1269899) (lf 6715425569931664982032) (lf 1269899) (lf 1269899)) (node (lf 97926681079912863791333380) (lf 9298122889031309770816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 135251742343224) (lf 15638241477) (lf 15638241477)) (lf 3260681)) (node (node (lf 11611234443) (lf 116559910174766) (lf 11611234443) (lf 11611234443)) (node (lf 51132458639373) (lf 130853696135278) (lf 51132458639373) (lf 51132458639373)) (lf 68726792233005) (lf 3342663))) (node (node (node (lf 4630683653) (lf 11678277678) (lf 4630683653) (lf 4630683653)) (node (lf 16308936883) (lf 9150395795362336374814) (lf 16308936883) (lf 16308936883)) (node (lf 134155184283858) (lf 792723703900438542) (lf 134155184283858) (lf 134155184283858)) (lf 68727597867093)) (node (node (lf 711647915559436422) (lf 963886881576763476) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1548349) (lf 8855401021365870575662) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 1044931881579905060) (lf 6376054815) (lf 6376054815)) (lf 1024123)) (node (node (lf 303139) (lf 900799095546380304) (lf 303139) (lf 303139)) (node (lf 98531217785703672605851654) (lf 1080980466318344270) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798663) (lf 1071971072335528016) (lf 7986798663) (lf 7986798663)) (lf 3227941)) (node (node (lf 97318390292621) (lf 138550545711156) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 1108015258624950299) (lf 130305886822541) (lf 130305886822541)) (lf 139104127393965) (lf 3293529))) (node (node (node (lf 1368199) (lf 13691805772) (lf 1368199) (lf 1368199)) (node (lf 1098981675319574692) (lf 954849988058923038) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 5839167561) (lf 891809492772634638) (lf 5839167561) (lf 5839167561)) (lf 139104664461525)) (node (node (lf 14026940559) (lf 94567664025616) (lf 14026940559) (lf 14026940559)) (node (lf 4362592287) (lf 8265096207105371308084) (lf 4362592287) (lf 4362592287)) (node (lf 827459) (lf 96768163774502) (lf 827459) (lf 827459)) (lf 2072825)) (node (node (lf 99517413499013) (lf 95668115193886) (lf 99517413499013) (lf 99517413499013)) (node (lf 4899528713) (lf 9298276037806919712880) (lf 4899528713) (lf 4899528713)) (node (lf 66528037642313) (lf 1098992666072973368) (lf 66528037642313) (lf 66528037642313)) (lf 3375413)) (node (node (lf 8707709976289488437388) (lf 123158187999296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 107763951239176) (lf 1712209) (lf 1712209)) (lf 16175194347) (lf 3178857))) (node (node (node (lf 13624500363) (lf 16107724912) (lf 13624500363) (lf 13624500363)) (node (lf 135802505322663) (lf 9297969755648862617644) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007709) (lf 7674737325460087685134) (lf 1007709) (lf 1007709)) (lf 13798705064518622167126)) (node (node (lf 1302663) (lf 6715326490739862650896) (lf 1302663) (lf 1302663)) (node (lf 175926223028284) (lf 900825483825446976) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 8560181054193896308774) (lf 1990851) (lf 1990851)) (lf 3187075)) (node (node (lf 11879637157) (lf 105564659515436) (lf 11879637157) (lf 11879637157)) (node (lf 1044949476249747652) (lf 747687708499165220) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150666052579048063176) (lf 9076861041537218084932) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408193)) (node (node (lf 105015105872015) (lf 131955086458956) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843385361) (lf 936857579513495560) (lf 62127843385361) (lf 62127843385361)) (lf 132507192107241) (lf 3539313))))) (node (node (node (node (node (lf 155655) (lf 3162487) (lf 155655) (lf 155655)) (node (lf 8781505959783715651726) (lf 15033172046) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178579089) (lf 1107994367903711240) (lf 132505178579089) (lf 132505178579089)) (lf 132507192074417)) (node (node (lf 42334217707533) (lf 16912449603) (lf 42334217707533) (lf 42334217707533)) (node (lf 66524816023607) (lf 7527136367765052981292) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827037) (lf 8560226076996030562318) (lf 1827037) (lf 1827037)) (lf 16712130791)) (node (node (lf 1761463) (lf 9297870661063897497616) (lf 1761463) (lf 1761463)) (node (lf 1581233) (lf 8265060184905422045248) (lf 1581233) (lf 1581233)) (node (lf 7852597349) (lf 8707800042780114944038) (lf 7852597349) (lf 7852597349)) (lf 3293443)) (node (node (lf 127555161342116) (lf 117659287601196) (lf 127555161342116) (lf 127555161342116)) (node (lf 1663051) (lf 891803996086911014) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 8781695123058330501190) (lf 15906726059) (lf 15906726059)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 132503030833297) (lf 136355548954736) (lf 132503030833297) (lf 132503030833297)) (node (lf 8929188018558074372242) (lf 1062946278478807052) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7986913395)) (node (node (lf 918828891648401540) (lf 98966985883700) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1564861) (lf 9298276000423524368428) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 127555160834068) (lf 8389369933) (lf 8389369933)) (lf 8121147449)) (node (node (lf 10551960982613777399822) (lf 9150395787665754980368) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 112713432342661) (lf 1117002666804363336) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 1071964475265761348) (lf 16443547845) (lf 16443547845)) (lf 3244301)) (node (node (lf 8633859947400709554314) (lf 138550143057966) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082885) (lf 891820488761327684) (lf 114912724082885) (lf 114912724082885)) (lf 132507057873069) (lf 3359055))) (node (node (node (lf 107763146522757) (lf 13087703092) (lf 107763146522757) (lf 107763146522757)) (node (lf 1482805) (lf 7896071241543333707806) (lf 1482805) (lf 1482805)) (node (lf 7986667591) (lf 792724803412082702) (lf 7986667591) (lf 7986667591)) (lf 112434528969722038816768052)) (node (node (lf 1187857) (lf 1008923977362178134) (lf 1187857) (lf 1187857)) (node (lf 8389107765) (lf 7379517383576880857140) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 7305793448880598712356) (lf 14967038111) (lf 14967038111)) (lf 14020088513050675216444)) (node (node (lf 1466531) (lf 9150503874056812068880) (lf 1466531) (lf 1466531)) (node (lf 963880284776317062) (lf 1135024762163740750) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257863) (lf 1108013063494090856) (lf 15638257863) (lf 15638257863)) (lf 3260711)) (node (node (lf 130304007577765) (lf 116560447045686) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 1062926485121237000) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298226494919463764140) (lf 3318163))) (node (node (node (lf 9740205138888510980100) (lf 14227767363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339772796967) (lf 8855392005370522796062) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510256201) (lf 1098975075632054286) (lf 6510256201) (lf 6510256201)) (lf 9298276040563618513076)) (node (node (lf 936845489248256140) (lf 109960827043856) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1581247) (lf 7379562420672666271798) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 1071953479478394918) (lf 1925349) (lf 1925349)) (lf 2040033)) (node (node (lf 56628540203047) (lf 112160789856286) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047028805) (lf 114359611817992) (lf 7047028805) (lf 7047028805)) (node (lf 16175145191) (lf 1108015258624950328) (lf 16175145191) (lf 16175145191)) (lf 3424567)) (node (node (lf 11142112669538808283150) (lf 13422411848) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750412361) (lf 130853695766536) (lf 53331750412361) (lf 53331750412361)) (lf 1080995317913796782) (lf 3391851)))) (node (node (node (node (lf 1106053) (lf 3342711) (lf 1106053) (lf 1106053)) (node (lf 106114751783085) (lf 117661971955796) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080978823225868432) (lf 1107999865461932040) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 16175177961)) (node (node (lf 95117487743115) (lf 810737553727979550) (lf 95117487743115) (lf 95117487743115)) (node (lf 1405189058732695604) (lf 8265006130714777223212) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1827027) (lf 8781695092272004923406) (lf 1827027) (lf 1827027)) (lf 136905775308983)) (node (node (lf 14429905055) (lf 7527046280379342618640) (lf 14429905055) (lf 14429905055)) (node (lf 680003) (lf 963875879145553984) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 9076861025044543668262) (lf 7315693637) (lf 7315693637)) (lf 3449251)) (node (node (lf 15570698404) (lf 138550008840236) (lf 15570698404) (lf 15570698404)) (node (lf 13758980235) (lf 11812429880) (lf 13758980235) (lf 13758980235)) (node (lf 1071986469458493610) (lf 9003056057440805912656) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3260741))) (node (node (node (lf 872488965) (lf 810737552788455440) (lf 872488965) (lf 872488965)) (node (lf 8855301943827497320592) (lf 7822194193255813709854) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5704818709) (lf 9076861010750892507148) (lf 5704818709) (lf 5704818709)) (lf 16443662515)) (node (node (lf 43433863553039) (lf 1008913531129298998) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564851) (lf 9150485876150976970798) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 936857579513495572) (lf 16980353237) (lf 16980353237)) (lf 8121032761)) (node (node (lf 1302673) (lf 7822239221555506102288) (lf 1302673) (lf 1302673)) (node (lf 117111747289221) (lf 1008918473160114252) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 1044943977013116998) (lf 7449944167) (lf 7449944167)) (lf 3359007)) (node (node (lf 59926403915789) (lf 112162266251316) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510062301381) (lf 1044943975603830854) (lf 121510062301381) (lf 121510062301381)) (lf 132507057823949) (lf 3539279))) (node (node (node (lf 4764803079) (lf 12886237248) (lf 4764803079) (lf 4764803079)) (node (lf 64325255864357) (lf 900806792127774750) (lf 64325255864357) (lf 64325255864357)) (node (lf 16577650899) (lf 7674593210272011567118) (lf 16577650899) (lf 16577650899)) (lf 139104664576181)) (node (node (lf 44531361882121) (lf 1080987066810892384) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685058221) (lf 9298023803242437673012) (lf 12685058221) (lf 12685058221)) (node (lf 15101321425) (lf 8707755005684329529380) (lf 15101321425) (lf 15101321425)) (lf 16980549821)) (node (node (lf 10773348927598900822020) (lf 1134986279256702992) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646665) (lf 9298122900026426048596) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 891820483057057848) (lf 16040911015) (lf 16040911015)) (lf 3391789)) (node (node (lf 130304812884133) (lf 136351656640566) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197556295) (lf 96768029392904) (lf 61028197556295) (lf 61028197556295)) (lf 62129856929839) (lf 3490145))) (node (node (node (lf 1188989885118226436) (lf 14362894422) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 93696104730989123407855654) (lf 9150666011339979096094) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549291054145634376) (lf 936826793187803150) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 9298276040562678857908)) (node (node (lf 14161436819) (lf 117657408552976) (lf 14161436819) (lf 14161436819)) (node (lf 12819226783) (lf 9150485880549023481910) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 7305793449980110340134) (lf 1925351) (lf 1925351)) (lf 1843393)) (node (node (lf 12282355879) (lf 123155906297886) (lf 12282355879) (lf 12282355879)) (node (lf 5436416009) (lf 1062934733606715404) (lf 5436416009) (lf 5436416009)) (node (lf 136904835899593) (lf 8707755023276515573828) (lf 136904835899593) (lf 136904835899593)) (lf 3277113)) (node (node (lf 97318524477583) (lf 131954818023496) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412305) (lf 114354578456584) (lf 53331750412305) (lf 53331750412305)) (lf 62129856913489) (lf 3211631)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 11879702673) (lf 138552693194836) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 1108019656671526920) (lf 1728595) (lf 1728595)) (lf 16175177905)) (node (node (lf 112709673787525) (lf 94568939372588) (lf 112709673787525) (lf 112709673787525)) (node (lf 499739) (lf 9150503889449974857772) (lf 499739) (lf 499739)) (node (lf 1663131) (lf 96768029392916) (lf 1663131) (lf 1663131)) (lf 16577781943)) (node (node (lf 253979) (lf 9297933711458680799248) (lf 253979) (lf 253979)) (node (lf 1728707) (lf 8855392024062220468288) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 127555160834104) (lf 6778560549) (lf 6778560549)) (lf 3383707)) (node (node (lf 3154468875) (lf 109962840309806) (lf 3154468875) (lf 3154468875)) (node (lf 42336231399437) (lf 114361021718608) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 9076861061328427384936) (lf 68727060930637) (lf 68727060930637)) (lf 3211591))) (node (node (node (lf 2483134469) (lf 11544059948) (lf 2483134469) (lf 2483134469)) (node (lf 7717969971) (lf 8855220868584682405918) (lf 7717969971) (lf 7717969971)) (node (lf 134705007206597) (lf 891790796242714638) (lf 134705007206597) (lf 134705007206597)) (lf 1108019665060905138)) (node (node (lf 96217938911371) (lf 963882483530252364) (lf 96217938911371) (lf 96217938911371)) (node (lf 1466523) (lf 1116988373153202222) (lf 1466523) (lf 1466523)) (node (lf 6510338127) (lf 882802294994272292) (lf 6510338127) (lf 6510338127)) (lf 16712130793)) (node (node (lf 1843345) (lf 7527136352371890192400) (lf 1843345) (lf 1843345)) (node (lf 8412670172895966150788) (lf 9150666036628746534988) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986864231) (lf 1107994371796418630) (lf 7986864231) (lf 7986864231)) (lf 3490079)) (node (node (lf 11068532865973856059404) (lf 123157382692916) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306155323533) (lf 1062977065811017832) (lf 130306155323533) (lf 130306155323533)) (lf 139104127590605) (lf 3178841))) (node (node (node (lf 1171591) (lf 13422362691) (lf 1171591) (lf 1171591)) (node (lf 93091568025196665124454420) (lf 8855355976573503766558) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16577650887) (lf 9076545759876487626766) (lf 16577650887) (lf 16577650887)) (lf 136905641205973)) (node (node (lf 97316511015053) (lf 1117024662070427760) (lf 97316511015053) (lf 97316511015053)) (node (lf 1564735) (lf 1008905279020580916) (lf 1564735) (lf 1564735)) (node (lf 1843409) (lf 9002947946860493013028) (lf 1843409) (lf 1843409)) (lf 1958111)) (node (node (lf 12148056197) (lf 9298239956233342550032) (lf 12148056197) (lf 12148056197)) (node (lf 5436416071) (lf 9298276023513268551766) (lf 5436416071) (lf 5436416071)) (node (lf 1908841) (lf 1044949469739221048) (lf 1908841) (lf 1908841)) (lf 3408175)) (node (node (lf 8707655931444491223180) (lf 12885540928) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100948774286038799349235726) (lf 1062939679260966920) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 61030076637231) (lf 3195235))) (node (node (node (lf 13624254603) (lf 15033983072) (lf 13624254603) (lf 13624254603)) (node (lf 12282388647) (lf 7084360466799689891884) (lf 12282388647) (lf 12282388647)) (node (lf 778333) (lf 8560172033800502018062) (lf 778333) (lf 778333)) (lf 66528440148023)) (node (node (lf 1302675) (lf 138548129792016) (lf 1302675) (lf 1302675)) (node (lf 1441187619047702584) (lf 9150593966940080570422) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 8781532975879558823974) (lf 1990891) (lf 1990891)) (lf 16980517057)) (node (node (lf 100617059360903) (lf 95669054717996) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 1062934733740933134) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712081641) (lf 9002947964452679057476) (lf 16712081641) (lf 16712081641)) (lf 3506491)) (node (node (lf 96218744414351) (lf 116561923440716) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843418129) (lf 1044942872669356040) (lf 62127843418129) (lf 62127843418129)) (lf 1657386792662171728) (lf 3408241)))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 12953460909) (lf 138552827412566) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 7674584201973245181964) (lf 14295916691) (lf 14295916691)) (lf 132506789224625)) (node (node (lf 918813498284261508) (lf 1116999921515298860) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 516123) (lf 9298122878036193493036) (lf 516123) (lf 516123)) (node (lf 6510321741) (lf 936839987327189012) (lf 6510321741) (lf 6510321741)) (lf 66528440393833)) (node (node (lf 1302559) (lf 7084360451406527102992) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 9150593972437638709312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 891820490170613828) (lf 15638241445) (lf 15638241445)) (lf 3293449)) (node (node (lf 15772000427) (lf 117659421818926) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 134152231018612) (lf 59928551661581) (lf 59928551661581)) (lf 110016824881924623630630988) (lf 3391821))) (node (node (node (lf 4630814725) (lf 11677491246) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 8264961087021922041886) (lf 12282388627) (lf 12282388627)) (node (lf 134154714497220) (lf 7231862345302922264590) (lf 134154714497220) (lf 134154714497220)) (lf 68727597867061)) (node (node (lf 783705509597364358) (lf 1008922877850550356) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362575925) (lf 9298122879135705120814) (lf 4362575925) (lf 4362575925)) (node (lf 6375989279) (lf 1071953479344177188) (lf 6375989279) (lf 6375989279)) (lf 1007723)) (node (node (lf 319523) (lf 8855337954478412857360) (lf 319523) (lf 319523)) (node (lf 98531217821732469624815622) (lf 1117009263874179150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 1098992670099800144) (lf 7986798631) (lf 7986798631)) (lf 3260709)) (node (node (lf 130304007577771) (lf 105565330604086) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 1108015261108060268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9298240007368016167116) (lf 3342681))) (node (node (node (lf 1630343) (lf 1335374) (lf 1630343) (lf 1630343)) (node (lf 134153036538034) (lf 963857187447881758) (lf 134153036538034) (lf 134153036538034)) (node (lf 8120885333) (lf 936845489046421518) (lf 8120885333) (lf 8120885333)) (lf 139104664461493)) (node (node (lf 114910844559503) (lf 95667175669776) (lf 114910844559503) (lf 114910844559503)) (node (lf 4228309039) (lf 8265105214304626065460) (lf 4228309039) (lf 4228309039)) (node (lf 827427) (lf 882802295128490022) (lf 827427) (lf 827427)) (lf 2072817)) (node (node (lf 125906229502117) (lf 98966650126366) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 11812429947) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 1107999865461932088) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391797)) (node (node (lf 1433647) (lf 131954281152576) (lf 1433647) (lf 1433647)) (node (lf 44535523156041) (lf 108863462883336) (lf 44535523156041) (lf 44535523156041)) (lf 132507192058031) (lf 3211625))) (node (node (node (lf 7453250302387237781643) (lf 16644333688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16577388711) (lf 7084369473998944649260) (lf 16577388711) (lf 16577388711)) (node (lf 761883) (lf 8560181040999756775438) (lf 761883) (lf 761883)) (lf 13798705064518622167094)) (node (node (lf 1499295) (lf 7084261372214724771856) (lf 1499295) (lf 1499295)) (node (lf 175926223028280) (lf 7896107289032050409536) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990819) (lf 8707755006783841157158) (lf 1990819) (lf 1990819)) (lf 3195139)) (node (node (lf 15637733541) (lf 109962706092076) (lf 15637733541) (lf 15637733541)) (node (lf 114362699792580) (lf 96768030367780) (lf 114362699792580) (lf 114362699792580)) (node (lf 7449976939) (lf 8560226107782356140102) (lf 7449976939) (lf 7449976939)) (lf 3440961)) (node (node (lf 131403384938639) (lf 136353133035596) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192721) (lf 1044943972181000200) (lf 62128917192721) (lf 62128917192721)) (lf 16175194349) (lf 3359091))))) (node (node (node (node (node (lf 286727) (lf 3228023) (lf 286727) (lf 286727)) (node (lf 8781505959783715618958) (lf 16107044942) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178546321) (lf 1044949469739221000) (lf 132505178546321) (lf 132505178546321)) (lf 16175194321)) (node (node (lf 9887652990688889487364) (lf 16913031292) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 66524816023605) (lf 864785691690139692) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810643) (lf 8781587005880947834894) (lf 1810643) (lf 1810643)) (lf 16712130775)) (node (node (lf 14429708435) (lf 6420241635954756255760) (lf 14429708435) (lf 14429708435)) (node (lf 565315) (lf 8855355995265201438784) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 8781587019075087368230) (lf 7047258181) (lf 7047258181)) (lf 3318163)) (node (node (lf 127555161342116) (lf 123156845821996) (lf 127555161342116) (lf 127555161342116)) (node (lf 5302231115) (lf 936839992360697894) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 9003074066341757288518) (lf 16040943819) (lf 16040943819)) (lf 3178821))) (node (node (node (lf 1597587) (lf 10939924496) (lf 1597587) (lf 1597587)) (node (lf 12953460881) (lf 138554572243056) (lf 12953460881) (lf 12953460881)) (node (lf 1744981) (lf 1098975075497836556) (lf 1744981) (lf 1744981)) (lf 111830139851395719213236274)) (node (node (lf 1171471) (lf 954862087988478004) (lf 1171471) (lf 1171471)) (node (lf 1548467) (lf 8264961095818015064110) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 129754184122388) (lf 15101305045) (lf 15101305045)) (lf 8121131113)) (node (node (lf 10551960982613777399822) (lf 9297969740255699828752) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377215173) (lf 1135017065582280776) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 1098986073030033476) (lf 15369543845) (lf 15369543845)) (lf 3457297)) (node (node (lf 1417261) (lf 100067638165556) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 936856485035114564) (lf 130305886871749) (lf 130305886871749)) (lf 139104127639757) (lf 3408207))) (node (node (node (lf 1105927) (lf 12215148598) (lf 1105927) (lf 1105927)) (node (lf 31339638579237) (lf 8265006123018195828766) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856248672326) (lf 747675607227482126) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 136905641320661)) (node (node (lf 9346855575561) (lf 1080981571400237142) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107757) (lf 8264961099116549947444) (lf 8389107757) (lf 8389107757)) (node (lf 1826975) (lf 7674728330355460833316) (lf 1826975) (lf 1826975)) (lf 14020088513050138345532)) (node (node (lf 1351717) (lf 9298077826646756917264) (lf 1351717) (lf 1351717)) (node (lf 1035937878814244998) (lf 1080987063388209230) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 1071986465498316908) (lf 15638257831) (lf 15638257831)) (lf 3309863)) (node (node (lf 103915728511117) (lf 117659958689846) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898083468) (lf 1071933684510195720) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298240007367613317292) (lf 3375457))) (node (node (node (lf 9740205138888510980100) (lf 14228676692) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 65425170178103) (lf 9298122870339612098590) (lf 65425170178103) (lf 65425170178103)) (node (lf 8120967253) (lf 1107982274886811662) (lf 8120967253) (lf 8120967253)) (lf 9298276040563618382004)) (node (node (lf 1204243) (lf 112159850332176) (lf 1204243) (lf 1204243)) (node (lf 12819292335) (lf 7896071254737473241142) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 882796790993584166) (lf 1990885) (lf 1990885)) (lf 2040001)) (node (node (lf 10846928735012479320070) (lf 10603839518) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4899512329) (lf 127553751547912) (lf 4899512329) (lf 4899512329)) (node (lf 16712016103) (lf 1108019656671526968) (lf 16712016103) (lf 16712016103)) (lf 3506487)) (node (node (lf 11142328850567594852390) (lf 116561655005256) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843434569) (lf 134152230699016) (lf 62127843434569) (lf 62127843434569)) (lf 1974385) (lf 3457387)))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 97318524526737) (lf 123159530176596) (lf 97318524526737) (lf 97318524526737)) (node (lf 1080987069898653840) (lf 1071984262045827080) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 132507057856721)) (node (node (lf 112709673787531) (lf 107212987547678) (lf 112709673787531) (lf 112709673787531)) (node (lf 516157) (lf 8855301941074556616748) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 9076842997451894620174) (lf 1827019) (lf 1827019)) (lf 16577880279)) (node (node (lf 14429905031) (lf 774698305979777040) (lf 14429905031) (lf 14429905031)) (node (lf 1614019) (lf 1008911876090347584) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 107763951239224) (lf 7315693605) (lf 7315693605)) (lf 3482023)) (node (node (lf 1400875) (lf 98967723868206) (lf 1400875) (lf 1400875)) (node (lf 15772246155) (lf 11812167736) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 9076843033735778336848) (lf 1941613) (lf 1941613)) (lf 3293509))) (node (node (node (lf 1409359877) (lf 10940039198) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 8855211861385427648542) (lf 1466419) (lf 1466419)) (node (lf 7852433429) (lf 747675606019375118) (lf 7852433429) (lf 7852433429)) (lf 16577880275)) (node (node (lf 43433863667727) (lf 1116992771199623222) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564843) (lf 9150503890549486485550) (lf 1564843) (lf 1564843)) (node (lf 16980353229) (lf 1108015258624950292) (lf 16980353229) (lf 16980353229)) (lf 13872496543863466164280)) (node (node (lf 1581215) (lf 9150404794865009737744) (lf 1581215) (lf 1581215)) (node (lf 8412670172896167502018) (lf 1080976068271784012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986815079) (lf 1062958375522631750) (lf 7986815079) (lf 7986815079)) (lf 3408159)) (node (node (lf 11068316684945203691532) (lf 12080234548) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130306155323589) (lf 1062958374113345606) (lf 130306155323589) (lf 130306155323589)) (lf 132507057823917) (lf 3359063))) (node (node (node (lf 2617368583) (lf 12885450816) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864341) (lf 9298059819944828796958) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804653068487) (lf 8560036925811680657422) (lf 135804653068487) (lf 135804653068487)) (lf 134706483601589)) (node (node (lf 1225023080250851340) (lf 1080987068958376032) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16980091061) (lf 8265042163909842763828) (lf 16980091061) (lf 16980091061)) (node (lf 1843423) (lf 8560226089090658467876) (lf 1843423) (lf 1843423)) (lf 1139544861982818492)) (node (node (lf 12148121765) (lf 9150539902853831098384) (lf 12148121765) (lf 12148121765)) (node (lf 4899528773) (lf 9150593983432754987092) (lf 4899528773) (lf 4899528773)) (node (lf 16577781959) (lf 1062957271447273528) (lf 16577781959) (lf 16577781959)) (lf 3457325)) (node (node (lf 130303739076749) (lf 138550679928886) (lf 130303739076749) (lf 130303739076749)) (node (lf 61029271330887) (lf 882795691481792520) (lf 61029271330887) (lf 61029271330887)) (lf 62129856897103) (lf 3514795))) (node (node (node (lf 1006739467) (lf 15033172003) (lf 1006739467) (lf 1006739467)) (node (lf 11437512784544570728498) (lf 9298239963929923944478) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 1549304248285167688) (lf 1044913185855307790) (lf 1549304248285167688) (lf 1549304248285167688)) (lf 2023543)) (node (node (lf 1243039678052057092) (lf 123154966773776) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1564847) (lf 8265060179407863906358) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 7674728331454972461094) (lf 1990887) (lf 1990887)) (lf 16980582641)) (node (node (lf 11745419399) (lf 131951999451166) (lf 11745419399) (lf 11745419399)) (node (lf 57729796874249) (lf 747682759824424974) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016101) (lf 9002902928456405270596) (lf 16712016101) (lf 16712016101)) (lf 3309881)) (node (node (lf 131403519221927) (lf 136352864600136) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843434513) (lf 129749620293640) (lf 62127843434513) (lf 62127843434513)) (lf 62129722695761) (lf 3244399)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 16174686383) (lf 123159664394326) (lf 16174686383) (lf 16174686383)) (node (lf 5839167571) (lf 792711609138135052) (lf 5839167571) (lf 5839167571)) (lf 132507057660081)) (node (node (lf 112711552868493) (lf 954870334929666092) (lf 112711552868493) (lf 112711552868493)) (node (lf 1007677) (lf 9298077842039919706156) (lf 1007677) (lf 1007677)) (node (lf 999920077649821850) (lf 891802890870751252) (lf 999920077649821850) (lf 999920077649821850)) (lf 16577650871)) (node (node (lf 1302683) (lf 6715398548333900709904) (lf 1302683) (lf 1302683)) (node (lf 1613893) (lf 8855401031261475225664) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 129754184122424) (lf 15906709733) (lf 15906709733)) (lf 3178761)) (node (node (lf 7181033515) (lf 112161863598126) (lf 7181033515) (lf 7181033515)) (node (lf 44535388872717) (lf 127555161251944) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 9076870070726705397868) (lf 68727060930605) (lf 68727060930605)) (lf 3260743))) (node (node (node (lf 4630618117) (lf 11543273516) (lf 4630618117) (lf 4630618117)) (node (lf 12282405043) (lf 9150368773764572102686) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 936826793187508238) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2007157)) (node (node (lf 96217938911367) (lf 1008918479804039244) (lf 96217938911367) (lf 96217938911367)) (node (lf 1400987) (lf 8265096203806836424750) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 891809494249029668) (lf 6510338079) (lf 6510338079)) (lf 16712114409)) (node (node (lf 1843393) (lf 864770298527350800) (lf 1843393) (lf 1843393)) (node (lf 1630279) (lf 963886874261880910) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 1044949474571255888) (lf 7449927751) (lf 7449927751)) (lf 3178789)) (node (node (lf 11068532865973856010252) (lf 131953475846196) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130306960629957) (lf 1071986464089030764) (lf 130306960629957) (lf 130306960629957)) (lf 139104127590573) (lf 3211609))) (node (node (node (lf 11208351879) (lf 13423370312) (lf 11208351879) (lf 11208351879)) (node (lf 134702322573477) (lf 9150503881753393463326) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568553951430) (lf 96766553161742) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905641205941)) (node (node (lf 114908697059469) (lf 1135043458626453624) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362592311) (lf 1080962874132250676) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 9076734923155465437220) (lf 843877) (lf 843877)) (lf 1958079)) (node (node (lf 15369412773) (lf 9298275985030361579536) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453641) (lf 9150666047623862812768) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642343) (lf 1062963868517138488) (lf 66528037642343) (lf 66528037642343)) (lf 3506479)) (node (node (lf 8707709976289488486540) (lf 116561118134336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465358) (lf 891803990382395400) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13503521126143666995246) (lf 3309923))) (node (node (node (lf 11476787339) (lf 16107462768) (lf 11476787339) (lf 11476787339)) (node (lf 135801968418983) (lf 7379508371979579588652) (lf 135801968418983) (lf 135801968418983)) (node (lf 761939) (lf 8781532962685419290638) (lf 761939) (lf 761939)) (lf 65428660084791)) (node (node (lf 1499283) (lf 6420178585559972954128) (lf 1499283) (lf 1499283)) (node (lf 1441187619047702584) (lf 9298167919530025418806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 9076680881059448520742) (lf 1925315) (lf 1925315)) (lf 16712081601)) (node (node (lf 127005875364007) (lf 98967589650476) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035271) (lf 11812429844) (lf 128107132035271) (lf 128107132035271)) (node (lf 16175145161) (lf 9076734940747651481668) (lf 16175145161) (lf 16175145161)) (lf 3350935)) (node (node (lf 131403384971431) (lf 117661435084876) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192777) (lf 1062957271447273480) (lf 62128917192777) (lf 62128917192777)) (lf 1657386792662138960) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3473789) (lf 1204363) (lf 1204363)) (node (lf 11879686289) (lf 131956428636256) (lf 11879686289) (lf 11879686289)) (node (lf 16309215443) (lf 96766418944012) (lf 16309215443) (lf 16309215443)) (lf 16174948529)) (node (node (lf 7527046280383705464964) (lf 1008913530592428078) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1007679) (lf 8855446056262632734764) (lf 1007679) (lf 1007679)) (node (lf 8389402717) (lf 11811618836) (lf 8389402717) (lf 8389402717)) (lf 66528440393785)) (node (node (lf 1288063580369010702) (lf 810727102998806544) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 97926681115943859833552900) (lf 9298276011418640646208) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 936856486444400708) (lf 16443613413) (lf 16443613413)) (lf 3326217)) (node (node (lf 11745452171) (lf 123156980039726) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947140) (lf 135251742646390) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 110016382146554406048989228) (lf 3457357))) (node (node (node (lf 11074117765) (lf 13087653934) (lf 11074117765) (lf 11074117765)) (node (lf 16308953267) (lf 9150404802561591132190) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364932) (lf 7305649321597894688782) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 66528305913909)) (node (node (lf 783713206245908618) (lf 1080980471888609364) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4362575917) (lf 8855446057362144362542) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 1098975077108449316) (lf 15101321431) (lf 15101321431)) (lf 2072701)) (node (node (lf 1351843) (lf 9150485859658302554128) (lf 1351843) (lf 1351843)) (node (lf 127008023060679) (lf 1135023662652096590) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 1107999869354557520) (lf 6912794663) (lf 6912794663)) (lf 3309861)) (node (node (lf 95119232770189) (lf 109963377180726) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 1108015258960576620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298240007368016167084) (lf 3359067))) (node (node (node (lf 13356032135) (lf 639043) (lf 13356032135) (lf 13356032135)) (node (lf 134152566751396) (lf 1008893184392675358) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510272585) (lf 1044931880103510030) (lf 6510272585) (lf 6510272585)) (lf 139104664330421)) (node (node (lf 11879456909) (lf 98965710602256) (lf 11879456909) (lf 11879456909)) (node (lf 4228309023) (lf 8855446060660679245876) (lf 4228309023) (lf 4228309023)) (node (lf 843843) (lf 891809494383247398) (lf 843843) (lf 843843)) (lf 2072801)) (node (node (lf 8412526040113556504708) (lf 100066161770526) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416069) (lf 129752774959212) (lf 5436416069) (lf 5436416069)) (node (lf 13282196222757368004680) (lf 1062977062656868408) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424565)) (node (node (lf 25841409253391) (lf 136352327729216) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412365) (lf 114361021104136) (lf 53331750412365) (lf 53331750412365)) (lf 16175194287) (lf 3260777))) (node (node (node (lf 1155085) (lf 16643981379) (lf 1155085) (lf 1155085)) (node (lf 1107989974220161190) (lf 7379517379178834346028) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778315) (lf 8707754993589701623822) (lf 778315) (lf 778315)) (lf 113038991888536552793096246)) (node (node (lf 1761439) (lf 7379409277394614468624) (lf 1761439) (lf 1761439)) (node (lf 175926223011896) (lf 8855337980866691924032) (lf 175926223011896) (lf 175926223011896)) (node (lf 8929278100447367282850) (lf 8781541983078813581350) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3219847)) (node (node (lf 15637815463) (lf 112161729380396) (lf 15637815463) (lf 15637815463)) (node (lf 127556839325892) (lf 936838892849070116) (lf 127556839325892) (lf 127556839325892)) (node (lf 109412288176133265261412394) (lf 8781587036667273412678) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3473729)) (node (node (lf 7010555477762724118670) (lf 138552156323916) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556937) (lf 1062958370958917640) (lf 123709085556937) (lf 123709085556937)) (lf 132507192107217) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p27691 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15643b5c4d50ebb12a41df455994461b842dd8a8c8aaf095433d8389072a120423f829f05320334030804b0ce61d7413887610ec61c5438587f30ffe17e42ab85590d4e189c6d2475d85be0b5402680490cde1a8433a85f90fe61c543d283d90d93172433cce1f0db119de70487288ce7012c026804900120004286831b0f121bfc3db867104e21d843b287670e2a1c34388880f0f521ecc1ec84470bd211b421586ae8ce319c43398da484ab19ec1c48395090211fc23c82dd053e0a3c066806114d619dc215826704aa19e438a88170d8a09543f74679809a012400480010f4a1ebc1ec844708e21ed43db86fb0dfe1fac3c485d709ae0c6a2d0c29b051e002400180010cf1095633b826700c20e5433d8389090211fc23c82d7019a002400180010b420954286859706361e2c3808725011509560308a6b085610b414f8299051e013402486c90f62205c40e83d90e2a1c342e787af0ffa1d7c223862704a9168603080cd051e0a6414f82d708fe12041ca83890cf619dc133875d0b421f4a3aeca6b085610b402680490fe61fd438a870b0f4a1ebc3fe875d07b2111c31385cf04ab11c46d287bb0a2a1c1c12a876f05191686030839514d610ac216848108fe013400480010a1a0c6c3c4878b0dfe1c043b587b70fd20a3423885a1088e06b46fb46798e461e24045831b0a2a06c233bc3950cf60e24240847f08f20b7414f829b05320a3c066804d0092000c000867709ae143428885150cf2382c3648817103e1c5438787a50e9e0f640d885d701161fac40987209c1719e43f7c2d70fdd201e30986150c1a34da33cc29908fe12041ca83890cf619dc286850700c20e1418b80cd00fe012c02680490bf21fcc38a8679100d29ae004800108e6383418c4a53902a1e2233bc06100960134004800106361e2437f87b70cee11c2403c2df05aa0a643b087a504e20f6433785c91c161b6426084c714a519e62c78e1905be0b5c16a82990096013402487610f4a09c41ec866f0b921b6426084c714d61b9c5234677900e19e433b8da49c331c543f987d38bea17e42e78e048cf700041ca8061001219ec23383190f161c043f487250fa60e2423f8479053e0a6c14780cd0006022c70c86ab0506294426587c90e161d3440c81b10d8a14342ce4e198092013406687d31c3219ea707c7e910121e2a33dc7d3072a120423f847905ae0a7c14780cd00c2013433d826709961f1c3e487150e161ebc40c84471c1e10ac36287ee9c4320943d74df784aa37dc3d7467b8fa60e241ca847f08f203340308e170cf5387e26184c712d53866000839500c2002423383190f0e1bec3f58e1f08fe11e414c804b1c31387e1c4847f08f20b7433984cb0bae1f2c1ec8e1d8e1e1eaa70dc81b0e99386613887611c2f1c543e384ca96b736cc3e447b1853e0a3c030804d0f4a1ea438a870d102e1ec436484470856383a403c2711c2e111a33dc2dd0532012c02680490ec21e94138867b07b11fbe3f789dd0dba1b8c58f47ef8dd61b843738b5a8cf7002400085350bae1fac3f786fb0e021e1c403831b0632136422c867a8fa711e43e987150f8e368270bc7b30f9e1d9a70ac5b509fd380621683190f1a1c0c39580ee8fa711e43e9870f0f963682528c009000e000428a831b029a1fde3c787c50e7d1f4e0308395019a11e423f848107123804024804d0f4a0f642e78e050ffa1ebc14f82990fee1f4c13384471c1e10ac3138a511b49384e25783c49c23084c1658de89c1f0024000831908de38363c48e09902a1eda6d2c009000e000418d84e11b4a1e1a3e9c7f700c20e54066847908fe12041c48e01009201343d283d90b9e38143b08299009609c43e98a518a1a17e23e9c66f00c20e54066847908fe12041c48e010b9e38142e48385062e0b7c16a807f0012001c000831b0f0e1bec3e984e10cee38242c78e0b0db2130c2638a509c170f1424286d89c131fdc06685f89c0f06646ef4e0580120004283831b0abe380e3c488150fb9380614f8299009601340248009000e000423384cb06321f1c3e587870e2a1c3c37d87610f4a1ff43fb87d307b2173c6ff85f90a1a138433886270d5609c26ffc6ad0d4209c26fec117023602ea6fdc63d058a1b126d5c0ab1b5537e62c085be9bef20943ad4df5833208026f9c5430af537c60cc85b902a6074a6f7c1d10572051c11782509bdb1c3c3fb4deb8286051415c4de98332075a6f3c38d092d379616885bb0d9d371e16b8dc69bc71c3c39380ce9bc3372c17b4ddf829e0b340e84ddd8ef6376e40d875c9bb30c4c18a84969b6b36d42fc4dd791ca27946e889629bab08dc6e74dd3858227c26e8c0ab097a36c26e7c199059a0ae26e6c6bb050e18f417b86c31b9736cc3bd4dab8d760b1c2cb85f50fe61fd438a870b0f4a206436384751b55372649d80af11fd371e118826e9b8b14941994dc38e6e37064098742817f02fc00b80c08f071de417b47138e261e0a3acc7130eb136fe37d87d309c136f60f487f30ea720943a94dbb883210ea6dcc155031136de2fa86c71b6b1fd46d9c81b103136c608a82db05f604946d7c7791b5b209439647358f9e1cd26d5c47907ad36a616681d29b4f1f6c6d2c8130fa5368e25a84b714c536861f582ff896a132a17ec2ff051e0bf26cfc115096e0b6c0914d9d8ba617da6cdc38b0779) (q (ReplayFast.packedGroup 6 0x1c3c637870d187119e61338c930cf231c23d2c4d502711e363ef878b8fe21ee2392c4d50e490e2602380c50e16110c225849707121cae03c80ba871330c462f842d0a0e00240028001063a1e243c686ff0e061edc395846f01de1ab464f4003862e0334025804d0092011c00187a5071204a407f878b18f61ea618883448f1704a407f878b18991e9609880c50096013402480470f4a104410b83888f4b0e4c3b5831700c2012c0268049008e04a407f878b1896311c18883770696313c29586ad1c091e2e0b8817f0c4e0dfa3b5c04b009a01240238389825203fc62d859d1889000e1c98003062e033403080c500fe012402383890e2a1324254876b077e12441c680bb186e10e4636842d13ae0a14535476b87fe274415f8dd68ce70c441a34389862e033403080c500fe012c02480470e4a19cc3b5838907fe0e0c1c680bb02fe31323b5c20b12f919ce1c984d50ce51d9e22584968e5b152c2a982008e4b000c38ac0c502711c4618887668e1f07b40bd817f18851c361258a508e1737f45b8470182a200a21ecc01f02210e6e1cd872c84ab38743994003819a0314001839304a909ce70b872c84ab0124026804b008e084c09b82e30dd6103c62e8d2b19c20c442a9870b0695000e02480cd04aa04bc10983d900c2031403f80090006000404587250e021e2c18d85070a1a09cc4be89e312c60b2c08a811f1bd21cb42d9871513da1fcc2fc46c18d761b021ecc12f04aa033403080c5010a0f62339c009000a00047008ca287b30134024813704e6258c4f58115023e12dc39687330e2a1c3c3e387ab0ed62792139c04d0096011c0248263042619cc0b883d9022a047c398870d0eca09cc62e8c5b06220ddc388427385c6098c6fe80bb003e067c0fe827309860442339c67319c109ce36c83030cde0ae411782728ed70f5423c84ca87b3012c0268049008e20cc1ec8c5d18b631141bb85530e230d2c62f845504ce319a1ecc96505c6012c0238dfd0176007c1c6871107b23382388c96505c6012c02680470ce60f660fe83d88cf31ab413843d9826e25b41ec81108ce7062c1bb8cde87b3130c22186790dce11344b8849708ce12ac4b442678d4214bc7024255819a0184025804d0092011c12a826705be0b7416b82d507b22582240c7ef102d0f661ec84811325155e0bc854d0aa21b62240c4810aae1c4418786728ecf154c1a34673825203fc1a28c5a8903082c4bd43d993a21c444c985cf010a19cc4ed89d113a60c844eb849b13b6131c4ea84b509961f1c38a87a50f5e0f541ec84810b921b64337844701fe2762339c4c7025231cc62483110aa607bc3394395828205e2133c2df05ba0e54133812f05be01fc109895912c606646ef895d0dce25c41418d131a220dcc68747118aae04a4388455782523162133c0c5010a0b7c16e812f072a0b7c16a82631066258c4b2821304ce155c388cc5d06e6316a2abc0bb003e155c6958ce102221c2e0fe86ed88aa19ee26186d88aaf10041d7837906e625bc0c58d2d1a5e07f42f48d3084cf347466e8d0f0aa6099c1a584551a51095616f82d70aae09542e7c13112c115660cc855884ab0b5c2ab825513a91566105820488531e941cdc8250f8d09562ab825505be0b5c0668061009a0124214839b05ae276c25a867a88532584025804d0092011c00480050002276c428842906321e34381872b01de04a407f8c350ab230ba2abc1370b9e155a364c1990409173e024804d019a09542e74429853e0a7425a849b07aa1e9c38587c10852120a357c4ab087119ee1ea8e170f4919ce1a584550db119c62a7862786220d2a2e7c2df0b9e04bc25a83d50f4a1c543e382df0c4e1b844b94627893e132a2e7c12f12d916865ad84ca8b3b0c442acc5530695095612a82d713aa09542abc2df025e259a236c1410aa605e21cac12f12b50e2625483ff077d0a6620c843e84e314b4702425580c2033423c847f09020e541c4867b04aa11b42ab82d704e20a6437686e9160d0a6659986eb160909c6024804d009601fc03080cd062e0e1423c847f09020e5433d825508da0e242ab82dd0ed60a6440b881f0e2a1c3c3d282710e9e0f641418a510ab2163c1e089eb0802287a2acc29b051e002400180010b4206c437f808b0fda1c942eb870109ae1e2c18d429988f20e1414f828f0d8a1b1c31d858f078a12ac507427185be0b5414c87610f4a09c41ec866f0cea1b222abc29f05320a3c02585570ce61b1c40b88190e2a1c2c3b087f51bfe17e22abc29f05320a3c02680490d5a1a9435586c5102e206438a870b0f4a1ff43fa83d90c4e17e42e7850d1b4911b603f82d7062e0e141ca867b0aae095406687b10fa611b435688070ed6287a236c07f00c2033423f8395071209542ab859d05ae0c5c1c2867b0f621564338848105ba0a64025804d009209c43b087650ece1c5438687110e96203c3d487b30b420f6422386ff0f6e1fb423685d7085614b4357467185be0b5414d828f009a012433786750ce219e428a85c903620f643a587ef904a1e923f4c0f10f1a1fc4395459d80120004286831b1c1e16723a6c8090fd1155e12a867b072a0e1418b82d705360a3c066806100fe155c356828314a21d342c787d30f611d362fc87f50e161d340d887b10ab315643e9c3c11c26135451147b193f21b7c3768b088ab3) (ReplayFast.packedGroup 6 0x3bc61842198aa60c440018061018a012402381290f5e1cac3858673069607f41b9845108aa112c10c8d291a4a125c26887ab1a421a8429a81291a1e0e2420785e70ac21f7c381876d0a0b0a2c1d9c2f302710e2626883b31a4604e42f482f30ac20a2c3ef82678fe21db210cc0470aa60c441a580c50f5e07f4094845508a2110c02387ab00c201241c484d104ce086468c8ca91a961a8c0774267994a34546a286a501dd0866062821904ce1a841c9839d01de103c3098ca68433346c3928caa8007098c06680610096013402480470a0a000c63d8d2b19f207b40a081790a9a151c0bd8d7f1afa332c6a887eb1959000e28280c500960134024878d18961ebc025804d0a0a1e3466f8003043233b21d6c30f027e010c0144219809601340248c4b03e633fc0ee812904c6018406280470176007c6748111043213342298d010d4a0eb467e85d719f618741bc8410875b0ebc30b840e8433098c023804b009a01246258129018a02ec00f811119d2003c39581f319fe07741878b8500c21fa467d86ad0432113420c8d010bae206467e4219892e13441d6840f043204e23f4c30f06f2146c3f48333151b106424b478d8a0a000c1318061018a01340248047000e00040a0878d02f2138c276852b0aa2151c3d78c7318b6320c63e817b187e31ac28486a30abe1f7437f87390296069c0d68c7f075e185c2e0478d8a0a0134024878d18b6012402681ef190229de0268049186a31ac030804d009205fc0bd8c7d187e1fae12587ea8f1b07b40fe81f503ba1e32535c3af0b191fae00380010a5a1ab428487ea8f1b01342828d111942000c68e830f1a6204a40a0826300c2031403f804701761cac007801f02221e341bc851b0a8e1fa41988333075e106421d817d1a5e163465b81d509fe092c0d6864f14ed1e36221804d1a220c3c5c98d2d0a5a1ab4535880f099a114c69a85d71a5e14841d7840f066a179c21385610f1a11ba407c80f092d29ae187844d083234d42eb8d2f103314841d78334901f110c18784d1075a103c2f38561031a1f7c2938703066a1ee4213846e8a0b000c13180cd018a012c02480470a0a11b440787af1899203e131846d018a1ebc6248b6f068b0dcc1888673068a138c276845108961fa424b83a50722003c19847e989a20eb420545058a0a077400180cd00c2031402580490fd233bc6708c4d193a33ac09481f31a0e2e1c1888263008e02ec395800f003e0444221845108aa112c68584970d4a1ff44018d050bae2026681880786ea1d02401c521076e0cd23fec427086a19dc1278d088fd3077403080c50096012402387b30fd23124623837300c203140258049008e1eac3398c4f0a96153c3568c5318aa175c62883af0c2e10323f4c1dd0622098c023812903e602ec39587ab1bfa003c00f811108a2115422587e906e619cc2718331075a125a3f4ccf519ce33c467b84970d5a175c2688cf30c2e0ecc20747b3862233745c18c4506e604a405d872b0ce60d1400784e308a2112c19883330956125a394c37318e9141600180cd00c20314024800700021ecc2828c5d186e31b40f7817f02f6321c6428c410d5a14b43fe4505808e154c0f68d1f1946141469b83750ce519de00280010ced1c1e40a87288a0b07b40fe8d3b1a2604a42a981dd0aaa063429380430d5a2e54188804706961cac221845108aa112c69f84970bae34e41db8335084e10d42378d3d0f76093c28286250c8a1c1c40147b3808e154c0018061018a01243d981ed02fe201c3f48c74900f154c062806100061ecc0bd81ed03de01243ffc311008e001c000867306960dcc22a8c3318ee31a461e8c790a6a1ab43fec50904961fae2af814d0fa61f723d9c0470aa601243d98c590fd30dcc33947c18a4e010c19847b3808e154c0ee8311009204a40fe870b0f561cac339834b06e6114422a844b1a1e34946908d29092e1ab426885d71a460ecc309840e8baf14d428185e90afa157c3ed86fb0fd6175a3c7c7c50f1d09c62a5834a8007000c13187b3019a0184025804d008e1f046958cf91aa205040bc854d0a8e05ec6bf82711af91f060668061018a012c024804708da313464e8ceb025202e400f81110886115407786a51a151ece0018263018a1ecc3d787c081df10b4002800101dd19de078867708dd1f4e40a873884e31ab43868271085a325a3e0c061009601340248047189630d4635814102f210b42a6854719021c3463e47b3808e11b41888061018a012c0248047001200043d587af185e311c627842d0a0e1ab4386831d18a61e242a586ff06961edc3d8c44308dd1ebe09480be8f570ddc3a0c5450ce509c62968507000e0004138855f010a1f8c0a587098e121d0203ec11b00f91dae6298725885a1c32387c51504961fa418e470d80120004283852d0d5a1eaa001c0c500061c343928131081e085c3b5470d819a0184025804d00921c3438787af18f607b467c47af808e00240008311068a19cc22a852b0aa6151464e8d0b1a0610b435085070f57157c701831c8e1f0c5c06680610096011c002800107060df42a283110696110c22a817f193a33ac685842d0d4a03be23787b7102a1ca4077470d862e012c0268047001200046958ce10622154c6518d130ce60d2c2168383088611540be8d3f19721a9428a846f1c1a0c7233cc1ef0cf2))) (q (q (ReplayFast.packedGroup 6 0x31fe0bf8cb88e23017c3884c7d8c52149427f4c798aaa0d941d087e10f8a1c7463c4c7b885a0c7263ccbd3031a00cc03481ed0092310263bc30f1b8931d6018802d183931ce62c804d18e31f840348c6f8f8a1c7230bc13b0c2d31ae331823b0b8d2b3609e816914f71fac034434386220d0a53ac059068d09860aa825f84c20a9c12f466d86f2146c2bd46678cce2b341638a748ccf0b0415e82bf14f5171e33684e70ccd170e2e384e50b8531a61ff84a9078d316e35d84a5010a13342cd81b50f0b207c3a7c7f90e9d1d463c2875098b314c42af47438e861e4c0b480ad100531560c881e898a7149c0af4c5180e2026a627c6290cc9312e27e8028988f30e46238c4a98870fbc6214c4b98723552624c5210776171a623c6ab1b1931166aa8d590bd2355a621c0ad0ba6321a596c3ef07fa0fd45964c3f8eee1f8a61ec5211bf1052e09d8035035a052a61cc6ad0d4e356a61bc0710171027e038809e986b18a43344c339a7234ec2f48d36985f15440bc434b85c60d2a5c3c30f094e12a419a476590221d925c2c071013929de08d809c94d7106c31a4a5180e202ea493c143033600a2490c78d00d5206602687b2901f09a40b54809803613fa401c53f10030c2419d473d8e7a1fc440047ff846e0ae23fec1410a9a13fa3f5cdc10e2d1fa63f489270c7624823f4c63d0c7e254239cc0670e721ee640a87188f670c2419d87a580ce1e363c988130e2d07ae00c81ea8edb06640ff476b8d7636da3b4c4ff0c5e125a394c2d905ed1c3e16086c286370c1c18d470d90261e4a381c48b092a0efa37fc13b02951b0e35d86c28df71aec16286c28d470c1c2838361063518ae31584968c2f092c284803902990e8628383650abd02961c3849d07410286050800f0149049608a82e1015e04921c4c2d90711141632d864b09fd1336163859b0d8d1316160849f0966114e265843585f610ce3e687cf0f010d2e0cc820d04090d1625285951b6d0cbe00f8019098a02ea181c58707210a2e02e831108aa153c1a5427585de1b620fac51b065d07c63c5871a81df14240a5400989aa1042001c0cd018a012c0268049008e00240018c7b1a5633e409481f480070024025804d0092000c6258cdf018a04a418287a480c310cc21a8496800f132409c4003801201340248047028203bc62d81f1190207bc2a6817f02f231f413e8c6b190614bc351804d0092316c0bf8c7d000601840628007000205ec61f8c6b0a12157c3ee87df0dfe1c0c39c876d02960a2c0d381ad05e608b430b8c7e83e30024026804901de29dc62d40ef818a011c09481f5009a002407781f084e3109c19941f19726011c062812903e21ebc05d81fb003e044413a82b9018a0c0c3d240ef808e031409481f501de1a6c0048061018a01346508d110d5a1aac6968d330a8e135430c85190af605f41bc8cb71a3a092c5288393081d03be02380c5025203bc0fac1ed018107c603b81f5017103be221800900060184062804d020a32840778d1d0f5e07d40fe804d172604a402380bb0e56003c0f883790fd22bb42668575082107c60268d311a22328469687eb196e149c6988d2d0a5a34445c98443028205c40f8880f099a114c69a85050ed21db437d8703100a1f7c10cc67f09b2157a0f8c30f083e106427f8a6b066907ae00f80ba8013086418880cd00c2012c0248047001200140008271068a313464e8ceb03d61a943568d0b1a0611542a7834906ea06046778cb1085a1c3a0f5cc9d018a07ac0f846ed847e0ae2268c4ab078507c60948ceb0622011c3d7834b017607c40f984e309e6153c2a2800f003e341c68181110fd609fc65882370416057a0f5cceb193a031422180ef19de112c228844302522e1c18880470f5e02ec39581eb03e6003c01084971a0e1ff44018d050b1a202418887eb0dda32c4311852709fe0cfc19943458432012c024804709a2311c1a286a50d5a315462784550e510d1610c8049009613446238c2f0e1a0d123b3c6590d711ca618883770a8a0d221a2c04900962dbc1888061018a011c3d583450696313c624854b0ed51c3610c8049009613446178b6f00c20314023844301de0d1462444d1818a011c09480bb0042003c13887af03e21eac10c83110312084c10584d10e1a04141a584e30a9e057c11b827e8e1b031402381290176007c6fe872b022211443b344d189a204e2138c2190622033403080c5009601240238ce119b6326c3d9842d0f56338c356870d01de3394221827087130b0417d42198432154c1c447258e4a35543508d5c8e4b1ab43528d8e8ddb14b400480070afa17a428184e11b4e158210cc6ed043203340308049008e11b40f681ef02fe05ec6368c87190a31043f58c368ddb154c1c48219019a012462e8553008e11b40fe81fb06221bb41a546798e061ee42374219843219e2385c1a7045919e62a9804708da0e261888047071114d61888389820a0d2a10cc2190aa605ec0bf81ef0a6a03141c480610092011c33987ff0e5114d62a98311008e14d41a5461393fa02144c545d78bae323c3568c708a6b115406282190712011c3d58535020a11b22ebc6a50d4231ba29ac00300c20124082820b0cf202144bc438983da1eba10cc0c50092011c10c8b7107120d1462c4389809208642a980610622011c3d5834b18be110c22a8c670d42) (ReplayFast.packedGroup 6 0x1740354347869a0d1a220c04b0a7a1a7c220406b8ee201ac1a68741199d1e2600f80c28ee3332c035835b17a515f64128771054501ae035805d0af91d0e2b784fe8dfb151437e457d80d615f4667468d8b0217ec2e045d58a6e0f44400457d9986332c023805b00aa03ec08181011962136c66b86b519862f4c62084db19ae150c34c862919aa1aac66a853f1986326412f802f049e28ec56680a9015e206226ec4f50bc901ae0358bd288831124312867f19ce1d2221ec43d090e110226dc0530af90cce187833281cf13942f240c18922123c22b406b999e01ac66185d501821a342a2831101ce137426b8c7f1962012c034871d0f8a1d1c224816b19ae136c359834919aa0dd42888cc68bab030434680e70baa30740018c7f00d232c438e87c50e8e11243a18cd68bab03142ea80490f11175607380c10e86335c34680690e3a1f143a384490ba91e261448c408e871a342a2831109ba135c22a834906ea331c2888cd50c521a64131827d1962012c61a45d598fe32c226fc30f0082137a060cccb1972039c26b817f1962324c060457d993a175422440c1809a03140348acd0e2e07744098743188204a406040e781ce330a224c13d101d039e65c80e70d3615e42b3817f196204f4025844919960c441a484db0d1a01a438c871f0e3a20543bb87c50f121ef43a3816b0a7a335c35987b119a9136e134845519ad112665c817f1962012c07386b519ae136c224874881cf03140738049000631041448c1c81cf31fc658857d1996039c66b868d14f6136e29e813d09b530d653d816a8d1b1514188868c8fab13c427980288afb324c073804d0afa01a22eacc970f3115f666b871f08931ddc3cd850a851304a452840e7997205fc6588cc301ce332c224828881cf32e4073817f1962012c2be87190e3e1c7440a87770f8a1f543cd87470baa200a5bfc789102a1c640344b538622145c020837509bf0eec19840e798fe32c40738ccb0892137c65c44498622150c5bf802b006631d4663851b06ea0d241988449089e1dbe1dc83a9092d137e6618289809601a438c871d102a1f143c487470ede327c674804b027a150c0b5828909be14e41228cd3186a181466386fd8a3632b2346c03319c1188e224849681cf31fc658804b19a232e4073857d809609ee649806881cf1c742be87c504c6321a035cccf01ce137426b806b0d6a09ea308c68109fd142e0268c9c84f7137426b827b00d7335c63f8cb1009601ac38e87c50e8e136e0b58269198509ee26b84db09ba31fc658804b00d61c6438e88150f8a1e243a38ce902d509de13b827b0571136e67586fd1996142c280862309b6330a286c5fb1951136e658804d0a16140426e84db09ae329c036871f0e3a1a343bb87c509ea18a4317879b0e8e3354400833d02d2144466381dd19622dfc0c186111942087c2bd8ca90b82334c19083b7074e174c5a9849708b213045ab450b99a21434663830f0a16151466f450b9996142c675c5430df9142e0268cd10a163354036871f0eee1e6c64e8cd70c521a3626d84d70e3e1c743bb87c50f361d1c19e8ca508861a346584ce78eee2032671c8150faa1382402c8131009320e03880d501791ec62a287b106ea331c183803319051ec6188834919ce1ec2407c53d101d337617782b880db01ac000806c995b0dd42bd4ca98b021792643c747124132062fd85410bc9175629f813d02d2077418485d48c473204306857a8bab150c65284f50c4613842ea8cd30bf61792457cc870b791a3613e869881cf333c0738c7f1962330c0258545062201ac38c871d102a1f143c487470d1a22bc1348cd708aa32b2457c13d02d614f435a8cd68d1b1a34025806b0e3220543c4871d0f8a1d1c64f876f115e09a46718cd6915f012c09e816b115e0a24576853d048a0dd466b8c35198d1a36025806b0e3220543c4871d0f8a1d1c64f876f027a1514131816b0512137c29e824519ae1a3466e8c351951327e025869b0d4a335c64f8ce984c6338e22a8ce2993f04f40b58539193d339e2178c9899cb068415c4ce38a8a0c441a4869906ea18a46638cab19a933866638cdf86ea0d1a3dcc7b90f113376188810506911a362a283110d1a32b6359834919aa0dd46638cab8066321261ac033063a32142138cd50a3230d2654c375198d039e0738cce924304f429f816a8afb150c29f813d06121c6438f871d124220543bb87c50c0a1f543cd874719a632942be862309c1329e34d804d0d4a1aac0358cd719aa1c7c38e85430c521ddc3e2879b0e8e3294658827d06121a64368844319a614dc19e4ca5861204f429f816b067a098c2218698924314fc09e83090e321c7c38e88150eee1f143ea879b0e8e0cf40b4844303ba329c34c46fd9996013466b89211939039e6658c7f196214fc09e804d061201ac38c871f0e3a20543bb87c50dfa1e6c3a3833d02d6110c1318ca51972332c026830901be036460e8c75188201bc00580e7025a0442653c4f50c461794270857d19a532966588ca1809a14fc035871f0eee1e6c09e871d0f8a1d1c0b48c9d19ae200c0ee87af18820f4464fc6d119a53276184853b088a0cf23a1c13d0e85326e3c98813038f1c5c03441bb838e06ec15c4c978f8a1d1a281c5030abd324e0178c98991f16fc643c4f50cc532161838511190710ac18e4c818702)) (q (ReplayFast.packedGroup 6 0xf340188cd918a2070c6a443cd80e20f346bd83cf1b220ec404e43cf982601346cb81c71b2a14b41e48c9b10010f36609804d16fe071c6ca85071826013403f8d970a5a2eec5df80690e2e1c34400833d079a0f3c1e48416838f071c6a4409f8a2a0c6c37f8393034e027a241c51b06f201042e74417863a0c6c250841707461e7c2414807900e35ea661c51b19851ece22186268e93093467347478a321adc2bd462380c6304a0e3cd9718261d243a38c2d005a05fc6868539038e1ecc64880c703c6188c0b44cd398de018a663c05d0e811ece6098cc71b12334c1b68d90838f365c0bf8d0d0a72304c3a38c2d005a1d243d98d91199e324406e8cd7038d337e28a831a99af370466f816899a715146654ccf8a7200b40638cce8f67365c0bf8d0d0a72060466c8c130e8e30b40168cd719a21ecc6694ce78a26053266bc34d18261d1c616802d0e92365c06680670e32294c6708cd71af5338628a880a99bf07743d74cd786ea32e46c44cd587161632669cd8919a632423a4cc13009605fc68647479b2e05fc68685391826012c0c08cd90e921d1c0b481dd03c6324402a8c828e8f304c018874718de01a41a6881b86ce35ec020881a8e93304c6c8836d1b2e05fc68685391826060466c80311b22334464880d500e2335402a87488e171c2c0a44cd5982607743f147e783ba1f9a669c0590e81334629c804b0196333e0f180670fd71fac0b44ccb86ee29d2663c35b1825330e1ba8330997314dc3d9c04d005a0f2406687b2807700ec125814c99630b346f44cad812e0f02653c03d0a2a329412587910e120532652c42d0639206e28d85ce8f2f150440d46798cf21e5a650c14d19b1327e39b814c993314cc0b443c78ec609ba1e0c3c109120f1a63dc03b18f5325e2d986208fb714c43ee87db14a61c3435183e31001324e11b8258991f08fc5354c87834213fa63ec58900e701cc0d24c75872631d263dc42d060d31e617582b898e732742228c7298eb109c19a4c738f2e1e2c2384c5b8a96189a5e9c4a708711fc601b87f0959b144418e482580ea027240dc6010af5205648f894b050e24da2b1c56309ae1582408c38d00f9202e1cb831a900736b409147f98a0e15723f8c3970d451f9e401879b0e3a05a23f2c053194909ee6ec827a8fc7012c56647d986ba31ca1a2c6bb06891f5e1638c5a8aaf05042ab45cf861e2f4a220c269088104ee1878c7c81df04ec07744cd8d761332052c3df01490c6609b85ce823f045408f4149827605220a6c13b02990c1e1838318863f0c1c18f41678502371a093c115024d048e08a812282430454090413d827a059a19ec309067905a609e81688f9f082c6f847cd8d7637ea362c6bb0d891b1e35d86c68f8b0d943f147a18f9e1f323bbc7cf0f411c7e3bb871e80171f1400547bb8f8a1eea2bfc7f90afd1e7e3fc879e8e4f1fe4393475f90221d7a3dfc81b0f7d1c1640d87048f3b206c3ce4773904a1dca3b0c8250ec11f0e3f8880a8e472054391457f8fce15fa3dfc7e50afd13863ec84e08eeb1f5c27044838f86120a3b9c7bf09050a8e3ba82a28e0b1dcc151400b8e0a002a629c6cb0a3e323a620c53f00a630fe1e588008bab152c1a1405180a21752490c0531241142e1ad850a94eb0c4453a4c37827e314a0a5c50f0295200e029880286070c4c1814125897a04920fac30f03e906960a181a487230c4c1c8415f827e057a19ac30f0669090e0a28242884b0c542124331861e0cc21a4c54f069111b602f846c8f830c3c3e04c1d895e37925e9c3b1066122ce15982af04fd204e20c845683b703d401441d583aa0aa40ed421986ca08623f1c03b04311ed62a586728f3316042de44df8a42137a3c9c2e71ba91d2609480b88e3b1ddc3a4462b871a0f0a281c4c304e905e62c084fe80d72f4c035837102f10cee02f867284e3036405c4219860e141c63d417984e2110c65c8bd300d6330c35685030676011c0258049196231040a0855308aa07b466b817904c6043410c87770e3e01b40628003186e307226cc14103110cee661850317a601ac3568271088632e464c8c350e3e1c743bb87c50fc620343a3845508a2017466b852f089208642af8cb104c613640a0855302f20cec13a450397a601ac3568271088615546658381061214c4026833d0c561e643c98cc70f8a204c3f087170abe140c034850119a2137c63a462b806631c41d0433b828207bc0bc82630cf909ee315849701d61092138c06b0aaa06244078bd3198601ac356855519960e04026827119ae30fc658827b027a01ac29883090e3e1c743bb87c50f361f8c3a3833b0a0615840b48cd10bce07746494271809a01ac29886ad193a11143cc879311661f1440987e10e2e1ed42af83a100d211bc2808cc7005609c261fcbd31996013403585310aaa0e0466186ad197230bc64b821703da30fc6698c410f321e4c1e887c510262c8c3f0871718f217a42af8c87198e334428084de843314bc10c431d860e0c720b5c13d02d5325e0f78c2e9927174c66985491951321e60e8c7518ff031c0334c2f80b6050413e8c2e987f07b40f78c410baa334a10cc7e3101a086261ac02f00d129ee02c86269477160c24b480f80be16723d8c71f187e1572311c7eb00c5113e2278622868f0c441a343498622017422a83488ee312ac21d406b8ee2) (ReplayFast.packedGroup 6 0xb1432186c499d7053c11c825899cf024c6734ce9829e0962673c08d00513366059811099af053c0c14caf9bc21b12650c2f71937372c3634c9989220f0a1cfc387073d32460b0826c99070b7c25d8675024e09bc63fc7650e6131d6292833098e3177c177820100ae0812632c0bf18c930fe05981fe985b36d43604c13829e096a5dfcded0bed2eee1c383d696ff015c0144acd87ea0d12499c5b3123b025c0eb481b84aa0f5a403c78503611ec62a783428f5f128c31d86c48f53166c513478d85c608123c4c1a90e091d663ac87ac8eef1ddc4104755903e1e7c1d1474b8a3e1994385c4f50b7919ae0b681fe8cd301743d446238e4e1cca305c04b06b614fc034878d0679167628c851b1af1035e29f816880c7352406b806303e603643d7458980aa1e2408844318a1200c438c87170fa63704077814d19320b0c0c8843089bb1cfc63784a198e201a2218c533009632640b5823105ba1c143aa81e8851b01643da426780662dfc64241e1805e30d43dc8218829310c4566413d8a661ab41d040dd8a1200c429980490e321c5c3e98dc101de053464c816b04620b0c0ef81e10afa1d2c0da408789de1372031c0dd1a1a304c6488049195e00bc09e80c500c61c64529808709ae14fc2998d891b2a017440380f3805e0d9c6524087982632bc6b2813d1a92021c6ca80f31af6038c6c88363194e060466c40f3827a35242c48caf182600bc6488d65027a012406280630e2e35240438d950302336438c87d301ae18143a48d990a821c3425040879aca304c6488049195e00bc09e80c500c6352438d82670e321f4c30b8cd9029235ec021852701c6364407986ad051a0914043815e81e704f46a480df192232bc6b280dd1a1a304c09e8049005e031403187171b8205ac38c87d30c2e33640a48d7b0502149c02187070e4630b4037808918ea03ca0a4c13d1a9205242c4c0e31b2105266098caf005e3244024813d018a018c38c8a531a921fc406f8c2c827b04f41828d48827b32bc6098d6501ba34340178c91009204f426b85891b22032c03187190e2e1f4c6e081691a9207742ce822d034e021c0a48cd88b3b182406b4087982632bc0178c910092032c03187190e46069c0e18c2d00de021a2c4c13d09ae32bc6098d6501ba34340178c91009216246a4859d00d21f8c38c81dd0e461f4c11681a7029219a466c45cf8ef20bea0a4c24b029116766a48caf0b12304c6b2802f192216746ca86230e321c5c0c087d31b823364305824b03ba1c2a09eccaf182600bc64880490b9e365409e837100d104f606e8d0d0b9e365409e8d911a9232bc2c48c131aca00bc64880490e321c5c39187d31b82185c64c8cd903ba08b40d38669838630b403780c7010d173e09e8d911a9232bc2c48c13005e324431187190e2e1f4c6e085cf03ba182a311cc130092188c03480c7069a206c616460b81ba34346098c91009205a429f8d8906ee331a2c4c0d70c16352209eccaf18260374686802f1922012406b80cb00c631bc3f0813d0bce35243028d950a660dbc2ae413d9a92304c1b68d6501ba34346098caf005e324402480cb00c61c5c6e087190fa616246ca85cf03ba04f43868a53188236246528d7b06ea24cc0c082811941173e1168181034e1bfc66c4589982632bc01780dd1a1a359464880490196018c63787e10e2e370438c87d30a66185c1b78c9902d633646a4855f03ba08b41418285029e24722b0c527177d1396316824289431d1c6098049069a0dd461f8d8881bb03746a4446f88a2189a1a3c52700860cd2181c07506050cee3bd82f8838f16240d240dd81ba05fc6ca40dd81ae15346488c1301ba071c1a6835d067636220e3cc13009205ec66c803100d1037606e817b19b1037606b854d0a12359406e8d8900be0d1c06b860901ae07bc609854d0a1200c438c87d3029a09146b287491b3203746c4805f0e361e2c06b86270bca110c27a84e50d5a11bc21386690db619aa06ecc6f0fc2304c1ae86ad18b1035e0e38d951b2e173c06e8cd90a1214b425085cf01ae30b460987e118de31c460980d7185a173c3d843cd805a012463f40dd977631bc3f085cf1b2e071c6ca852d01ba0f342b040dd9826365c6418d0d0096173c06b8c2d199e32445dd87171b8235240e38d95193207742f68d9101ba1eba641c17b1a912eee2e780d7185a304c5dd8c71800601b25ddc5cf1826035c5dd8c2c977f010c1994bbb805a01a23d8c02d18e11e6e016852d019a17b43d880668b9f071c6ca859d86e2304a1e7c3a5092d035e0e38d9518260dc46a48c1301ae0124648804b1a1a011c0f68c8281af071c6ca80d719b214241e78d970a5a304c0348c6f0fc212862af83cd8d5a3592144c0d30511035e1e78c1301ae3244024806901ae32441e68d4881af00fc09f83cf01ae362418881c71b2a304c03880590052034c528859d00d21c5c6e0810709411676609804b1a1a041c2ce44a180b202f431381dd0aa612821e6cc130092071c6ca8d970e2e37040bd8d0d03c6326206bcd97038e36542968c13079a031406b83cf1031035e1e883c91922035c6c843cd879a010401f8d7b19b232bc609804d0b9e31bc61a45cf838e3654283873f00763592250cc991a190f36609804d1b2e0f3464880510f361c7c1e78068882f141c20b43cf982600bc65743cd9826)))) (q (q (ReplayFast.packedGroup 6 0x2db406a8b6906ae045c5db83c90fce02fa0f6c16b16da0f6c5cc80d50386046c08b8059041602e20e1c4950916046c050809b00820ef206fc16b16da00fc08d8b990386037c04d41dd83022e620b5c07f02d62dd413181dd03da2e220eec1dd02d62dd403f8271176a01540c0814a84e32da4066802d0096019c38c8a5303ba05ac5ba83db092a122c03f83c30232046c2aa87f117520eb43e08059070107765b4802d019a05ac5af8113170207745da836f0a1209c45c4804b0f3610c4033427182d62dd403f81ed8236045c02b814b03da09c20eec16b16ea01fc0ee8b8902fe015c00941dd9702185c5d481dd04c70db45b441dd96d2012c28d802d019a05ac5ba83db092a122c03f83c300ce1c5c6e0870d03ba0cc4472800d01b2052a0eec11706ea2ebc29f8921067a05a4131844303ba162230bcb69005a03341b18ce117321e440bf871f1712012c033416b96d2032405383db00fe05ac30b801301ca017c3ea8bae8c2f2e8c0b5836d02f605fc1e68b81176a1c643e9861716f105ae5c4802d00920db41e687190e2e294c3868c41175e202c6e0816b04c61faa405c4d70a6614f45da8bbd06920dd44058ba88fd71c5c38680490232045c6208baf00ba044422a806308922e8a3f1c7eb07991f561e588e88f4b2e541e48b928f071d3c3bf468d822e04e2336c1250c1f36b43c1452b8d0e115a285c01316d601545b880c716c113762c08c808943370c0b443a1809a1e9428543978bfa16fa0bcc5810ff9004e0a58b6b00262e5c5c686ad16c200b41b884a10e3231bc52987d30fc205e4187831117222e4c29883a082f31ab41cb8b910a0e321409e83a109ba2e745c1852b0a5a2e7c28f8629028205e45cd43978232046c1d6839716fa00a428481410abe14cc5c14185827e05040c2460b861e0c441bf452f97222e5401bc521006d137629786a10abd136e28385091722010c5be439d82b607421cbc04316fa185c5bb40658232046c27d8c4a806f0ebc1984013892a0464245811b00260e74014830f006e2e541df8b6b061e2e441cb885a806f2dac08d811900260e74014830f172200dc1888b9309ee07d40a58517056e0aac307834f00ca07445be85c10a2a0e4c18d87910e3e2d84026806880cb0c445c9830f17220d3c01b84fb16c20194026817d171a2e0c03484db0e2e2e7c6e0870d0fc901961888b9316c201341878b91069e00dc08d81170186019406280c701762dc21cecb6b027e2df401a82ab056e074427c8141002607d40a5851709ba0d342bb85c10726182c5ca87031a5e2e4c5b0804d073a033438b80668c170d3409f8b7d06f20ddc5c88b930a2a0e743c3831a89bb04fc15582b703a213e428b84dd0c1e17041d78b91027e2df4155848b056a124c3a38b9d086e2e3412d842b049a229a26ec141170604fc5be82ab056e074427c851705620ad430685c10b7e15ec38183330ca22e7435a8b8d04fe096c5cf824d04d222821cec1411706014c29f8119022e3704386833d08860444131892083eb046408d87d481870d9c38c871714a61c34655850b173a1acc5cf401396c2030c2a0814b0a2e004c00a858109fe17ec0fa8b9100562dac1b3839d0f562e4c250842d809a0d9c38c871714a61c346558c9d173a18a45cf439d8e0617040a88044818707d45c8802b16d62d841b380c3172a0e5c5bb8c7b0f221c7c25040c38296183c0fa8b9116c20d9c5cd802b0a2e2dac15b82b116ee0114250871914a603cc63d84d7072605f40a88b83040217043f180c309da078c5c98ccb16e1030e029811b022e0d4c66780c283eb052c5b582b70556010c0e88b6100560e740fa85470a8a150c5c18b93173e1114305439d96c2145c1a6832506f20dd45ca8b9319721a345cd41f596c2010c5be848b09260e7430783af0cda07d42e1865108750e760158b95019a0db403687190fa618343a38b9d0e922e320a5c88917322dac1ce8b9116c2052c1a6835b06e2334a0a5cb6100862df401584dd02950e765b58b99092a122c2498317073a0f145bb8439085a27d2669cb970e822e4a44ac34d00d92246669873e8187030c5b8488985560adc0eb84950232122c08d811717322dac6998b7d035a22441e2830f005205042798889170634c40a58b930e6e14fc0298dc102d207740618895015e2dc2448cb7d035a046408d889107320e745ca8b91061e00a40a084eb06620de40c34d3396d62e6424a81190916046c09f83ad00520f145c8839d10b5224e16d82f89123046408d8891112600a2698c6731a5f0dd40c34d29818a37f233cc4450cf23272692c16f02e2189a691c16d0315168e2d185ad09fd347e290851f086d09ae16b826b1a1f0be43bec7650ef934362c384969a17041c08580289a13106421c4d07833e0812682c64d0cba13fa0dbc38306fa151431341b3836e0a4c0d94c3f9ae6301c1a98d7c95db160c1c84575845615d2568c2a9054a05bc61f420782de060a0b9c1730305080e10382af04052b165768ad1050a2b12576c28705022bb2681c16d11660802680c49f0f9933fe0c887d68eb307a43ac83d699fb1294363462f8c5e109267dc1e90e6a1d5a150c2a104a133de3a981e899eb06440da44cd894a13322bac575031933ce1c383a28eeb130436c45af8cea09ba005c00b0ee916962d785a509fd33c61fa85f499df) (q (ReplayFast.packedGroup 6 0x19c1d08719173e1f4c37f84d70a2620645ce87a50c522e6c2c087fd030500de01d814900962e4c0a5804d0056046c01b8b9100da00cc5c9804d0026142c03383a10e2e030c2168b9f1b821c342a187e500b62e0a0b4c033009a019c1d080c31be62e7a01bc379006d052e1a6835306ae14ba025c1490076012c1b68367172a07745c8404b82d201645b882b10622052413882b703fe2e0c025802b0a8a00ec0a58b6b199e07820a5c16905620c440a48271056e01640ff8b83009600ac2a2803b022601a438b8dc1029607862868b9a82d30c440a482711706012c015803b0232046c009802902262d4c09f8b9116fa14541b380690e32294c3e98cdf0dfe0e4c0f94149801a004c0208b9106ce00340098b77007e2df40208b91194e2e3209ec0d314a101463688050809f16f404c85be805700ec027802b069a137c0b4402b80562e5a077c13f007e00a2036c3b500da028c06281a7039e07b45be402b809e00ac006804117222ddc0778b7100920782077c0d3022e2942015c14900560c44027803b04e203bc09e81f504c6086403342638232046c023804b005204fc5bd41f580560c441388147030d04f601d811b018a026c09e87f703e9086638c8a5303e903be015831104e20524027811b014629dc0d380c5043203bc39f8c6f00ce012c02480d316dd086601d811b0146073c5be4149809e044c01d402b809e00ec08d8b93009a14c4015811300ce1c646378a530fa61f8409e81f50146010426d8b9116ee157462c831d0292179c34d842718a62e720fac393076a0eec5ca86a3172104f601d81a7039e03bc5be4113823604f2015c04d0076046c0628113005600cc04e83bb1721044e062803b0236044c04e806d01360e4c1dd8b95034e073c5c886a316fa1e4438480ee822703142988b5d00fe044c020803f09b62e445be81f50142069c07787370e7e1c343c78801067a0c6c1c384b907c6105a0fac0411722136c298803b07260ed418d8b950f0e1f6c38687f907de20020f9c1a7014504f6015803300622e445be83bb039e028a027c04f00aa004a027c13d009e2e4a028c2b509261b2c31a404f80262e5c02d804f005a2daa027cb7106ba14c400980470a16019c38b870d10320ac415b81ff007601441e58b9b172a16042ff804f07422e7a0f1c16f03fd07761b9803682d32e5c1b48b90829714e40b481e316e104f602e801281bf1b445cf40dd8b421b1a036c3b514ed013e2a485e480772da40368baf009a013c5d480dd1702145401e803b069a2de465287b918690356233897080db2de406e8b8101aa2ecc01d8377176a013c5d48515007a0d3465281e10f22011c024871f16ea34a403640dd809e2ea401d834d01aa2ecc5b48b79027a2ebc1bb8bb50f8a03743c8871f00d9037606e8b69001a00fc5b680c5018e037a09ec0dd001a00fc0a5803b066e013c0c0837e81bb03740ee8bb481e71a9433c40dd96d2013c5d4813f00760d3408c811b01ba2ebc1888029008e07845bc40dd809e155401d833706fd013e06a8bb3009e2db40708262809f03545d9803b16d2013c5c0811b02320eb40168373175e01341bc8bb50a620d3408b80690e2e3704386880100aa016c5ba8b89018e05a405780dd11b1013e5b4802d01aa2ecc01d8b6906f22ed42848373175e1f643568ba28077013c01d805d16d20d6c5d7404f8076016c01d804f00aa2dd2027cb8916d2045c0278ba90076011c06a8bb300ba2ebc29f80dd04c62db401680c7079a206447f8717015e37040b440dd81aa2ecc0718b98809f2da40278b8900b600ea027c033009e00ec0238ba300d21c6438b8c6f00ba294c6e0870d0fc22ebc6558449027a2ee45de8bb50a8618a435987e4809f0d9c5b4403b80762db402780dd176a2da46fe8b7506e2031c472404f81e600ee06a8bb301c203745da80d51766098c5d4804f005600fc5c08b79043203545d9826317521e44384803b1745013e06e8bb501aa2ecc1b18baf0f6a2edc296831104c62ea42838119023607d404d8271005229d40d38b89027e2dd45c0804f03c600f40f9436381ba0d8c5da436f99be1e4438486fe86c70d8c06a8bb304c62ea45b48b79009a0782131c04104c50d8e1ae8b6884c70ec453b416b856e0aac08d809d014200fc0e940df9bfa2dd206ec0d5176603743d58baf16d2037c2418ba906a600cc0708dfd16ea0f445db8603081a0e4c5cc80d51766120c5d4818117022e8c66f87f70075037e06a8bb316d21eac5d7804d022e2db40a5817f171214fc0798dfd16ea037c0638dc90fc503ce0a580d501c62eca01dc51500762de206fc35b16d1037606a8bb30f562ebc5b4835b13c903560b58b6d01e6010418780d516ea037c5c08b5f02262da401880cb00922e641b1827117122e8c131806719a21c6438b80dd176e1f4c6e08bb50c0a1d2422486fd17721acc5de436396d22ebc1ab80d516ea0f2c5cc80cb01be2e0401888190a6214fc5da817f171109c608c811b0282017c01440f381be2e045d48515007a03545ba8271018a2da41b1804900ce1c6452980f316f109c61ed8ba901aa2dd406f8b8102d62db40e181a716d2032c1b1804903db145401e87390dfd03560f680d483e7128437f40d582d62db45cc80d51bfa015c5c48b9902d62db406a811704e207cc05f4271975e14fc0298b9902d6) (ReplayFast.packedGroup 6 0x6444c3466b818a200438a80d10cd62d744cf466b85e2045c068866b01f603d45a982cd057209640ad892696bb1c2416085cf05e20b3408b87090b921d4c0f4818f05722d4e30485fd03b9143608280fd0c0a0b0417d899f0ef236b428640d181a22ce607e87148c3f378c39940d1818a1afc122843102722a7c4e4870905820bec3bf87270dc616746178a21050a27ac50283e901a22b441a4861e95a3344c30c818a8c3f187c30d8d5106ba3552450c25904be077431b88a0956f0bd4558cdaf024514364b6850d142d2a9e23a812712d92a7e50280ad133d2a66170812694bf046411c8dce8fa7045c1788dcf0472167437c86b114be156405bc0b70fa5297e0ad825e94a7053c0c44933899a1ddc29d450d81520b8428648ff91fe2882490c637090523fe14289c8919f100464b48898c6e1b1226fc3211a1110c640088890862137c4da473b8c06281226fc2c1085a261c26f89c905ae0bec3bd8db30e7627e4241832109561004357863709221b0c2c783bc919b12ac30848b99b5a173a457c3210781229e6d781269143163c36148898dc610c229dc4a50b3614ea218c4310df1181616c82db146510c630289b50862222435a88a1045a30bc0c548a191121ad40a78c2f0311039e27180e6886326d430286d70da217244508431114e15e4160870905f61dec6d988090d71229e160870905f61de43a98a9f157e06440f480ad168d10c62e4823704fe05842bc84310d720b0440488230e260e244cf4431953e2afc16c8191071210c40f348a18da2226c2bc82c10b92287c38482fb0ef21fbc3bd8db30d7218dc32c86c508f211d42518ab7167202b41f783d691370b343ebc23719d1181637c87d7136a181444447a5858225b43a6cdd11409181630281388d0b0acc15482b70e99181634286b50d62140c3d282ef02ae228444d862706fe18141c048a185660aa412d47d3816a00a23d2c7d310e21a1435a850305de182c09587a50342170c44d8627113f0e041d7837e913702dc0b782088f4b04ac0d086850d6a1ac42818cd50b1a1e9444cc491091210ea444c59d0271202631b865910111f5e3eb86f8903308ec31a48098d861b142cb84a315311f5e4da86d1101215b62b687d6901326d436885e10bc61f4c50f8801101215e435c4809858218dc32488090b2e1b0c438882309fe1c4c456880b85ae0bea404c899113613fa400c0fd02711ff646688cf09fd1fe62bc87668fe318dc32c86c50946283a3f5c6c70fcf136c41147d38fa61be409c859d0d621f960a7825e8a071a1c28147a5881e0e0c3d283348fc708e401447d9977e1dfa3e9c7d303320b343ec84e909d616e40ae81d90132024409c87db81f6076a3ecc5e10bc60bbc34688750fa91f4e2f085e305de1be436887d30b7a147c28b86b88fa7172410587d28faf195c35c47d5859a373c6f5823b09fd1f4e0cc82cd058232c40e9816b027e05746e7823b09fe22e446788b707de0d123e2c4ab064212e421b47bf824a0b8467d47b9894a27e22bfc6950afd1eae0b780b704051e96006879b8c4e0e023cac38b071a06923c7c19f04111e1e02083828e771cec510474d9bd6321c15c473f85b60b5c51e473b8296283a39cc03f18a11c2616c82d7154d1b2617786c88d7b08ec15c46a389ce138c34c46798e9a1cea2abc05b0aad188e3118ab1015628ca335c8b9015a227a311c0a9015a297a30bc0410669184619083bc8c0b0c8c2074603815612f409345ff82b607522cec4c705e21b622c4c5e309fd15fe34884fe8abb17242fb453f8416348a29dc08507c633ca298c41b086d14be0ce8cd48a5b0b5c6f045158bbe15dc10b86208a1b12ec093450985b6049a283c5e119a9137e16084cd0fae208c14d84db8e260bea174c2e9057110b62bb842c89af12ec09144b989220ef2250c59519f9120e190843c88631d4c3bc442d8442105e0a7818c881b089449943d1859a304a1e6c6bd0afd0d5e35e87be81af082c1ab405380a6035a1e5c21515a10f2628b859c876b128c67743b186ce32aa1d6c54b08dd0e861608dcc86df378437d40ef8a4603ba138c31104e10d8e0218c3686af0bbc2f181711be90c7624e83f109950a8615081ae8637208c132c7130711098e167865f04b9086615f82f483eb049c31180d083e70b9c33541ed8cb210ea0f0c4330995077615982a7029e074a0b4c201040a01c45bf414b85821eba0a4ccd502571a14308411385ae064417a82a304ca0792077c03f039e057a06fc3a7076e125a061c51f02f1027e09582ef017d01b608c811b01dd019e28f88ae80970c841c1402b80562d8201dc03b17560d7c5d2403b869e0d545d34037803a2022015c1490076012c5c9814b006e2e54061809f173600ac00986d100d900ae01d802b0a2e027c5cd80670bf6030c0a4804b1726052c26f8b9101be03140b440df8076046c04e809b0726069c0e78b7d0a2a0dba04fc03b0186019c01b8b950292012c5c9814b009a046c29b87a5197220644008b6b018a032c3ca84df01362dc452987d31722073c04f8b7c818700b40898b6a80db030c065806c81872e7c29d8819079601b602a8b7080cf00dc5ca803b0292012c5c9814b06fa019c2858b6b005a32e41d080df1735019e1878037007605240258b930296013401585170236044c1dd80a314ee069c0e780c516fa))) (q (q (ReplayFast.packedGroup 6 0x2ede0ba81fe847b08f415c4bb58a3a0752457c401115d14a635a86b102560cac29446559a1e059a323c6550c8e16225d9c12b065610f226bc2df09ad2ebe2718664975703d41214ba9897609bc63f8122974f0bd46ee8250974b002c4da4ba3862a0c3c21b4b33807e0962063cc2917da031c6364b2d857e06c22c4c5e10b11016e15f81b48017016c0054165965a0594599405b8dc2016a00ac023002a026a3c7c2cf0cbe12b4367469d865a1aba02dc05b0015152627885490f1e00a202dc05b04261a725cfc2d705e92e760d486c29737147428c825e973313d42768698972f10645cac3210d5d2e4e20883391a552e0628f85be8f0b1b443c24b7b828605041004b71840a080402b8a5096bb05c4101469d8d3a002a3c2c1f704fd1a7651186eb0d3a08dc16487850c6e09723c2cb71058e1a7411b805b05c60b2450f859700561b0c15c881f031e1d3c0d8814704b11a76097869c8d5310642558321086d1a7651186eb12da2dc434e85c9143e28141f78daa8d3b016c17182c90dd625b44e482df0dce28845b882c7143e165c0158b9316ba029c34e818f05662e043c28b7a8d3b00ac16f805b057208041178161140a0fbc5c6872f0e661cc46d98ded0eca1b0c2fc86a90d3a09b25c9cb71143e165c163863717231b0c40b8dad171a28125c7c4ed0b7d2e3616f860296bb0b24171820505660972546c4ab1519071e03b81c696732ce45ae80c70196308a5c4c421092d2e0e15f82fa9703045416386bb0d8e1b0c23a8637024e1cbc70d8705045e2dea5bfc623018a02fc1828c5685d308dc1744b7d83221efa5bdc25b0572051c0c781b096eb0b1c3d747958f2a0ae202dc00b025e1bac50f899f00b6261c0c8896d0c462dd20d7c191035d2de60c886bb13920b742be4b77943e2dd650287bf8ba61efa5b8c05b130d2dbe0668bca96db131c6ec4aab8a822aaa5b5c0ad019d2da60cc820b03a5016e02d8b61855a2d7e1668ce895a3107c34186491031030e28186f880b7002c568805b018a04bc1068199059a053c0e9858f005605bc6ef887514a2373c2ac823b0186097a1a8c35117f520061fa83a280b72004568814f00b60b34649405b829e06342a3805b07292d765e48c17019a317259ccbc9178203245ef4ad19002335a555c5430db1228609780be90030874005c00b13b5157e1a6855e80170bcc00540d185de03423a6c73d0c891c2626382f10aad187e16086c48b5f1a5c36c45a5857e261a2c8c65904bd095e2f1827481a3178c2f087d48017034436d800a8467195c0ab825e836716cc0ea416387de058a0b2c3e3168d058e30180ab0c3d020e05488a080172ce42d2800b010623fc37c82cf05de031434682fd1bd61dec70d8a1f10ea261c15f81b3095e059409c81630572063c0d08257059e345c3678d050bc634642ce85e90a8634520b2c4af018a1a3416782ef02ca0ae40cf823284af163c36581b1028e096a119c68d1bd608cc12c41b3930e031405089f90b32021461581b30d96051c12f4165859e0bbc062868d1bd612bc0b286cb0b4e16d42c8825e82cb12bc0b24163898e376416782ef1bd60acc11d859302c6169c70a416385660b3c367850704ae058a2c9c2ef0bc608042a8859c8b2308e411d82b30d1a05540bd813905de131c6ec84ff016e178c10442338d1a055409c84c701f637640ed4165859e1b3c34682b304ae141c09c8163859e0bbc6f584c71bb234142f181710b3a150c0c440838b4a002c17786f9018a21d4438868d1b9e08ec10580d703ba02062d485b709fd002e2d285af0df20b3c062822d0e12287c4378873144227244cf8987050a0afc0c8874d17162e3c5c687790ef604e42be8e1b098e0bc41178233046a155c15c8cdb100205940b18147035e06c404080830b22164c00548ad8cbe120a2d7c709018a28844e4828505fa1de43b08139029e0b3408b82f110020ae411780ff0b5e285a400c2b304b11f4e15781d881a30344511474d8432261a2d2c0d10dba288a286c2db0c050346068847701fa25b223bc2c10e99111e6d6873a81a3169406286bf048a10c44f580d1058214344e482d705f61de43bd877f1b5a38846d98ded143e28141fd85970c061b1c2fc85f512da11d423b855b0b922884281859d142e19bc19c84468a1b14344c345a5818a200406880c50d7e091421886e3144227ac10b89c9050a28141f48bd91a262b4430c87111a2a0d74688450d818a143440082d71391143616082fb0ef636cc28680c50d7e034450f84a113f204e443a82ef059a045c6e78deb04761f4c2f185e10f9e13fa286c0d10bbe08441778df50282297c0cc86c9018a0b3428682db05ae2aac51e88ad022e167405b8dcf0aa2056c11d85a503a52aae34687928a1b0b0417d877b1b66143254fc19d057122866d6811e90130b0445c466b8ae61ae2286c2cd0442053c45040d18a1a1c24068866b05820bec3bd8e1b1b66287c54f8809133e097c0a387f1130d294e2aa818a829305242ce47f18b2e06440d8466b8a1a1c5417884c7018a034433585570b921c2435f824508620b043f88abf15560fec17d877f1bda17dc2aa8a528fe3034454f83890ef636cc16087f10fc92d4e1fd89ea953f1afc37c466b8d7e167461786f90d6a294a0f4c5d31409034659c8a9f133e034433585c90e120e243bc875303d2) (ReplayFast.packedGroup 6 0x36c201bc0370c7e2b8a01bc63d04a10086010803709fd19e60b688b303e51956291815e8c470d8c0af8523077909e6645827918d9167e07482b884f309a462640e984f203a211fc2d7047d14e6007800d017502e66ec8768806f00dc01180b88a67090c15c452986fe1042074c0e9088d143e0aa8182888f18c4121443185be2ea21e2c11512d909fe256843684df372c39442538cb20972128c63b15b509262cb83a0848f14cc29c85f2832f072c1164165857a0bea0a4c2c10d8d02d60c882c30e09020e6d984a08103386c3828249036100e60c882c70d76386c38282470fe1009e04180c5027200e41378083029209fc10582ef001603f456389db04a6009c36e85df15c62bdc2ce8df50cde058413640278016031407e819905de045c013827f158e065c10586f905a20ae404083c5081e05946894081822e066417782d10572035c105859d0d9237d431880b504a2090c008809d010237a21e2c2d1183a1f3c316858884ff1b6c5114149807209bc10582ef01061afc4ed81490df2177c2ce8c371bea19bc0b0800b158e26d416089c904db08c416b8b9f0efa09b20a4c26f010600e437189db0d7e082c0628149086203fc33483c4829321d4105827f0da22ef42e486e313b60b044388a1f13920a0416b8acd05f227e43bd81491b661d3a13fc6e313b61afc10580d701861eac313827f078b1afc00580c515aa2b7c2188add07de2e4c567427f84160bbc6fa8161186e276c160826b1391076e0a88af48293035c0ed85e10c8e052427f841b0ee1076e105859d0d921eac35a80b51796076a129c2bd136906e6140860e832f37ac16888d0804f234c01382d10571052610581530ade063201cc083018a04e413781b905a2288c35d808313b6267c16c800b136a0aec0d383890ef21dec6ed8db30292179c3718a21050e0e8431e87cd08fa129439d82d904622e9c2be82530a1e065c01c859f0cf21bfa0a4c26f010605240dc41df80f207a20a4c2bb133e0b4451189db07121dec6d98a1f094227e437c800b136a1dfc6f687790d760b6407e8709139208c414081df10e221d415481c1039228141f781890aaa15bc2fb85c9029108fe140865483d312ac1e281e9078506e604180c50272020c0dc823f001626d44ed827f14450a8e0a9856b031909fe15e899f05b20bec35d877901fa1c244e482310502077e5c58cdb04fe077c2be427f8252315a0dcc083018a06e409c40218042006c05c41b98372020c11fc00b136a267c4ed82d90f0a0af417a87790ec203f44e486db177e288205ec01f003202f20dcc083018a04e413782210106002c43a89b5133e276c5118a1f05820b6417d877b0efe36cc6f683b50942283c4fc80fd0e12272437c81b90b3a172411f86b90aaa15e45a985f6847f276c00589b5058218dc35b8ba7028e06220dec7c30cf906e617881171bd6131c358823f05722a7c0de81b90a5108fe25581f917660e2c24b41e986421042041c6e104de020c09782cb0016031437381e9136a288451189c912da18f4118828305be111c11f42518f9e30aa11fc2c50eb6205c1288c130df507a6172820d03320b2c0b681f3186e1b4413f8101028a08fc05d8a511a46008c6f485170b11020e37082e504de0b2c005821d0dce07a44da899f1442288c4e4863d0d760b1416e8231050604bc4b68623022a1bac50f881d00fe142c3af818f01060a8c40b87350f1120765c8896c8ebf0b146f781d70ebe163c40e86fa8c7f18fc5a84b1d8c5a19920f4c26f00161bac4da899f1446287c1628b1d13f207a45664b1d98a22c744cf812f12da188c00586e714421bac438887516fe063c5bb4c51933e04bc4b682e10dd6287c03f8b9182c628125bfc21d0a160b2c37382e50572075c11f85b90b561994062857f017e2dfc34f8c6696ff03143118c64963b04bc5bf4af581320742574c6330842090a563cae915962e445634ae995d22e4457a4ae9963a0a0c5744c4b847e09fa620c23104a130de105816d05ce37d2617c4230c6909ae118828104d530ae0cc817103fa13fc2d58cd49853090415c402789f6009c1214c17803e004404e4c138b1e051c5b44ba784620a045d34bed858a12825e5c15103192f261c383e307ad2f060a8809903a92a9e14382f884df03145538139154e276c00589b504de1e1436d8a2101fa002c4da89c913b60bf43bc8761177f03fc50b867502cd2e46140828515c12bd61438af4954f1b8413745af85d616ba3d2c57700951e1614386db14411cee07e89c884df09bc511447782da07cc10182b30f0909be13784770dd61cea3c4caa70f991cee3d289da88ef09bc4b6847704de1e2400589b512da1cec4e48987143e165c16286e7144218f45c84ba58af2062a3a7c3b5141d1cee4c3873b08ef11dc4ed473b943e05b42cb800b136a0b1410986e7144218f43618817103e36b43a7873b053606c40a381828f13261c4b6899f0c4606445bb426f944604bc00586bb04de26d44c389db058a1b8c51082870c7a0bf43bd8ddb1b661f3437d847d01fa272411882d70f1209425bcc2d9043109be09789db130e287c2cb8ba5058a03f44e4823105022e7c16b87790ef61dfc3b08db31bda1b1c23e8b79133e131c50283ef0bea172413a866f04dd07e620e841b0485071e15c81f9038d2ef60b688b3025207ca5dcc66f1921)) (q (ReplayFast.packedGroup 6 0x1264428885710c212d426587c91b66216c2018c0510f5216e24c8c7507b6110443a80e30a5611dc440885110c212d426587c91b66103c25588670296221a071c52b18ea110463c8c7507b6110443a803b0b9221ec42b88610806182c462885b0aaa36843e58ded0be2163c2cc883905a2038a63cc139081e12bc469452b98ea0f6c2208875007613dc278801d004631e443d8857080620ac2f2886108ee14ac4698833017602ac64286e1110d321625a8c9d193620e416f820d033207cc425452b9102110443a84ab08ce219a071cc7509ee13c407180e10a5531e60998441081e31d6242827e849b08341264c05910e216c5ffc2c109412e4624f8b908107020c3bd4bd790f62144436885b058212cc3224bcf8936219a1aec35d17e50c3e371830e974f0bcc0034ba38f3e1f2a45ac2ef11692e461608ca496db37d45dc8274918f0b6417d430f91020c3c230886c861f0c3c46380ff1b3e20ca187c881118e0c3c3978db30dba221c24f814b0c3e219c31b843c966b0f7c26548d3822e2db2465cdad09ad231e3758850911f12d425b888e918b127442d48c18cb210f230ec61d0821071e12181c6917b0f8467948b7850e0bf245ac5df040922c66e588928edb194c167825c8e9b0b046574745858a37841da452b9bd217920fac0a905c207d2269c44110e911de01d84d310ad110623b827f0aee1102242c311061e0df223bc44109e213a4188830f09aa1b941be857a88830c3c188827f09aa0dea1b4c0e301c2004a13fc03b10ad0936171876c837b0bac23b403d837a1d1201dc30f062200f43fe803b069a13dc27884e906b60d9c1b4857b0d36321435a87471ae235bc126852b117a09fc46085bd090a35b2126c62506ce0d6c188830f08be11942208ced02fa331401885130e9209343a64369861e0c4401e83690c321ff61ad837106ce35aa01ec369007a18643fe48ab8986125a3fec311061e2cd4328c34f06b22fd213fc65104fd00f601e8b9106220d34278834f06ca1d1c5fe448589ee13c427484fb0ffa22dc2ca88d2807b2e4401d84f709e213a418884fb007a110c1a7845f117a1ff4460827f116e16f4469859517fd09fe187831504fd00f65c8803b09ee13a4188830f062a0d3c01e88bd118210dc25685bd116a2ffa01ec4e909e20d341888b91069e0d945fe857b18060c3c18a803d086e121435a8456807b13a4278834d06222e441a7836517fa15ec215810517d622ac01e88c5116100f634d8311069e0d945fe830f05021ad4602862504d200f45eb817d179d23161a68ba2917b2e9c462845b117922d645a88c70b2a232a5d1c369007604cc2084b91861e2e445ed452b898614aa5c8c34d06d200ec0718410966b2fc439ec36517f9133e25b82df172100ee188830f099e135401d43698e7a0c441878b3486a30da41a84b35966a2fc41aa8bf2966b0d7c1a78bfa8e7b0d9c39e4ae585c2329a564c21f029e0752295c311062a14aa460c4ab1745134e188830f0af20dfa267c4cf09a6376245dc8bb08c2230239ec311061e0db41ad8d688a2316042c28204807b144c01e873d0a212b1632f8c7892ab0b1c2cb849f0d8d19de21c8c75087503ce35280f2888b0fcc59a40f3888a19dc0794947958a2b945648283160119161f8859501b915362a689550b36250a2a6c5990b2e251a0c3c5410a9a061a288c42b0a221912655c6b3189d329e1fe80a91935329616d84b708a52df60578b7c993b0b1c2cb80dc993712dc24f86c8992f02ac1f686fa99230a145cf4c8787160f0a39ec73d029932166a6836717d532065ed834f17b92f3e5e7834f17a112262488489086d31fe24284368fef12ac21b431f807a1d243fb831e86df0af42cb836e98f7129c6dd4a3b9a3e28ec2de4c79846e0972633c2c10b2e326c5c14b7f96fe319c36d88f298cf319c47186e116fd319e17984c90272118407f88ec98cb15141a14c5987d623a2628c5a719a930be23088f2985716d432d86ce96f70af4553481b815e206a3dfc0af0f7d141e0d085068f73127c3dc4241848230ba1d6c05d07591d5e15b802b0b1e0aac0eb41138eae044a0b4cb7b02d10a8616182a081bb127c06e4c29823230a2609c31b09992efe16386c4977b127c4434bb3899a25ea5d4c017001a028a5d3c45f08ca22ea06ac0d512d1010628d8040953302a454c4b93802e003404d4b918efa132a30bc3bb0c2d068e0d1858c97170b3c3674b7f893e23d25bbc49f13e12d4e1f983f913c51f9e11d87e685d3045c174404180820cca5a8c99508d6268a2b2c56507292cae28d8332963336bc5c14b09857e262a57ec49d093627d257bc23902212bd61678d050d9d136609f84d88f8704fc3e14ae3896e09cc090415582aa011256fcafd08d62c6256ecb2b08d62d5204ac09500512b6e4ec8acf88c2277a54fc97111a311844b548b385b60bea453c66104b5207624f849d13fd1f9e3278a6a8fc7127c24d8a148f8705040c147ab85d61b6230bc5210c2d1e2617586911895168625b85a08f0b0afc160898c8efb0e6c0914769810a25923afc2db114d1d6e11b8c788e9f127c24e8a588e77127c24e8b088e5337ac3f182b88e1313bc27186628e0b0b043f3861e8dff052c1608de08df712dc16d86c989960e6c093460f8c1e049a2cfc1170b3d19f63ec82fc8c7f145c6fc42518582) (ReplayFast.packedGroup 6 0xaf4136461189561842328c4ad0fb50d861ad865086a30d841a841b3844a06ca0a2c145106518fe2fd863e8e2b0bbc44b46f1894e0a62346c2cf1589186e2578c2a8b4714646554551855e168a1d5c3ab0e5114be2d5852e81030b0c04041138f02044a2a4c5510a9109b6140826c847f0af411f426b857a09aa304c2c70fe114b626182750342212a27ec2870ebd13e6379813889b70b6423a847907ae1d643d6829309b513ce41c87c689d70b442dd891c8367025c0d944e1894a052226cc2bf106906e616d81b909ad0c4625a845282831b840a082d1118a13820a1c3ed16d50506275884d09d6031436e84f30dbe1a340a08143062213e46f582bb09fa0bec3bf8ded10ee0ff43e1822d09b215542fb85c90252082227ec2d701fa211a27cc2f109e71384275c3050f85138636f871486231b7c4384185893e1faa09fc6410c721382012c2db18cd006e012801b0d6a1362012c01b122a211c16b8883058204fc01285910de221044388281093e13ac31b82f70ef61dfc6d98ded0292061435c85550c3615e443b8853105a0fdc10f820b0bee209c41d85c915ca1674417418589f213f4188818489d71bc4438849f10820e5e140825b858214b436240259106218c251801b122a211c16b8145027e009431b86431082096c16688350dc6319c43b40259106218c2518915108e220c16086c510461c4c405401b922a211c43e828511060b5c00d86ff10c5006e441887d122a211c160813f003604744468c9110e21dec24f8db3121a1f3431b825f1081006e00d887d110613ac27e882f004a1994420892718f621c2012c82f003621f448a8847110604fc12f8637127621c4142888305ae0b044448475156d006e48a801b004a044448a884710fa0a1427984fd0d3221a433a88a5027e051412c82cd0b3a0e5c031882d10ee182468d48a589d613f43328841114a359a444c28511060b5c1608c9111aa1dec63d8db3111124ee160890d10461c4c6484927893e22c6160828711621f3248ac883020a21a407e882f0976244616082db117322e4091490d893e187a462c1171189235e6d98d0091ab218c37f888291a7049c05380e49193127c38248c585e237aa1cbc4f909d60e5a461c779170522a6163859707ee0372308c4010c212296441863d10f920b6441859710691bc609a8827026e1bc4426882d1119228e14082fc905b0b6c4168164911b04c4417482d8ef236b4301885c8de304d4378882d115204dc09888a3111a2294460c0ab097a094245fc77908ea200a3afc75f05f922ee1f08bba913b05440c148978bbe1b62440c54d127a0fac49d454d87f20fdc1f2894883bb153448689110b2a2452027c04f05920ad4674404f85c6373c0ee82e30592381c0e7825f03321af428f8179009e2204097813c809f01c40e7825f0a3e1b2c0cc85810bfa013c02a870082f308140bc81fe911f0fac571488787da0fcc4f948818696015c295487b8ca22fc243ac0d102d121b626987d50a820dea433c017001a02723e0c8c10f821642430c2db11722a620d0c1a118a1215e6d7812490a30e6c172484b8d261a3c2694845896e2a623f5c2c10fd500ee0cc803a907f0664010820f007707fc6f4803b03a120e66d681249037206c09248338a8618c426948058e92189439b88050cfd20ae1f083448fb7197c6dd47d58b02152c269479387820d8c0354765858222ca3adc4bf10251d0e31486b10d311cc63ad86988e53160c03a8390802b005457a4701802a1ca2342c0150fb5162600a85888c8f005432340b7802a02da068c01501a1182e00a87d48b470054342457f802a15fa0b4c01502d104ae00a812a82f300540bc4505802a342a27fc0150b4513ee00a8d0489ef005467344f1802a249a274c0150a09134e00a84fe8053005401444858ce613b41c844778436080a220c71305022e7a188c0150f860c4218ac5170c1a16fa188c5670e850c3e026835b18e50bfe05a877a85cb0fb417f427f87fa114a11bc01503ae074c038870082cf00541738199046e1e4c52f811b0eae2ccc0148055176d0256172867a80db00540478094807700542918178804700540368012803b00543c48588802b00744198015088221d423b803b10d900562208875096e00546cf8dad0f8e059c13f848507b6132c0118bbd115a2f3a0b3c44110ea005418a83110986367c398876508ae19bc0828015108a059c42540e3857a329201dc4611101008e22088c510e90076269802309920072011c0ff026221d423b803a802b005442840218332083c102401d90ea005418788d308ee12b437c4015826620ac011801501c613dc27884e909f604bc00e8021107e0874419887b0152318c2e988608a570b8c1068df4804704dc1878874803b0054071801d0046219c1a54313860a063201dc8bb08ce116446440158dc200ec63a8619026600541ed813710ea13dc27483130b7e11dc443840f03d22f3c30587c9107214ac23388968c1704dc43a8bcf099500ee01d860b10ad221e09b8875025e223a41cc8871b661b1c1638838912f22fc4618597112d219e09780ba81c7134c18780e281b30364069801290b70b6c5c1452b91aa22742cb88d686d3087420b40e38a5631d4220887500760074071885b11a604e41b488571bb2100c2618bd7110d216e220887501c614ac63a83db0076))))) (q (q (q (ReplayFast.packedGroup 6 0x24360cc820b03a123563298c1c86bb0ff41f683f3165d0d4661f835106ba35a2457c32b0fed213e2788810851b1c441468df48c6b107c31a42078416053c10340a594c6029452b480b8206213a2d8c5b11015229615e84cb08662a9a052c0a505c922161f683f3160521fe1f683f3166121ce140825b8c86096a0f6c419095607b242cc5df0a05213e07c8028908725141f889528f4704bc0da4751837a1b840da45a182da312a2aec3ff06420df20dac1bd0dbe06d2174c52f09a506d60da86dd037908fe2338a0c836b285c50c81bd11da27641748985036a0afc11f896b096e21646d8423f857e0ff436d8a1b0b421dfc6f6846708d628344f488ad136603f44e3855d047d168650d8c9110850ba647689d90b4206f4174849b10e628342dd8c1d0d03141c06b84e885d306641688a03192e0b944b587d10e260bf436d8a1b109e0a1417489c68b43168450c41b5930a06d44fb45a193b223b42d0899c87470afc6e8429b8d0216220dac2bf07fa1274042859905360c7423f83a30f461c4c3a881b485370afc3e487d11c361c4c0dac1b505362e0a0dac0850b3206d243cc5d318a921ce24e89f690d716dc2d484d28abb19bc350855d0b3920de3e88441857a11020deca1d037a04dc41b486590ce2942424c32d087920de0de88ed026227641608a031ba225aa0dec83705e606f241bca17027227644768849106d217e3d082e490ab15ac10b8d22909f26cc1438a1a90930b5c421c0fd138d20de160884305f5168626d8a02837b21244ec86eb142e06f4476812f109e21520dec6e711da04bc0278837093e25ac2d081bc90b302ac50148559432209c4c2439b85ca0e6c5c64851893e132c5ad84cc909327640978a1711da267424f8a03109225aa427c4b712d52126428884484e712dc139884490630ffc3e2413f90620cca010c021027d20060108ce28c6300846df4345815a174c1a245938b2a2002182c085060a30921a2c59507ea0d142fa8293051e36f21b7c5b3115d02066d986bb02920204387427785820b6417a877b0d76319c2cb819106de020623e80808423066410882ed022e131c37187150bbe164c15c8df50c6209dc34c44db8ba6136a421c49f0f021e841728a028ed70b1c3b547318d7a1cc241bc3ed106d06f60de8a1a907b0b1432246c78d8e1b120dec7cd136504860de80a7024120de1fe8b4080e701cc15c4255897a174c057812504aa22ea418c01108491e9624f87a490530fac64e481985c20fac0578c9a8fb71de440b82f90d5624323d2c4cd0d2f2d6c59a469185b62c64092468b8c6e1dc2341c6f70271013e106804e89bf156c1f38d9c88530c940db430d8d161a0c269430b85d61a4436c4309883e206214ec4bd015e1d7a14bc6970e29008641888730042127c44286db0042126c432849d10b2126443f846b08c2215426f886a8043008442f4295864221c2010c02110f20a54371887e852b0a541f2885507be21641ed802110f2119c3d28864852b008443c84b5061a0c2c26587c70fa21c4c14a887f08c221ac08288490dd6213c14b8c90852b0084371887880430fac25a83091b4217242e987c70f921f4441e87ef1b661c4c17788a5014e008444286db10fe119c230886510d612b408286e10fb621244278843057a3242010c30d06161aec4aa8773106e0a7414a8021069620a413f884e86130fac18440a597460292184cda108520c220b9c22b02e5231638a86f886130c2418584b507a509be13784cc917f0b0464848a586120c2c25a83d4852f0a5c14a8772912f2aac2bd443980520cb421c488d8cbe3072444c54f14e920c609888891061222e14286fe8d8f18dc363858f0f89222636f88888037083c00d4889910a22241608135111620a46d880ab10bd222e25e885e911304dc4274883910602b40548a6091072acc0558a348547088415144db815a0b641f684b509b6114c172829319ee1f1a3d6c7ad12b921f61738d0290ef169c26948718ae610041c14037806e2b845a7864316b121b610581f290d316cc708486385b2114a42ec2ef041e37d2426c3eb17211fae2ca87ea82eb150c35a857a8037006c0ba475980361d62296c01b0a591f5600d87d49097006c4254805803621b20b3c01b02cd08de00d823680db006c036401d8036007200ac01b002902e600d80b88d0b006c3424549803615222c4c01b0b11191e00d8646816f006c05b457f803615fa095c01b0255141600d850489ff006c27f44fb803613ea27bc01b09ed04ee00d813a89d3006c27444d38036134a014c01b00511f0e34f88048c2318442488b948037006c3e14847897e189a26cc3e508a5006e00d822709b120ee42b83888ed7165c3b544d989b22132417c3eb0ba602bc26d86fa89b3006c096821f042a136441d884705f61de46d6885d024a20ba3b5c3eb093e1daa429c1250f7e36b414985ce908f0b6416d888a8fd712943f54807858e13342cd8806828312dc413401b80360c14426401b8282006a420c63d0e0920fe24f82e4904f0ff464e41418282209a41ac15316d120ce25786ce905b091407740678d96019a405c2111bd1099e1b382668fe30b6c5c188bf18cd1eb64b983b512d11d6608c84f70ead08f64048d9e82eb0b9c0cc81ff02ea0b443ac84f7023208f23acc2d105ce06643ab86ed107d1ca615e85ce84db) (q (ReplayFast.packedGroup 6 0xa2602a8288854703141514113857e044a299c581100914ae16d8ab682cf0b340b34523858227fa288c9dd07d62752285c50b160e0f7c588450b87d60fc458144e58b2a0522258c49d132d0c0e16c830288ff16540c2444785c2312a1a5c851099a166c23f875483c3078417c43038b360612180c2d917050b8e5d989e084df0b04137422189ee377a0d1c93507be24da0b5cad10cae134a084c38f034502963c28c630ccd00fe56286eb020a2b14084816b007e0292106c11b101500fe562812f014e00fc5bf88f111b2223c474416b958a042410682cb02d60c4c4a8416b958a042402786e1007e04bc4a986e712922dfc26587c91b660c040b5821d814e2b8a0b5cac50212013c37084c9007e04bc4a986e712922dfc26587c91b660c040b5840f098608341a585110da2305c2728221099e1c94497416b807e25245bf8ac502120b8c106819905961324258821d05be1b24053834b0a220c0c209816b0055104e57488aa862700ac0b587568603240c47c8d01120909362a28456843b245434b893082132b143758108830f2464057894a82a72464092894a82132b14450824d0212061c5624109958a04241808c84821309341898ac5043a060c0c581530ad208741658b9f012a04246548ca6862709345628313030f08740c34313958a0c046428ac506020874261818b0dce326a126c03f129231cc4a98b7f09961f1c6d68c3e8487168c1bf41db94c62ad40558a36813b12d45dd4045808a202a01fcac5013a066410682e3025e00fc0ed886916e200fc562809d03b6083405281fd0c02062a0edcac5013a00fc052812f041a066416581db0a56015c52881d1173e02520edcac50a46027401f80a5025e07ac37084c303fa1724053820d03320b2c0818dfd0e5608dc546858f18f2294c3f1892b15c61f2c6f685f112dd0296165820d05c60d2c126819903b606643e7816f0b1230a4427403f820a2b1404e820d0546013c097819905961bac3708951014a00fc43281eb03a21c2c12140a5958a1b8440e809d041a0a8c16589510dd6130c027819905c62ba4097852309920d2c288840f06ba0c0c03f88ab096203e4272843d04420c5c62380a518ba02ac2678af2807f08340cc82cb007d0a8e015850b02d7163c0b5419d8a2e2ed2084cca90211054626185ae813b2b14450809c821306742f2409d958a087404e8151030e16cc5e0810882a3211404e8ac509920a8c0a88cab013a132456288450546104c10e8619082e10041ed85b302a21bd416581d703361414291831288272b142648845013a0a8c0a8821d19562ce2189cb510626102e24f8b88862709cc57a42a3883208746578b39172a10420dfc4e9067e15a41bf409d820a21145628523099202743758c9106020874165840f167229dc37084c3190a062c0c18571029e06fc15c8b1d04431064074843d0dfa115a04ec4c90816104c1518ac502a20cc44228419060208741658b3914ee14cc433809d0c1a007c0cd82210572111c3a084e518fe115a0a8c21d001a054418985650305104e562821d0a4613242098bcb1671326e5558aa6830f130c2d7810902a22f040c38ca8908b326c56286e1158a04bc1ed85230fc62112648c21d001a054418981830ad20e52299c867043a062c29984ef07292f2e433821d192213bc29985430a820252299c301043a0b2c5e58313082e29dc04e81bf003e14ca64dcac50dd6326a653cbc11955326e64d8ca7195f0264655c0911015329e562821d1671326e1ae8ac50a4604bc57e884592561f1c6d6884499230e54553c18b154e060a642c4c30aad00fe708803f03a531e61f683fd140d31d6663845698e704bc56245bd89262ba201dc199121a00ec4088151185200a2288c2e303320b2c70881d10a2216f2291c6e7158907460eb852303a12ba657482b894c702b40548a6298c70b144f04c5586e20d945f94c518c76277a625c0af0d9116a60a7859089e713cc6d044b9898616a42db80d1109609d2087c487097104260878109109d30fe47488dd024a236248bc2d705b2245a615c54f0a860e025cfc6d1173d309633088ae9817106402e8456981328a42338a14980b28a414289ce908b30142338969108a266a602c9a3108a25c25f8c14f16d12f5e2578014979f18ec3824bbd94022ede2338a0897472e8c232846b14252e8e4f3846713dd2e7e297884a971328a423589f096d723cc23388ea92470fac4914b5b93ae119c4ef4b4f8db627825a0c5890a592cce2338a28965f119c4dc429789860a5a591cdaf16f52936531846b14992bd64b9895d12e2259c6808b5b107d24ae172892b09952b9624f89e095c3126c4eb4ac5899203fc09c4ab388ae040c3da4aa78a3a15ea54cc94705f9296e26486f88a9b0fb42a683fd164524964dc846b135500fe01f8b848fd31fa44924a5787e609ca4a7c32906fd2496492894e946b0b645bd4a0d858223d24e3c1191711213e4278091005125264a483eb07be250a4a4c94907e225024a9c4b7096a24020cec19d03ad25460cc8cdc925b0b6c5bd46c9896e1b222f4cc07181617a4604492b896e368c2338a5a888b0ff42224221829e08846d449298bfa167248dc3f119491a5e494892d123624ac34b83b4924b255c3218924927b1634269493b87be1bea48ec5b90b56134a427c84f0051245624f849b12a1) (ReplayFast.packedGroup 6 0x2286233899a8ccf0b9416e89a30cce224e23085ae8ccf1e144d2849f13320fb425a8453078f0b5c07e899085cb0f1c46f82e5078e199a35ac3ed15ad199e4d784db0dba26da172c3c711be0b741e382f30d6a16bc33388c70f021e84172887f893e26ea172c2e5135d1ad623089b8878f0f1c16e86b490af12d41f588628d5330bc0da43c7878e16bc35482dd0dba118450484db1449200e21689e4878f1aa416e885711260b641798b0910fe227440184530ca20f1a44ec49d13f9215e35482dd10ae224e44986dd08ce284426d8a0091270bcc328885d88c206d242bc2f31006194445681b510a7117c4f7480396121b5446387810f420b9450446d58936284a181c95712260c0c4a246a985ba1aa435ac2f30d6a23ca354c2d905ba1aa42d786d51192131431b83f907da0fcc2308459164a2cc42418b3c8dab118451446a985ba0bcc16c878505f61e043d086a9107e282435ac46101fe06d2354ca2914160b94230881d0fc606d45cb840a85bb1b6c35482dd01fa1b5435a88dd058216bc259849f0faf316443146b58582127c2d784b307fa09fc43186b48dab1b5447a46ed87d6253236ac6d513490b7616e89a5093e03f43768907122e319a376c0fd05ba26941fe80ff037a12cc262882705ae29ca16ec78505b20bec3c087a105ba127c6338da101fe06f4259827f121d0b7616c878505f61e043d086d516fe0b7236ac4db14151aa635486e313411ad616b89908d531ad435485af05b21b8c513849f098a1c140c283db07f20d7431b858f08b227b43e28a108d531aa435ac6e311e11aa63718785118e1e043d08a27107e281a1e3c4b303690b766d0894c8343130c28186870c8e068205ac23105ba02d41e3422b84620b0c3bd822b1bb6310233cc407070510e62038380853b12ac21c422b8d761de43bd857d1b662e7210fcca909c637e201cc13313b626d401c8167144500e6096822b043e085415e860505f61dec1e2829d130e267c01c8a1e853b0a744c38277133d0a7615e829c8023004400681108c9b167435a86f88bff17fc62a88a08bff0d7c1b5836d17e90be6603835917f50a7655f8a6905f22d1a0b4c0930bfd059e0b3813313b5059e09686db0c9a05a40b382d1012e16ec47c896d11fe281414e899e8c9b04b4326465d864232b2326c16712da281436e801b05b6287c429899e82d30bcc0b4461b8162341a0b3c6dd02cd0f764fc8a0507ba27aa306c06d05e914b620c88aa82cf04cc0b389da8523106414884c30a5a2d04347864b0341059e50f8167130d16963ac84e8840f100c19081b682cf059c10342f587820f0c196838d005106863548ab282cf068417981670c1a0bd4184c5a50b4e16d45a0884b0c9a0c222d2c4af1716141c5eb865d0bc614b217ac5a505b60bcc08286db158e0bd43bc8dad140a15fe25e81228523196c45741a1823a0684148443f8c3612bc2f085e30da21624274841b14d61b54419843f056a037a0d0c2f302ce18340b682150f12062c0c1851d0b1206842bf887c8c1b267c5be8a0485231b6c14844e58b4e16d42bf44b983220c043c18b2c89170afc48442f990ae0be219dc2ad04430acc11d8178840f04b44b641698dba059a040c2c10502020419d416782ce27e206cc60d01b1057616887d6802b0b440cc81d31bd20bbc52f815d02d2178c2f080d1091600520bbc20f02da03dc0bb859a82b31a2408082150cf205b407b81830b4221f40588159005105de05980b1113a00a206cc20f033203620b3c9db02ce04b44b68a1f1446281416d87b909ca12f4401881682cf059c4ed40d9840e088200dc20f03320bbc168801b01a602cc06c8de903a21bb4435858902ee21720b3ca05025a25b450f8255133e12f436d8a211126059c4e48291050a12e44da82bd0a55059e36d8a2105b6059c00d89b5014e183e15e82870c1d224e096896d097a0b6c4c38ab1170510c64258308852325b450b8a21139212ec142867508620a4429542f991260be416c8a328eef056c01445938582164c3bb84a0921333d43c18b788e6b129c21d4113824a02bc39a811285ff0b64140823105fe2de247cc20f1bd1235e2bf86d883e708540f948a19ae60d9c603483585a216dc41a487b8ffa21ea3acc3830a8a0df23aac2cd11410486109812082b305642c4470187be1d5227bc20f05de297c0cc82cd116a31c4058875909ee0e74380444787be111a0b3c20f02cd1ffe0cf87fe85530acc154825c9143053c486488f87be2662442c3eb13e5220646b87c890eb0afc15e89088e1712d441b870a90db09d45dc820290d30fcc42845dd842e17745ae47ff85ce1ffa433c0b1108b02cc0144843858225ca414c85b12ed1b3e451895e89730b44177820f0332297c25c848b00561d5c2c780931b521b3c0b4815d0c9a162225cc2ef041e066425c8cb11b52024c0ae8874900b1d044b347a98ba61daa3b9c5990f511d561f88a068de71bcc40e434b893a0d2a2c5c08512b1105653784cd145d027625a870b0ba61f1c3f7809c853f1fbc6d68115070e0f4c19b8457082a1dcc14f812287230e442c582b88e8312d438541a3910a068a222c4451085164e25285928e17127459a409d87be02722a6c54d11011a5e1ae89488b430b9c2d0460d859a33aa300c4b5105117c615e8c628b630b442d845af807e1d422cdc19910d9))) (q (q (ReplayFast.packedGroup 6 0x76232bc5951179159e25587f709120ef420d84fe86c321ec3fe83610e7905c60b885670315121e2438c988c93195c32486b10f5122860ab858885670acc45385508ad315a42b884d290070bb408b8ce509f609723d4c5890b391d3e0b88db8873b083c0cc82cd07391cee02e89448df7067c408469d88321a72335c57903190dbe4178a0a86bb025c1b7411386ba044c45082dd122205a44b58a19130a2df45014169922205a424e866b14ae111c37d81128e0336cc48746fb826623a2335c11302d2244416e8133007e1b8446c895919fe25ca0b4c16906bb1bac0894169822604cc0b4423d93fa119c4fa416982d2244411e835d103a194457e435d86ba250c279894086bb0d74139423d822605a448882dd0479173e47a8ab7144d08f626186e10dce00fc26480bf0b9e10642558b970876309411e86af0a9a1044276838b00c215ec5b98ba1176202a435681868b9f1f8c49a8c7904e508f620c84c3184a212c483809482d3044c48882dd0dce04cc37589650dc205a4419803f0a9a293425a85cf099505a63708973007e2e5c0b48701047a29822e7c7c91b6616ce55e896e82d305a44ac423d92e61ea44b341698f5229b42338a64822705a448882dd022625ac24e84471405044e0b4811313ed05a611e86e302d113c632c87c10ae6101c3358455070105a60b484f11222044c11e85b30b9e1bec24e8447141211ac40146fb893a111c4c083df98260f7a2e7c49d088e2ac22d9c16909e22444089823d0dba16cc17085230b9e36b40928b31085a11ac59045b38a46244417085b30ccf36b409289f28b671de41808a970fb62a52278c11316b6194439d816913a6244422389d4881b277c188c46b13a105a616e8911047a044c53981690dba1d3c20682c105b20c444b3440d82260b744b241698dba25ca089c23d0dc6044c333823d122205a40da86dd081a291420282e1096e13c416085b30e5e36b46d987c70fb61b1c2658b4307ca2ca22d9c125140513c62028b450d222a7456e85b30cb91036206883b157510365aa8467169905a64ec8113847a1b8c488823d0cce232436e80f9020a044c16685af0b6610341128169020613c2089c2e1022628b420c84ab172e10ec31b86fb0e0a2d2c2358b268df702bc09286fb0e5e36b41f28db30ef2187c1808a92945b28b40928bbc945b1e141708dad0ef20c0451687db131528b654d84671549044e08a847b093e282c4e7811313192326333823d12221b745ad8ae5172e2324589846b15f5232617080af125e1b22333c23d05ba2444371896b01aa10644b086dd172e1dc431b88c90cce16ba464c83305b21e1452684b51192114c1f28a4e9067127c4b947019462119c516468b893625a211ec23d143208f4345891105ba1c045578832948b127c50e4893930a319c50e48338db62942380c6db14ce127c52283890f021e846d08a5c8ca7284423289ec8b4f1c044fd423d85ba2444345823d13ba25bc36d830d0712289a186cab90ef108f6345891105ba2aa411e830d105e1b6c442847f9722282a186c6db05b211fa11eca8d105e0b64186823d14150c3656882cf0ca620cc2da85a7061a224c2694a8d8db62a3255ec95912aa25ca554c68b12220b744b08abd0db61cec5544abd85ba244434589610db607b43f18aa8956f0ff41394a77812e0752345c68b1432244453b868b156d2aee59b846716852ade4ec8aaf905e280a345c91114ee2abc55b868b05c2289c51282c10fb62ae66d68125140d1a2e41782e114162ef424f8b910e0a10643458884956f27744888ab393c220644ea4aaf94ee2abc5598a2508ce19445084ab3922220bc558c65117792abe4ee8a7712221944556cae1155313cc4ea4a7785ba25ac16e891114ee25844b78a8d92ce25cc25a83eb093e0b04431447f92ca11fc4b94a7785ba194406a4a7385ba2582528cb1b10322c32488c869131d228609985ae90d3228437388689143228416e89109323202426b443585b610d2450c8690db62692449c5670d7121a64d18a510266224c16e899112ea22844ad84b70d7e2374434899708c206f4537cb9716a129a623081bc94c71f6c529cdad1b3d294616e89911223256c25b8911132526464c88a378dba2692519c49b1335264616e899112b628dc5198ac308c22af251bcac108c22aea519c99d08c2117c22c8aad157222b43468aaf15521274517c3f1099d10ce219885a9323269432888a11345254e2dd8097159116a64d083eb13310b762d482dd025e264a4a6c4ef175d16a62d482dd025e26a24a5c9bb12ee209c4db46b587fa1ad22d4c12d0b5125161458c5b0b3916a6097894505ba03fc0da8461129616a44ef494b81fe06d422c89d6928b04bc16e894b128a03fc4a4494b85ba03fc3718949959e06d24a2c6db13c227744ea87a912f5229e0ab88a6926b23d446d88e90f5223c23b5c8e911ea23c43b588da92632b7c230845f160124be4ea83e513a124ae22c84611425245636389d6921f23c447a895511b524366d986c685bb04b416e4909865a1412483c5e50a96115a47fc0eb0ee122163808884915f1184235823f115a27a21efc81d0f0a0b644ff8a0b06230f7c1884667829e06ca11fc461047d0b965018459140106be15f81ae8337066c40842dd85ca263c16e82e511b90b7617282dd0cce268c179885d0ca2) (ReplayFast.packedGroup 6 0x234204ac12b174e01b409580950266258204ac06d025602540ab81bd096605c4375896082e325644b9896f104e23620abc0950ea204ac03686e108c2292204ac06d004a04ac20c865112b202543b885dd11b10256095802500da2564328897311b22594167823280db009409584b7012a01b432c859102ae08540588171044207b46cf8dad0f8e05ac0f9811111fe20743e084cb0af20f6c3cd41ed812a009403680b1042a16440ab8659026604ac0f6849915ca36ec0f941ed804a0254036822101621964099812b03da044447f86e3096e084c28584ca8443085432c82a9016605bc1e581ff055a094a0f9c78f0eda0ab411c8cd9044107b625b81ed0426132a0f6c1ed09e2142a036c095016207cc14d850f057e009404a806d0ca6127c1648a1b139a135c267872f07b6117c6d989ef099a1b1c4fe42c9804a02540f9829b0a1e01b432982bf0591194e5148461143901b615f82db096e03e40818d9f0a561cbc6d68db3180a1f6c26689fd011e01b20f9c6dd03e5143e0f9829b13161b744c6878505930b6c531429b804a025409984b7016225ec4de8adb05be19444f081230e5e10346d98b97099a274a131c3f707d6279211dc95513b907ce012809502660a6c0bc80b104760b6c0f98b191b3d07ce16d82c91b3d02c610a816d01ee040428780290162067c0f9423b95ca12dc11d821309960f6c49882630ca6205c6d6812305be2b9c2308aea8ca70b1c26689550d8e2c1a131cb1b08c22c7a11dca9108c22a2a0bcc2150cbe1e3c131826104be0aa4156823b0472055c2c481790c362112164c80913190a6e04a8133004a194452d4213896e1f1c6d68d9f02460b7c4de4095812a04ac26486830ca613240958025012a084c0de84b7053604e432c82c909961bcc330c45f0767120c5bb42c98d2e120c2a6421383da1f042bc81390ece1bdc22a840f0701025609584c902721bac14d8653004a04ac26486f9012a06f4109846103a1084e25b84cb08c223cc1fe8a24812b025410985c2853704ac26483b30f8e36b425b812b09920a6c090813885370a6c3e38dad0f92194c25b82b305be048a159cdb3139e25544e5429b8f8e36b425b829b024225ea14dc2c90ca613ec012812b05361f1c6d68213056606f2109c2130832130c04a86af0b1b163c01580de85931f1c6d684b712f60484329897b0b861f1c6d68025025602543a882b389ae25e204ac2c9012a0acc2c6825f04ba22640ab823b0b1224f22c6c21305de1984327858909a608043c6858d02de1caa159c2b30c9e0aa2329c12b099213e432986f50271194e01284b70256132434783b30ca51a3e32887510ada22b43a14653804a19443a887c71b5a135c34686e1137915b634b8461113a132a20ac41514a90a6e14d890a86132a3c53e8a2f1509009601286db06110e6e544845915150c263ab812b0612009436d80d486130c2436e8024861312dc01286db07360b6c2b68a1114262e0c3c087a1063a27d418488ae8adb0afc24d8467047e2894184891b13f90e6e01286e113ae009409584c90736031437081388737009436d8b5b08ce04cc4794025825600944ac8025073613fe4c184671316216422c8984873713fc012839b11b62624099897b109a260227fc02513190fce3d4897282d72b4434385030bc617842c4816b17361ae2012c12b004a03544b4845908ca1fdc4b5423d8c0223a2012c23d0dc61f8c37384ff004a278450a82db08b21194449856d13e1009627f87e3004a0fca27fc653142215b422c8a18847b12dc1cd8ba316d62ef411f8c090f4a1a3c11e840709fd1a3e300876889ff130c38a868f185613fc28a4769944a119c50843f387e6116423287690ada2c343008b168ed32bec3008afe87e72c543008b0a87370e6c3ab839b0ed21f8c1f986eb177a325c5ad43f3818a0e6c49581bd020a1da43f18bbd07e6180410282df13950e6e1cd898308b211944c2856d12f90e6e3b484b7018a1b8c3ff86e3096e1f8c082856d18f20e6c64e86528fff06f422c87fd9422209c50a4769818a1da4095896908b211940de87f792c615b656886870a0615b42c447698256035211fc23f1256286a3abc98308ce262a3a7c4b512cd0e6e505839b139d1cc646589cc8bbb18dc4198973177e208442f89668b1711844c544fb893e26321f9c7e307e6119c27d8b4a87e71f8c1f98b3e89f7081416f89cc87e7081416f89c4869731444eb42ed88c22822167c58b0ed228aa14dca7d07362a1a119c3f3069508161f680ab0d91051608d87fe82570514094864905da097c1548233025605ec0c0820905361ae2095c20503fe17840be812b0d7105162ee82cf01fa03fc09481450b3a178c2f084fb1006097c11d88a0828b0b3c3518b99028a1cc4130874f09f51cc607d80f505da045c3428549033e1cc20a2c2cf098e0bb4555814510051d0e23088528bbb132409781d701fa03fc09486f90bba1d5c3a182a88eaf085c45a41d7898e23120e8c49f145105561778a5f059a083c04b81550eae25420aac2cd0332083c04b808f073a075c0e8815500510a662ef84ab098609d4347869309fe141c425866106560a6214bc9cd052e286a376c3fd0dd91cf639e8972811f067c058838d011e01f20aac0b3044101b60368029065a05523d4c96f0e7b18044b340958bc61a4c04a41d98ede)) (q (ReplayFast.packedGroup 6 0x1a5c0d186e3110e11841818918817b01cc09687a301e602e416e80bd0dc612cc40e84cb0f9236cc11d81f305c502f601280f305a601cc09680a101720bc408b84c9081e170c1168d3903ba2ce405e823901ea03f409540f58c9a30ca079c0b900e604b407986dd0d2d03ce36e80a10992103c36d822d1846118430988f2817304a405c40e98d62191c2ce40b980e602e401282d305e2131c09681ed01fe1e8c07e80e90e2a1b8c2cf86a3189e067c21e8685065203cc5a9823281e712cc40e84cb0f9236cc22f89f108c20882074c12d099203fc3d184b30e7603f403980b9103a009416980a105e207b408b840f0d2e132c3e487d10e26117c07980e906520c9c1c086850c9a067c2c4807d057218b444c40f3804a26ac4e888a3056629fa05cc073025a02840f684c90dba103c05c80f3065204a426382f101fe1cec3428381033e2aac03e8899071e13a2079c6dd0db604a4039812d0d2e132420780a1004a03fc3d180fd0466031c22f8946817304b403984c90dba103c05c80e981fe094a05cc1ed025a01cc26486dd081e1a5c36d802501fe1e8c07e873b096610f42b6865b0c961f442c487130b3a1a8c0ba8a9913a101ce09780ff025a1e8c17884c703da00940fc80f300e60f6c1fc83ed01d21b8c05c83210c2216b44948383189e2aac2b340e980e631e40fc40b988c22c92039c02503da03cc16980f501f601cc37184ab05e2131c08b80fd01d2155c5cc86a30f2a0ae405c81a51556003c0af818880e70bc4263859d0c0e176c2fe807281f703d4079812d03da0094264821f05161be4096822d099200940f6821f05ba03ec1908243090503ee26484110d6234f4689824f194503d601280f305a60bc409681ed099203d417a80f505160b4c17884c7061103d6255859d03ae191c21e843b0656106c2c440f381e607b436d812d0f461d0c190828b0db612ac17884c7022e03f407d80f517321a8c125849101722aac1bf40f383da1b740968299004a07b409686dd042608b426487a30dba167404382f1084e045c39d82c9047e120c21e841106c603cc035423f8d9a1b2c1544213847e07b20fcc12d03da009410982d305360f6c0fc82ed073200940f682f1098e045c07e80fb01ea155c125841b0dc62e6434c8073155618540c54399804a07b40968213053607e417682d305e20bd6371839885db0f6c264854d06420e0c32685a30c7e1f120fcc213025a1e8c0f6859d05da1b8c2fe8611046501ce255811701fa03ec07a824b05ea07e403942ed825a16742e4876a8537084c09687a305da0a6a1ccc11701fa03a435182b9189e067c1a8c8490d090a6e0968b7f09660a6a184c4ab022e03ec07a80e90496339415c8491033e1a14196843d0b462e0429483bc85db1b8c617421f8b3a0b4c1788117043e021c15482c981fa2eaa154c2b90f2a31f40f4429b89961c043e44213825a07b436e821305330f6c2a6832104a703ec0db423f847e1672109c12d0f46094c14581ed0db62dfc25980fd17321a8c14c82dd09961f443898212853303d407d86db09560bc426381170252092c24880b904662aac4a7854882eb05d41a842138426118449c4213916e084a129c59d03da04b45bf84b301fa08fc471802510ea245c229424b8956125c1c6829c847f178c2f0843f09d20a9c21e8a6b0656162211dc46113f908e650389fb131224cc51341718d6a05c2119c46108be24fa079cd131a5634fc651845f049603ca110c9fd099a262a0f6c0ff025a1e8c259823f03da04b447586e31306284441386db1429084e48c82d906022dec48941f3857a1f4438982fd118e0a1c4d141ed81fe04b409784590369071e1408287139906be447899682e3248c48f412b810e071a04ac8850b4d00460088ba907b2028a012c245004a0b7404a81f302561b6c419412b83e60914012811305ba11644b48245004a044c22f81af03da21a40b8819103e6025425982dd0cb2164444c86e3028e084c16c82bf0602114c25c812b0ef60f6c2c7807f073236cc268841518ce2962109ca4b1482201c2418a42840b11644b4417183e609140b841f3835e09140128095022607cc3f1881d0cb219820f9c1af048a009443482e1012a044c25981f303da1b8c091872f1b5a36cc3bc8301047627820f9c1af048a009443482e1012a044c259844303e61a24091845f1b5a1de437382050f0a0bea102c39b0ff22a0a0f9c0950dc606bc122802510d20b8404a8113096607b422f81f30cb208143c288b8840b0c242418a8283e71164221839b1536264454041ed8dce02520d7c6db012b0254122802502260b740bcc46112e105c601282dd12b102561228025022611840bc809510d205c40f681af13bd07b62308b1f0d222d2a0d7c83b05d905e60998095048a0094089886908c2074417088f3040a282204ac245004a21a404a81130d1a1b842308171159e0c04398877882e30914012858b0225055e3e8871306022582095c3010f0606ba04ac245004a24ac089406d892a1e52012c4c90256009403680950cb205ac0b88133042a02c4110896102ae2564419897312be044416b88ff18ce1f044b78579174a349421c4171812a1b8c0958095099213e40b581bd096601b40b841578d1a194427c876d04422bda04ac06d004a04ac04a895912e205e44b983f312ce12d43d289650532) (ReplayFast.packedGroup 6 0x51c06a80f501b62e5c5348a2881b7036c0b2c6eb0149036e06a8073096e068c0b281a3093e1afc05280d500e612dc01288a901b623c41fc84cb0f9236cc3e686e71449068e05281a30dc227c20d1c0a501ea11ac3708a2882cb27b441388e480e706ac06a81a3014a01cc0128165045215dc0c68363070610044b988d912ce24cc4b2416582ca068a0d5c073035606be2358962835701cc07a8970834701cc4b7814700e61cf207dc0f50eae02943758073034625a407d84b7028e1ff20d1c0f501f6068c0d583b510421e8441f8bb68357051c07a8b328347009459740fb81ea03ea0b2c6f50149051e37080a481f703545b540f58dce029206dc94b11bd035609980a4817b08144b540b395b20ed459e40a5814a01cc00340a580e602f44b084b712f602cc4e980a50dba27843d289d4814b029405e807312c202cc4e989dd07e2127410e40b3817a009406a86dd13c22b940398961096e26a40d780bd13aa0094052897b01aa1b744f08ae5080a26a4161807312c202cc4c981250e5e36cc06d40b381661b8c5ad8b97040d036e1da891481ab02f4052897b00e625844ee84b7014e009428889d5193a2df44f08993095e085406a816d1a46034c06d8183028e0d8c28e8793077e0074272848f04e9035636d89bd15b60b7c1488ae10d9102f607a80d500e602f44b384b50dba03ea05ec073017a035607a80d4822b273c1da89c481eb12dc05280a705b6049c6d68779004a059441440f39396056451240d581aa01cc01281a281ab01cc4ac896f014a029c06a895b05b20c043bc875310f2259a06ac073004a257407a868b035620ca052c073099204e408a84b7014a03cc06a8025135225ec4ea82c3037e274c3d286dd13c106fe4ea84b7080a1b744f08ae5037e264c07f812513a2243439741bf880a1b7457289e10bbe11dc0df81af925e1b8c265888113bd055e1188283190504560398961014b055c08a80a501e6075c24e84b7035e111c4c086dd07bd06be0d7897510a228da0ebc97f132e0c04333877882af0454052807312b225944ad81571009069624e8446822b029407980d50bbe086c1778d07022a101c07280a30aee1e1a08ac6e30dba01cc01281a502e903ee4ac896512ce1e944b940a581e6035401284050dba02940eb80fb06422e5c0db805d06f903ee0ee86dd096e00940f986e301f607e424f81d1134a045450541f996a211ac07f8a0881f724444d780fb137507ce4ca89e5107627c20eec6dd00e600940ee829502e90776039883312b6259c4b182d9096a13620ebc02501e6035420286dd00e6086c2ef8203034606940dfc321172e203c1be41a584361b8c2ef820302c200943888743171224944938a1b052e130c409866f04d9068e37186dd02eb20cc4ae897312e218f4230839703b9045605784fc81f7127c07f40f381e62774079897b022a03ec079899316fa275208ac0fb096e03cc06a8025135225ec4ee82c3022a274c24e859907e2191418e89e10f8e1f2425687610f3a1b6c4ef840d08c2276420c84c3020a08544ea89bd00560e7c16f8231050622ac18b886d0b0e06fc244411593ba144464e89e10db60a4456d40fb82ea03ce07980fb022a26844c4830d0601045607d811501e5068608d824a822b06944ba882f130103ee08a80fb01e626244fd84330e82281a08ac0fb01e60b6c06a8025131226dc08a8a1908320a440d08a27124e289208ac2bf08c2117c51289ed0db6100c513849f0d8e372c5c140fb81e6075c25b8025022a25fc4bb80fb0639045625b885b0f021e8418e89ad096e216c3c087a1063a1dec6d9895513fe1dfc6f68ddb1c361de415f82db022a0254652847b03e627dc36d8105098627f40d189c083e7118436d89fc83db10640d041d781e600940eb81a509f625dc07d8da11301075e06a81d70db60a442c5898483af0694079c0f303ad07764b5810512bd075e039802512ba25644ad83010ef636cc2d986db12e211844b5810501ea257c23d847d05fd03ce0798073017b06a405e40f381aa01cc012895d03ae0b5c4af810501ea25ac419846101e5075e039802512ba0af417d877b1b6616cc0d5c6db05222a7a0d4c49d12c902f607a80bc81f70af421a40d581aa03ec4eb40ff85c202bc1f286c881f7119406a80fb004a2d6c07f89d082eb01cc4b040fb81aa25ec4ee8b5b13aa18045a740d581aa03ec0ba412b850214aa07dc2db004a03ec4bb898302561de440b8b7b076a262c377898c825736b427f812b12e903ee0d480fb0dba1b8c50a8927142503ee0d4846705b60afc17d877b1b660ed407d41a985b600944d888c31b5a26bc01281251222116423389b310b226e20bac0d502ea06a43ab89891306126c4c08da10f9236cc36d83b5131906a606a81a590b6294c3bc41a3850e0af4118857d031e068c2e485f50bee06ac0d486a70541068e17782750412067e337816104d905d601289b7136225dc24d82bf194a0fac4d740ff8ae6067c33c40d581aa01cc4b2802502ea03fc40240d582ea01cc012896901aa11944b18871033f0d8c2ba417580e602f434580f580e625bc4b380f51b4104ae092898081ff1f246d986dd0f5903ee37186dd145103d603987c90fa236cc3898abd05fa0a1c079c6db12e102f6012895c8173040407b802880e704bc07f80b900e604b43d180f3017a)))) (q (q (q (ReplayFast.packedGroup 6 0x5c401f81bd096621fc26587c71b5a257426b8121134d025609786e1013a1bac039803f0b5e12cc3738095047620f432940a98966118422284ca813b01cc2d786e702f2023c03982cb0dce16bc25986eb013a11840e887cf014a30bc1fe84cb0e621f1a052cc3702da007204ec073012b16bc2308a24811f1b8404740938b5e01ca047c12f00e6024c04a8911058a127c00a803f037a12cc37584c908b202744ad89a11336068c1fe84cb01ba117c4cc87c90f96163c4ca80ab1b661c9c19080cf0d8a01fc31b808e813b005446e40958126127c00a8073007e06f425986eb0992025463c84cb04e61f1c3e487cb12de259c3f78db30e4e37b405685d3013a050c2fa83d70bee259403f858f070a15540f483690f59025600a86eb11b223a440c88f08127269400a86eb01261bb44b98a0b012a173a049c6eb144d023e24481e8803702ac0548ab4802b01cc00a812d0266006c4b089d5011e1b8c4ef408f811e119c3a089d713a60d74188408f844a1f1c3e48dad1b6604944c9819909ee22d44d480d31a0216c44f0401b826604b40398015044a023c20386dd017a024c0cc84f70dc6177c45a80a702ea12dc16d81270e5e36cc2bb8515119e163c0a4801a81270054371809300e6005404786dd017210b405240bd8fc60d7440e40a5814a282451489b9034a04944fe872f06ba36cc1da8a12814b0b6c05e8927014a20e44d740bd85b612dc50589bb015e183a05cc9a31222249c4d24093802a023c09686e300e61b742168174811f04b400a8073012613dc3718225033222d404782db096e029c0938dad0e522492049c01501261b74371840a812700543718093017202f450480ff13dd02f604980b9002a02f407a89af01fe26aa05ec92703f21b744f840b983f22652049c12d011f06bc4b8401b903a27844ff89731276282a00ac133012627740968961002a006c57289e10be202f425b883d13a6023c4ea8da10f8e1f246d68db3076a1b144eb8637033621244ec84d7017226f200dc093025a2584039801b017b264c4ee89d50a2213cc04ac5d308f2050200dc20f0332006c2758511137a274c24e84ce802b024c0968961096e277404a89d3063a1f1c6d6801513c219141478122802b02544e989a900e60054488825513a902564d4807302aa2444559888d1559024e0498095025a25bc05e8a27124e03544fd80e3030a2682071ca070e821f4438988a301e5035615e80e31342281c24f812501fe1cbc4f68db308060352071c927096e0af409580f281ab1b1c1da8a10817b0254096896f012601cc16880d5093a27ec04b85bb11f202f206ac07301aa02f64d082db0db6281c5128b230249025604980bd012a127c07180fb06de269207dc093017a0254071849f00e612dc15e812b02ee273a071c093017a025424e80e301f6057425840fb812a1b6c07184b7057a03ec4178a09050e14aa07dca3313461184537899c81c701cc25b82bd0db6006c0e3852a812b12dc15e80fb0342038c0d1809510c5068e4d2883d132d038e0d080fb01c60fac1ed82db057a16a41318a0b07121c143bd86431b661b1c50041a181f60af40d08073041e0b6c25b809701c60f6c1f58a0b1012234a07dc073057a03ec0d0c095194903ee06a84b7057a16ec36d80fb105e218c5de83db0cba098a07dc2db096e16a445289a281ab0b6c25b82bd041e066436d801b09d6071c04a81e0817b03ec05e812d106502f607d849d01aa03ec04980bd025a1b6c4ad868b12ce25c451a84610efe25ac6f68b9709be258a07dc093017a0af4096895b10ae259a06ac12d12c902f6039820f033204b405e81a909d620ca05ec073025a0af412280bd12e6259c25a8da10c8a1f243e889651b661c4c04787ad0c3e228c31b895f109202e205ec199041e13ac4b2801b12ce1c2c4af4093817a035404989fb034201cc06a80d9136d024e06a80bd0126289c4db807302aa244441d8a06812726dc03980fb13f6024c0d0c911030b069450340fb859a025c2dd88d511f2289407ac46101e9035605e84b701aa03ec1f8831d0f9236cc5ff89bb030a244412a847e830b036403940fb81aa02f407d89bb109a26ba07dc0d5017a068448880fb105e0b6c23f89f314160f6c131849f030a1c142c786370f8a0b920d0c2db096e01cc0aa881d0a46025422940d5817a0b6c25b80d50efa0c7206ac07301aa26b4049891102bb20bc4f940d585a2025c2dd88f9122220bc56489ae817b04b44b7895d034203d406a80fb09660b640ae883312e60b04322870510c6259431b83f7017a120c4b1415d834203d4259807312a6259418e87d10db61c4c4b882fd050a05744af41a180e6024c4b982c102aa25943a78644812701cc00ac20f05de024c52f801510ce163c2db833b0056373a0cdc4c3083203e4081816983420a7208ac7c90fa236cc38988a302290596255860c828f0b640f34141897a206a089c4e70861024e049839c81f7110c0b440f5848a044a06dc0910335035612288688077082c01d40a585821f6a050c4a3179d01ce03980a5004a25dc0a3898d01ea262c68088210f4204cc46d883f130101ce0b280d501421afc07a8073004a036c47889b7144a118468081bd102e04146d689cb171a281a06dc0d500e602840a0823c814302940a380d511ea036c2e180a113fe1dcc18240db81f6) (ReplayFast.packedGroup 6 0x31e06381f916de30620edc1db030e240a108c64b0a61083e2ff8383007d081e0b3819a840b203c53d81fe84070ce401f41f9819603245e141a1870206820f9c419147501ce52f807283d30b3c46c41e786c200fa0d5c365007d06860d5803e821b068401fc03f021a1b7c4f8410d821a274409b803e821b079c0f482d705b626fc086896283d300fc0fc86bf1ba61ba437289ed13de1fac17d80a113c6279c0f981e912c507ce0f3803f097e10642548117092e0e3448486ae83cf27a401f81f903ce07ca0fcc135007d07ce098896283d31de46d688e50a1a27920f3c4bb058223946d880ab13c9075e19381d683c30bbc3ba413b98ee149409d806107160cc20efc027026603ca0eec02701e5075e36881d38fce16220e8c05918b5071e05c82bd0211067e17787150bbe06640cf820080af335c20b80570ac901ee03d82b882431cb433940cf8242165c06741c39a8217ac6a140018a7a0002042c085022905662da8876824f04bc093828102b106fe62281bf1ac617bc6b041bf988a06fc2f68d5e837f17ac62241b98b720c8c63441ab83560db41b5835517f906be42587b081070b0404141ab85f20dc41ad8d7c83530bac46b41a7854a1f4a0d2c135025a083c06a815501d2088c0848167107605c2041c0830ec9068e09a88f0834332041b3835b1a3904560d08959026204520d0c1a511b6068c0d041a5826a04520d0c1a112f604544c086df015609444c641a3897a26020d0c137022906762718b8e80571ab40ae40238026008c15b82ab0056163c0e981c28337002c0794185858232820bcc83b01d105de0b38170800309a431287c30cfe0004406871d0891001e00383dc82cf001c0b34037800e00da0bac007061d05ce0038b5882e3001c5114165800e11c20aec00708e505660038aee82af001c50b4155800e25b20a2c0071479050e0038a388283001c523412f800e2c12095c00714f1049e0038ad2824b001c5654123800e2a8a090c0071541045600389868213001c4ed40ff800e21ba07dc00713f103de0038a0e81eb001c51040f3800e23ba074c0071409038e0038af081bb001c58740d5800e267a069c007143d033e0038b56817b001c56a40b58e121d1a00ec16d016a30dc105853f033a007205ac59b016a03f443240b581a6166a059c69304ad025e28b879880db001c4e4404f800e04d40b38a230073001c09a89b5007204d409680070582285c4b681b9139100e601c8159000e04b409a896d140a20ec4cf403f800e27aa01cc00701ba001c06a8039026a04b40038167017200fc003873f050e288c4e4863d009d00fe05c806d000e059c511896d05b6092401f8a1e80db001c1438167012e01b400383c5144627244cf86bb0cea02d204bc0070c0a001c1438a230e8a283a036c00705d618141e281a702ce0b4c00380f7050e059c15f81a71446267c35d824904de06445bc8a1f13f20e843bc84050956163c2be8165045e0034036862302e500e600380dd000e035400380b301c602f409a812d000e00e44c3896d012e001c23189eb05b6100c3dc8840812f12ec458892d0f721de404b8dad019e0392071c1351445037609a8a2081ab04d450b40bd800e04d44da40b9800e26d2059c007026a059a056c321119a1b2c21b40a98da2042442540a581662d2a04ecbd91a26033460f40958196315a013c007004d024e0558156811f0b5c027c2c505ee1d3423e822a807f177c177821702da21f43c482010d2a21542a8400b800e002a012c34d00d1005625d8860800f001c047804f004a0b3400a803f0172084416e404f800e023c37180150125001e04a8007004a013c26480b9013a1be432487e4813b001c04a802503320b3417780b9022e1af4166814f01ae21ac5b44073859a051464981010eed001e00a8073014a027404785af02e2001c26282d701fa269a052c08f1376005404786db0127024c4dc409d811e013c4d44095802a023c16e8006811f023c37180b9013a005403985af014a03f404a88f1140e272c41b883e812b023c05480fd002a01cc2d780a5093e1b6c15e84b3099220f405683fd04fe037426582d70b1e04544e0809501d20d42056c8e911c220dc6d040a9802a01cc2d780a5093e0af425980a911e2268463c88628153005403985af014a127c15e84b301520ff413f8863078d02a63eb88dc814b023c00a86db057a12cc5058a2711ea136c4d280fd139e0b5c13f87e3103a117c07483b2813b02e4027801500e616bc04e8459011e1b6c2f88ae5096613244ee851113ae20f406e84cb13a6163c3e480951b661b1431b8350813b013c5a7808e812b036c03881de811f0054039808f0dba02f451280bd011e035404e80950b7630740568a0909b61a044d1409d80e6013c05e89df057a02740da889d011e1b7405487d10e26228c46380a481ab02f402789df00e6023c05e86dd144a02f42d788f309660af436a808f04fe0b6416b80a5934602944e640cf814e142205ec0150127118404940b9802a001a052c8350149001e0278006813b00fc039408f812a023c027801500e600fc0da8461093e0274504883f192e1f444b88713114603f44e6409d809e005404e40ad809e0276039803f0d510256027801500e600fc4a4408f80e628a40278015007e2172027c015025e01cc047804f0dc2023c04a80730dd6)) (q (ReplayFast.packedGroup 6 0x59c0ee417589aa06820aec15d17be0514695415d828205ac5ee402f82ba2f340178bcd03ae32d402e803f030e32ec1bb806b03da306c0db844302ca1ef438f8895019605d20f6c03f019a225438d878b02ca110c0db41d7830e32ec5e681d7179a061c65d8375005f00bc65b41d7828a331c65b41878aaa06320bac289187505760ae81ed198105765e6802f196e05741a4402f805e05120aec02f051632da017c1d7009a325401780250e361e2c0ba8cbf085e05743558cb282eb05d461583370342013431486b3030e1c5a0ebc1d7196a0de40c641d783ae05d6660817503db1a9465941d7866e0c5c1bf81d70d361acc65f842b076238340ae41d7866e0c5c1bf8543006601341338025197e1c5c31481878e1a075c0c385370da232f20ebc4430d3209f40c14133840e066c09986f883a704940bd8d9c83a305b40e8407385ce01ca03cc16702e2089c084812d042a01e20e8c1250bf1073e1638114839b146c3cb40ad864202b421b838b0b49020e471808311e9071e4f98a070fd6282a0e1c1c3028204bc6ba41c39ade02f46c041a5894e19da0b2c34d02c9068e1a6830682bb0d340ae4187869a0cf201fc367007d05f61f4803e82f70f9c01f417788d200fa0b6c3fb007d05ae1b6803e82d3118c01f415f88b600fa0a2c35b007d050e1ac803e82830d5401f413986a600fa097c34f007d04a61b8803e824f0dac01f41258ab600fa089c72d040902d635b80b480730bcc01c401b8036061a088c4a50cad013e179804e820f12b410840978bf6025a07dc1a514ed03c627a81128167130c05940e38dbe081a040c2d7010100ee01d855881bb003421440a38dca028a05ec35f007d028e0ee8105014502ee16d857e81471b9c08480a302ee02ec05e81ed01ca03dc439806c8147028c05c40bd8dce028c0bb80bb0a06172442c80d3025a130c34380bd10260cdc06e80b90f7203ec5ff88171046110407140dd8282049406e812f097a0f841c38bed09020f4a05ec1770dce028c0e380bb0a06172442c80d3017a0374415812e817b05dc3dc80bb0a06172442c80d3025a028c26186e70d0e03c40938bff102e038c1408143020e02f2071c0e3028a041e25e83e1053d03c60bb87b9014602e407b825b00d902ee0b380bb02e1039625180f6817702ec096807881771b9c08440a38dca066c37386e502121b94096816b040e02360b8807981aa05e40aa4069883231d202fc7d90711012620c8c0b01f205a2015c391092d007e14581a0800b001403c40118c420124478400580d2001402182710e220dcc293817b02da007c046833500be16043ea841b002203cc5c3802b0bfa1b7c51d40118a4e010c19a812d01ca03bc0e785c50ca2004202fc527008605ec3888373000a01a400f808d066a017c07280ef039e0cec051837301ca04b40b6801081470dcc07282710756028c30d82a508a2018412e405f82f601a402f82ef1a0d017e00280f30056149c0218b8704e21c441b9817b00d2007c046833500be00a420e8aed092d02362a9805f07760e9c1db80e50df603cc0788028803f149c021800502da007c0af808d026e04d40b088df11c609ac470408d80d20014021871106e6154c0bd805f01e60394046880b0c4d007e293804304e21c44002817d02f601a40b680bb06e6017c20b801f01ca316c1d6844b08aa1dbc0e98334803f07dc02f80f3003e316c405881103ae0cd200fc13100be026c083801f08960442083c271170e00ac09a876f104a125a05dc3730c4201240d180d280d30014021871106e605ec0be807903fa01a4310804901a623c4433805f000a04d405d4049986601240e140bb803e03cc09880ba80d3154c53d8069068e010c138807681e3189c01589c6812b04d4069407988da154c02f853480ef112c22880de80d3010c138855300ee017c0948069012a01e2034c0430aa6017c0344077808600142a9805f094e03cc034c06910ce03e431340698aa611b40828a7a800b010c138871106e6149c2a9817b00be03140028b3900d20cd403b812900f2129c0ef813880f310ec2378078812b106453d40798e560182034c527008609c4388837302f6001459c80c500be01a41b1800b170e00ac03b849702521caa03bc5530e220dcc0bd80051672112c53d4069808609c4388855306e605ec0028b39012a007c03b807900d21234243891d039a107c31982b903a207ec185846c80d30dcc59c80c50aa6017c034845101be125c11b84a9059604a409c40958aa60dcc59c80c500be00a40348107017501a61b98a7b16710016062804304e2154c02f8527000a01c401480690e7202543b7832f0c4d0256210842303a20ba2034c0c51709012661985ed0bde351a015c55300be211a002c04302f6149c2a9871106e602541a6805f02fa00145ef8be10d5a00ac19a842702ba1eec3f085630bce17b42f78be517c616040e785c080570eec0fc8be2800b010c138817b0e220dcc04a834d02fa001469b8c5d0d5a01246518c350e3631bc3c587e1005605942b18427085e110c1a386171a7a0ee41d48c33075a09ea002c04302f6149c2a9871106e602541a6805f02fa032c62f86ad186200bc1098335084e05743db87bd0f761c1c38f87e100d2158c00285ef01e220b46304213877631840fcc5ef0ac61f7c3c587b302c90256689809517b1) (ReplayFast.packedGroup 6 0x524051804d007a01b409581750a2e05e41a086fd008a125c09d82b1056e37f4011817f032e072c10487d500a218fa022c0fd00da0e341d5872b008a060459c417981ea04ac1be83a7064a083424b417582e20524095820f064a083406f417182560524051804d02ce01bc06f820e82cf04ac061807b04990526051804d01fa00f4036858f083205c40b3810501fe25a40a48177149105264b48149120624140b9c05311f505264b4814902ee29c20a4c9690946052440f8ded12de07444b8417181fa10644b480a3009a01b42c7806701fe23644b2896f12e225cc25283f50c7630e461641678896108420f804d01fa01b41be81a107760c94081844d1016059c0b6c91d109e02cc05f4167892203fc18a8c3d0b0a19ec04f807c82c30b6c050415f8fd623d2066cc271a7a03345f34157824607ca0aac1090db102566c28145181d001e04a8006807300e4003414f9062001a018c031000d012e0258006829b0694003414797a6001a09dc75d000d04e639a8006826f06e400341358eb6001a099c6f1000d04c663d8006825b0c64003412b897e001a091c4a7000d0426260800681ff1b7c00340fd8262001a07dc3ff000d03de372800681eb12a400340f389aa001a074c12903562f6a072c1e1000d0386177804e81b3001c254854109ba366c2f240d58416062a069c37f03cd033e0ba8006818b157400340c3801215ea05cc0db0a0902c60948d2c815f1c6401240a780b21caa04ac6e5012a04d44794095858222cc3bc8dad0a1a2822047c129024e2f7a046cbe102d634da044c11b023200a2040c16d02f6205203dc0091be501e6107813b00df01bc5d8812916c901be0b5812716cd01b609a800680a70b5c445404f8012225a026c6e9000d00f609b8006806f066414681fe805700840154035898e125a018c4a90c5500be34f803c800331b46268c890002322a004c0090ae2331c027851b0ae2014a004c0090a3a146c28b856b0ae215bc28080350e221354079840902ce0e4c017806f006e109c0188bef1aa604e46a74031809a0c7c018404d999a2f5409c8cc8806f04cc01b40319ada2fdc0268030805f002426a80f30a2e14742b8856b081203ec01a817f0a3614640368d2702ce147428d8079024600bc0d680e1184101e62b7856b00f2034c28e85190b2e18f412f812a80f3033c0b9406d89aa14742b8856b08120e4c01a87110a361464280806c80df145c28c8d87079204e460840358ad615c42b784e3154e00d426a861c806300c4448874880db00fc02b812f08562f4418f8bea807b1124134853d0c4a00f202dca3f15f22bac4608af280af015c5fc812f1805015e0a2803f1add00262b58571018a0022029c05317e605146b44053807e04bc5fd40018d3e0002027c56b009e034c28d85190ae215bc271805311e205f45a4805706861bc40bb8b3a80af015c2b7851b0ad6013c2b8805311e205f45a4851907b6070c0b586ab17d1015e2b880bc80a715ac04a804f800e04d42b8816d02f623a2025c20f07821d742c18314807313541074035826a01e2013c5d50f621b62010c07b092d002e15f8114800f001c01081dd0016045406c81df0212059c0464007800e009c0ee400783be04240ee816700f2002c08a806d006a1be400380b9009e00e4261819f01a9001e01a81df03ba059c37c810900da03a4010815501ea0a1403c800b022a03640a7842d00ae03540d98007031a02bc30c8c6c807303a40ee81df0212059c0b882c100da00840aa803505b603d4142866c806b077c08481dd02ce05c403c800b022a028c0ab8039029e1644335815f01ed008609681dc8017002c03680210172066c01a80b101a900d6096815503be042401080b9040e05e40b8402183be0424005806d006a03cc0108155074603a201ac245004f077c0848105009d008600580fd00d9002e005818702e1002e0ef8109004203d4142800b02aa0afc07484bd0a55002e005812d01e5002e00580b903be042414080270043008437180d2804f077c08480f50c7a023a010c1df0212008414080b90336077c084812d0fe20552010c59703be042435f86bb05ae0afc07f8219030a1de43bd847d094a1ee407287531c3636cc36180210096035424581910c12079401a857d028e144c03782350b9a17443188721004e0222025c1df02120b5c10c877f1bda012c0ef810905ae08643bc8dad0bce030c0ee812d02aa135c0ab402183be042415f859705ae08643bd8db30d861dfc6f687790fde061407287b908ea11e407f8161048e075c06a805b031e064c04083a10042190431c871d10021f743f6804b029a058417785d90402082403c80a701e60fbc02983d4829b17d42f982ef040201e4079855f02d9012e2e485f50be60f6c2aa80e9009605ea040c1df02120afc2cb82d704321dec6d986c30c6e1dfc6f6818501ca1ee404085c90bea03a4241817a810302e402d818f01fe077c08481d701aa0584177820100f2066a02dc0ff03be04242cb82d704321dfc6f68247057e1dec6d986c31c361de40c2847d08f21aec02d80810afa06c401a82350a2607b428980ff029a1cdc31885cb01d107b612383570c62327a0ebc59705ae08643bf8ded048e0afc3bd8db30d86386c0c2847d08f21de435d848b04ee064430480350afa144c11a814d0e6e18c42e683cc830f))) (q (q (ReplayFast.packedGroup 6 0x3ec01a805501fa01841e081370e06163c299808701a20382030c0fd01320244030802880ab03f401a80fb041e00240774035864602dc01a80710b3a03ba01ac0b700aa0e9c19180f5006a03ba05bc10900aa03c405b820b0b1902de19180f10b12066436b80550b56163c192806501fe03dc2498633083e03444a881c9022603a405b80e081e3013402a85ab0bca13742a5889e80e32e7c31740558646015407e80ee806300a44278071006103be084806d00ca0bcc07b80ff0a5e06a402840b9833205bc105820080ab0c9419180fb01ea015427a84ed0b0e020c048802900c200d4085842480c301b407b80ff00ca0bcc080805080ab0134036832501f601542a585e5017203bc0538059027a0182077c04d00aa0c9436b854b0bca066442783410416044a05cc73b016e02e202ac0e901fa0152074c6d7064a03ec4278109009a068455585e50332082c0f1405580da03ec02a813d0e560182070c06d11ea01b43f480ad0d86208c389806d11b223cc49688de815b01b4506406781ea03ec190810f0159017e026806d11e2240448288f70ba6019c02f409b81a6026c1e7406580da0192022c06d0089037607d80dc800b00f4002401b86f6006a015c04d00550356091852c806b045c01a40cd807a274a065c123086d030606080c981ee277a060c10901fe278440f879f13aa044403f80c10ec60e4c00e820b0eaa26f44d48231050603242e48b6c819316543fa8cf0818f27543d3879d1b66032406080c68193032408a80ff13c204445f6807f0eaa26a2064c53b018f03fc4f040c193aa0d144c940bd80da0e4c4b08bff103e1e7c4b38111068a01fc0f4875512b502c60268a268153013450340158582005204ac095028604a460040a580da02fa04fc44f0ce1026e04f81430135027e5b381451759026e0948b62811f04243d5408d80da026a041c0f509a62474643407d8582273a03bc0770cd101e6047808c80eb020c46c406f8a8a030a035c03d00da06d2032c03d11c5018607a83c2801f00f4007405191d60274028405b92d2014648288fd02e6240a022c153120500de388803680871504061403f807e0514058403f97ba050c5f0403b81d2348401f8be080570424010c0f701c1006e0108127003500860108141017a35aa010c0211ae5008e0bb8968804304bc6be401b828606ac6b440079206255c0038938801f0134002c01b0832000409881470a4a003c1948005198604d4054880a800b068422a81310832051c292800f03420cfc1a083290036048c07e812b00da000422181051016046c030838f0e5601d427484d30c9e18b401088f111ce001404381bf102a0f842f4872502ca07c444a400582560bbc01582d3000a082c0ea40218832048c0958b3900420bbc13a802b03de0b4c0e081888043021c1ca802103b6016c504827907c60fbc4fd40218e4a175c06480cb11062f142f58bc6801f10640a38131003604ac0b3814d034201bc007800d090a018200dc41902562e5c098814702ce0cb402481a10a9e01e2000c021026203fc00085170a42083a000c0510146008c5cf80010dae006c04c803b018204ec19281cd034100ee07e806d0a72014404c800d0b560084026854b0faa179431a82a70075006e028812b00361f5420f80648037014409580f5173e03f403680c108ae271c20f80cd101500060288023173e008407e806d01ca19ec05f82ad01b618d448e801b0002202a00dc051074e03042a2820e8003008c0288099007a04ac07a80a3009a2e7c010867b055a18d448e82d5056201b407e80e5017e01f40228443092e04ec1928043089606842a380010036031c04e401b8d4a1aac60a816b1b25000600d811f0e5e36cc0528067000201aa033c17b02fa23c2011c07d00a201342df8df907161614033805101ea0354006803d009a054416980fd00da14e404f86d30826008c116820902fe11540d0409f833a0394116809e81ab03bc1b1804a80cf00f402681510b0a0b4c03680670caa16f4177822d1016067400b809f872a060a03ec12b00a2013401080fd00da03e4078826100ce027c00b80cd033a37e406a807d017e113413a407d809a16fc2c2849100fa3124225837c81ab028c02680c30ce60682066c01702d9027e01082611015027647988e311ea0584475406780a204ac032c80b01ea046c6f340218256014407a80a3009a01b428f86cb00ce314c2e38c6b0cc603e4166841f020609640ad884f0052019404f802080cf04ac02880a3009a10640248693172e1a740b3807880a3028c026806d013a0144033409d829200f44e9806d007a0524471803d029227540a4804d007a2774022806d007a0134051814901aa277c07e8255132603fc17785c3012e15641058865013a1aac06640d580da00f4026814901aa028c62389de81ab035447389fb07de2c0a06ac0d511e20f8449b40d587ea0f8c5884005800a0352028c6cb0e96170c02882cd056a0c4c0e282588293011416d80a3009a163c0a480ff02ae071c05584bd0a1a1cbc3998dad1b6638743bc8bc90b92138451482fd050a05444e7415785b6148c17d87791b5a180c0e3414980da239c02688f1008a0b6c07f815e80a304ac0ab404581fa01b446c8045009a03f401e80ff12c225bc4b982c112ca1fac56682d70b9205444af404581fa01b446c817101ea) (ReplayFast.packedGroup 6 0x3dc177804f01ca32344448094800303dc00182ef009e001400885c9007a03fc4f080010b2e04540cc820b0172048401f400181ee000c02780110032004c0798009024a362c0b4800100d5001600480110006049400c8013005212f405d87331bda17dc2e4801501fe002a001c011003200a425e8003000a016c16d80691b62045401c82bd01fe01fc3aa89ba800b03dc00182ef0022006408e803d000e033402685c901fe278401b8595094a045400e820b0ab202e400b89bd008a00ac16f80d506961b046d98004802f03dc004806b0032001c066803d00060bbc008804d0b9203fc4f08037022a039400e80d7041626f43518b99008a018430589a8800f002401e800700d6008400b845d13ad008600480030332001c035803d05de082c089845d018a275a003c0f7001200f407d80ff13c2000c00c80070002275c2518105137a00ec3978db30f9a2dd43d789a9022a0aec5f84003802a006c008801905c2004c25e825516fa015c3df8039000600b40ca808b0e4602ba00dc03d132500560088019005212f40348db105260af43df898f01c62692008c009003200f400a805b022a02ec6d68779125a006c033802101fe041403980110085019e0048019007a005405d8dad0ef222fc07f80b0809b006401484bd00de22ea005c0090ebe36c4142800b186e01f200cc03d0031012e19080fb172a10f408786370b1e1c3a00cc0090032012c35f80a9022a073c4ea859710b60b6c02680a10ef61dfc5008db31bda1b0c490805e803303dc004804b0d7e00f44ea82db0582013445980a10ef228046d680071406135c4e1801902d1012e07f8a0a802f03dc07d80070642019c06e81b70096005c046406781f60c840338759020e056202ec0f7001d002607e800880ab0e1c02e80548013002407b8071141201a407f8a2880e303dc4b8400581820012037c0c7000901b605e800480d32304002406580da029a030c0930009017e0e88004809b01340e3404f809a0424027405d810a001202dc3a30009015e0fa800480ab164c002405180da14e2022c2a30009010e03681bc808301b40f5403b971a001201cc163000900de4998004806b01343a5402f98860012001c003000900ae036872a805302ac0024027809a170a010c04d1395006e02689b6802b01344ee401387de0012008c04d000a289c00a89a0801b01344b74009807a0322003c04d0069001601e806d11c603fc07e804d00da23c400288e705e601d2002c06d001a0014190806501ee03fc179809d00da0024476800d01ee019417980ff01fa001c002832108ba25a2004c06d001a019407b82f301fa001419080ff0012041402d400980da003403280ff01ee0bcc002832101390016026806d00ca003407b80fb01fe0bcc00480fd000a0414028400980da002400680fb01fe012c5c981b6801b03cc07e804d01ee0034002806d00ca0bcc07f80f711da05a4003400d82120134004806505e60044334801b004e0034010806d009a08b4086400d80da013408480f50a362cac020802b027e00341168013079e0572013c04d09de03dc061401b802219a40674011809a042403282f30012028c00880f5003601ec226809b0341006e02680a30036010c067401b821201b4026806500120bcc13a822d007e043406185610a8e060a008c06d009a042407a828b00ba331c22586730f6a02cc36c822d056201e424b83a50075002602681090022006c00480f700de009c145866908961b6415282af056200e42b0807703b1009e02680110012006c36b87b5001a009c19980e7041600da013c04d0012004407b806f0071002607b810900da013400d801101fe033c02780c3016a002415684ef07a21fa402b81090562158402081a701be0ebc000813e80370424026806d01ee03fc013801101860194179801b0086167402782ad16be253403488ed0aaa035c02f84bb01e602fc06d854718ca23c405688490272107401480470a56205404082031b0633e40178d80804f03dc08480650022006c02480ff019e1cec01382d505de01146d68779015a0bea022c06d11da05a402240498212012200dc04d01ee006c01ac0f30009006e008801b006a1ec40674035809a1acc03d401b81e6013400880f700f61b4c368852f00360cac0d781a080370424099802700350046008832101f600d40a780cb0b5616e420d875909a500d602a852f01f6004419080710eb200d42694055809a03ec008832100e2083c06c8589006b106c5ca4019864203dc07d80ff00321b4401a805500c201c628c838280c3226c3324055809a16840434035864203ec0a78c8f0b7214ca00cc10905d60c8407d852f0db20c2c0d486950706247428c814e8023004407c80348023042403680550a5e004409b81a901ee03fc03282f301fa0142008c109006a006408c80fb002213bc21186270ede0df2008c109006a006408c80fb00221dbc0db4011821201b402a852f006a03dc07f806505e603b403084e30352004417880508023042402a8035023206ec555801080c303ec269891d0646043a008c06d01f60e0c30b801080ab00d407b80ff0da21b5c02a806101f2042400c8c5b023203ec07a80eb1a1a1dbc2b4801a80c3042407f80f7006a1b4436b805501f604dc0418aab0a96068202ac04d010e090452f85c6806b013403280ff01ee)) (q (ReplayFast.packedGroup 4 0x4542e4855880170004003800505de00344b3801301fe25cc00585f70bf217242cb85590229002e0008009001a259c0098555003e1c92003c001001200140068967002603d40288041000e03ec0058555034201640328089013e1c92005c00101f60bbc00680ff12e617dc2fc85c90b1e165c08a80b90061001e07b800900020014177800d12ce004c07f897300be049400a804f0b1e17dc08280b30a0e17244af8a7501ca0b5c14280d310961bfc1958968800b0004004800d12ce004c052895b000e074c07d802f0da20012003c00101fe25cc13287fa800b002400280fd000e1a84352867500161724000800d0cfa04b2005c001011e257a003c001001203fc002845d01fa25a40018443181a001c0058393064203143ac8d770066068c3c8871f004a011c313400b8016018c04b8155001203dc0138d5d16c21aac01a8d92801700044b28001001a00042ca8972800f1c94004400581fa01ac07f80f70002003c4b48105007a00044b08009000200140298972800b00044af40038012000c02e800a8007002400080fd0045000600480050022000c09280190026000400d85d30bee20e43f94001800a00440008007019a00f402640078012000400180050022049400c8029007a001c3688015009205dc4eb40158012002e0b4806a800f) (ReplayFast.packedGroup 2 0x7e803d0002258401e800101fe00344b9884300060e4c25088230e2600144ad896700da01544ae801d0d9d0016000800d01fe25cc421800306361282001c0010012259407f8973000a1fd46d9814b12d203cc0258002800b0024000800505de00344b3801301fe25cc003800b01f6017c09285970bee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27691 : (runProg 6 (evenMask 217) (s27691,get4 s27691 0) p27691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h44 h64 h75 h76 h78 h80 h84 h103 h108 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u74 := (R u80 (R u76 (R u75 Z592 75) 76) 80)
  have u68 := (R u80 (R u76 (R u75 Z596 75) 76) 80)
  have u92 := (R u80 (R u76 (R u75 Z597 75) 76) 80)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s27691 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3847,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1196,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1196,Z1196⟩,⟨Z2068,(R Z6852 u68 68),Z2068,Z2068⟩,(R u128 Z2871 128)⟩,⟨⟨Z250,(R (R Z4180 u14 14) u78 78),Z250,Z250⟩,⟨Z1414,Z5447,Z1414,Z1414⟩,⟨(R u45 Z2306 45),Z7141,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u127 Z3026 127)⟩,⟨⟨(R u76 (R u75 Z546 75) 76),(R Z4776 u103 103),(R u76 (R u75 Z546 75) 76),(R u76 (R u75 Z546 75) 76)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5714,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨Z2522,Z7603,Z2522,Z2522⟩,Z3322⟩,⟨⟨(R u84 Z1028 84),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R (R Z1869 u68 68) u108 108),Z6382,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u113 Z2708 113),Z7773,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3878,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1240 84),(R (R Z5184 u14 14) u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2122 109),(R Z6972 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2889⟩,⟨⟨(R Z297 u78 78),Z4422,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1477 29),Z5500,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),(R (R Z7229 u24 24) u74 74),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u44 Z3060 44)⟩,⟨⟨(R (R Z746 u11 11) u16 16),Z4831,(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨Z1749,(R Z5753 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2554 113),(R Z7646 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3372⟩,⟨⟨(R u93 Z1083 93),(R (R Z5111 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1946,(R Z6502 u92 92),Z1946,Z1946⟩,Z2759,Z3677⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4138 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1299 93),Z5258,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2188 u74 74) u108 108),Z7087,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,Z2964⟩,⟨⟨(R Z351 u103 103),Z4664,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u29 Z1504 29),Z5581,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7510 u24 24),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4868 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1800,(R Z5824 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2602 113),(R Z7673 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3496⟩,⟨⟨Z1132,(R (R Z5129 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1973,(R (R Z6719 u24 24) u68 68),Z1973,Z1973⟩,Z2783,Z3735⟩⟩,⟨⟨⟨Z148,(R (R (R Z4160 u14 14) u78 78) u103 103),Z148,Z148⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z5288 u103 103),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u44 Z2248 44),(R Z7113 u24 24),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z2992⟩,⟨⟨(R u80 Z394 80),(R (R Z4756 u14 14) u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1567 29),Z5644,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2505 49),(R Z7570 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨Z936,(R (R Z5062 u14 14) u78 78),Z936,Z936⟩,⟨Z1830,(R (R Z5982 u24 24) u68 68),Z1830,Z1830⟩,⟨(R Z2653 u20 20),(R Z7719 u92 92),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3572⟩,⟨⟨Z1165,(R (R Z5146 u14 14) u78 78),Z1165,Z1165⟩,⟨Z2033,(R (R Z6823 u24 24) u68 68),Z2033,Z2033⟩,(R u127 Z2828 127),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3854,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1200,(R (R (R Z5169 u14 14) u78 78) u103 103),Z1200,Z1200⟩,⟨(R Z2077 u103 103),(R Z6858 u68 68),(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u128 Z2875 128)⟩,⟨⟨(R Z269 u14 14),Z4194,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1437 u12 12) u20 20),Z5457,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2315 109),Z7149,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u127 Z3032 127)⟩,⟨⟨(R u75 Z554 75),Z4800,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5723,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z7609,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3328⟩,⟨⟨(R (R u84 (R Z1039 u68 68) 84) u92 92),(R (R Z5098 u14 14) u78 78),(R (R u84 (R Z1039 u68 68) 84) u92 92),(R (R u84 (R Z1039 u68 68) 84) u92 92)⟩,⟨(R u45 Z1885 45),Z6430,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2720 113),Z7789,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3979 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1245 84),(R (R Z5190 u14 14) u78 78),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u44 Z2138 44),(R Z6984 u92 92),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R u113 Z2921 113)⟩,⟨⟨Z308,Z4462,Z308,Z308⟩,⟨(R u93 Z1486 93),Z5529,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),(R (R Z7234 u24 24) u74 74),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3067⟩,⟨⟨(R u80 (R u75 Z755 75) 80),Z4840,(R u80 (R u75 Z755 75) 80),(R u80 (R u75 Z755 75) 80)⟩,⟨Z1753,Z5776,Z1753,Z1753⟩,⟨Z2574,(R Z7650 u24 24),Z2574,Z2574⟩,Z3413⟩,⟨⟨Z1102,(R (R Z5116 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1957,Z6550,Z1957,Z1957⟩,Z2769,Z3683⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4143 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1316,Z5265,Z1316,Z1316⟩,⟨Z2229,Z7097,Z2229,Z2229⟩,Z2976⟩,⟨⟨Z357,Z4684,Z357,Z357⟩,⟨(R u93 Z1527 93),Z5598,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,Z7526,Z2435,Z2435⟩,Z3183⟩,⟨⟨(R Z904 u20 20),(R Z4879 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1815,(R Z5832 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2612 113),(R Z7680 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3506⟩,⟨⟨Z1136,(R (R Z5133 u14 14) u78 78),Z1136,Z1136⟩,⟨Z1983,(R (R Z6736 u24 24) u68 68),Z1983,Z1983⟩,Z2787,Z3759⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4166 u14 14) u78 78),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1369,Z5303,Z1369,Z1369⟩,⟨(R u44 Z2256 44),(R Z7118 u92 92),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z2996⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u93 Z1591 93),Z5658,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),(R Z7579 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R Z959 u20 20),(R (R Z5066 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1834,(R Z6010 u68 68),Z1834,Z1834⟩,⟨(R u84 Z2664 84),Z7733,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3581⟩,⟨⟨(R Z1172 u24 24),(R (R Z5151 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2037,(R (R Z6829 u68 68) u92 92),Z2037,Z2037⟩,Z2841,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1231,(R (R Z5174 u14 14) u78 78),Z1231,Z1231⟩,⟨(R Z2081 u103 103),(R Z6875 u68 68),(R Z2081 u103 103),(R Z2081 u103 103)⟩,Z2879⟩,⟨⟨Z283,Z4334,Z283,Z283⟩,⟨(R u29 Z1469 29),Z5461,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),Z7165,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u127 Z3038 127)⟩,⟨⟨(R u75 Z564 75),Z4809,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5728 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7634 u24 24) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3337⟩,⟨⟨(R u29 Z1044 29),(R (R Z5103 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1920 u103 103),(R Z6454 u24 24),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2738,Z7810,Z2738,Z2738⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4123 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),Z5219,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2156,(R (R Z7041 u24 24) u74 74),Z2156,Z2156⟩,(R u113 Z2934 113)⟩,⟨⟨Z329,Z4528,Z329,Z329⟩,⟨(R u93 Z1491 93),(R Z5561 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2381 u78 78),Z7493,(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u128 Z3079 128)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4847,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1761,(R Z5793 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2578 49),(R Z7656 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3463⟩,⟨⟨(R Z1117 u24 24),(R (R Z5120 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1963,Z6606,Z1963,Z1963⟩,Z2775,Z3719⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4148 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1329,Z5279,Z1329,Z1329⟩,⟨(R u75 Z2233 75),Z7102,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z2984⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4702,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1535 93),Z5614,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2476 80),Z7541,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u84 Z921 84),Z4887,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1821,Z5845,Z1821,Z1821⟩,⟨(R u113 Z2616 113),(R Z7697 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3534⟩,⟨⟨Z1142,(R (R Z5138 u14 14) u78 78),Z1142,Z1142⟩,⟨Z1996,(R Z6797 u68 68),Z1996,Z1996⟩,Z2794,Z3764⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4170 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1384 u11 11),Z5310,(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z7126 u92 92),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,Z3003⟩,⟨⟨(R Z483 u12 12),(R (R Z4764 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5682 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2513 113),Z7591,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u128 Z3302 128)⟩,⟨⟨(R u84 Z969 84),(R (R Z5070 u14 14) u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u44 Z1838 44),(R Z6122 u24 24),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u84 Z2670 84),Z7739,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3589⟩,⟨⟨Z1182,(R (R Z5155 u14 14) u78 78),Z1182,Z1182⟩,⟨Z2044,(R Z6839 u68 68),Z2044,Z2044⟩,(R Z2861 u64 64),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1236,(R (R Z5179 u14 14) u78 78),Z1236,Z1236⟩,⟨(R u109 Z2110 109),(R Z6890 u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u128 Z2883 128)⟩,⟨⟨Z292,Z4350,Z292,Z292⟩,⟨(R u29 Z1473 29),Z5489,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,(R Z7207 u74 74),Z2329,Z2329⟩,Z3049⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4823,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1734,Z5740,Z1734,Z1734⟩,⟨(R u113 Z2550 113),(R (R Z7639 u24 24) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3352⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5107 u14 14) u78 78) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,(R Z6474 u24 24),Z1940,Z1940⟩,⟨Z2750,Z7846,Z2750,Z2750⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4132 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1286 93),Z5242,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z7047 u74 74),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,Z2953⟩,⟨⟨Z347,(R Z4632 u103 103),Z347,Z347⟩,⟨(R (R u93 Z1499 93) u125 125),Z5569,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2393 45),(R Z7504 u24 24),(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4856,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1770,(R Z5818 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2588 49),(R Z7662 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3489⟩,⟨⟨Z1122,(R (R Z5124 u14 14) u78 78),Z1122,Z1122⟩,⟨Z1968,Z6678,Z1968,Z1968⟩,Z2779,Z3729⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4155 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5283,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u44 Z2243 44),(R Z7108 u24 24),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z2988⟩,⟨⟨(R u80 Z387 80),(R (R Z4751 u14 14) u78 78),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R u29 Z1555 29),(R Z5629 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),Z7559,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u84 Z925 84),(R (R Z5058 u14 14) u78 78),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u44 Z1826 44),Z5866,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2639,(R Z7708 u92 92),Z2639,Z2639⟩,Z3543⟩,⟨⟨Z1146,(R (R Z5142 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2002,(R (R (R Z6818 u24 24) u68 68) u92 92),Z2002,Z2002⟩,(R Z2813 u63 63),Z3774⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4175 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u75 Z1402 75),Z5438,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u45 Z2299 45),Z7135,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3019⟩,⟨⟨(R u76 (R u75 Z542 75) 76),Z4771,(R u76 (R u75 Z542 75) 76),(R u76 (R u75 Z542 75) 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5705,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z7597,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u128 Z3316 128)⟩,⟨⟨Z988,(R (R Z5090 u14 14) u78 78),Z988,Z988⟩,⟨Z1856,(R Z6214 u74 74),Z1856,Z1856⟩,⟨(R u84 Z2674 84),Z7760,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3614⟩,⟨⟨Z1190,(R (R Z5160 u14 14) u78 78),Z1190,Z1190⟩,⟨Z2048,(R Z6845 u68 68),Z2048,Z2048⟩,(R (R Z2866 u24 24) u64 64),Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3848,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1197,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1197,Z1197⟩,⟨Z2069,(R Z6853 u68 68),Z2069,Z2069⟩,Z2872⟩,⟨⟨Z259,(R (R Z4182 u14 14) u78 78),Z259,Z259⟩,⟨Z1417,Z5454,Z1417,Z1417⟩,⟨(R u45 Z2312 45),Z7143,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3028⟩,⟨⟨(R u76 (R u75 Z547 75) 76),Z4781,(R u76 (R u75 Z547 75) 76),(R u76 (R u75 Z547 75) 76)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5717 u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2523 49),Z7606,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3324⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u92 92),(R (R Z5095 u14 14) u78 78),(R (R u84 (R Z1036 u68 68) 84) u92 92),(R (R u84 (R Z1036 u68 68) 84) u92 92)⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6402 u24 24),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u113 Z2713 113),Z7774,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3879,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1241,(R (R Z5185 u14 14) u78 78),Z1241,Z1241⟩,⟨(R u109 Z2128 109),(R Z6974 u24 24),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2893⟩,⟨⟨(R Z298 u78 78),Z4426,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1483 29),Z5501,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2335 45),(R (R Z7230 u24 24) u74 74),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3061⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z4834,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨Z1750,(R Z5764 u103 103),Z1750,Z1750⟩,⟨(R u113 Z2555 113),(R Z7647 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3373⟩,⟨⟨(R u93 Z1088 93),(R (R Z5112 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1948,(R Z6514 u92 92),Z1948,Z1948⟩,Z2763,Z3679⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4139 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1304,Z5259,Z1304,Z1304⟩,⟨Z2189,Z7089,Z2189,Z2189⟩,Z2965⟩,⟨⟨(R Z352 u103 103),Z4668,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1505 29),Z5584,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7514 u92 92),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4872,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1812 u103 103),(R Z5825 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2603 113),(R Z7674 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3498⟩,⟨⟨Z1133,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1133,Z1133⟩,⟨Z1974,(R (R Z6720 u68 68) u92 92),Z1974,Z1974⟩,Z2784,Z3738⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4162 u14 14) u78 78),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1360,(R Z5289 u103 103),Z1360,Z1360⟩,⟨(R u44 Z2250 44),(R Z7114 u24 24),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z2993⟩,⟨⟨(R u80 Z399 80),(R (R Z4757 u14 14) u78 78),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u93 Z1581 93),Z5645,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),(R Z7572 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z953,(R (R Z5063 u14 14) u78 78),Z953,Z953⟩,⟨Z1831,(R Z5994 u68 68),Z1831,Z1831⟩,⟨(R Z2654 u20 20),(R Z7723 u92 92),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3574⟩,⟨⟨Z1167,(R (R Z5148 u14 14) u78 78),Z1167,Z1167⟩,⟨Z2034,(R (R Z6824 u24 24) u68 68),Z2034,Z2034⟩,(R u127 Z2831 127),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3855,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1228 84),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2078 u103 103),(R Z6859 u68 68),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z2876⟩,⟨⟨(R Z272 u14 14),Z4198,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1438 u12 12) u20 20),Z5458,(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2317 109),Z7150,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3033⟩,⟨⟨(R u75 Z556 75),Z4802,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5725 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z7610,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3331⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u92 92),(R (R Z5099 u14 14) u78 78),(R (R u84 (R Z1040 u68 68) 84) u92 92),(R (R u84 (R Z1040 u68 68) 84) u92 92)⟩,⟨(R u109 Z1905 109),(R (R Z6449 u24 24) u92 92),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2726 113),Z7803,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3635⟩⟩,⟨⟨⟨Z35,(R (R Z3980 u14 14) u78 78),Z35,Z35⟩,⟨(R u84 Z1246 84),Z5213,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R u44 Z2150 44),(R Z6987 u92 92),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u113 Z2927 113)⟩,⟨⟨Z309,Z4488,Z309,Z309⟩,⟨(R u93 Z1487 93),Z5546,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2360 109),(R (R Z7236 u24 24) u74 74),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u44 Z3068 44)⟩,⟨⟨(R u80 Z758 80),(R Z4841 u103 103),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1755,Z5777,Z1755,Z1755⟩,⟨Z2575,(R Z7652 u24 24),Z2575,Z2575⟩,Z3417⟩,⟨⟨Z1105,(R (R Z5117 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1960,Z6570,Z1960,Z1960⟩,Z2770,Z3684⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4144 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1321,Z5266,Z1321,Z1321⟩,⟨(R u75 Z2230 75),Z7098,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z2978⟩,⟨⟨Z360,Z4688,Z360,Z360⟩,⟨(R u93 Z1528 93),Z5603,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7531,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z906 u20 20),(R Z4880 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1817 u103 103),(R Z5835 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),(R Z7683 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3527⟩,⟨⟨Z1137,(R (R Z5134 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1984,(R (R Z6737 u68 68) u92 92),Z1984,Z1984⟩,Z2790,Z3761⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4167 u14 14) u78 78),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1381 u11 11),Z5304,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u44 Z2259 44),(R Z7119 u92 92),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z2997⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R (R Z4761 u14 14) u78 78),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5660,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2510 113),(R Z7580 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R Z960 u20 20),(R (R Z5067 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u44 Z1835 44),(R Z6054 u24 24),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u84 Z2667 84),Z7735,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3582⟩,⟨⟨Z1177,(R (R Z5152 u14 14) u78 78),Z1177,Z1177⟩,⟨Z2038,(R (R Z6830 u68 68) u92 92),Z2038,Z2038⟩,Z2843,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1232 84),(R (R Z5175 u14 14) u78 78),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2082,(R Z6876 u68 68),Z2082,Z2082⟩,(R u128 Z2880 128)⟩,⟨⟨Z285,Z4336,Z285,Z285⟩,⟨(R u29 Z1470 29),Z5471,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z7168,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u127 Z3042 127)⟩,⟨⟨Z618,Z4810,Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5729 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z7635 u24 24) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3339⟩,⟨⟨(R u29 Z1051 29),(R (R Z5104 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1924,(R Z6458 u24 24),Z1924,Z1924⟩,⟨Z2747,Z7815,Z2747,Z2747⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4124 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1266 29),Z5230,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2170,(R Z7043 u74 74),Z2170,Z2170⟩,(R u113 Z2939 113)⟩,⟨⟨Z332,Z4568,Z332,Z332⟩,⟨(R u93 Z1493 93),(R Z5562 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R (R Z7501 u24 24) u92 92),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3080⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4849,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1762,Z5807,Z1762,Z1762⟩,⟨(R u49 Z2579 49),(R Z7657 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3464⟩,⟨⟨(R Z1118 u24 24),(R (R Z5121 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1964,Z6610,Z1964,Z1964⟩,Z2776,Z3722⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4150 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1330,Z5280,Z1330,Z1330⟩,⟨(R u75 Z2234 75),Z7103,(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z2985⟩,⟨⟨(R u80 Z381 80),Z4704,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1552 u78 78),Z5620,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z7542,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R u84 Z922 84),Z4898,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1822,Z5847,Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R Z7700 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3536⟩,⟨⟨Z1143,(R (R Z5139 u14 14) u78 78),Z1143,Z1143⟩,⟨Z1998,(R Z6798 u68 68),Z1998,Z1998⟩,Z2797,Z3765⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4171 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1386 u11 11),Z5419,(R Z1386 u11 11),(R Z1386 u11 11)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z7128,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,Z3008⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4765 u14 14) u78 78),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1606,(R Z5684 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z7592,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u128 Z3303 128)⟩,⟨⟨(R u84 Z970 84),(R (R Z5071 u14 14) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1845,Z6138,Z1845,Z1845⟩,⟨Z2671,Z7742,Z2671,Z2671⟩,Z3591⟩,⟨⟨Z1184,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1184,Z1184⟩,⟨Z2045,(R Z6840 u68 68),Z2045,Z2045⟩,(R (R Z2862 u24 24) u64 64),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1237,(R (R Z5180 u14 14) u78 78),Z1237,Z1237⟩,⟨(R u109 Z2115 109),(R Z6947 u24 24),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u128 Z2884 128)⟩,⟨⟨(R Z294 u78 78),Z4352,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u29 Z1474 29),Z5492,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),(R (R Z7215 u24 24) u74 74),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3052⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4826,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1735,Z5741,Z1735,Z1735⟩,⟨(R u113 Z2551 113),(R (R Z7641 u24 24) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3355⟩,⟨⟨(R u93 Z1076 93),(R (R Z5108 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1942,(R Z6478 u24 24),Z1942,Z1942⟩,Z2754,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4134 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1287 93),Z5244,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z7083 u24 24),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,Z2958⟩,⟨⟨(R Z348 u103 103),Z4652,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1500,Z5573,Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R Z7506 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4860 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1788,(R Z5819 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2589 49),(R Z7663 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3491⟩,⟨⟨Z1124,(R (R Z5125 u14 14) u78 78),Z1124,Z1124⟩,⟨Z1969,Z6681,Z1969,Z1969⟩,Z2780,Z3730⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R (R Z4156 u14 14) u78 78),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R Z1355 u92 92),(R Z5285 u103 103),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u44 Z2244 44),(R Z7109 u24 24),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z2989⟩,⟨⟨(R u80 Z388 80),(R (R Z4753 u14 14) u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 Z1556 29),Z5633,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2493 49),(R (R Z7567 u24 24) u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z926,(R (R Z5059 u14 14) u78 78),Z926,Z926⟩,⟨(R u44 Z1827 44),Z5869,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2645,(R Z7709 u92 92),Z2645,Z2645⟩,Z3563⟩,⟨⟨Z1147,(R (R Z5143 u14 14) u78 78),Z1147,Z1147⟩,⟨Z2030,(R (R Z6819 u24 24) u68 68),Z2030,Z2030⟩,(R u127 Z2815 127),Z3793⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4176 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1404,Z5441,Z1404,Z1404⟩,⟨(R u45 Z2300 45),Z7137,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3020 u63 63)⟩,⟨⟨(R u76 (R u75 Z543 75) 76),Z4772,(R u76 (R u75 Z543 75) 76),(R u76 (R u75 Z543 75) 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5709 u103 103),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z7599,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3318⟩,⟨⟨(R u84 Z1016 84),(R (R Z5091 u14 14) u78 78),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1865 u108 108),Z6350,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2675,Z7761,Z2675,Z2675⟩,Z3615⟩,⟨⟨Z1191,(R (R Z5161 u14 14) u78 78),Z1191,Z1191⟩,⟨Z2049,(R Z6848 u68 68),Z2049,Z2049⟩,Z2867,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3850,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1198,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1198,Z1198⟩,⟨Z2072,(R Z6854 u68 68),Z2072,Z2072⟩,Z2873⟩,⟨⟨Z263,(R (R Z4183 u14 14) u78 78),Z263,Z263⟩,⟨Z1420,Z5455,Z1420,Z1420⟩,⟨(R u109 Z2313 109),Z7146,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u127 Z3030 127)⟩,⟨⟨(R u76 (R u75 Z548 75) 76),Z4782,(R u76 (R u75 Z548 75) 76),(R u76 (R u75 Z548 75) 76)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5720,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2524 49),Z7607,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R (R Z5096 u14 14) u78 78),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1871,Z6414,Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z7783,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1243,(R (R Z5187 u14 14) u78 78),Z1243,Z1243⟩,⟨Z2133,(R Z6977 u24 24),Z2133,Z2133⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z299 u78 78),(R Z4438 u103 103),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u93 Z1484 93),Z5506,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),(R (R Z7232 u24 24) u74 74),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u44 Z3062 44)⟩,⟨⟨(R Z748 u16 16),Z4835,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1751,(R Z5765 u103 103),Z1751,Z1751⟩,⟨(R u113 Z2556 113),(R Z7648 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3375⟩,⟨⟨Z1091,(R (R Z5113 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1951,Z6534,Z1951,Z1951⟩,Z2764,Z3680⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z4140 u14 14) u78 78),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1307,Z5262,Z1307,Z1307⟩,⟨(R u44 Z2197 44),(R Z7095 u24 24),(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z2970⟩,⟨⟨Z353,Z4676,Z353,Z353⟩,⟨(R u29 Z1507 29),Z5588,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),Z7522,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4873,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1813 u103 103),(R Z5826 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2604 113),(R Z7676 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3503⟩,⟨⟨Z1134,(R (R Z5131 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1975,(R Z6726 u68 68),Z1975,Z1975⟩,Z2785,Z3756⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4163 u14 14) u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1362,Z5294,Z1362,Z1362⟩,⟨(R u44 Z2253 44),(R Z7115 u24 24),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z2994⟩,⟨⟨(R Z402 u68 68),(R (R Z4758 u14 14) u78 78),(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5653,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2507 113),(R Z7574 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨Z954,(R (R Z5064 u14 14) u78 78),Z954,Z954⟩,⟨(R u44 Z1832 44),(R Z5998 u68 68),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u84 Z2661 84),(R Z7725 u92 92),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3575⟩,⟨⟨(R Z1169 u24 24),(R (R (R Z5149 u14 14) u78 78) u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2035,(R (R Z6825 u24 24) u68 68),Z2035,Z2035⟩,(R Z2836 u103 103),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3857,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1229,(R (R Z5172 u14 14) u78 78),Z1229,Z1229⟩,⟨(R Z2079 u103 103),(R Z6861 u68 68),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u128 Z2877 128)⟩,⟨⟨Z276,Z4202,Z276,Z276⟩,⟨(R (R Z1439 u12 12) u20 20),Z5459,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2318 109),Z7159,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3035⟩,⟨⟨(R u75 Z557 75),Z4804,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5726 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z7625,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3333⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u92 92),(R (R Z5100 u14 14) u78 78),(R (R u84 (R Z1041 u68 68) 84) u92 92),(R (R u84 (R Z1041 u68 68) 84) u92 92)⟩,⟨(R u109 Z1906 109),(R (R Z6450 u24 24) u92 92),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2731 u125 125),Z7805,(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3998,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1251,Z5215,Z1251,Z1251⟩,⟨(R u44 Z2151 44),Z7029,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u113 Z2928 113)⟩,⟨⟨Z310,Z4496,Z310,Z310⟩,⟨(R u93 Z1489 93),Z5548,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),(R Z7257 u74 74),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4842,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1756,(R Z5791 u103 103),Z1756,Z1756⟩,⟨(R u49 Z2576 49),(R Z7654 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3460⟩,⟨⟨Z1114,(R (R Z5118 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1961,Z6578,Z1961,Z1961⟩,Z2772,Z3688⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4146 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1322,(R Z5269 u103 103),Z1322,Z1322⟩,⟨(R u75 Z2231 75),Z7099,(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z2979⟩,⟨⟨Z366,Z4694,Z366,Z366⟩,⟨(R u93 Z1531 93),Z5606,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2470 80),Z7534,(R u80 Z2470 80),(R u80 Z2470 80)⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z907 u20 20),(R Z4881 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1818,Z5841,Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R Z7688 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3528⟩,⟨⟨Z1139,(R (R Z5135 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1989,(R (R Z6794 u24 24) u68 68),Z1989,Z1989⟩,Z2791,Z3762⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z4168 u14 14) u78 78),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1382,Z5307,Z1382,Z1382⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z7120 u92 92),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,Z2998⟩,⟨⟨(R u65 Z452 65),(R (R Z4762 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1593 93),Z5669,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),Z7588,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R u84 Z967 84),(R (R Z5068 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u44 Z1836 44),Z6082,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2668,Z7736,Z2668,Z2668⟩,Z3585⟩,⟨⟨Z1180,(R (R Z5153 u14 14) u78 78),Z1180,Z1180⟩,⟨Z2039,(R (R Z6831 u68 68) u92 92),Z2039,Z2039⟩,Z2846,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1233 84),(R (R Z5176 u14 14) u78 78),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2083,(R Z6881 u68 68),Z2083,Z2083⟩,(R u128 Z2881 128)⟩,⟨⟨Z286,(R Z4338 u103 103),Z286,Z286⟩,⟨(R u29 Z1471 29),Z5478,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2326 109),(R (R Z7203 u24 24) u74 74),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u127 Z3043 127)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4811,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5734,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7637 u24 24) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3341⟩,⟨⟨(R u29 Z1056 29),(R (R Z5105 u14 14) u78 78),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1931,(R Z6462 u24 24),Z1931,Z1931⟩,⟨Z2748,Z7835,Z2748,Z2748⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4130 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1267 29),Z5231,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2179,(R Z7044 u74 74),Z2179,Z2179⟩,(R Z2942 u125 125)⟩,⟨⟨Z340,Z4600,Z340,Z340⟩,⟨(R u93 Z1494 93),(R Z5563 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2384 45),(R Z7502 u24 24),(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4850,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1763,Z5811,Z1763,Z1763⟩,⟨(R u49 Z2586 49),(R Z7658 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3465⟩,⟨⟨(R Z1119 u24 24),(R (R Z5122 u14 14) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1966,Z6654,Z1966,Z1966⟩,Z2777,Z3725⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R (R Z4151 u14 14) u78 78),(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1332,Z5281,Z1332,Z1332⟩,⟨(R u75 Z2235 75),Z7105,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z2986⟩,⟨⟨Z382,Z4712,Z382,Z382⟩,⟨Z1553,(R Z5627 u103 103),Z1553,Z1553⟩,⟨(R u128 (R u80 Z2481 80) 128),Z7543,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u84 Z923 84),Z4899,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u44 Z1823 44),Z5860,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2628,(R Z7706 u92 92),Z2628,Z2628⟩,Z3538⟩,⟨⟨Z1144,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1144,Z1144⟩,⟨Z1999,(R Z6801 u68 68),Z1999,Z1999⟩,Z2803,Z3767⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4172 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u75 Z1400 75),Z5432,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u45 Z2297 45),Z7131,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3009⟩,⟨⟨(R u76 (R u75 Z539 75) 76),(R (R Z4766 u14 14) u78 78),(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5699,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2515 113),Z7593,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u128 Z3305 128)⟩,⟨⟨Z979,(R (R Z5088 u14 14) u78 78),Z979,Z979⟩,⟨Z1847,Z6150,Z1847,Z1847⟩,⟨(R u84 Z2672 84),Z7745,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3595⟩,⟨⟨Z1186,(R (R Z5158 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2046,(R Z6842 u68 68),Z2046,Z2046⟩,(R (R Z2864 u24 24) u64 64),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1238 84),(R (R Z5181 u14 14) u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2116 109),Z6951,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2885⟩,⟨⟨(R Z295 u78 78),Z4360,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1475 29),Z5497,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),(R Z7219 u74 74),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3054⟩,⟨⟨Z724,Z4827,Z724,Z724⟩,⟨Z1736,Z5744,Z1736,Z1736⟩,⟨(R u113 Z2552 113),(R Z7643 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3357⟩,⟨⟨(R u93 Z1077 93),(R (R Z5109 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,(R Z6482 u24 24),Z1943,Z1943⟩,Z2755,Z3672⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4135 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1292 93),Z5253,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2186 u74 74) u108 108),Z7085,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,Z2959⟩,⟨⟨(R Z349 u103 103),Z4656,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1501 29),Z5575,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2397 45),(R Z7508 u24 24),(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4864,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1789,(R Z5820 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2590 49),(R Z7664 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3493⟩,⟨⟨Z1125,(R (R Z5127 u14 14) u78 78),Z1125,Z1125⟩,⟨Z1971,Z6682,Z1971,Z1971⟩,Z2781,Z3732⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z5286 u103 103),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u44 Z2245 44),(R Z7110 u24 24),(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z2990⟩,⟨⟨Z389,(R (R Z4754 u14 14) u78 78),Z389,Z389⟩,⟨(R u29 Z1564 29),Z5638,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2494 49),(R Z7568 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨Z927,(R (R Z5060 u14 14) u78 78),Z927,Z927⟩,⟨Z1828,(R Z5907 u24 24),Z1828,Z1828⟩,⟨(R Z2651 u20 20),(R Z7710 u92 92),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3564⟩,⟨⟨Z1148,(R (R Z5144 u14 14) u78 78),Z1148,Z1148⟩,⟨Z2031,(R (R Z6820 u24 24) u68 68),Z2031,Z2031⟩,Z2820,Z3794⟩⟩,⟨⟨⟨Z244,(R (R Z4178 u14 14) u78 78),Z244,Z244⟩,⟨(R u75 Z1406 75),Z5443,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u45 Z2301 45),Z7139,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3021 u63 63)⟩,⟨⟨(R u76 (R u75 Z544 75) 76),Z4773,(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5711,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),Z7600,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3319⟩,⟨⟨(R u84 Z1019 84),(R (R Z5092 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z6354 u24 24),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u49 Z2682 49),Z7770,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3616⟩,⟨⟨Z1193,(R (R Z5162 u14 14) u78 78),Z1193,Z1193⟩,⟨Z2050,(R Z6850 u68 68),Z2050,Z2050⟩,(R u128 Z2868 128),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3853,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1199,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1199,Z1199⟩,⟨Z2075,(R Z6857 u68 68),Z2075,Z2075⟩,(R u128 Z2874 128)⟩,⟨⟨(R Z268 u14 14),(R (R Z4184 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1426,(R Z5456 u103 103),Z1426,Z1426⟩,⟨(R u109 Z2314 109),Z7148,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u127 Z3031 127)⟩,⟨⟨(R u75 Z551 75),Z4799,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5721,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z7608,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3326⟩,⟨⟨(R u84 (R Z1038 u68 68) 84),(R (R Z5097 u14 14) u78 78),(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨(R u45 Z1873 45),Z6418,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2719 113),Z7788,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3978 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1244 84),(R (R Z5188 u14 14) u78 78),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2136,(R Z6979 u24 24),Z2136,Z2136⟩,Z2916⟩,⟨⟨Z300,Z4442,Z300,Z300⟩,⟨(R u93 Z1485 93),Z5527,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),(R (R Z7233 u24 24) u74 74),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u44 Z3066 44)⟩,⟨⟨(R Z750 u11 11),Z4836,(R Z750 u11 11),(R Z750 u11 11)⟩,⟨Z1752,(R Z5766 u103 103),Z1752,Z1752⟩,⟨(R u113 Z2558 113),(R Z7649 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3395⟩,⟨⟨Z1095,(R (R Z5115 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1956,Z6538,Z1956,Z1956⟩,Z2768,Z3682⟩⟩,⟨⟨⟨Z88,(R (R Z4142 u14 14) u78 78),Z88,Z88⟩,⟨Z1309,Z5263,Z1309,Z1309⟩,⟨(R Z2215 u11 11),(R Z7096 u92 92),(R Z2215 u11 11),(R Z2215 u11 11)⟩,Z2975⟩,⟨⟨Z354,Z4680,Z354,Z354⟩,⟨(R u29 Z1509 29),Z5593,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7523,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,(R Z3182 u64 64)⟩,⟨⟨Z883,Z4874,Z883,Z883⟩,⟨(R Z1814 u103 103),(R Z5828 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),(R Z7678 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3505⟩,⟨⟨Z1135,(R (R Z5132 u14 14) u78 78),Z1135,Z1135⟩,⟨Z1976,(R Z6727 u68 68),Z1976,Z1976⟩,Z2786,Z3758⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4164 u14 14) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1367,Z5301,Z1367,Z1367⟩,⟨(R u44 Z2254 44),(R Z7116 u24 24),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z2995⟩,⟨⟨Z406,(R (R Z4759 u14 14) u78 78),Z406,Z406⟩,⟨(R u93 Z1590 93),Z5657,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R Z7578 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5065 u14 14) u78 78) u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u44 Z1833 44),(R Z6006 u68 68),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u84 Z2663 84),(R Z7730 u92 92),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3578⟩,⟨⟨(R Z1170 u24 24),(R (R Z5150 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2036,(R (R Z6826 u24 24) u68 68),Z2036,Z2036⟩,Z2840,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1230,(R (R Z5173 u14 14) u78 78),Z1230,Z1230⟩,⟨(R Z2080 u103 103),(R Z6870 u68 68),(R Z2080 u103 103),(R Z2080 u103 103)⟩,Z2878⟩,⟨⟨Z277,(R Z4224 u103 103),Z277,Z277⟩,⟨(R u29 Z1468 29),Z5460,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z7161,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u127 Z3037 127)⟩,⟨⟨(R u75 Z558 75),(R Z4805 u103 103),(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5727 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z7633 u24 24) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3335⟩,⟨⟨Z1042,(R (R Z5102 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u109 Z1917 109),(R (R Z6451 u24 24) u92 92),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2734,Z7806,Z2734,Z2734⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4122 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1254,Z5218,Z1254,Z1254⟩,⟨(R u44 Z2152 44),(R Z7040 u74 74),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u113 Z2933 113)⟩,⟨⟨Z320,Z4503,Z320,Z320⟩,⟨(R u93 Z1490 93),Z5556,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2363 109),(R Z7285 u74 74),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4846,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1759,(R Z5792 u103 103),Z1759,Z1759⟩,⟨(R u49 Z2577 49),(R Z7655 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3462⟩,⟨⟨(R Z1116 u24 24),(R (R (R Z5119 u14 14) u78 78) u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1962,Z6582,Z1962,Z1962⟩,Z2773,Z3716⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4147 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1323,Z5275,Z1323,Z1323⟩,⟨Z2232,Z7101,Z2232,Z2232⟩,Z2982⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4696,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1533 93),Z5612,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z7540,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u84 Z920 84),Z4886,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u44 Z1820 44),Z5844,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2615 113),(R Z7692 u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3531⟩,⟨⟨Z1140,(R (R Z5136 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1994,(R Z6796 u68 68),Z1994,Z1994⟩,Z2793,Z3763⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4169 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1383 u11 11),Z5308,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z7122 u92 92),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,Z2999⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4763 u14 14) u78 78),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5675,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2512 113),Z7589,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u128 Z3301 128)⟩,⟨⟨(R u84 Z968 84),(R (R Z5069 u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1837,Z6118,Z1837,Z1837⟩,⟨(R u84 Z2669 84),Z7738,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3586⟩,⟨⟨Z1181,(R (R Z5154 u14 14) u78 78),Z1181,Z1181⟩,⟨Z2040,(R (R Z6834 u68 68) u92 92),Z2040,Z2040⟩,Z2852,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1234 84),(R (R Z5178 u14 14) u78 78),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u45 Z2084 45),(R Z6889 u24 24),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2882⟩,⟨⟨Z289,Z4344,Z289,Z289⟩,⟨(R u29 Z1472 29),Z5479,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7206 u74 74),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R u127 Z3044 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4814,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1712,Z5739,Z1712,Z1712⟩,⟨(R u113 Z2549 113),(R (R Z7638 u24 24) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3351⟩,⟨⟨(R u29 Z1057 29),(R (R Z5106 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1937,(R Z6470 u24 24),Z1937,Z1937⟩,⟨Z2749,Z7844,Z2749,Z2749⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4131 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),Z5232,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u108 108),(R Z7045 u74 74),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z2946⟩,⟨⟨Z343,Z4604,Z343,Z343⟩,⟨(R u93 Z1496 93),Z5567,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),(R Z7503 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4851 u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1765,(R Z5817 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2587 49),(R Z7661 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3488⟩,⟨⟨(R Z1121 u24 24),(R (R Z5123 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1967,Z6674,Z1967,Z1967⟩,Z2778,Z3726⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4152 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1342,Z5282,Z1342,Z1342⟩,⟨(R Z2236 u108 108),(R (R Z7107 u24 24) u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z2987⟩,⟨⟨Z383,Z4724,Z383,Z383⟩,⟨(R u29 Z1554 29),(R Z5628 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z7544,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 (R u127 Z3246 127) 128)⟩,⟨⟨(R u84 Z924 84),Z4901,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1825,Z5863,Z1825,Z1825⟩,⟨Z2633,(R Z7707 u92 92),Z2633,Z2633⟩,Z3542⟩,⟨⟨Z1145,(R (R Z5141 u14 14) u78 78),Z1145,Z1145⟩,⟨Z2001,(R Z6809 u68 68),Z2001,Z2001⟩,(R Z2809 u63 63),Z3773⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4174 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1401,Z5433,Z1401,Z1401⟩,⟨(R u45 Z2298 45),Z7133,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3015⟩,⟨⟨(R u76 (R u75 Z541 75) 76),Z4770,(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5700,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2516 113),Z7595,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u128 Z3308 128)⟩,⟨⟨Z980,(R (R Z5089 u14 14) u78 78),Z980,Z980⟩,⟨Z1850,(R (R Z6186 u24 24) u74 74),Z1850,Z1850⟩,⟨(R u84 Z2673 84),Z7746,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3613⟩,⟨⟨Z1187,(R (R Z5159 u14 14) u78 78),Z1187,Z1187⟩,⟨Z2047,(R Z6843 u68 68),Z2047,Z2047⟩,(R (R Z2865 u24 24) u64 64),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3877,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1239 84),(R (R Z5183 u14 14) u78 78),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u109 Z2121 109),(R (R Z6971 u24 24) u92 92),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u128 Z2886 128)⟩,⟨⟨Z296,Z4404,Z296,Z296⟩,⟨(R u29 Z1476 29),Z5499,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2332 45),(R (R (R Z7227 u24 24) u74 74) u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3056⟩,⟨⟨(R (R Z745 u11 11) u16 16),(R Z4830 u103 103),(R (R Z745 u11 11) u16 16),(R (R Z745 u11 11) u16 16)⟩,⟨Z1737,Z5750,Z1737,Z1737⟩,⟨(R u113 Z2553 113),(R Z7644 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3359⟩,⟨⟨(R u93 Z1082 93),(R (R Z5110 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1945,(R Z6486 u24 24),Z1945,Z1945⟩,Z2757,Z3675⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4136 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1293 93),Z5255,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2187 u74 74),Z7086,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z2962⟩,⟨⟨(R Z350 u103 103),Z4660,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u29 Z1502 29),Z5577,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R Z7509 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3158⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4865,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1799,(R Z5821 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2591 49),(R Z7665 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3495⟩,⟨⟨Z1127,(R (R Z5128 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1972,Z6683,Z1972,Z1972⟩,Z2782,Z3733⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z5287 u103 103),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u44 Z2247 44),(R Z7112 u24 24),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z2991⟩,⟨⟨(R u80 Z393 80),(R (R Z4755 u14 14) u78 78),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u29 Z1565 29),Z5643,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2497 49),(R Z7569 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z934,(R (R Z5061 u14 14) u78 78),Z934,Z934⟩,⟨(R u44 Z1829 44),Z5935,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2652 u20 20),(R Z7718 u92 92),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3566⟩,⟨⟨Z1160,(R (R Z5145 u14 14) u78 78),Z1160,Z1160⟩,⟨Z2032,(R (R Z6821 u24 24) u68 68),Z2032,Z2032⟩,(R u127 Z2822 127),Z3797⟩⟩,⟨⟨⟨Z247,(R (R Z4179 u14 14) u78 78),Z247,Z247⟩,⟨(R Z1408 u92 92),Z5444,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2303 45),Z7140,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3023⟩,⟨⟨(R u76 (R u75 Z545 75) 76),Z4774,(R u76 (R u75 Z545 75) 76),(R u76 (R u75 Z545 75) 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5713,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),Z7601,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3320⟩,⟨⟨(R u84 Z1022 84),(R (R Z5093 u14 14) u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6370,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2705,Z7772,Z2705,Z2705⟩,Z3617⟩,⟨⟨Z1195,(R (R Z5163 u14 14) u78 78),Z1195,Z1195⟩,⟨Z2067,(R Z6851 u68 68),Z2067,Z2067⟩,Z2869,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27691 ok27691)
