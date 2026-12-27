import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s39098 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490077) (lf 140753461313646) (lf 57349)) (node (lf 810742502000967812) (lf 7084324427007554584600) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 141300197695665) (lf 7822338327135587500096) (lf 141300197695665) (lf 141300197695665)) (node (lf 7852597349) (lf 6789041405042750504968) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3424597) (lf 972878686393401392) (lf 11476787339)) (node (lf 130304812884133) (lf 8855220867485170778140) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535388872717) (lf 747682759421771784) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218402152652) (lf 972886380290555912) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 46731190509587) (lf 918817891968114712) (lf 1062958370958999622) (lf 46731190509587)) (node (lf 16308920467) (lf 864777994706092062) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834406036) (lf 11007123492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913395) (lf 118756785913870) (lf 7986913395) (lf 7986913395))) (node (node (lf 1261038683667202056) (lf 13087653934) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 516139) (lf 8855446056262632734764) (lf 516139) (lf 516139)) (node (lf 15101304989) (lf 1130534359494672422) (lf 15101304989) (lf 15101304989)) (node (lf 2056427) (lf 130852890460196) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1335443) (lf 3506477) (lf 972878685588095012) (lf 1335443)) (node (lf 7046832167) (lf 9371756720948718764056) (lf 7046832167) (lf 7046832167)) (node (lf 46734412161093) (lf 139650862661696) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 96766150443016) (lf 15369543845) (lf 15369543845))) (node (node (lf 11610988677) (lf 3473761) (lf 1153018270220681264) (lf 11610988677)) (node (lf 91277957943850287122169894) (lf 105563585773596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062962225558880396) (lf 1130537656016338952) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192058031) (lf 90169349013516) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525703317) (lf 918841536836894748) (lf 1071986461069115472) (lf 117108525703317)) (node (lf 103916265447589) (lf 8855355976573503766558) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571270) (lf 16845946950) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16443416757) (lf 9445525680646158417940) (lf 16443416757) (lf 16443416757))) (node (node (lf 237595) (lf 13087801408) (lf 237595) (lf 237595)) (node (lf 2056371) (lf 918829986596061230) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 1130538758212337712) (lf 1827031) (lf 1827031)) (node (lf 70927023611969) (lf 11811815472) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 8707908128071660404772) (lf 13221601413)) (node (lf 10920940896786848186376) (lf 8855392002071987912728) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 15503909063) (lf 7896161338824648720460) (lf 15503909063) (lf 15503909063)) (node (lf 16040911047) (lf 8560027915313891016712) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222795) (lf 3285391) (lf 9445615772429915291704) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 9371900838335818137628) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 137998105182220) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 9076536751577721241612) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47830433718291) (lf 107212987498526) (lf 47830433718291) (lf 47830433718291)) (node (lf 12416508055) (lf 7084333445201925619756) (lf 12416508055) (lf 12416508055)) (node (lf 1008925627905638552) (lf 17181925504) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 2023639) (lf 108861718052886) (lf 2023639) (lf 2023639))) (node (node (lf 990895282651873428) (lf 14227767363) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 7822284277342989189172) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942040) (lf 1062957274601717828) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195139) (lf 13153992772) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3260743) (lf 972878685722312742) (lf 11208302727)) (node (lf 90671650296583557193433100) (lf 7526983236581629083676) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12101532526851584983048) (lf 8855446079352376918102) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9224444023324234301610) (lf 8560081958509419560968) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11879424137) (lf 3219847) (lf 891820483728162884) (lf 11879424137)) (node (lf 132504104607919) (lf 94568603549726) (lf 132504104607919) (lf 132504104607919)) (node (lf 8929188018558074372242) (lf 747682760227078164) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107241) (lf 127552879132686) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546515) (lf 918828892922937388) (lf 10671546515) (lf 10671546515)) (node (lf 1405158271937314840) (lf 7822284272944942678060) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1826971) (lf 1153059504323035172) (lf 1826971) (lf 1826971)) (node (lf 16443580633) (lf 972886381230080022) (lf 16443580633) (lf 16443580633))) (node (node (lf 352291) (lf 17046986878) (lf 352291) (lf 352291)) (node (lf 2089151) (lf 116560312827956) (lf 2089151) (lf 2089151)) (node (lf 1925349) (lf 129752774836304) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 15972810832) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 6789149506826970382372) (lf 1106053)) (node (lf 8412526040113556504708) (lf 8264916047727113371672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151792) (lf 9371864829330008408128) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693605) (lf 7231790284410349322248) (lf 7315693605) (lf 7315693605))) (node (node (lf 24740957888517) (lf 3408215) (lf 7305793455477668479024) (lf 24740957888517)) (node (lf 8707655931444491223180) (lf 810733699665920028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 828747552714588168) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 118756383260680) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 29139004465157) (lf 10200834072) (lf 1062968272603676742) (lf 29139004465157)) (node (lf 64325255864371) (lf 8855301933377975222302) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 16845684774) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 96766955749396) (lf 16443662515) (lf 16443662515))) (node (node (lf 119307280507017) (lf 12080930868) (lf 119307280507017) (lf 119307280507017)) (node (lf 94905178124558540946620442) (lf 139649520484396) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1008927826794610844) (lf 882802294390292528) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 115457138711704186097745982) (lf 96768163708966) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 872488965) (lf 3277107) (lf 9076626836764408348708) (lf 872488965)) (node (lf 3825606693) (lf 8265006119719660945432) (lf 3825606693) (lf 3825606693)) (node (lf 125908377247941) (lf 1080976068271767624) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986815079) (lf 9127460872) (lf 7986815079) (lf 7986815079))) (node (node (lf 13758734477) (lf 3162467) (lf 1153040263674855472) (lf 13758734477)) (node (lf 105015240155303) (lf 1080949679992668188) (lf 105015240155303) (lf 105015240155303)) (node (lf 16040681671) (lf 10403020812) (lf 16040681671) (lf 16040681671)) (node (lf 17114718443) (lf 107761535320076) (lf 17114718443) (lf 17114718443))) (node (node (lf 99516339626117) (lf 10940022812) (lf 1071986468182671468) (lf 99516339626117)) (node (lf 134702859460773) (lf 116558836432926) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061472918) (lf 1769595) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975260759) (lf 972878684514353172) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302683) (lf 1335368) (lf 1302683) (lf 1302683)) (node (lf 9224227824150015983770) (lf 9371864819434403758126) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826975) (lf 138003206307896) (lf 1826975) (lf 1826975)) (node (lf 17249067233) (lf 130853695766576) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7231862348606289805445) (lf 3473729) (lf 9445795905419894161444) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 9371909843336049639448) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 117661435084876) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 6789149491433807593480) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171591) (lf 3482023) (lf 118759604486200) (lf 1171591)) (node (lf 62125695688749) (lf 123155772080156) (lf 62125695688749) (lf 62125695688749)) (node (lf 1513271052884082760) (lf 1062934733606715404) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 70926084186217) (lf 972874285930905612) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 47830836371463) (lf 963877533244899358) (lf 47830836371463) (lf 47830836371463)) (node (lf 16577257623) (lf 8264925065921484406828) (lf 16577257623) (lf 16577257623)) (node (lf 1007709) (lf 828752501791981604) (lf 1007709) (lf 1007709)) (node (lf 17249001717) (lf 129752439291926) (lf 17249001717) (lf 17249001717))) (node (node (lf 10551816850382935736334) (lf 14362632278) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 9371810779537410097204) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668568) (lf 1130538759554515012) (lf 140752589668568) (lf 140752589668568)) (node (lf 3293443) (lf 135253084520516) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3457353) (lf 9445561719338782097446) (lf 13355835527)) (node (lf 90673421238059478307602444) (lf 8855148809891132719132) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679563) (lf 9372026971011221946454) (lf 1679563) (lf 1679563)) (node (lf 13429734148749317144652) (lf 828737103596027912) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11812323468) (lf 3408255) (lf 118760409792580) (lf 11812323468)) (node (lf 16174686381) (lf 7527055295275178770462) (lf 16174686381) (lf 16174686381)) (node (lf 12544200348022960848916) (lf 137998642053140) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507192074417) (lf 6125057700878335901710) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118208171532423) (lf 11544059948) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526425) (lf 105564659515436) (lf 12953526425) (lf 12953526425)) (node (lf 2056395) (lf 1130504672680280102) (lf 2056395) (lf 2056395)) (node (lf 17248886969) (lf 1062968269382451222) (lf 17248886969) (lf 17248886969))) (node (node (lf 1400995) (lf 6641530511643681980440) (lf 1400995) (lf 1400995)) (node (lf 1581121) (lf 117659824472116) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 138005219033168) (lf 1925351) (lf 1925351)) (node (lf 3326223) (lf 15839461484) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 8707610890496253411364) (lf 1597573)) (node (lf 15503581351) (lf 7527055291976643887128) (lf 15503581351) (lf 15503581351)) (node (lf 581699) (lf 9371900858127027437632) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 8559955857719852957704) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797112474035109892) (lf 3391835) (lf 891809488611885104) (lf 9887797112474035109892)) (node (lf 1433647) (lf 8264952078723155656732) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 1130512367248523272) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438324271) (lf 1107960283043332104) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 86321931657363) (lf 711654507528044572) (lf 127557845188688) (lf 86321931657363)) (node (lf 64325255864357) (lf 954849988058873886) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672278) (lf 12349300792) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007157) (lf 9932767252) (lf 2007157) (lf 2007157))) (node (node (lf 119309428007061) (lf 918839888039215168) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548443) (lf 864786790799114286) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 138000521101360) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099734106334) (lf 127554489745446) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630618117) (lf 3178809) (lf 8560172045895129923620) (lf 4630618117)) (node (lf 7046897701) (lf 954846689523990552) (lf 7046897701) (lf 7046897701)) (node (lf 954875284410613892) (lf 1008923970718318664) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449927751) (lf 134149546344456) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552966797) (lf 3211625) (lf 8781713125362212110384) (lf 112711552966797)) (node (lf 131403519221903) (lf 8265060165114212745244) (lf 131403519221903) (lf 131403519221903)) (node (lf 130856783528134) (lf 747682759690207244) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040911023) (lf 129751768203276) (lf 16040911023) (lf 16040911023))) (node (node (lf 6641530511650192507012) (lf 1144021518205829148) (lf 9445795942803289505896) (lf 6641530511650192507012)) (node (lf 9002857885867424759956) (lf 117658348077086) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441764505) (lf 15838961772) (lf 119311441764505) (lf 119311441764505)) (node (lf 17114783987) (lf 891794095449096212) (lf 17114783987) (lf 17114783987))) (node (node (lf 10478020865789331144716) (lf 954875284275494988) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575901) (lf 9371909855430677545006) (lf 4362575901) (lf 4362575901)) (node (lf 12987084341976450695248) (lf 1130537659237564472) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 141304358772929) (lf 108863999754296) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 792724799251415078) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 131951596797976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120453641) (lf 9372026965513663807564) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161865) (lf 8560036922513145774088) (lf 7584161865) (lf 7584161865))) (node (node (lf 10671480971) (lf 3309941) (lf 1153022668267192376) (lf 10671480971)) (node (lf 4362477613) (lf 6420241643651337650206) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 1130511268139532302) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186161) (lf 8707754992490189996044) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10268893331) (lf 1144003926154002462) (lf 10268893331) (lf 10268893331)) (node (lf 1107986675349635222) (lf 810742495758942252) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1827037) (lf 118758262661156) (lf 1827037) (lf 1827037)) (node (lf 17249001689) (lf 747680006884605974) (lf 17249001689) (lf 17249001689))) (node (node (lf 86441664369572064459407374) (lf 15033720928) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 12080185396) (lf 8523341871) (lf 8523341871)) (node (lf 942181) (lf 1130531063107223622) (lf 942181) (lf 942181)) (node (lf 3482023) (lf 127556637229126) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 3457357) (lf 118758396526630) (lf 1122313)) (node (lf 130303739125925) (lf 6641602571436743295004) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663115) (lf 139654083887216) (lf 1663115) (lf 1663115)) (node (lf 13429734148748914294828) (lf 8781478916191355863048) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 1543675923) (lf 3539327) (lf 1153029265336959044) (lf 1543675923)) (node (lf 3557187603) (lf 95668115193886) (lf 3557187603) (lf 3557187603)) (node (lf 119311307530437) (lf 1130531059751780372) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419347121) (lf 7305649321597894688782) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1253401) (lf 864786790262095907) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 8855355984270085161004) (lf 12953526453) (lf 12953526453)) (node (lf 6510321749) (lf 91269867634726) (lf 6510321749) (lf 6510321749)) (node (lf 1153056760913526968) (lf 96768029491236) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 3020201989) (lf 6420178589958019465240) (lf 3020201989) (lf 3020201989)) (node (lf 11806492703664705601592) (lf 131953475846196) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990891) (lf 138004548747372) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 129757942218856) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 972874287541518372) (lf 1597575)) (node (lf 2617548809) (lf 810731500642664472) (lf 2617548809) (lf 2617548809)) (node (lf 1630403) (lf 8855446067257749012544) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 972859992011096072) (lf 15906676933) (lf 15906676933))) (node (node (lf 13758472331) (lf 3318163) (lf 118759067615280) (lf 13758472331)) (node (lf 61026184060943) (lf 7527136358968959959068) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886822541) (lf 1044920334828765192) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194347) (lf 1153040260990500872) (lf 16175194347) (lf 16175194347))) (node (node (lf 117108525670547) (lf 864776894858919964) (lf 140751984918608) (lf 117108525670547)) (node (lf 93091568025198314593337364) (lf 1144001175227007006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 13154345028) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662549) (lf 135249863294996) (lf 16443662549) (lf 16443662549))) (node (node (lf 972878684850667668) (lf 1080969474624847936) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564827) (lf 8265006131814288850990) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 1130531061630828592) (lf 15101321431) (lf 15101321431)) (node (lf 9408965512754617893054) (lf 140748629475366) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074084997) (lf 3440955) (lf 8707755005684329529380) (lf 11074084997)) (node (lf 7046832137) (lf 1143997876692123672) (lf 7046832137) (lf 7046832137)) (node (lf 1630279) (lf 15033172040) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 6493992579054663139336) (lf 16577798375) (lf 16577798375))) (node (node (lf 25840603750407) (lf 3244397) (lf 882806687403638840) (lf 25840603750407)) (node (lf 8781505959783715651750) (lf 7896161312436369653788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130856783495310) (lf 882790748511567884) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856946281) (lf 7231862344203410636812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7822230220957683957892) (lf 810734798842003486) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416606375) (lf 9371954882630858309662) (lf 12416606375) (lf 12416606375)) (node (lf 15101272277) (lf 16375832692) (lf 15101272277) (lf 15101272277)) (node (lf 17114783959) (lf 9445795896623801139220) (lf 17114783959) (lf 17114783959))) (node (node (lf 85837127663780156267462668) (lf 13691805772) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 131953073193006) (lf 12953559221) (lf 12953559221)) (node (lf 1585337444088922192) (lf 118760410406980) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141303419248833) (lf 129754720993336) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4764917767) (lf 3293509) (lf 9002803832771928522790) (lf 4764917767)) (node (lf 26941055082509) (lf 6420178592157042720796) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 9371909876321398472788) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957033582820) (lf 7231916385199915925512) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11745353871) (lf 3277175) (lf 8707908139066776682552) (lf 11745353871)) (node (lf 106114751783085) (lf 7527046288075924013086) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 10403086356) (lf 14295916691) (lf 14295916691)) (node (lf 111225898279995991999184944) (lf 1044953870201847820) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 118208171548823) (lf 810742501865848876) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543157) (lf 8855247897879028072492) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 1062939679260966939) (lf 1810587) (lf 1810587)) (node (lf 16577667257) (lf 8560117995003019984918) (lf 16577667257) (lf 16577667257))) (node (node (lf 999903581552459918) (lf 16107462768) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575583) (lf 8855355988668131672116) (lf 12953575583) (lf 12953575583)) (node (lf 876611) (lf 1153059506604736582) (lf 876611) (lf 876611)) (node (lf 3211529) (lf 140750776959046) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10268778629) (lf 3293521) (lf 9445777892120896274470) (lf 10268778629)) (node (lf 103915728511117) (lf 94568469331996) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921869) (lf 10402988040) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057823949) (lf 8707745983091911983112) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161207443) (lf 810731500307120152) (lf 8707908145663846449220) (lf 14161207443)) (node (lf 12148170899) (lf 7896017198347805163550) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 792718756635082774) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587504) (lf 972878684111699982) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 31337759285257) (lf 963877534318641198) (lf 31337759285257) (lf 31337759285257)) (node (lf 499755) (lf 116559775957036) (lf 499755) (lf 499755)) (node (lf 6241820701) (lf 1044926383417786406) (lf 6241820701) (lf 6241820701)) (node (lf 1153055660596461752) (lf 11006509092) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 88255274414894044026257412) (lf 86871619387416) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115691389105) (lf 1008911876090298432) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990819) (lf 1130537662458789992) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 130857722298476) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90117) (lf 3522845) (lf 135256305746036) (lf 90117)) (node (lf 1026919682631049378) (lf 774702703623634968) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 869299194305118384) (lf 8265060184905422045248) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258181) (lf 8559928836122088685576) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3473749) (lf 8560118009296671146032) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 95667980976156) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1130494775062216712) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994218402152620) (lf 8707754990291166740488) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 29139004497941) (lf 918841536568459288) (lf 1107994367903793222) (lf 29139004497941)) (node (lf 1482805) (lf 7527136360068471586846) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 11006861348) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986896979) (lf 82473304375316) (lf 7986896979) (lf 7986896979))) (node (node (lf 84122774184073) (lf 864790088797028387) (lf 84122774184073) (lf 84122774184073)) (node (lf 516123) (lf 123156845821996) (lf 516123) (lf 516123)) (node (lf 14832804045) (lf 1130538757541249062) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 134151425392676) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3359023) (lf 8560118002699601379364) (lf 1597587)) (node (lf 3825524745) (lf 864774696171208728) (lf 3825524745) (lf 3825524745)) (node (lf 97926090784102505085681668) (lf 954875276826345544) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041038983332) (lf 101164197019656) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13758472325) (lf 3490145) (lf 1044953872617766960) (lf 13758472325)) (node (lf 91277957943850287122169870) (lf 9371810766343270563868) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464460) (lf 1130538755527983112) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114734831) (lf 91268860657676) (lf 17114734831) (lf 17114734831))) (node (node (lf 99516071190661) (lf 954870333855924252) (lf 1153055653616320592) (lf 99516071190661)) (node (lf 101716973625493) (lf 112160789856286) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 1269840) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134705544077493) (lf 7231952420594004721684) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 253979) (lf 112163272884296) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 11677532206) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 1153059505128341552) (lf 17114587351) (lf 17114587351)) (node (lf 70926084087873) (lf 14496956464) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 8781695104366632828964) (lf 11074183301)) (node (lf 1400875) (lf 116558433779736) (lf 1400875) (lf 1400875)) (node (lf 14430036103) (lf 8265096220299510841420) (lf 14430036103) (lf 14430036103)) (node (lf 16040911015) (lf 8707601867903835865096) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171595) (lf 3342703) (lf 891813886658396216) (lf 1171595)) (node (lf 1450033) (lf 8265105201110486532124) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 118757658820620) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 6789194529629104635916) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 17044108140551) (lf 918821190502998046) (lf 17044108140551) (lf 17044108140551)) (node (lf 16577405095) (lf 7527055302971760164908) (lf 16577405095) (lf 16577405095)) (node (lf 778333) (lf 747687708499165220) (lf 778333) (lf 778333)) (node (lf 17114783987) (lf 10066984982) (lf 17114783987) (lf 17114783987))) (node (node (lf 990895282651873420) (lf 14228676692) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 7896071253637961613364) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095064) (lf 1130533261996294212) (lf 123709958095064) (lf 123709958095064)) (node (lf 3219847) (lf 14497120324) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 8560118003799113007142) (lf 13355786375)) (node (lf 90673421238059478307651620) (lf 7822131141761518780444) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663051) (lf 123159664394326) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 9445525674049088651272) (lf 1941613) (lf 1941613))) (node (node (lf 96766553849992) (lf 3416479) (lf 972886384317087812) (lf 96766553849992)) (node (lf 16174686383) (lf 9371720695450234617886) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 792718756500865044) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 129751902421006) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118208171532435) (lf 918841537910636588) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526453) (lf 7896071249239915102252) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 792724804284579878) (lf 1728715) (lf 1728715)) (node (lf 16443580601) (lf 8560181045397803286550) (lf 16443580601) (lf 16443580601))) (node (node (lf 417827) (lf 17046683715) (lf 417827) (lf 417827)) (node (lf 12819226783) (lf 9371900851529957670964) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 138004547862608) (lf 1990885) (lf 1990885)) (node (lf 3162383) (lf 16509747280) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 7231871364596804927524) (lf 1138821)) (node (lf 1368103) (lf 8855211858086892765208) (lf 1368103) (lf 1368103)) (node (lf 1153027620231119024) (lf 8265096213702441074752) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564549) (lf 7305577260705321746440) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143932933) (lf 3424599) (lf 882802289357127728) (lf 42333143932933)) (node (lf 8707709976289488486540) (lf 7527082315773431414812) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 1130504670667014152) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1080994217999302828) (lf 1044909887320621064) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 46731190509573) (lf 10939990040) (lf 1153040265151250502) (lf 46731190509573)) (node (lf 29140480991253) (lf 105563719991326) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426780905495) (lf 11812429872) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880275) (lf 101165002326036) (lf 16577880275) (lf 16577880275))) (node (node (lf 119309428007063) (lf 12080144436) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564861) (lf 7896017207143898185774) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 1130511270421233712) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 101166210285606) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409359877) (lf 3326259) (lf 9445561718239270469668) (lf 1409359877)) (node (lf 3288637449) (lf 8855301930079440338968) (lf 3288637449) (lf 3288637449)) (node (lf 117111747289221) (lf 13690830920) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274567) (lf 14496628744) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049477) (lf 3309923) (lf 8707908134668730171440) (lf 95118293049477)) (node (lf 97318524477583) (lf 10469572636) (lf 97318524477583) (lf 97318524477583)) (node (lf 13624729743) (lf 9396248588) (lf 13624729743) (lf 13624729743)) (node (lf 140203773485231) (lf 9395896332) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117108525670533) (lf 10469531676) (lf 1099008065946943596) (lf 117108525670533)) (node (lf 134702322458773) (lf 9371900839435329765406) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 2056408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1684415537856004182) (lf 7305793440084505690132) (lf 1684415537856004182) (lf 1684415537856004182))) (node (node (lf 1269907) (lf 589891) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 8265096203806836424750) (lf 1548349) (lf 1548349)) (node (lf 17114587295) (lf 1044936279022436408) (lf 17114587295) (lf 17114587295)) (node (lf 17249067201) (lf 135251742343216) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1006706695) (lf 3506497) (lf 9445831934216913190948) (lf 1006706695)) (node (lf 15772000427) (lf 8855446045267516456984) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 8855446073854818779212) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 7231871349203642138632) (lf 1908841) (lf 1908841))) (node (node (lf 11745353871) (lf 3178869) (lf 1044936275599687736) (lf 11745353871)) (node (lf 4362477615) (lf 131951865233436) (lf 4362477615) (lf 4362477615)) (node (lf 1513271053890756684) (lf 1130533258238197772) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129722695761) (lf 828739302619283468) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10256777027746147745798) (lf 10940039198) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 855785096216887446) (lf 95669054717996) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 778315) (lf 1130504672546062372) (lf 778315) (lf 778315)) (node (lf 16577896681) (lf 135249997512726) (lf 16577896681) (lf 16577896681))) (node (node (lf 10551960965571011592206) (lf 14362001475) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 954862082686779444) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652184) (lf 138001997496390) (lf 140752589652184) (lf 140752589652184)) (node (lf 3318163) (lf 140750642741316) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3375437) (lf 882796791798988838) (lf 11208417415)) (node (lf 97318390292645) (lf 86871887822876) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772262603) (lf 139652339056726) (lf 15772262603) (lf 15772262603)) (node (lf 13429734148749317144620) (lf 972878683709046792) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11812323464) (lf 3441023) (lf 1044942872669454404) (lf 11812323464)) (node (lf 16174817457) (lf 7895990176750040891422) (lf 16174817457) (lf 16174817457)) (node (lf 12544308438262509879316) (lf 118757658886164) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419363505) (lf 6493992582353198022670) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14429708439) (lf 11543273516) (lf 14429708439) (lf 14429708439)) (node (lf 1581241) (lf 9371810775139363586092) (lf 1581241) (lf 1581241)) (node (lf 1663131) (lf 882796796832153638) (lf 1663131) (lf 1663131)) (node (lf 17248755897) (lf 8707908120375079010326) (lf 17248755897) (lf 17248755897))) (node (node (lf 1466531) (lf 7084252369413516525592) (lf 1466531) (lf 1466531)) (node (lf 70922862534705) (lf 9371909858729212428340) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990887) (lf 140754333728848) (lf 1990887) (lf 1990887)) (node (lf 3227925) (lf 16376332404) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 9445480653445977653284) (lf 1138823)) (node (lf 1035923583015338118) (lf 95667712540696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 614467) (lf 8855401031261475225664) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 82472499068936) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797121270128132100) (lf 3440987) (lf 972886382974910512) (lf 9887797121270128132100)) (node (lf 61026184060971) (lf 8855247889082935050268) (lf 61026184060971) (lf 61026184060971)) (node (lf 112713566560397) (lf 137997836746760) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291503) (lf 1152996279988125704) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516071190675) (lf 878288799225069596) (lf 129756868477008) (lf 99516071190675)) (node (lf 64325255864341) (lf 963857187447832606) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748167) (lf 16845832248) (lf 119311441748167) (lf 119311441748167)) (node (lf 1675403390463148084) (lf 14496727060) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 119309428007049) (lf 954868685058244672) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056381) (lf 7527136368864564609070) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 118759068229680) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099734106302) (lf 129753513033766) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630683653) (lf 3277113) (lf 8781532974780047196196) (lf 4630683653)) (node (lf 7046733833) (lf 963853888912949272) (lf 7046733833) (lf 7046733833)) (node (lf 1026932878448541828) (lf 1080981565829988424) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798663) (lf 135249057988616) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980775231620) (lf 3228009) (lf 9445795912016963928112) (lf 7527046286980775231620)) (node (lf 131403384971431) (lf 8855355975473992138780) (lf 131403384971431) (lf 131403384971431)) (node (lf 122059348295822) (lf 1130494775330652172) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114718383) (lf 135249326424076) (lf 17114718383) (lf 17114718383))) (node (node (lf 7822122132367603810436) (lf 774708756708950046) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002839869819446395028) (lf 9371909846634584522782) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272279) (lf 15838699628) (lf 15101272279) (lf 15101272279)) (node (lf 16577880279) (lf 8560181044298291658772) (lf 16577880279) (lf 16577880279))) (node (node (lf 10478164980977407000588) (lf 1080976073842098252) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4094074925) (lf 8855446057362144362542) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348688) (lf 1130512371275055172) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17248952545) (lf 12348686392) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1543626759) (lf 3195205) (lf 972874287675736102) (lf 1543626759)) (node (lf 1417261) (lf 9372026936926361485336) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 139651667968076) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040712) (lf 8707610875103090622472) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745222795) (lf 3162487) (lf 1062968271664152632) (lf 11745222795)) (node (lf 7583703085) (lf 6641602572536254922782) (lf 7583703085) (lf 7583703085)) (node (lf 102158438002440724053245970) (lf 118757658837006) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722499121) (lf 118756651696140) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118207768879251) (lf 783720904101576748) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974287171734) (lf 7527082324569524437036) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1810643) (lf 138003206144036) (lf 1810643) (lf 1810643)) (node (lf 17249001657) (lf 9445525681745670045718) (lf 17249001657) (lf 17249001657))) (node (node (lf 855771350710796430) (lf 15033172035) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341855) (lf 1144013269854912564) (lf 8523341855) (lf 8523341855)) (node (lf 827427) (lf 1130533262130511942) (lf 827427) (lf 827427)) (node (lf 3514795) (lf 129755660517446) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4899151881) (lf 3178833) (lf 1062940778772955174) (lf 4899151881)) (node (lf 103915728511141) (lf 774704902646890524) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 698134917183275016) (lf 1679437) (lf 1679437)) (node (lf 132507057873101) (lf 9445561702846107680776) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5570224147) (lf 3309953) (lf 1044953873959944260) (lf 5570224147)) (node (lf 7717953587) (lf 9371729702649489375262) (lf 7717953587) (lf 7717953587)) (node (lf 117112149942421) (lf 1130537656821645332) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419314353) (lf 972867688995258382) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 13745439023113) (lf 864786796906020910) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 112161729380396) (lf 12416622745) (lf 12416622745)) (node (lf 6510321741) (lf 137999850012710) (lf 6510321741) (lf 6510321741)) (node (lf 1153056760913395896) (lf 101166076067876) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 6778429477) (lf 7084261376612771282968) (lf 6778429477) (lf 6778429477)) (node (lf 11806492703664705601584) (lf 9372026952319524274228) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1925315) (lf 134154915373172) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 130857453863016) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204363) (lf 3375405) (lf 8560081973902582349860) (lf 1204363)) (node (lf 7046750245) (lf 7896017195049270280216) (lf 7046750245) (lf 7046750245)) (node (lf 1663171) (lf 123158187999296) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 8559964864919107715080) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479093899) (lf 3375457) (lf 1044931877553176624) (lf 112710479093899)) (node (lf 61026049810447) (lf 7822284264148849655836) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306960629901) (lf 1130531058946473992) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192090799) (lf 8707908112678497615880) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283283) (lf 107212853280796) (lf 1062977062656868432) (lf 117110136283283)) (node (lf 101716973740197) (lf 7822338308443889827870) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 16845930564) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662517) (lf 6125057704176870785044) (lf 16443662517) (lf 16443662517))) (node (node (lf 7969822186296669536392) (lf 12885426211) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2056383) (lf 8855301942174068244526) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 1062946279485440048) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 101166881374256) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221568645) (lf 3473723) (lf 1044953871812460580) (lf 13221568645)) (node (lf 7046897673) (lf 7822338305145354944536) (lf 7046897673) (lf 7046897673)) (node (lf 12027736542807803314182) (lf 16107044936) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257863) (lf 6789140484234552836104) (lf 15638257863) (lf 15638257863))) (node (node (lf 1215988393071165446) (lf 3260781) (lf 972885284000137272) (lf 1215988393071165446)) (node (lf 8781442908838841073806) (lf 8265096193911231774748) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1071978770662473870) (lf 1130511268005314572) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 70926084202605) (lf 7305649320498383061004) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7822230220957885309060) (lf 864777994370547742) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416606359) (lf 131951999451166) (lf 12416606359) (lf 12416606359)) (node (lf 123709622493337) (lf 16510050422) (lf 123709622493337) (lf 123709622493337)) (node (lf 2089207) (lf 90170020102166) (lf 2089207) (lf 2089207))) (node (node (lf 103914386137229) (lf 1144026463994478659) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559213) (lf 9372026949020989390894) (lf 12953559213) (lf 12953559213)) (node (lf 1585337444088905808) (lf 138003206406212) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 1157564758318907584) (lf 135252279214136) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 9445525690541763067942) (lf 4765048839)) (node (lf 59926672416805) (lf 6641539521041959993372) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 123159530176596) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 7305703361494888349704) (lf 7449976939) (lf 7449976939))) (node (node (lf 9597722761) (lf 3309943) (lf 8781695115361749106744) (lf 9597722761)) (node (lf 11879702701) (lf 7822194193255813709854) (lf 11879702701) (lf 11879702701)) (node (lf 16309215443) (lf 9933119508) (lf 16309215443) (lf 16309215443)) (node (lf 111225898279995991998988336) (lf 1062968268711362572) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10268893319) (lf 864785690750451747) (lf 10268893319) (lf 10268893319)) (node (lf 35737953542169) (lf 98967589650476) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827027) (lf 1062939682415673380) (lf 1827027) (lf 1827027)) (node (lf 17248985321) (lf 972885281718435862) (lf 17248985321) (lf 17248985321))) (node (node (lf 8191210140077751713934) (lf 16107044931) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 112162266251316) (lf 17114341567) (lf 17114341567)) (node (lf 942147) (lf 14496784464) (lf 942147) (lf 942147)) (node (lf 3326217) (lf 1769552) (lf 3326217) (lf 3326217)))) (node (node (node (lf 83572078723204) (lf 3195219) (lf 9445795906519405789222) (lf 83572078723204)) (node (lf 130304812916909) (lf 9371720694350722990108) (lf 130304812916909) (lf 130304812916909)) (node (lf 42336231399437) (lf 16845438984) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823917) (lf 9076680864566774104072) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7748434236364146507923) (lf 864774695634100248) (lf 9445777908613570691140) (lf 7748434236364146507923)) (node (lf 16308936883) (lf 8855247890182446678046) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 1130511268676403222) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731837104) (lf 8560117990604973473806) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1261021641035644936) (lf 11677319203) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 499739) (lf 9371900847131911159852) (lf 499739) (lf 499739)) (node (lf 6241755165) (lf 1130531060959739942) (lf 6241755165) (lf 6241755165)) (node (lf 1040507) (lf 14496858148) (lf 1040507) (lf 1040507))) (node (node (lf 99517413499013) (lf 9371657641756916432920) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744817) (lf 1080969471201968192) (lf 141300197744817) (lf 141300197744817)) (node (lf 8929278100447367282850) (lf 1153059508886437992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 135255768875116) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155659) (lf 3359007) (lf 140753998184566) (lf 155659)) (node (lf 1026915284114751620) (lf 7527046284777389129752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9445602264933595545776) (lf 8855355995265201438784) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852630117) (lf 81372987424776) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3539285) (lf 8707691961886615994416) (lf 1155085)) (node (lf 6936768500368374268044) (lf 9371729701549977747484) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 792718755695558664) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855504637150434525356) (lf 9076689871766028861448) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 46731190542357) (lf 963853888912908312) (lf 1153030364848586822) (lf 46731190542357)) (node (lf 31339638579237) (lf 7822284265248361283614) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 16845668388) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986896947) (lf 972859992816402452) (lf 7986896947) (lf 7986896947))) (node (node (lf 119307280507029) (lf 98960878886964) (lf 119307280507029) (lf 119307280507029)) (node (lf 1007679) (lf 131952938975276) (lf 1007679) (lf 1007679)) (node (lf 14832803997) (lf 828759098861748272) (lf 14832803997) (lf 14832803997)) (node (lf 70927023792239) (lf 135250937036836) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 8707691955289546227748) (lf 7158066364012550996100)) (node (lf 7046897703) (lf 7527136356769936703512) (lf 7046897703) (lf 7046897703)) (node (lf 97926681079912863791333380) (lf 963882476215304264) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 107761266884616) (lf 1892455) (lf 1892455))) (node (node (lf 11611119757) (lf 3514795) (lf 1062968271127281712) (lf 11611119757)) (node (lf 97318524510375) (lf 918820090991411228) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854107422429315212) (lf 1130481581190922252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735727) (lf 96766418878476) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108257235077) (lf 963856087936163868) (lf 1062977069904658536) (lf 117108257235077)) (node (lf 134702591025317) (lf 9371864810638310735902) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 1007696) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1103514964915290292) (lf 7305739396888977145876) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 221203) (lf 117653516124227) (lf 221203) (lf 221203)) (node (lf 2056363) (lf 8855355985369596788782) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 1130511270958104632) (lf 14967038111) (lf 14967038111)) (node (lf 1729453183866896480) (lf 127555160834096) (lf 1729453183866896480) (lf 1729453183866896480)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 9445777891021384646692) (lf 13221666949)) (node (lf 3154485291) (lf 9371900836136794882072) (lf 3154485291) (lf 3154485291)) (node (lf 15503777927) (lf 116561923440716) (lf 15503777927) (lf 15503777927)) (node (lf 16577781959) (lf 9445471630853560107016) (lf 16577781959) (lf 16577781959))) (node (node (lf 10671480967) (lf 3375473) (lf 972886383511781432) (lf 10671480967)) (node (lf 3288719405) (lf 117658213859356) (lf 3288719405) (lf 3288719405)) (node (lf 12396716473473078755400) (lf 1044920335097200652) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 70926084202577) (lf 7305703363693911605260) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 47830836387863) (lf 954849988058832926) (lf 47830836387863) (lf 47830836387863)) (node (lf 16577405079) (lf 7822203208151649861676) (lf 16577405079) (lf 16577405079)) (node (lf 761939) (lf 792723704772952100) (lf 761939) (lf 761939)) (node (lf 140204310323415) (lf 14496743446) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 8117414155484147122316) (lf 1008923970718318627) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864795044384964764) (lf 8265006135112823734324) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1153045214564942040) (lf 1130534361507938372) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227907) (lf 127556503011396) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 8707691956389057855526) (lf 10134610055)) (node (lf 90673421184014633310388236) (lf 7895918118056491204636) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7181279307) (lf 9371954913417183887446) (lf 7181279307) (lf 7181279307)) (node (lf 62129722466349) (lf 7231952413996934955016) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9530605704) (lf 3359103) (lf 9076689904751377694788) (lf 9530605704)) (node (lf 12953460909) (lf 7084333437505344225310) (lf 12953460909) (lf 12953460909)) (node (lf 64327135043605) (lf 1130504671472320532) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107185) (lf 135249460641806) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14429642899) (lf 1080958479508570156) (lf 14429642899) (lf 14429642899)) (node (lf 12416622745) (lf 8265006130714777223212) (lf 12416622745) (lf 12416622745)) (node (lf 2056403) (lf 1130500274633703462) (lf 2056403) (lf 2056403)) (node (lf 16443449529) (lf 118757322784790) (lf 16443449529) (lf 16443449529))) (node (node (lf 1351843) (lf 17047249022) (lf 1351843) (lf 1351843)) (node (lf 17114325167) (lf 8265105214304626065460) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 138004682096720) (lf 1876163) (lf 1876163)) (node (lf 3211535) (lf 17180917840) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 972868789983297572) (lf 1204357)) (node (lf 10847144907794593103878) (lf 94568200896536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620096901296) (lf 8855392024062220468288) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6778560549) (lf 666607517010395144) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217674757) (lf 3539287) (lf 972885283463266352) (lf 42334217674757)) (node (lf 8707709974640019669132) (lf 7822230220953321111580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 882790748243132424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 1062924286098538504) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 10201096216) (lf 8707908146763358076998) (lf 46732801187861)) (node (lf 64324987412517) (lf 9371810767442782191646) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856248672326) (lf 11812167728) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16309182643) (lf 107762072190996) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094446217) (lf 13087703092) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548467) (lf 98967723868206) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 891809493645049904) (lf 6510338135) (lf 6510338135)) (node (lf 141304358953199) (lf 11140726822) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 7305793448880598712356) (lf 4630585349)) (node (lf 7046832165) (lf 105563317338136) (lf 7046832165) (lf 7046832165)) (node (lf 125907840311429) (lf 1144026463994478664) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274535) (lf 127552476479496) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093893) (lf 3342691) (lf 8781695110963702595632) (lf 112710479093893)) (node (lf 131403519221927) (lf 1144000075715379228) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966907023) (lf 738675560435449868) (lf 14966907023) (lf 14966907023)) (node (lf 16040943791) (lf 14496661516) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136348821) (lf 13087506460) (lf 1153051261475487852) (lf 117110136348821)) (node (lf 6936804533563976614036) (lf 8265105202209998159902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509781) (lf 15570526312) (lf 123709622509781) (lf 123709622509781)) (node (lf 1684411689229664342) (lf 882786896194338836) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 1269899) (lf 1597512) (lf 1269899) (lf 1269899)) (node (lf 4362575925) (lf 116559910174766) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 1130531062167699512) (lf 1843297) (lf 1843297)) (node (lf 141304358904033) (lf 140749300564016) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1543577607) (lf 3522881) (lf 6789194543922755797030) (lf 1543577607)) (node (lf 11745452171) (lf 123155503644696) (lf 11745452171) (lf 11745452171)) (node (lf 40136939708425) (lf 123158993305676) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274569) (lf 747672310303211528) (lf 7047274569) (lf 7047274569))) (node (node (lf 1302671) (lf 3228021) (lf 1062950674377605176) (lf 1302671)) (node (lf 7583703087) (lf 9372026939125384740892) (lf 7583703087) (lf 7583703087)) (node (lf 1513271053890756680) (lf 1098963530625744908) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129722695729) (lf 9445561705045130936332) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10256777031044682629126) (lf 10603749406) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107989974287270054) (lf 9371729710346070769708) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 680011) (lf 882795697320525860) (lf 680011) (lf 680011)) (node (lf 16577896665) (lf 7231862349700968775702) (lf 16577896665) (lf 16577896665))) (node (node (lf 10551960982613777399830) (lf 14362894422) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 963869282075738164) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 118760544624710) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 13288210502) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3391821) (lf 972885282792177702) (lf 13355901063)) (node (lf 97318390292621) (lf 9371657643955939688476) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980235) (lf 131956428636256) (lf 13758980235) (lf 13758980235)) (node (lf 110016382146554406048989228) (lf 8560117987306438590472) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11812307080) (lf 3473791) (lf 1062957271447371844) (lf 11812307080)) (node (lf 1080969475564880044) (lf 8264925058224903012382) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12544308434414017740820) (lf 118757188919316) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303419347177) (lf 6789140487533087719438) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429642887) (lf 13087637548) (lf 14429642887) (lf 14429642887)) (node (lf 1515673) (lf 11543314476) (lf 1515673) (lf 1515673)) (node (lf 9224371956932425629850) (lf 1130511269750145062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 15638143161) (lf 9445795897723312766998) (lf 15638143161) (lf 15638143161))) (node (node (lf 1351717) (lf 702645109585575960) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 123157382692916) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 127557845606504) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 16510550134) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 6789194542823244169252) (lf 1204359)) (node (lf 3288653861) (lf 9371729699350954491928) (lf 3288653861) (lf 3288653861)) (node (lf 680003) (lf 117660629778496) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 7305586267904576503816) (lf 15638241445) (lf 15638241445))) (node (node (lf 10537246859) (lf 3490139) (lf 8707755012281399296048) (lf 10537246859)) (node (lf 26941189316623) (lf 98966515908636) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 118757658787848) (lf 130306960629957) (lf 130306960629957)) (node (lf 13503521126143666995246) (lf 1044953869933412360) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117108257235091) (lf 783715955829489692) (lf 130856380121168) (lf 117108257235091)) (node (lf 64324987297813) (lf 1008893184392626206) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 13153894427) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724904574675183108148) (lf 127553281785876) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 828746454143238280) (lf 963875879145439267) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 7822284274044454305838) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 138003206242352) (lf 6376054815) (lf 6376054815)) (node (lf 9445881521099733975230) (lf 130853024677926) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 972886382169604132) (lf 9463472261)) (node (lf 3825606665) (lf 1080947480969412632) (lf 3825606665) (lf 3825606665)) (node (lf 1026937276495052932) (lf 14362001480) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6912794663) (lf 140746616209416) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 3309929) (lf 9445840948013237714992) (lf 1171471)) (node (lf 131403384938639) (lf 112160655638556) (lf 131403384938639) (lf 131403384938639)) (node (lf 130855441318030) (lf 792718755963994124) (lf 130855441318030) (lf 130855441318030)) (node (lf 9372026984762366017710) (lf 140746884644876) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7822230220957885309074) (lf 783715955963707422) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857884217955877012) (lf 8855446048566051340318) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509721) (lf 16846258284) (lf 123709622509721) (lf 123709622509721)) (node (lf 2023667) (lf 1044916484390387732) (lf 2023667) (lf 2023667))) (node (node (lf 10478164998020038606868) (lf 13691543628) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094074909) (lf 123156980039726) (lf 4094074909) (lf 4094074909)) (node (lf 1585337444088922204) (lf 107762542051396) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 17248952513) (lf 14497022008) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 8560081975002093977638) (lf 2617368583)) (node (lf 26941055131661) (lf 139648178307096) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874309) (lf 8855401042256591503444) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145191) (lf 9445480638052814864392) (lf 16175145191) (lf 16175145191))) (node (node (lf 10671480967) (lf 3211639) (lf 1071975470918910008) (lf 10671480967)) (node (lf 62126769446957) (lf 7084324430306089467934) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430150867) (lf 1130531059349127182) (lf 14430150867) (lf 14430150867)) (node (lf 70926084153425) (lf 1044912086343876620) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 87421443301511) (lf 878297596391964716) (lf 87421443301511) (lf 87421443301511)) (node (lf 1107989973884518550) (lf 7822230229749414133804) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1810635) (lf 1044925283906158628) (lf 1810635) (lf 1810635)) (node (lf 16577798361) (lf 828744800177422358) (lf 16577798361) (lf 16577798361))) (node (node (lf 999886538786652302) (lf 15033983072) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581247) (lf 7822338320538517733428) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 1130534361642156102) (lf 876647) (lf 876647)) (node (lf 3547567) (lf 134153707094086) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143286557491204) (lf 3211601) (lf 1044953871946678310) (lf 9740205143286557491204)) (node (lf 97318390243469) (lf 7527046286976412385308) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 1130480481410842632) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057873069) (lf 882780299124572168) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 702645109250031640) (lf 1062968272469459012) (lf 10134659219)) (node (lf 11289920812058490978322) (lf 7084360459103108497438) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 134704738771141) (lf 10403102742) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153054011731837160) (lf 8560027918612425900046) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 31337759301653) (lf 878307492130979886) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526425) (lf 9371864818334892130348) (lf 12953526425) (lf 12953526425)) (node (lf 6510321693) (lf 118758397141030) (lf 6510321693) (lf 6510321693)) (node (lf 1108019664322756792) (lf 107763145932836) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 29140078338053) (lf 711652308840333336) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806492703664705568816) (lf 139650057355316) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1925283) (lf 1130533264412213352) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 135255500439656) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335435) (lf 3391789) (lf 9445525689442251440164) (lf 1335435)) (node (lf 3825606695) (lf 8264952076524132401176) (lf 3825606695) (lf 3825606695)) (node (lf 1728707) (lf 9371954901322555981888) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 90169080578056) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552835723) (lf 3408225) (lf 1062946276331094064) (lf 112711552835723)) (node (lf 61026049777679) (lf 7896071240443822080028) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464516) (lf 1130533257969762312) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735783) (lf 9445777875628221857800) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 86321931657349) (lf 918823944650850332) (lf 1071984262045827152) (lf 86321931657349)) (node (lf 99517816152213) (lf 7896125284738862252062) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164807) (lf 13288824902) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547861) (lf 6493992585651732906004) (lf 16443547861) (lf 16443547861))) (node (node (lf 972878684850667656) (lf 12886237248) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1466539) (lf 105564793733166) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 1130533260654116912) (lf 17114603743) (lf 17114603743)) (node (lf 70927023743073) (lf 107763951239216) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 1062968270321975332) (lf 10000375941)) (node (lf 10920724719606016802824) (lf 7896125281440327368728) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 98531217821732469624815622) (lf 1144046255204073544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 7305649318299359805448) (lf 15638257831) (lf 15638257831))) (node (node (lf 1215997189164187654) (lf 3309933) (lf 8560172056890246201400) (lf 1215997189164187654)) (node (lf 8781505959783715651726) (lf 8855392004271011168284) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750395977) (lf 1130512367516958732) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 972867688861040652) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 86866250719262) (lf 1237015) (lf 1237015)) (node (lf 12819308711) (lf 9372026940224896368670) (lf 12819308711) (lf 12819308711)) (node (lf 14564368537) (lf 16846340214) (lf 14564368537) (lf 14564368537)) (node (lf 16577781975) (lf 101165136543766) (lf 16577781975) (lf 16577781975))) (node (node (lf 846763051944411276) (lf 1080980471888609364) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559197) (lf 139649654702126) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490649) (lf 1044942876092203076) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162371) (lf 140749837434936) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 7231952430489609371686) (lf 9597689991)) (node (lf 59926672416781) (lf 7084261378811794538524) (lf 59926672416781) (lf 59926672416781)) (node (lf 12101532530700077023300) (lf 131955623329876) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040960235) (lf 792708306576998408) (lf 16040960235) (lf 16040960235))) (node (node (lf 11879440525) (lf 3449251) (lf 8781713129760258621496) (lf 11879440525)) (node (lf 132503030849709) (lf 7895981169550786134046) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 738675560972320788) (lf 14430134419) (lf 14430134419)) (node (lf 111225898279995991730552880) (lf 90169483231246) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 118207768879239) (lf 864785697394393132) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825639449) (lf 9371756731943835041836) (lf 3825639449) (lf 3825639449)) (node (lf 1827019) (lf 1130533259848810532) (lf 1827019) (lf 1827019)) (node (lf 17248985305) (lf 8707745990788493377558) (lf 17248985305) (lf 17248985305))) (node (node (lf 303139) (lf 16107724912) (lf 303139) (lf 303139)) (node (lf 1564847) (lf 7896161325630509187124) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 16846094416) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 15570108496) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1006739467) (lf 3375445) (lf 7231952435987167510576) (lf 1006739467)) (node (lf 130304007577741) (lf 7527055294175667142684) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710733) (lf 738675560167014408) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057627309) (lf 9445615746041636225032) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1220629) (lf 864780748853870616) (lf 118760544010310) (lf 1220629)) (node (lf 1466515) (lf 98966650126366) (lf 1466515) (lf 1466515)) (node (lf 9003002018649834406084) (lf 118757658902550) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153054011731804336) (lf 972885281181564942) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1261038683667218452) (lf 11678277678) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1007677) (lf 117659287601196) (lf 1007677) (lf 1007677)) (node (lf 15101305045) (lf 1062940781927301158) (lf 15101305045) (lf 15101305045)) (node (lf 2089211) (lf 127554355527716) (lf 2089211) (lf 2089211))) (node (node (lf 125906229502117) (lf 6420241640352802766872) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197728441) (lf 12885491776) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876069) (lf 972854494452875272) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 140753327095916) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 6494001601647080685604) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 7822194189957278826520) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1153027620231151800) (lf 112163071557696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 6051198663690790535176) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143932939) (lf 3359063) (lf 9445561724836340236336) (lf 42333143932939)) (node (lf 8707709976289488486564) (lf 7084360458003596869660) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 1130500272620437512) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080994218401956012) (lf 9445624753240890982408) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 46732801155093) (lf 1080971123154092056) (lf 1044953874094161990) (lf 46732801155093)) (node (lf 31339638579221) (lf 7896071241543333707806) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834291348) (lf 11141341222) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577896691) (lf 90169885884436) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462601) (lf 954862087988478004) (lf 101715094462601) (lf 101715094462601)) (node (lf 417835) (lf 9372026947921477763116) (lf 417835) (lf 417835)) (node (lf 14832738461) (lf 1130504673351368752) (lf 14832738461) (lf 14832738461)) (node (lf 115457138711704186634616894) (lf 140748495257636) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1089541) (lf 3457327) (lf 8781478931584518651940) (lf 1089541)) (node (lf 7046750217) (lf 7822284261949826400280) (lf 7046750217) (lf 7046750217)) (node (lf 97926681115941660810297348) (lf 1008918473160097864) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 108860778528776) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758603405) (lf 3539297) (lf 1071975470382039088) (lf 13758603405)) (node (lf 131403519221931) (lf 954848888547246108) (lf 131403519221931) (lf 131403519221931)) (node (lf 1062970472097415308) (lf 698139315498287116) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194287) (lf 101164465455116) (lf 16175194287) (lf 16175194287))) (node (node (lf 117110136316053) (lf 1080971123422527516) (lf 1071984269159415912) (lf 117110136316053)) (node (lf 103915996881045) (lf 8855392005370522796062) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076770979996205891734) (lf 2056272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 828743700665794580) (lf 2023543) (lf 2023543))) (node (node (lf 1286299) (lf 131954482479176) (lf 1286299) (lf 1286299)) (node (lf 2056347) (lf 112161863598126) (lf 2056347) (lf 2056347)) (node (lf 2089183) (lf 138001057972280) (lf 2089183) (lf 2089183)) (node (lf 17249067249) (lf 129754184122416) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 9003074047650059616292) (lf 13221798021)) (node (lf 11745468587) (lf 117657945423896) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575395639430) (lf 8265105227498765598796) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 6494001586253917896712) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222791) (lf 3457393) (lf 8560181064089500958776) (lf 11745222791)) (node (lf 35737416622125) (lf 9371909845535072895004) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513262256791060552) (lf 1130531059214909452) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 62129856716849) (lf 792710505600253964) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47830836371475) (lf 963857187447791646) (lf 47830836371475) (lf 47830836371475)) (node (lf 16577355943) (lf 7895990184446622285868) (lf 16577355943) (lf 16577355943)) (node (lf 761931) (lf 1130500274499485732) (lf 761931) (lf 761931)) (node (lf 17114783959) (lf 127553416003606) (lf 17114783959) (lf 17114783959))) (node (node (lf 1302559) (lf 14362001443) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 105565196386356) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 1130537660042870852) (lf 140752589668572) (lf 140752589668572)) (node (lf 3260675) (lf 129755526299716) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208351879) (lf 3375433) (lf 8781478932684030279718) (lf 11208351879)) (node (lf 90673421238059478307651596) (lf 8264852999531353325596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5167996939) (lf 131955757547606) (lf 5167996939) (lf 5167996939)) (node (lf 59930162339885) (lf 7305739390291907379208) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 96766553849992) (lf 3383707) (lf 9445624786226239815748) (lf 96766553849992)) (node (lf 132504104607917) (lf 783713201413275678) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308438262509879364) (lf 85222083919892) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419363561) (lf 140747018862606) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10671546503) (lf 11543085091) (lf 10671546503) (lf 10671546503)) (node (lf 1515701) (lf 8855301941074556616748) (lf 1515701) (lf 1515701)) (node (lf 1728667) (lf 828753601303609382) (lf 1728667) (lf 1728667)) (node (lf 17248887001) (lf 1044917583902015510) (lf 17248887001) (lf 17248887001))) (node (node (lf 1368227) (lf 6420169582758764707864) (lf 1368227) (lf 1368227)) (node (lf 17114325151) (lf 8855401024664405458996) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 138005084799056) (lf 1876131) (lf 1876131)) (node (lf 3244303) (lf 15571026024) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335429) (lf 3522847) (lf 8560036937906308562980) (lf 1335429)) (node (lf 11745419399) (lf 7084333434206809341976) (lf 11745419399) (lf 11745419399)) (node (lf 565315) (lf 116561118134336) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 972858892499451912) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 3359067) (lf 9445615768031868780592) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 7896017197248293535772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 1130511267736879112) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574767) (lf 1098953083654373384) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83418980840614172431630340) (lf 13087473688) (lf 9445777909713082318918) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 918821190503039006) (lf 31339638464533) (lf 31339638464533)) (node (lf 12617996332616565440534) (lf 16845766704) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9224480056519836713138) (lf 108861583835156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119307280490633) (lf 105564055601216) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548459) (lf 9371756733043346669614) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 1130512369932877872) (lf 8523620447) (lf 8523620447)) (node (lf 141304358887615) (lf 14496874534) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1409392645) (lf 3424565) (lf 972885282657959972) (lf 1409392645)) (node (lf 3825508361) (lf 9371810764144247308312) (lf 3825508361) (lf 3825508361)) (node (lf 1026937276964839618) (lf 14227767368) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7986864231) (lf 129751499767816) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552835717) (lf 3178857) (lf 9445777897618454413360) (lf 112711552835717)) (node (lf 131404458762415) (lf 7822338307344378200092) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040648847) (lf 1130493675819008012) (lf 16040648847) (lf 16040648847)) (node (lf 17114718439) (lf 127552744914956) (lf 17114718439) (lf 17114718439))) (node (node (lf 117110136283269) (lf 1144000075715338268) (lf 8781713156148537688168) (lf 117110136283269)) (node (lf 9002857885867424759972) (lf 8855401012569777553438) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384981) (lf 16846225512) (lf 14564384981) (lf 14564384981)) (node (lf 1684415537855905878) (lf 8560172037099036901396) (lf 1684415537855905878) (lf 1684415537855905878))) (node (node (lf 1286173) (lf 954875276826345539) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 117659421818926) (lf 4362575917) (lf 4362575917)) (node (lf 70925010329681) (lf 1130533261190987832) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358904001) (lf 107764488110136) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 7231916401692590342182) (lf 2617319431)) (node (lf 15772016811) (lf 9371954879332323426328) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874311) (lf 131955086458956) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258185) (lf 972868788104249352) (lf 7047258185) (lf 7047258185))) (node (node (lf 1433743) (lf 3277173) (lf 1071957873766563896) (lf 1433743)) (node (lf 62126769446959) (lf 139648446742556) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728595) (lf 1130494775464869902) (lf 1728595) (lf 1728595)) (node (lf 70926084186193) (lf 972885281047347212) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 87421443301523) (lf 13087522846) (lf 87421443301523) (lf 87421443301523)) (node (lf 1107989974287270038) (lf 7084360466799689891884) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 104576584825608356753915930) (lf 118758262923300) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249001705) (lf 8560027923010472411158) (lf 17249001705) (lf 17249001705))) (node (node (lf 10551960982613777399822) (lf 15033172003) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 1008905279020531764) (lf 4228243487) (lf 4228243487)) (node (lf 876645) (lf 138003206422598) (lf 876645) (lf 876645)) (node (lf 3449251) (lf 14497136710) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 3440973) (lf 972886382303821862) (lf 13356032135)) (node (lf 130304007577771) (lf 6420241642551826022428) (lf 130304007577771) (lf 130304007577771)) (node (lf 1925323) (lf 139653010145376) (lf 1925323) (lf 1925323)) (node (lf 13429734148749316948012) (lf 8707691939896383438856) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 1204243) (lf 3506559) (lf 1107993268392165444) (lf 1204243)) (node (lf 1466419) (lf 8855220868584682405918) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509764628) (lf 138003206012948) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507057856689) (lf 7231862345302922264590) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7895918115861830975622) (lf 1144008874291871788) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288703129) (lf 7822338316140471222316) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810525) (lf 1130512369261789222) (lf 1810525) (lf 1810525)) (node (lf 1153056760913527000) (lf 91270471270436) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 3557138469) (lf 85772107743256) (lf 3557138469) (lf 3557138469)) (node (lf 96718788228421268288241712) (lf 9371954894725486215220) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892515) (lf 138004280311912) (lf 1892515) (lf 1892515)) (node (lf 3277079) (lf 17181638784) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 7305703376888051138596) (lf 1335431)) (node (lf 3825524773) (lf 7084360455804573614104) (lf 3825524773) (lf 3825524773)) (node (lf 1614019) (lf 9371909865326282195008) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 675614716265152520) (lf 16443613413) (lf 16443613413))) (node (node (lf 11610988683) (lf 3539291) (lf 9445624775231123537968) (lf 11610988683)) (node (lf 61026184060967) (lf 9371756723147742019612) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793800333) (lf 138003205914632) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203907735787) (lf 1062968268442927112) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 99516339626131) (lf 864780749122306076) (lf 134154915053648) (lf 99516339626131)) (node (lf 93089501971846011145191444) (lf 10603790366) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881991) (lf 13154607172) (lf 122610110881991) (lf 122610110881991)) (node (lf 1675403389523623988) (lf 129752305074196) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 972861642219094152) (lf 1008911880586788928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564843) (lf 7896071250339426730030) (lf 1564843) (lf 1564843)) (node (lf 8523603999) (lf 1044931880975925296) (lf 8523603999) (lf 8523603999)) (node (lf 9445881521099197104318) (lf 135251071254566) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 8560181053094384680996) (lf 10000343173)) (node (lf 7046897713) (lf 10201137176) (lf 7046897713) (lf 7046897713)) (node (lf 8412670172895966150788) (lf 1144031961552699464) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 6125057697579801018376) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603750411) (lf 3195245) (lf 7305793459875714990136) (lf 25840603750411)) (node (lf 7010555477762724118670) (lf 9371864809538799108124) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130856783528078) (lf 1130500272888872972) (lf 130856783528078) (lf 130856783528078)) (node (lf 1974385) (lf 6789140486433576091660) (lf 1974385) (lf 1974385))) (node (node (lf 7822230218758660702340) (lf 878297595452440606) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424645268) (lf 123155906297886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384921) (lf 15973179502) (lf 14564384921) (lf 14564384921)) (node (lf 17114783975) (lf 8707908119275567382548) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164998020038606860) (lf 13690830915) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094009373) (lf 9371954891426951331886) (lf 4094009373) (lf 4094009373)) (node (lf 12987084341976450695248) (lf 138001863278660) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17248821441) (lf 127555697705016) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4764852231) (lf 3260741) (lf 8707655927592038826022) (lf 4764852231)) (node (lf 24741897609229) (lf 6346391615862070296604) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 117661971955796) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175145189) (lf 6789194527430081380360) (lf 16175145189) (lf 16175145189))) (node (node (lf 11745222791) (lf 3252619) (lf 1153040264211726392) (lf 11745222791)) (node (lf 7583834161) (lf 774706002158518302) (lf 7583834161) (lf 7583834161)) (node (lf 16309199059) (lf 1130533258372415502) (lf 16309199059) (lf 16309199059)) (node (lf 62129454063665) (lf 1062926485121794060) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671562903) (lf 810742494416699427) (lf 10671562903) (lf 10671562903)) (node (lf 1515577) (lf 7896017206044386557996) (lf 1515577) (lf 1515577)) (node (lf 2056413) (lf 1130531060825522212) (lf 2056413) (lf 2056413)) (node (lf 16577798329) (lf 972878684648570902) (lf 16577798329) (lf 16577798329))) (node (node (lf 999903581552459926) (lf 16107044899) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575599) (lf 8265060178308352278580) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 1130538759688732742) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 135253218738246) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10268778631) (lf 3244369) (lf 8707908129171172032550) (lf 10268778631)) (node (lf 130304007577765) (lf 8855211860285916020764) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928820162635) (lf 1130481580922486792) (lf 59928820162635) (lf 59928820162635)) (node (lf 130307900154029) (lf 972885280778911752) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161191059) (lf 783709901133471768) (lf 1153040265017032772) (lf 14161191059)) (node (lf 1482931) (lf 7527082316872943042590) (lf 1482931) (lf 1482931)) (node (lf 119311307415701) (lf 747682760361295894) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818464107210014896) (lf 972868788506902542) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 31337759301641) (lf 918829992434565166) (lf 31337759301641) (lf 31337759301641)) (node (lf 516157) (lf 7896161321232462676012) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 138003206160422) (lf 6241820749) (lf 6241820749)) (node (lf 1153056760108089528) (lf 108862657576996) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 55528894341157) (lf 7895918115857467949080) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806492703664571351088) (lf 918839882200711232) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1990851) (lf 1130534363923857512) (lf 1990851) (lf 1990851)) (node (lf 3522841) (lf 140753058660456) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597579) (lf 3457325) (lf 7305739405685070168100) (lf 1597579)) (node (lf 3288653833) (lf 98966247473176) (lf 3288653833) (lf 3288653833)) (node (lf 1613893) (lf 131954281152576) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 91268592222216) (lf 16443547813) (lf 16443547813))) (node (node (lf 10537246853) (lf 3440993) (lf 1071953475720052784) (lf 10537246853)) (node (lf 91276186993368266130636814) (lf 8265006121918684200988) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 990904631520952460) (lf 1130534357481406472) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194343) (lf 9445795890026731372552) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516339658901) (lf 918820090991370268) (lf 1153049056546455632) (lf 99516339658901)) (node (lf 134702322573477) (lf 8265060166213724373022) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 13288562758) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 972874286467776532) (lf 16443547829) (lf 16443547829))) (node (node (lf 972878684850651272) (lf 12885450816) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466523) (lf 9371810776238875213870) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 1130534360165761072) (lf 15101321375) (lf 15101321375)) (node (lf 70927023743041) (lf 108863462883376) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11074117765) (lf 3522875) (lf 1153040262869549092) (lf 11074117765)) (node (lf 10920940896786848202788) (lf 112160387203096) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 12027736550504384708614) (lf 17046683720) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577847527) (lf 972867688592605192) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480971) (lf 3342701) (lf 8707746009480191049784) (lf 10671480971)) (node (lf 8781505959783715618958) (lf 116558702215196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418185) (lf 85221547048972) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 8560027917512914272268) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 17044108140563) (lf 86866250981406) (lf 17044108140563) (lf 17044108140563)) (node (lf 12819308695) (lf 139648580960286) (lf 12819308695) (lf 12819308695)) (node (lf 15101272217) (lf 17181139072) (lf 15101272217) (lf 15101272217)) (node (lf 2023655) (lf 107762206408726) (lf 2023655) (lf 2023655))) (node (node (lf 990878240020267148) (lf 14228414548) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058221) (lf 7527136372163099492404) (lf 12685058221) (lf 12685058221)) (node (lf 141302345474265) (lf 1130531062973005892) (lf 141302345474265) (lf 141302345474265)) (node (lf 3187075) (lf 108864805060676) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3227975) (lf 828753596270444582) (lf 10134560903)) (node (lf 59926403915789) (lf 711654507863588892) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101424440460528091144) (lf 139652204838996) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906726091) (lf 972874285662470152) (lf 15906726091) (lf 15906726091))) (node (node (lf 11879440521) (lf 3187075) (lf 9445795916415010439224) (lf 11879440521)) (node (lf 12953460911) (lf 8855211861385427648542) (lf 12953460911) (lf 12953460911)) (node (lf 16309182611) (lf 1130493676355878932) (lf 16309182611) (lf 16309182611)) (node (lf 111225898279994892218925104) (lf 91268994875406) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14429659287) (lf 94562832187427) (lf 14429659287) (lf 14429659287)) (node (lf 4362543129) (lf 7527136367765052981292) (lf 4362543129) (lf 4362543129)) (node (lf 2056415) (lf 1130537657895387172) (lf 2056415) (lf 2056415)) (node (lf 17248985273) (lf 891795194960723990) (lf 17248985273) (lf 17248985273))) (node (node (lf 319523) (lf 17046683683) (lf 319523) (lf 319523)) (node (lf 1564831) (lf 8855392017465150701620) (lf 1564831) (lf 1564831)) (node (lf 1892581) (lf 138004279394384) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 15838576720) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597722763) (lf 3391829) (lf 828759093828583472) (lf 9597722763)) (node (lf 103915460010125) (lf 7895990175650529263644) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928820162629) (lf 1130493675550572552) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 891787498379329544) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 29139004465171) (lf 83567716098072) (lf 1044943972181082182) (lf 29139004465171)) (node (lf 1990835) (lf 9371756724247253647390) (lf 1990835) (lf 1990835)) (node (lf 8117540287063797563540) (lf 1044920335768289302) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153054011597586608) (lf 972886380693209102) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1261038683667218440) (lf 11677491246) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 516147) (lf 9371909854331165917228) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 1130533259983028262) (lf 15101305037) (lf 15101305037)) (node (lf 2056435) (lf 129753378816036) (lf 2056435) (lf 2056435))) (node (node (lf 125906229436549) (lf 6641602569237720039448) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197728433) (lf 1144019866924679232) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315726437) (lf 6051171642093026263048) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 135255903092846) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p39098 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eb4940c59d0b8d10d627b8434906b239c41a8388a4ff183c32e86e10d0917362e6843aa4fb047c059527b8a6e066293cc74106a1141e0c1807a8a07140c2a98506a4ef00dc03d52758e82149a939c585037d49962b1855d0a41214e42988e100b64992938c5630a41125e20b849690b3218c42c872ca4df11a425b526d8cb619b289ec65b227949ae31d91baa4d30aac8d94497808212642194493892e124c2b646318c6210ea933c7310bf5216644c88da8f971f2c42c48d391be234a397c72f00e9499642e9200886b105c21a52638ff6201a930c24f075147e625780ea8e5f47e4429472b8e5e175c3954435808a10d292fc2ad236549761f3925b8b56075a92cc7010e59495e00480190c3a13d421a525589ee04ca929d17f10b947ce43191f30ca549462ae849ca49f17c435a51f3913222d2294c41923e5149e293855b0a514936298924b89aa1492383c7070c3a17ea923c40f00b2112c2859245248e052a924c61d09ea47d2454c4171151491e19b8860a48b18cc285843ca4870624409c05f00f50d4e3228063088d0d461a8839506a51f9e46b87e68bef17dc2f588128fdf00240b7433791821fba199c337071a0cca920c1a30ef6163c1e987872286073291fc57d0b32170a91ec1210b0a140291dc59b0b8d48e62d386a30f2146261f29188a46f2f1c91ac3ad075e2d6a919cfb502f23c4a918c73b236d48be91792311efa08bc7db5231846608ec7b9522f9c5a388c1188e1ca45b381471883151c3948ae0f2803f040148a61e5859123a5489e23484b2a44b3c4c7da81751e89488e07a81308d17006c04d91528d0f1a2c2f08686903f232440f42098c420822279c4f30ad948860688024a43f0f741a5521d81ea05ba90dc5df0bc21ad290cc7b70b91433e86590cf0d724332909c55f0965453e151877b229d2076909881ca42f18648ba52158b4215b284fd09d213e1ae484d521391c623a28b0c1a922c215b2907c551241d48462cd85c3241f155425845cb882e15f42bf84368b93172c2a885c8907f23c41c4884f107d07661f181d88387069c0e1520d87ae1ad2905c4d70e1d48260f482490049481e3c686b4a40b0f5c2015203819203aa900c6350877104421d478f855e1e3c35a48cf9182233a8ffc1e70c8617ea28ac0f90a2a13828fec59b096547ee3218061042547e647087d890f3226443c4db1a3da21ca42dc85b11be1f5a679cdb1061e33ca8fbc05d0965220646e8880a3eb105c8f9c03b08691c2e2fd877f0e1615b28f8c3c907dd47be1d883f0884b103c21251ed91be216a8f5d1eb23da3e4410a8f7ca3db08b41108f6ea3d73dc47d2821b1f1147a62ac856b093d479e02e91e580c612ca8f1c06f09654786207860308aa10928efc59b0b85477607a8132a3b716ac1f38796a2a30f7c8a851d3a3a616d28ecc77d0b461d1c3ca51d78f260d0c15f51d58b6e474e1f9848f9146229442541d78352075a245c48b0a8e123a8e8c5710b61144628891cf8f9e20228e6cc1b18da1e7c637413b88de1e042d386a90f2e0e5c3304135826a003409d440d83ca00e430f8325040d102e206838b08151f0e02284308f83001c3e187c0a3971df439887950ab61c3a8e4c5b70f12471e8a0889aa38b0b648b947f391ba1fca8e1c3e50f314706309842ea37f185432c51bd83ce084a8ddc419102546e60f38649042546de1f08792a36b0d3c29282f709aa04e28d9c1e70c7a084a8d8c2ff075146be2c184a2a35b1c843ba51ab883218ec22351a985ee0d328d3c045026d1e663be87989067230441951a5882e10d28d1c41703ca011c01251a189aa15b28cfc619092a10ba8cec619092a10da468c5830ad91f2e3e588d0a33718840238432a333226442c48138a36111a3e6c7cd1025020e0d68082a32f0aa415283a8a31b15fc384c469093d0c7e18f861f0e121c92402d18d1009465634682bca327226c2db519181b20af28c7c3c303814636473889aa31704ac08c8024824b04540928024838316140e041d98b5206a406c81d8a2f7069c8bd51898efa169c3598796a30f0ef420451858cc6098a8c1c4d50a0945e60d3917890af043c42b87ed91821fb245cc8d7117146062bf849ea2ff2384429488791ce221a8bec7fb1139222e471881c8f9f1f3c445517b8b0e45e61de81c29003161c400513d8bba44f442847938efa1e4a8bbc85311c222c28bac65d0d051b6e46286da91cb091c15c48c591ca239c46248c7825e10ac28347d18fa2231a8b9c3bb080545c61b7913ea2df0d541ce82c0a2db02b40e1516b83d207ac1d45169848e0a2a8b3c21b1f09459642287fb91c61fea8b1c3af16d9458607c81d6905b238c416515f883610742b6515d89a214428adc2f722ad45661d88aaaa2af091c1df83a8a2ab0f0408f83f6a2a7070c0df83c1026d45460d4815703ad22a630e8434909b44e41fa47d58faa21323dfc7bf115217728a7c78911da209e46488269047239c411514d81ea00928a5c1a903b1452626a8500a28f210c8a2c8e71009450e477880d914a20328a0c8e711c944fe1dc8402a27b237c454513b87e644e647288e7108520060d380b10786070a3e9c7d3100107060d3812103810fde0d381c087eb0fdc1bb83f4a26f06842ba83b1036916ee0d18591079607322dcc5bb0a8616e289ac661074615b2899c46f0961) (ReplayFast.packedGroup 6 0x40ce3098432902b3dcc80588151ede4c247bc92ef24a5402e40a92449e9b15742e34eb98c5a18d481b481586a63bc47bc806323564b9422386251e9a014c03d803b006a402c75c807d20660a7405e87e7102940ce821845520653d3695c8f4c9e9f00ec031807a86a73dec0c9818f1e9e0d4c9798ef125b23ddc3b083331e763c1c7c1931106263dca988cbcd0a161d547c252d98326038496c530f8d4e46f2986c3bd07ed4c2e1ec81d2a61308747b852d99ee64b647be530785f203ea7a7c063118246ac97980e11efa3dbc1108f7086a73de41a98f4ea48b49147bc52fd85fa03ea473c8e7204640241109014a5e73a847bc92f31ef6064c7a793071eea4bf4240818f1eea4af495d87090ec23c1c2828f8309ca308a97ecf7b03264c1c97e5031a0624b72983c0632356230497c493d817624f43e24f4f9e9e494e7bb84491ee93d3e03191ab1eea11547be47c58fce1f127a6cf4f08aa3d3221ec0310c564b74929843ca60b158c24f53038aba170a980c2ad23f54bfe43b8854a5e73b74979861325ea12d444c80e8a5fb12d403b80e911be4be2979d2f325fa06341a98ef100ee03a425a92ff11be3dba97fcf770822016c42e805580aa077c7838ea11e7603c4017807d0f814bf697992f900c24bee47080e8a5f33dbc7b982251ef94bde30c92b089f713ec45452f38076018c22385df25e54bd603191aa86a700ec1a9861325e7469429e8f7aa5e318dc25a52ef8c264bb644c84b486a73de41a9806324890d4e7bc835324894bae236808286a700ec778844706a6177c8d292eb03263dea8b7c3dd22dd4bae29e819909f61dd2816c5a903a917362e684249de33bc481652e98c1e4b6e37086589de301e496d4eef9de2112477750318f7a2142816c05f25b600344634815902a083275fd031206e11548164eb99d7e115475c52e790860fc2972c641088d4b8e77a844f1de14b8677a84551ddd402e8078455201513366d884cca5bf09541838828a5bb12048f05031889e112481852dba4863dea96cc2371ee14b5e30c8432a577156c2b184b2a5130f741a652459efa113c7bb4669916e19a28ebc09500491ee63dc840aa2db167c8a551538b020f040e151358b0206fa473c8e72036087480748e7844a08dc80348e3a3be166c96548e1896a237e15688dd8c8646f246cc7b50815235e2cd9226919316a41f3914a918f05bc1ef85a9229523063248446915b477c2cd92ba91570f848eb48a5834e454a451c7812269226631b928e912f1afc9444707882e1c1a44ac41124891e3e375878e9127160c46341b5834206d20e4c1a30391073e0d181ce909f161c8b641f983ba07e20dbc1a1036d06e60d081b8836306840d841b3834206ca211c40f084507460d181d0839b068c0e641cb8346072a106c1df041910f6208843c8f171dec3c547878ef61e1a21fc411087d1e263bd8788901f213c4074803909e200a3fbc84f0fed20ee452883a9083229445147f5914a1fd217ac84105e91fa642087e88fb721043ed47c991321f22431c89910c51f8644c87e090e323244384869919221a240cc8c9103120be46e882e9073238c41c482991c620a2436c8e310d920f6473883c8f8f23043e348919182236243bc8d710ed134e47084d28fbf23843ef47bd91be1ef22eec8ad0bb9223e45585dc8a9f225c2a7487b9126153a41ec88f0a9d20ee44a854e907322442a744d390f6134a1c4c83d071120de41c8388905720ec1c44829906e0e2217ac82b05e91f1e41482f4800f1f1c00347c58f8a001a3dec7bd000d1f263e48006a4e717c4341523f834e49ca318c0570c6148e6296923e8bef01b42fb435388320d4a104c1e5041147ee0f391faa4171dfc9054515883a1452900c77d2471016e02d92008f87105c3e151c587ae47128cfc417233d467620b919ca383105c8e051bb80da46ea96ac63d237d03ee0d580fa8e1f1dfc387425183d209423c8c77d0f211e563be87948f2f1df43cb41bd834e06f20dfc1a7037d07160d381c4840f0794103420383ca080a102c1e5040910c620b8430886f105c21b46618f021982223c419088d138620e84e08403079410041d5835207520edc1a903b5074e0d481d28867105c219442f882e10ba94cc5a725314a4e3229292a4d3019c93452d387c247628edc77d23b5466e20b919aa5a30e741cb834c842700942f68212a59f053c01252cd80be061c03d428f80c2079c155821285130a241c7828ea597155425b52c98d4e1be2963c0fd03314b1635c8652a5871d0429252c1819e03a295fc4190a320d4a95ec5512577155425944978c32125a8adc3dd22b54ae601d807aa56f22742d948179082205a95ac18f006e4ab2959c33907514ac623484a2a55f00ec92151c38b46470a956c06100f54aae2b1852aa55311a425852a783ce084c19c91968d17161c34552a589ce4a8e44e887f91c621fa950d16507d913e6237868089e713e42794427881e109a94fc62b08754a760698024a537197434052998d66470a94bc57f24bd49de0c69276a4d701b49355295895a15b2949c41900da147c22352918b0614028e4c58f23914a3e3748658916f238445b525f88d215b225cd25f096b12d42ae84b8a51b00ec30991f50a7a01ea945c60b09ca1c523f1c8df0fc54a2612e8607090a49b2943c18f24ed4a163098434a507)) (q (ReplayFast.packedGroup 6 0x50b2a09c747282550be09084fea85b0f943cb542b8b024552475c8eb0f0d50a61f791390f0d509e05381bea84b14fc9d4542387b61ec4a0c54218b321712a0fc4dd01f550762219226a8370dd49f5541987720dbc203541785920914332808f04cd50563479410a827057c1a7541187a6165c3c4540f8b3a1712a06c4710105502e1eb82df080550260428260a80f047c0de540589821b6aa01c61b04094f8e1eb93e2a49f17ac92754018b02477a9c2c2c92709465605a9194a7ff20d440d8262a7fb0dc420353fb8c36080a9fcc73b0f294fde1de937ca7eb0ee49a653f38f6a4df29f8c53f0b914fbe2c0923aa7db1eac8c453eb877a101a9f4c82305454f9e053917aa7cb0f5c1708408a7c70b7c8b853e1848a0b2413353cb8b024f2a9efc46909394f763d386a524614f6e35380cf096d4f6629f91dea7af1604940c7a925014ece23893b2a7ab082c3938350a7a7083c90f53d18cf619d42fd53cf879a1e1a9e6c35923e14f2e3d9923a9dd70f5477553c98afa14e48ef53c78f6a4e029e2c2e708154e5e1e180a5037a044408e935f0aaa01dc0129209272e037c04153c3827a4b1a9e0c57f0b854ede05093b6a77f091c16d80cf0d660f9415e53bd8f3617229ddc35905ae0fba9dcc68f0f114ede04b8024a76b1ea42e453b38186020a9d8c2f706614ebe2ae84a2a75b18648d253ab8e4e04f41a853a98f6617229d3c1270a014e9630e8432a74716041fb539987864e629d0d1410f114e7e26c80faa73b086482a539b841e031c15b4885900622129ccc58126bd4e5e05281bd05160a1408e93958c36081a9b6c3bb05b24db29c9c4d50a454e4622085faa71f1ed49c6c37508154e2e29a91dea713049c19853878afa14ec8ef53858d1e1b6a9c1c67d01520a2a9c0c37108151b6e36d8788a6ff167c8a8537d87aa0dac203536587c64d929bdd143039d4de608181b4a6ef0e741435375872e0a1a9b9c12d07ed4dc62cc85330b894dbe16f936d87ae10229b5c3d705794da61d98577011e4d9e08681b8a6c714e49b15365819645b29b1c57d0b89123624688710ffd4d8601c807aa6bf02940e147f18ff61fc29aec28504961a029adc3d5227f0d8c89f5359808608029abc3d303a21e1c9aac13d0e4e0d3a9a9c615040545e62c09178a6a3080c10085df001246f29a7c58103854d361ea8369080d4d2e1ee92b305814d260c1921ca68f18549a2c03904094536032914c828313940a048dd80ce23729a1c03f04094d0630f8202a67f18dc32c533d8c261962993c621264d4c8e0219322a67716948a55339807e039a99bc621008e496299ac0430c3e0cac103533391121432998c04108614cbe3108047086d4cb61ea9170a65703dc27053298a362302993c0472349145e28b85130ad94c9627b87c2a573011c95c44fb808a13ea94ac4ab25294c8e30a93218646081a235c46b0cc14c7e31d8658a63b0bdc1a752a780de4a9a98dd317254e177c98cc207040a0c6c135833d07514c5e13983210401216e025863110b601d213fc32104fd4c560c9807aa6271f7404953118072490a984c88110f54bfe17b83dd069d4bee2a88524a5f30efc8b452f381521282977c15301f54b8e01c806125714b8630a8204a42b135490a52dd8b064ac296cc55b0b8509fe13f8200a57318f430a9259a37a081c8ad8204a4a718841035245872e0a2a8f0c6210409410e13a8204a06300e41004f838b4249ba7bac5a903ad3d3e08f8f3b8782129e2c383f6894312842aa84a69de31c2423485510961237615a88dc9ddf0f7c1a74eeb86d2100a774c03109021732415c81f10553b062da883911391736264887510e645fc8f685cc9d7f03d48d34eb985ee0cb2619c64723792c4e12785fa9467156c2b184b6934b03ec012493f9162194a49ec5610ad612ca44cc60f2535224621c84b490c317a434048178dc61a1a40ac47510791f9e8bb86528fcb1c8427e46d58afa477a31ac47f23c112e697f84c8887b15fc2e044278ff644da1a9c38f038508362ff86cb0ca505362bf849c800b0014030835300f600d446092fa8177046c07d405580624b72002cedd1ede001425c805500b6219440b863500ae02ea0a0c60b084d02ee10682951ee1001600292f51eed01567b78ef10972001497a8f7700ae18d402d8865102e12d431b88990dd2178410682910d6a169c39d83e10f2a1da41a840059dba47ac7b78353097205043f280e11eee2054029805b10be21843f3833725f2015405d800500fa053475e850b0eb23b0202ac4b91ef2016c430889110be21dc42e8eb90822014c7788f7d028a3a8402a843d006e12d47ba84fb1f061b542648c3309061b947bf46d58daa3e1c3a992591f092056519850b25f23e143ac8f7a8fcb3bc479d414189720d4c7788f7900c64b9403d8027007600d401b902d1e76014c3f28815162624fc0a0893d00fa3a8240ac0531efa3dbc09f81451d423dd40ef89a500fa40c23f2c05311fe3dbc7508f8100aa01f414e87e5017912e61a98f7909722054774806111824ae4777481589723dec1a98f79102a1db425c8f7906a6205497a8eef0c263bb410e92ed1dd520569718f4f25c112e61a9881500c2230475f806100f600d425c80e89d7f205403088c106a63de495c8ebea0170e2c1aa47c58f8a02f240ad00b1ef61db440a50378076) (q (ReplayFast.packedGroup 6 0x1a4666549d9b2e114c6c6549988b236e28dcc06f2371525e42283eca5b7207c42451e5a5b6338667086e10dca18242b5856123ca31e48f1930ea3cb15ac2b091e499c31b94370860900ce017467052558356069c92a548d87320e7c3ac8354a61f4c3c6b182391af14c3e10f82271b2d4b6e2b58561096d49fe11a8d66a347005c00c8637261d3786307863725b5347639c852098e71b0c4d34b6f8bca179c012489796de345a304c609112e237407448978c120e8c1cc8ccd112e46e25a6c419096125ce1b6815f29191f0668082291a2118260768d0b0c120e8c1c883990ab2348c8d1828524fe1f0415c8ccd1bc2183c63992f50cb250dca2786ed081225cc1688b4d16921e8469f49738ad615644b98b911732526c25e849f17251f063e094991a3949fe8d18d0b1bc2525c6858d379a0e0a5c69b4d1d895e34723e0cd0b07460e448d182850c1215ac2b0927f0bce17d425b87c11bc149fe076927f293706ac0d684170076009293fcd0b07460e448d182850c1215ac2b08559093e378493f84b6a93310e48d18d0b199a3784a4bc6090cba0e441d191a3050a183c3e054958bea1a228d1cd23035a06ac8d1856b0ab2127c0f280ed00720094a4a8ca9035a06ac0f28039004a468c68b84810892268aa4ac4191a3935f601c8d7ca9271b1c26447c18dc21a0a211d17f0f8204042115491850a1a1aa46c741069d4c3e307839f0ace19742fd87630eae1c3a6e0c1e5004936f6370868099c333846858c99043e35e26cdc2351b55362630788610cb135c62b58561097535ae0a08cea9ab708ac11a8d4899cf1a0c2f4865899c3342c11c8c7899bb17c43444ccd8ad615842584cc58356069c0218132998719748ff4cbf835606a428d816e997307ec142404f809e01346b1834119f132c611d82331b0a4c846a24cad8c1e1962653c785185931ce2b58561140b18dc31d84b092c717a4344418b83560e641cf81a902de062c1a646099a16182469847cd80fa024a304c39107460a2c4b18609196231e43e6803b1a2e15642b5803b094a00dc01c825d090a281466e8ce70da62dc410a8ce10c864c3a5b7cd1d089634b2502c03b007200dc63981a714ea01e45028103020a2d4c3908b6e98e7069c53a83910ab20e7c2b383350a0a2d4c0868b6e8f9b31cc01d8039006e32fc656822d198a1f343b08cc28f9b329c6568cb9072215641cf8567199a0cd428287cc9a9b08ac6aa4cb180e203b245fc71b066118261d183990c12225e06782bc8f9b139418a8b548c13225c30487cd117d32362c89462917f31f4a478239237a18f46aa47cd8c12225ca47822b045a46f431e8c988c1332a42ac856b12c600ec252839107460a2c44b8d37197e00ec35f86091a9a12145a18b71052e356c6a14609807608b410a8609090a36f48d98d6a8c13085430480370d7e196c01381a714ea19b45b888bf0f9a01e46ad81f9140a040c67048979a6e15642b581ad0356468c25289630072009c1c883a30516225c639821f196246f431e82391989225e35f825d191a1214303889716862dc445e8297233210946ad8c8108ae35c26add1bd0c7a1be2646cc8d043e35ac8de863d047236f2664c519069d084e0f38212997f32fca468cc8997f096412e8d5a92c70e441d1828b0ad6156465f8d9b196a37042518d4504be06ac0d68963090a524c6c44dc187220e8c1458d7c92ab096c4aa4d7d835606b4a484cbf9afa0e441d1828b1b8215ac2ac84a3197e32c410a8221195a4b846624cbf835606b412e8963197e120c8d18d71042a3de2a49c417004a179c2195491840a07942f280249b6b0f2c1f84963835606b44b08963004932fe65f848308fe32e265fccbf090a36d2a47d48f042a08ac640548f9a86087c63e4de19bc208b41108d429bc3355410a8d789afb0e441d1828b1b8206ac0d68d7d291e00940f28de0a91f0e441d1828b1b8235f4a458de1842a356a6e0c56b035615640d681e7004a105c2f284a5291e33246e082051ab5370620b8dc104b2258c2408de0a91f15642b58417094a523c12d896ca91f179420b948f04ba258c24282051a99523e1028cac92ab06ac0d6895512a60092a46c25b1959522e2f28204a9130c941015487811e06daa42c6730cf217eaa41c6190c2e13f2a40c57526f151fe0b18169004951f62c7877b034215d441c547b849a0af2a3cc41708361272a3bc3df0b4a05ac0eb54758b1a163c60b547387be055c0e954718b4a05640ea546f8b4a05640eb546d87be059c0e9546b900a16e2a34c61d09f64694a33c0ad038951962b1855d0a49518e0e78269900a16d2132c26906f20992a17c531285d51868a0914507a650440e7868d016a12ea955c5a1255612eaa2fc727027a4902a2ec58f0b222c32a2dd0eb1d16113487f54598892115c733545788ae115474e50fba1e239f422d90faa8ab032422184b4a8a71a2437c5451810a02d4074544f8b3214cc2e1544d89a213aaa25c73b07c251262d38794a88f1d441a85445823e0ccaa21c5510aaa4f6aa20c38f287150ce1d782c7286550fe7219041044e40422a6c5f10e4911d62a6847509d10afe1f291d885770afc1cb82baa87b16840a985370a4950ee090923ea80f0f04a035439819e1a9c17182bca86f1e9c39c9200a86b1ce494c5433848a099a9f8c79b27e150c63d6942d8d4a) (ReplayFast.packedGroup 6 0x472236dc59b1af1151e3cf86da88eb151c23a52a78c924a9a345c00b0d15468e30e91a2a7730f449dc4dab88d236aa6b3c3d91acd32c63138cb0a9130144a54541387c2504aa1ec4dd287950be26a942ea6f30ed49bc538385d24e0a269c41509a50bd60f182f48f8f078c3e35487876e4a323c3c5970f0d51be2cd926ea8d3166c21e4d458a7a3512673c5a719cd4e9e2bf92b0997f01b465f533d8c764cf20a0c03302814d2602f9348a6bf0f0c9af53738b0a4dca9bbc615040d09fe01f827ea65301b4994489580b22252987c3d922d9213e0d3884e83830ef40e04df38b5237ca8f0c04723c1230603788c08413011c10452e987a645148a092e8a5ef0f64a3752e98b2e1e1c0e68727027a1492962c573098216da946c57b290d4a2e2bd92a1290d49fe1fb81c300fe462a933c12b03891e1e1e98786a3cf1cd439f9484a3c716741f08794a34710bc2c394689be70f8c06c81da9bdb191428e84469bb71e842c785b49b574bdc24f4d9b814a501a6cbc0a72875364e39d834e9b1b16342ba85b49b0b05ac81645118a2207326bcc4b70aaa17026bac3c1038135c62ca8145039935ae06680e49acf0b942044d63816a073a6adc5a91aab03348a54d4f8b6a35368e387868db70f3434782cf0db535262d583e70f2935162a8855b1a871c849d34d0782ae0f7c1a54cf98d46476a67bc3bf26ee0cba673c6af0e6e1e42279c04509e64eb2671c5870385334e33186fa999b0f943528792996b1cdc9334491892212542b64cb18bfe4b1264ac0612519322697a85a10c2614a481b858309aa497a642c58308d248522b5c1ab035a15aa0c5c06d2526146c0c5434580ba0d1263ecdcd1b7211246ed486581521a023edc60f19cd15ae0f2803f0049013e3018424804f34c40138c7d1ace4c3c2b58c810c1201bc63e8d670ad63204304930f00ce013a2b5c56b1b2e08cc6a2456b84723532027cd670ad6158425d865d18fa0e7c2b3930f190a0d0402782390456355430d8c810c12006400491ff040e0c941a1870e809f31f4642949d19f236346cb804f046618ac6a2843b0c3632044328609196a1f6c004802900ea32c40b98ce2990b321411d82391b0932166cd8d9698fb321431c92e918fa320430481f918f23254644806700de35c264ac757190b32140fc8c7d190231e4304806b1912468c304806d0ad6158403284ba990b32141cf83990c7a0d52642cc7d1902182400492e10c1e081c00c81e5073e159c64a8325190932561cc839f069d3226644927f1ac5322610f82231b09321638785fb0cea32b2640c03f19ed31f60fc8c81190a31f40fc822919121db464a4c81990235146ad876d1a9d3206117822b1b0a1db46c947c1a91e358c6a282191909009e6988027190220443e08d010432341a3e0c60f04ee1bbca5787c0990307e46668c948e5f011ca0140279a6233340fc802729423252013cd311a86186c13b8c8129123334a0180470086009c0fc834119c2325467e8cd3009637b46dc8ceb1be652640b9872f1ad5350e6b38ccd1bda34461198d00990307e46408c99993234446d54c99991235d464c4c8183f2500c640800911be479a666c1f907220e7c6668d430c36500c13b804304060cc43b08c8119c235e2640cd49193232041128c889af315ac6a1940300121584a534ccd83f233343b68d78999b15ac2ac940304ee00fc023849f199935e62b585611af23384a5385610ad6478c6bc4ccd999a1a1a92ac0cf01c9479e2b0856b19c212da8ccc04524a935e66bc9199193135f63a383548f971f2c9454d439a86359e0fc8c789a9335f48f34d43a91a1db44088d49045e088c6a14d499ace08646a4548d9a0208cc6964dab9b5608cc6a44d11847634426bcd48d1af208646aa548d844e08cc6a151e79b56089c6b351999902086c63e4d7d8476088c6bc4d75846208ec63e4d11993208bc6aa4cff82be0662408c6ef102133de30d82830409204631e8cac83f333dc4088d070c7a07e43e0c6ef195907e64088d0700c207e4685860919fe1f02408c1f91a22087410b881099ef07e46888d2d046208dc408cd011952342a0fcc36d03f10d1606d80df0c1107e62b5856103f20d146ba805d00c2018c02f8cf719f208844084d75868a182469cc03500f533fe1418d7c902333fc8d184ba868b32a40fc81ab035233d402f816f068a0d046808811296132a601c9402902315842b3948d0eda14820fcd1e7004e00ec01c8035006e35d42f885e10bd252b412986751952340468b860d1a4634e40fc88112332015432c8d2c9a7333642ac856706060c5469c87250eca13faa56d1e7006a52b26bad1e7006a35d4a56cccd0ad600ec2ac8035093e1a1aa46c6ef0c1e4c7a6bad1e7001200d4304803b0ad6156416d82e9093e35d42ef86809aeb479c01c8009027a46f4656948d295a35d2a5ac13306692dbe0d581ad16dd52ce0d581ad0be617d401254b19a0e086c69651e780f615ac2b091e6a95f17a434154ad9a9e086c6f6540384ee500aa55c76d066152a6226843aa94f237c25b54a3816a12ca670c2ab00ce237c67051e58b2e073a670c56b0ac2529a666c56b0ac233848f28ccd29460aaca53d1b90961528e66691e50dde037ca5151778ca645dc02a54a584363de2a51cc79294334b41138d06999b47946708ccca93f451c1f84ccd8c12)))) (q (q (ReplayFast.packedGroup 6 0x58161a6960384160a82b00c387060a0982affc2852bfb186caf955fb841e0adaafcc03f26ed57de17f920b8e32482aafac2a525a157ce01c8206abe345148a09355073a4652af7c74102be49e48dc956aabdb185414455eb8cc6128277ac22f1de957a60af85a12499579e33e92dcabcb1a9c37d55e3876a15e408681b4a32b0f4c8ca55e18ff606d2929c04724a5577e3fe882f062d577617083d708091c7638e85faab0356047db47178aba127a389c03f007a0cb22e8c7170ba21c4aaedc3af04c5099e1d78266abb3002409955d78662010c19755d58b2e0f4c0e651e587a64792ae9c583094a158c28255cf8782573aae8d5c300720cb2ae7c11f2686501aae6c24d01364baaae5c6150c220ccaae4c68d016a0aea0ffc12903fe0ccaa61d4c30f115036126940cab8f1f4436c55c588de48529bdd41107a6165c9bd55c3865a56ac10255c185ee1c7c38d94a6a4c31e0493046ad8d5a1ac42fd55bf8d1a5042adec16702c20092addc583229156e601e803f066546862c191a0ab6f38b470f821b1c3950cea1995b2a8cf161c1e09466ab6b13742b655b3875e0fcaad8c8092b5f1fcc0be5391896e12d42379390aa7f0f7ca9f412d8e4216140965343ab564d0c19655ad816a1a347c153558b2e0f4c8a2914126a94fe61f093f8ab570cb430f8330ab531a1c7d355a78e4e14aaad2c3df069952e617b94b8825b04b48a455a3865e186ca6e55a1a9ee099aa64c79b2991560e1ed9582ab3f0914130559d8f5635228a4c52f2291566e3bd8c6eab33160c24e5597a37212d2acac5a922a1564e1ed87af08095646a7b8260ab1f08c482a558d9c9238dc1188e50ab1755a4ac4cc33069d561e2b2855709fd560e3d78796aabb55747118f8b044e3eda9ced16507e1406e26885118b2a14423f8c7f10301401e2bc95829c7338e480d939d1cc138e671c82270466401aac2c5790762560e08281b4ab03086c7c5557fa6ea1012abece6320b6086480e4e399c72086c723554b877e07ecaa5557b8022008c09955798c861ad2abbc2350472087c8314e4b843a392aabac0d5205955ce26d87330e36537aab8d3d12adf536c2fd556d8d660b02a8ec3d30b2e5474a084d638b2a358aab5c5370a4d39fe2258e7eaa8f0f4caa3556985ee0d2a790cf2102e63d4aab3c1d700ca452aab2c3bf025202ac0de55639b0e322c11b8c9a9b0f321c6c3823b1b3113e6259922709f155866c38d650446321aa9ac5a10961380e1ce82849c0354d472a4dff9bfe38041188e028c8f191c03391bcaabf557c11782231edd557e70f82171c395576aae8225044638b2aaecf910476387aaadc31d075155560ab95551a0d55668348e55045e404aaabc2311edd55561a78647237a019c0e95553877e07ec094832caaa30bdcaa7c73b0699553629b819caa9700d41425547848e0adc47280b50d1a551c8f2554983fa33da8a1d1432771429e85390a30d724292aa3d1432821352639d8d48aa8b107c27455438b264ee2aa0c3671f3519c616e824707c619c2a9fc74102d60d3aa9ec13d03ad532e2c294caaa771a8c9105539816254de2c392b0aa6b391410d8e9caa630bdca85915b0efe54c2a99c35f1f79547e3a387988ce31a9c8c8466f8d1a547a2e7c6710b9e19baa98c2f722b60f743c094a6aa5f14dc0ac8198aa5b1684460552b8e42049c1995529a64e1282a93c3bf29420cb2a92c67d051119ae45b866aa8674b6ca1955238efa31ba3cbc6a30f2d54862d3926eaa3f02d493754c3a98623c2a8ed14303994d563c393550399545e2d486a72a2d546e0f68332aa3321141f9551781b249baa8ac1eb27d1544e10888e4a32b50448ca91e4aa2334fc6a0915aa75f15449d7550f8ade4552a86c78104960ea2a85c3bf03fa1c7c197550987160cc2967c155259d541e3cd873b28913abe0588eae9dc30914770550583fa1c7c19952218f4e48c206ac0d52441540e8a381cc8f2f169c3cb523d8a62135491e550185de20d2a7fc3cf039d4a7606b929ca9fb06ac17c9156a9f707ec0918332a8cf04a4a3354f9a86653de40f87fea9eb01ac8de54f3822e04a401254f1a2ca0fcaa77d14707e553b619991e10a0553ae8a381ce95db0f241e58aeca9d351fc0eb54e78ade457aa72c39d071e0e8c58954e3873a0e3c19754e182260092a6fc2fb0e1d1f2e3e58140a9bb0cbc198804304091fd63fa884aa3970bec38d91caa3871ce48e154db88de19829f4c2f900493e3638f87709dc34fa43fc4eaf8b0e0712751ceaf04363a8a76fcfdd1ef2086c7c64edd9dbe3b7410d8ee0962745ac58983a8a9b300fc97054d7a2ca0fd2a6ac7a719f1534ea508334a9a316140e254a5875245ac12585fa969b106c5a65073a94a41caa67d14707d909463cd918881030204128431b86360ea2a66c5ab07ce1e62a65c12d038949fe2c2927ea9931cec90054c7849611aaa62c73b2531530e3ea83f0a98316540e754bf878602c414554bd8d5611aaa5dc84307d952e61ef83a8a08700fc821537387824dcaa5bc595039952c62b1849ca95b049c28154a986be0fd2a53c5fb293208441a654a1873a0a32a4ec31d0519526639a873f0bf5523e07e82ef0661523634c869f0bf53bbe17b8eeea72f0f041fb46a18b4212da34dc69b0d4217ea9c2c3d1270947266cd93969dd311247744d798ef6) (q (ReplayFast.packedGroup 6 0x5454b3352ef89ba4bbab69c64929095b46619931cad9f0f4c6464ed784b6096476b56cd9f663f7411d8e28ad97466c21787c30c3a0cca828ce5d04464142b64c6110c2a0cbaabbd57708615b1e30991a4ad8b15c460756c3a28e56cab60c3c917795afe2ba85730ae22aba82ac04720a95af61db82d12515353e2c78d4eaaef0f04094804103793946abb8e51044208dc7244e51aaee394410e8e6c99bb178c66e56bb87825454198832f03ca53cab5cd6b91c9e085471f56b98456087c80656b78b0e127269bc13d29d525561e794ea8ad7009c2b58d0b1a0234dc4aa56b58866003c2fd56b38e2602cab58cb032d5f2b54a438a5cad5b028c01256ab87c20d2a05dc2f9017552562f39494ad53186c9a252ef85f24bbab53cbfd097a301a4b1c5df12c55a96715821f1f1d09a62c8826903955a8e1e583f2ad4315d42b98ab4ad1f019cb475581ab023dca1f3c5a7299a0f9c94981d6a94b0efca52569f82a20652b4ec5750ae22afab4dc7fb290d5a665919471191a5a5e1e78b92ad2b43f488884531d115a4e25e8b16ad23297c25e8a60ad1f169c61983e10f3149c693884b0ad1b003c05956778c3210bab32c39507160cd2a70c03729c201eab16d6652ced1d0e1f087432c5901260918048ad170ec41d78a78ab1b0f248134805900a0732a75c59104d20732190c3cb29d50c6e190831aa01f403cb46968b043608ccac6568da01e08ec112958cad1738ec1139008a01f403cb458217045e5632b45d063043239b2807d023201e088c72054d3a9a65a2c10d82331c9d5a2e71f82272019534e81d8e95043241d282ac3bf00820114a694e479cc2413482a823b1c8d3986b458e61044a395ab45c2270446420ab43c2f92d0d5a2628e9294ad0f044c07d568580ca019cab45683842e3dc2b40c573164559fe2b98c06a7d30f040d3916b27d20ea2b3ec8410b6d59ee33e9538acf3019402e819a99c7029c671567795ca0b1456a4ec99d92097c80c56758b220f2cb39c5b72ce320140e7566fa93e073ab36c3c92b662b8286ad08120c20a5c86a566b8ae615c46225669814a03b2b33c1c5004a154c07d566585960b4456854718b220f2ca314f1fa102397c0bc8f1ea7c316342865195a282451412382db07ba46529eac0cd28e11c7638c871ca05311a405491aea04f521c8b295b2903b4f8440e93b8860b0f242cb83048f0b409c3c29028860b1e7c3bd82d5075a09149dc88e911e2222cb2387d52bb60c141f742a18b2e45148a08823039a1e2c150813d27a959861ef8d5aab8f0f341e58b38ab37033446453ff87161e5241bc08f0cca20da8c2c3cf1ae120be162882e904b512c412504bab8e23b2412d3f7104920be12282a0904b2fb41ea8d552c9e20bc1ab9185269a102c1d583bb05860b7c6368c6f166e165c1e98bb52b362e0c347835703de2094b2196291ef21b3c36593b9208a23a44769647104e0c24b02874b20952096122826327fe222c4125629a3c24fecb0ed22b09414a3629e8125033d4616417835d149920be4178e7186d6102a358c2110d620aea417cc6f05ca0b7c417836918da39c47de506783de2e0a738cbb517061a3c0f7918504064d4c10085df0bc2002403c91bd0d6a39c4833822721b54616813961d204a1b3c7bc482f98de2b245268d5505860b9416f8c6d166e165c1e983d52c9e0dac1da8bb51706091434781ef2cc220bc9bc9629251a20942b78085189a222c8c292b0abbf0434aef95e2acc70d5c2054d558b520f646aa566187a21dec3fc87fb104a20d22a6c6170a9a1a028cbd22b26b206f21a3c347232d50be2c2942eacbf16140e15617815604740de4ef587b6585a6ffcdff04763bd277dceed1df608cc6ff565d83d6008400b816f06a907e60fc828ca6cf0ed42bc9366ac9f06840d18a66aa7b161c08e964ea9ef16a4a9e54e98e424e22415c5a529d106e60d094f7105606e2757c3c31d5d596e1ac8c1aa4cf16141e180ab24cd3dd61ec8f74acb30eec9be4abb82062aeaaf8c3dd2be1595e6d58682acab1d040b7565383de3dc2b10c3d52c41341e68382ab28e559462d092e8ac9f02b40df564d82d637cab25c7330e7a4f42b24c58524291c2e322870a904b23a4412878b0e4e5812b23c245076620a2a5fc67d297d583e05a960e861b222c414830d04c558768ba865d2c3959163438ffd2c8731345c1866518d959061ad8f0aac7f186c340409d813a0a322a1c543036958f61f085a72c621aa43cc563b8e725862b1cc73b0f31541e1f09506ac6f1eac9be56358ff64de2417c103076a0684b1983170a9220bab19c3b50206577c9bc56318b4e17ec65a86af0f3149363a3924cac5f0e34145562d85fe0d32965c5512595530e1e694c2ac5745148a09194ac530ed40d8810314992aee0838abaac4f0fcc8b295e2ac4b0d6c9ce9378ac4714dc3a08776ac430dac2025605870e0bbcb02561f826a0414785561d8bbe1ad2b0dc2fd069d5866297924aac2f0eec2045615828a05f2b06d14522824794a0880b52c19584e29e819aac231654632560f827a1c9c346916eac1b1a34160551f87c2547ab05c63b0bf558061c6834e90570c3c183882b04c153de1d99600906f4f84a7b928c905f20bc41b430b86160982b04c3e10e761eac3ca560787c21cec3d59448ab5f56bc3fe56018ff21ffc41a881f2c01) (ReplayFast.packedGroup 6 0xd74b6c8bf0ae675b640ce8bf1252607bc81a8e3f089a40bab91d57f170a5c8cb668bf12e5307bc7bd572394a2102c07084a12db2313c5f8842106ba42eab2fc503006e01ec00a840b01c25b6409883bd2cbd5c461dc96ff080940468088e431cde085c7295011ae2208bc1119010ae23409410c90649a9b163c6a6570d8b0613f42b19598adf7160c27e557f85ca55fa891cf7922460c4486856f980c246f2b78c741118140fe81f822f21ad576600a95d8aaff0eecabf56d987725bfc20356cdadfe5062b4cc57d2d315ace0d99251a2fa16ca2e0c57f24a21702b4cc4fd2d23156c2e2482b87b220aaac6c3d506d6100aab7c53f2431498e93181ccaaa34de49318d70aa930b54ad9538985ee0d949c454bd85aa0fbaa40c3e50f25518e0f78f78907f1dec122883f277151861da81b4a81b019c8d941d187a6074277dd711096937fe6ff8efaa7430f446a753578faa0fd2977c4970a094a2e1b395508d17069c345527d876249f2938c24f2979359e1dd8d66a44b0ed4a4040d381a650321d1c3a3004e198c1c8828a8847103c2114ce18b2e4d5a580c59728c1173622485cc926f0edc945408186ce0202051c3b125dd020604082e92406020417480a30dce1a7c35397288c8f033407540a38102028c17480ed077e191c376970d0e9e1d6c32a96e3019a033c06491bd27620d4407a816f2de24eda323c08105d203b437c8283245d184630895488ad70f4449b408181021bac37396f901d50ca62c793a10b6902062b5956f01ba030c06482e30de602041e081bd0252045c109955c810315acab780dd0de61bc404084a123c248ba040c56b05c61bccb89856b0de65574b7b96a10ad655bc06480cd016a0bac3d382e30de60b0c051879b19c246f432382f70bbe17a40408b01235a1dd419485a124e10ca6b659727245e08140218329001a0ea40b783c7244a518cb6f89f496030bdcb50879b0eba5a64a6e838b069e04f413496cd097a5a445738ad72b1a2c02ab7c56b05c612d48dc97228ad703ac06180c901da5bec20c856b0782027c05396bb2a2a1d6c37c96b3268515ae07580c30192033c07696fb014615ac3769733016619cc33c96d91c8d15ae20c86f90cae1d6c32a91b32b7255bc22380b30ad60814a6e957329c60ccc1c994db190a17ec0108132ae6316a4066926eadf703b4b9886ed2df55cd62f285f30d115cce01f922eae6303b425a80c9019e1be432b874f0eb646ccadc82052dfe46a2b59d49529e65acab69c41903ce5b4ab97ce7708aa3a52b96c32f09f60cb2b7dcc81245d5a963b386f8aa1312dc23880b29b830edc0db40a386e6028a0e5c38b069d028e0e596fb0145072e05186eb01d5028e1b980a30de60b8c17496a50192030c0e5819f0246044c109819f0226048c6e041cb81465a9406e94070192033417482e30de61bc41b987b50f4e1e6c3ae87510a7a14dc0e592b10942483c8f091b9201d072eb4e81cb05ee0d448d481852a11072eb9380b5237a177c17b94dd07164c7409e85b52d9a5a6444d914503965a4ab52c0a305c61bcc25a91b906e6557293ec3b716d1028e93e80a3015219f4a45c4a1051240a499340a3a4fa0dccb5286ed0ece195432b874f0eb6028c06780c9237a522a051d2cb1466039c9ef8d4301464692b52d27d06e61be407580cf0192030cb5280ed033e028cb9856a58192033c1b9875d2e5949f693e972f2e665c3432a80cf019246f4b525733ae5e49f41b980eb019e032406180ed033e0284b98c1130426391ab97c3730eba1d9c37c80eb019e0324b96c0ed19020cccb7f81852da2391ab95c537088d49f61b9927d0dda258c07580cf01925ca68de8e46aa570dcca9556f580260024059527d86e61be43b3875b01da03ac0cf807f2b7249f2a45c2f72dea46a26e0d00f2916067c80781231b814bbe9ce81b6a0bb044c9774e4b9c96417410f8e649c9708d4725504f9cb2413c111907cae4f163c2c8858d16655c96993900eae471bccaae5721879635c2b8fc06b24395c764608e46a3df0f2c8f75719918212d2b86c3bf0dda5c6451996e3083218ec32b874f0eb65c32b8dc55f0ad212dab8cc6e70969148e2d08522ae2f01b422357158c9217eaab7c1eb2add5c4e8dc955cae231a84223556f873a0becab74e679cca112c733570fa17a113486356e18e3e5b82b86d4df2ae1415682a8430adc307f431155718bf6092cab856dfadbe5b82b85c58f23a95c261d891d4adc339dcb708e94ae0f177c22357058ac615542805703876e06d2b3ed67d11dd35366a685b6ae03163c6ed83cd27434e8444d56ff872a0e2c1974eab890a3aaab7ec0f702655bee37586e72df3237472356e383ca5b8a18dce390636366464382271ac9558e1e68d789b0f558c6c356f78abe15a425856d983ce5b62b7ac38b29b948161dc9204ade715d455556f18b422d32a65c3c129955ae6b5c8e5e8177136405d56ef88b243a2a5cc1a929715bb60998332add74c9c13a84a0add346f4aae5563aac608d411c8dac9ca353cc1fb4e479ca2391ab73c58f0b6d5a96b528fa2adcb0ec40db56dfadbe43cc2269106adc707a414356e188963a02b6fc45308b2438ab6ec5730ae2300272fd0811cbe08bc80c56db8c361a22b6cc4190c922304ab985faadaf3e6c71082231f115b567108fa5044e3e22b33c3c129e6))) (q (ReplayFast.packedGroup 6 0x4a1469545d9919617646908c7b089a346a6e7c5690aae127c640849c9b770e4c2ab83a10aca1c84a558500994334bc2ec88cb1a42114c63d48cb919601742af85d90ad212ca300c6012335232e01c85d900f6232c20b85e5040e0e4c1d08d072ab25cfc3b08dd11b7e11246ef48cb807201ec1c983a1194236ec4659252994300e46e7801b00f617641c983a103ca341c943819319424edc9a18200994300e403d85d90ad20e946e78d070326490c1cd808301be030465096d11bba346c2248d209bbb36446d3821d1ae5373e01c83a10aca079401285db1b7700e403d85d90aae159468392531a864c9a683cdbb1b9e11246ee4ca1874a0e4c10082070c360a2a2edd243250e03ea2ecd6cd1a36176c2ec803900c601ec20c87810ad20e9c1c9855f0aae0e842b281e50c42494c29497150e16049c4658501081a5772465d2492e7d176eb6697390bb636fc8cd86010f7f5ce40f286212e2a1c566bd821f1b3118062b485570e5e341c25145dbad9a116c1138db703ca1884b8a8d728bb35b34b9c8c9b191e494c99385d90c021c8465045d9ad9a323ca6c8641193e0794310971519064c9c271919b08e6494c18191e104a65ce464d87bf0bb2176c64986c1192e13d46508715119a22e433697428f7f0794b668c8f0c425c5464194d90c82327c2af84190aae1e042b483a70e16328cb9c8c9b03be4c9c27194d90c4a494c1818c9709ea3284380871511961efc32d9743993a08843978c86ae83320c1108c86ae7f4a1c0c98330ad9b5cec22a8459083e0e6c1d08c932d9a00e4031807b2486064c664973d9b4e08946b9573b9a5e5ce60f286152c15332666488c0ae6f00b431a57158f021dfc20c9714ae4711fc627570d8dae324ab05c7810efe1064b0556d9890a1092b66cdbb08aa3772aeec39b07420d32aafc73d0a415566aac844f08aa36caaaccdcb089636daa6cc7810efe079420b86210bf5371e30186011b8d3af612d8ebca88b1e849e753058f6a0dc4aee443f877a06f202cc0590a1610fa000c44908fe181c21d80010849458e31b86e70cb144b635e865b04be19b2891c583260a141288cd5b70466089c7b75117820a56bc803437987920b3c1f983790545442e3478d78a1ef0f2c2c891d4a1af167c1ec81d691a311a4468450780be00dc2834e999d32442a722d5590446085c7224e999d32113487b50d38cfa40a281fc21720b5341e13a91e099ef09d4a6c46d18e9e1d5c7de45c18da240fc8b18d07222e184c30786150eae1d543a7970d098612fc60d85c1180d1b4636886130c1e33dc07084a099ef40fc88b8c071a0e458c25f903f0da233dc161860f0c2a1d543a796d89d9719947ef4cf7a2c6341c88b86130c1e1d5c0708cf70942301a67bc4bf219a42e424280e11d951b4681f91631a0e445c30786150eae1d2c3a790d321ae0b4c5b48cf705122f1c0548c07097e448c36890cca1a740fc8b18d07222e183c30a90d305a608a45b4828901525b3460350d39a0e183c3aa874f215242943679098a07f341c3aa874f05ae434c81f912d0e7644645c4512da07e341c30787570eaa1d3c16b90d70e76511488cc79f2151435e84390850d9e41fa81fd0d322c6341c309860f0c2a1d5c3aa874f2232435caaf912d05b640fc8dc9010a07f40fc367970caabf40fc3cf873b2889435e3a787550eae185430786131a0e458c869911925e6038486b85c92abe0d64b91973717d95c8e16b84c32db1557eaaf8c4d097e42e42428ecaaabf130c3d190d0a88b0d64b9b8bf4a853557c7b98f8b0432388a896d0c521761134735503fa07e3a6288cd1190b922e0a86bc0e10b921284b918fde919f233c2e850d38c2a1d547bd8d0705ae458c309860f0cae1d5c3aa874f21a608bc86b912d1d3242a412980e10b92128488c9642a1af1d3c3aa87570c1e341c16b90d3045e185471596d90d9e3fa2869d0d721a61b3c864511989861e8c88c5163a22e2ff43a787550e961d5c30a8d0722c60d64a14879f21ad458e8b1879f28531cec61f516397a20b5c39387410e760bdc61a9445187e542c2c9835f079a458ca14544586660bdc51b8c35187e03f4a8594452a56164cb458aab185e4f3c2bc95e111d153c6a789136ae6f0bdca855733acfa4f3a949c38b071a4a4c756c8c10695397e3d08c709a0f1d3c3aa874b0eae195c3078613222e307cb9b8c3b0c2a5ccc1ac8bf1288a54ac17b873b15963174a858c71076215e45c282d11a0e3dec7f48fa304be03847564d07983e2e14168835917e20bdc72f82ed1a0e313c2108e77045e40ba683c5c118da341c3d0922916755cce60f90d721a642ecb998c4f0b8231b43d0873b18e15cde528835f1f695cce23f90c8a22f184c30786570c2a1d5c3a587550e9e445ab6ccf792226446484c82170d7641c49809114acbf30e43ce8c3eaaff16443ce85b7238e1e1a88bd1172afe2db4b6c972917a1445e88b965eae47130c25f8c4ca22f445cb6c85c92e1a130c412570d9ef23a2411790c8a22f55fc2e4840b2db20384250970d09863de488990e92192445c7698311090a097c5a9570d97062fb462681ef2d9b12fc7bc565faafe17245c28c6d2e463174b868c4f097a5cccb2f8f792d9a07bc5f857338b9231b4b918c5d2e1a313c25e957f170a5ccc52880731d115c8eabf8b852e465ccc52880731cd6) (q (ReplayFast.packedGroup 6 0x360c3ac8d7680070c94b9c80011b9e15a40018dc71bea089c6bf91b90c9201bc46f82ab1df5000e00183252e7200040f28d991b3a089c30d97151ac9000e1929739083200046e7877f03ca08e410f8df51af622d402b864927a1000601f8dcf000217640f285d50c2a5ce46d980031ba611fcb7b87810efe18dc4d185fa80070004b9c8db30c2a00fc6e785d90f021dfc3be81e5190222d40018cbd0dda37542408dd9134617ec31c8ca71bad17560008d210baa175c2ed466b8442320a2ebc66b1a6a10646e787810efe079430d8dc72e2a17ec32085d68cd7373c0f2866b1b86186c6e397151b1608846b6466b8bb2189c01f86c10c06194c458917f00aa373c0f28d351902186c6e397151965176e2ea8419007e373c2ec8781074a1dfc1cd81e51bea36fc640861b1b8e331cb8a85fb1b3212046bd86411bee0ae414b8ba08bab175401c839b0742176c695466991be187e155971a8bb7018c95f807b2486064c1a745d79b0208846cf45d58baa00fc2ec8c9b193e323c365847f0bae083445988770991175e64d862d0c52320c651806f11be0d0c6c345d5807e17642eb8c9b191e189c2ea8c870c3e31d42ed80548c3f1a3406e971a8bab00fc2eb8c8f08fe1af434686630ba9175e68d85d70c3e00fa2edd17f0bb5187e23f85ff0d7a196c2ec8cb10cd222c22edc8b10419175e331803f0d7a36fc23f85d71b32018c01c8419074a0e842b281e51bde176c01280e12765175e34685d59b9e176416186f918510c960008d20856308e46c741df8442342201fc00103ca373c6e597391bbe00fc6f1861b1b8e5c546c882211ae500fe01f82531b6e00046e597391bbe180c2ec861f03be369c0008dcb2e720ac46ef41df8002372cb9c8ddf064a379c01f82531b6e180c2ec81df1ae601bc1a18de90e0218a42ea8de511be36443668653115e234c396850925c9175630185d683bf00046e597391bbe0c946f3803f04a636dc30185d903be177c2ea861f9bca175e32d86b9196219ac45845d5ae72377c30185d90baa22c48bf91f3198209d41108d908bab18b43c0877d0ca61adc36686b505b636420efd7391bbe18b40ef8603081e10642ec87810ad21dfc1d3855f0aae07943858c7b0bf637a467486410e02050489e8de4864b00046e597391bbe1dfc0f2861f266a5c54b9e8765064900fe6e785d9007e330402b8de31b6e121461542b1846e08ec1128d9119264c046b940578f025b6a01fc0011b965ce46ef8db70bb2320401f922b1bc60814181861f1bce015c1918ce90f960ac438086c91bd21d4c6f540578002372cb9c80571bbd0ac630181410f9645fc2eb893e80af369c11d8237192603846c840019a4e0ac46e784390bb21e042b4877f0abe1df40f28da50002185431b85fb00224b8400180570d6a173606784b280af0e941c986e90516015c23f89a280af1ba46ce8cfb11ba35fc10f80db1939000e3c08dbc80030ac4000847f0902000c6fa8c81198d000e0018da5056200042408dc880073694158800108fe120400186b71b9e17646e38df51996410c06e861f19ae368ca4440039b9e10e42b4855f116a37d46658dc51b9100066d282b11b9e000445a80031bea015c6cc86d3189d015e45a8df50c0e17646508d7b19f603744298cc6800700046e785d91852369400080031942373c45a84390ad2157c3658d7f044e327406f84b28007373c00088b51b4a0ac421c85d919a22374667805510a221548f6887700b613243658d7e800336946e78cf1000232046e38cc71bba333c652400199e21adc6d282b10bb231dc3758df91bea3664663800119aa23746bd821f01b6326a000c60700ae13242e6887510e6000c45b917f23da1f8c00080bd0baa0b143364df99b4a31dc3758cf11b9310e42b4855f0966333e46e8cb3199e359411c80db1905333e113822101b6321a659ccb7044232ca63bccf11b4a10e42b4855f0dfe4d0c6e48ddd18ee0374659822701be31d263bcccf194a089c0708c769bbb10e42b4855f2945372621c85690abe331c6e2c0dd096533c635b8da5056210e42ec85690abe33c49a18dc51bea35ec303885390a647ca6e2c2b10bb23712678c2b10d6e32ec6d28dcf0bb2186c6e38dc51b3233c466a88dd1af533c61588dcf0aae159410f821d193636b42068c7b1bf2141467884e518893716315860322ed32ee02b8ee8916b1e04b1f42b19b9e10e43c088b51b7e18541588ddd1b850ac645a8dbf1b6e10e43c085690abe1df465d86b70d7a1b4c6e28d8b0c6e1ad415884b2997732ec6d2c4392ded32ee67d8663116a36fc30a8db71b9e1e041d2877f0726079431b85fb002208146d28cbb0516120c37489b29b4b22d46df861511ba35b48218d8b043e036c6474cfb887233462b49212916b36dc6e785d90c5633ec668948910c622d46d28d8b1b8e08346e14dc78f02186c13b86889b4b176411b82390dae3694647840d1b8e194a67dc62b1b6e1764a558d8b046e08e411086d71b4a323c6b6840d0686371c6e48653115e47b444a834119f552ae21c80df191e089c6b688dd2ded522602b929ea687237425953218c6e5bda8ffd1ff2ded47ce01896d89bbb1a0437096f6864b0c94ac387249b7718aca444da39b8e18ac8f94ca18f021df4156957898f7010c99048cbaac21da46d145d99942176492993271b76) (ReplayFast.packedGroup 6 0x1f9e20b87e71f9519ae3be8417138626b44dc85890842169c335494987b636fa491c5d91a46566c49189ad09862772491c53d124636dc20c841b0b4e12c425986b3016a25242c685b3113645144a781cf079e0f2cb048974929325244bc8591079e59c42d949238aea15c449147bf8832105c3df945b0896114c73a4dbf8f56506a6dec419082e3f347e0844d1c511efe20c841721c21efc87f4db98836105c37096b68fe3401c08287f09b6f14dc342487190e222826d9c1ef0009346e1f28d1a9b5b0b44ad94da7891e0fc26d2d69b1139368e3fd90069b4304347894d9f85d64e326c9c38f2b2536462b989b89b1f16cc8be92249b175804b104d87882e10742c185049b070f3caa845d98832106c2d385d89b03169c35a84b49ae71c8429e94ac9adf029407446df8ca21b7a6b6c1ef05a24052442d5e309d722142754d6980e6060269ac4211e1933a6674970f1cd934ae20d84170b0e029c24f4d2785d64f1a691c5f30bca106c20b8587014e12949af86829a43029ca654d1d88423f0268dc6a5057933461dc8cd099f7161ca134cf185ee0f846c94ce99cce114c22c90b699af11347164cd5a2ca06d2668c2f706c60cc2667c4bd1359331e2ed894e99830bdc1b183d506951f9e20c8fd90fce112c7fb4cbda90e26c68be85b89347268c26089a6920726c408289029967270c082890e99630f441944ca79c6a08647cc4ca587c24a2a651c58f2889327e08296b2993715fc8ef4c93834e16042eb4c9190ea26b2647c22d042a41d2643c3d9267531f684a901704be3b12461c39708051fa6175938e817b230c3f480bc98ef3ebc1f58f9c969b167c45bc5810b8921d643a85ed0bca106400c801100f62d340008207116e0dcc63b8dcd218a496410e906e98ef004400c887500f62d3445b85e5040e17b41b98c770892000420c841718fa432492c821d20e131de2f280110bda000400c84171b7242ec92c821d20d922de20c841718ee22dc87191071907115487e4c77802217945a682050bda106420b865905d231dc8494b4d88323f3c20b88b70bca17b432c8b4d10ea17b400c841b082e31dc06f86e91df531de84c8449211931d62258fc2969b004400c887500f6105c63a844906da2d3263acf7904520db48644b4da05e08a485d493f84b23b6a465c22d205d22de45b90e90896444245bc44f089243ca45ad2a309d10166319805890ef21dc4ee48b3938610844dc48af93ba275443bc79d13c91a162d1868490eb106420b88751cee3a042248e8890eb106420b887508a2115c87148758832105c874844d21f9217e1f1914a90af15fca3c48558b362d32429c59b0ad91f9e7f287671fb51f8e20c84170fc63efc2278fc48fc7112422a8fd08f97106420b8fcb08923f623dfc4591cfd1cbe0f081e310511c5616e92f88e170ee498246699a46349c3348fe48c030f2c30046c585be4d6a342c419083a3472335cd1722bd19a62df85bd22bd176e20c841b0b52176a314c7fd110213a2312c3b90811181e1e683f08c030d7c1f845fd89063f1a2edc0cd0965176635184b08baf1df42ce915e8bab392c827405580aa11543f3433d867a4aca264c5df0bd21a12263c06124ed10ee27281410626215a206c3bd27c90c961de927e8637181c8f942b186da0662155c53d0a05016e8be85b080af15f42e1403f807e3e941188f9a807f08b41148fb6800300046934003a4a61c8499340018002494c8f0804707260e84001805b007e492427b919b0c020cc40c9807b00ba02a4074403f8002536401f8645064900fe02b805b007e192c00091ad24a5015e02d8003000218842ab8565081a015a106c3672359016e000862123ea000a01fc0032e7600049298047264e016c2b4855f041a049c01f420d87260e84390833080b70004993919b00065cec31080470ad2157c2b2840d18f64a440c9803fa3ee01ea001c0030002016c106803f05565ce43df872f1be90aae00094d91ba63744397863d1b1e087c6b7403f841a000402d8003007e374c39782b0807f0004300800124a608340f286212e2a192c01f420d8002016c001862103ca3274648872f2e72131a02dc2ab08721e0400084170efe18848ff800129b2016c1068c872e1a1b1c64d8637193d083602d843b0dae1b1c18d8001041a536221dc05b00025364929843b007e366221dc6371b3e1b14465405b8002176421d8d6500b6217c43b85db099110ee00094d90baa175c21d820d8c6e083221dc0510002536431285d9043e360421d885f10ee524c2edc4732335175e21c932119351756325800124a600fcba044c7990e326cb8a866a89734784054919a864b18fcb7b431b9b3e087c6c042ab8c02000202bcc7b0a0100fe03883a5074e0e6c6c382390635000e331800123c215a42ab919b0152128a000c32500ae46e4037866903ca0c9402b97150bfa000cb9c8001007e17641558dbf1b3200b423f84250da612e2155c1e5064a015cb8a85fd00065ce40008071007e17643658d1b2e6e45fc45882391b0e0d0c6d086290ca5015e00083252e72015c38a82271a11083610f8d7a80af000c1929739000200fc2ec80571b7e35ec016860708fe109442a8877044636b43be84c7099216b435b86cf1bf610043dd40578002015c1138d6c80af00fc00180010bb25cdc8bf88b1044e08ec6b4820d0c52))))) (q (q (q (ReplayFast.packedGroup 6 0x3b4c23f8ece9387120c24290e8937b444c76d848121e926e6b6a89b91c5a087c7c849b98472088470f49b386b20b441fa49b181fa44da4d6c36525fd269e16189a386ae57c24c0c3ad2775181e123860692f3032ca39494f85ee4d52437c88110dd24862ba8ddb091e106a213c427113921d612382db05791f9e1d6835b07e11f2e1b393548c0f0f8c8c845eda2fa376a20ed47124520a641944377898659f49dc401186ee27544d68875002217b43b389788023107400889208bdb1f2c3f3441b8762181a20cc5570abe171a06cc6810511004600889dd01b200441bb85ed13a9036620c80d9096a033c05a841b0962169c2c58d55129e27944c0914323c926861e9898da8d635c2473c79d11cd17ce1ea85f2925b0d8c8d449138b1e4ee2473c3d12215004600882e785ce1ed4457c3bb2c4121de0528284907f03f40da46c9876e401a2f9c363263917b620e88768bcb0f4c6b845db9c02086411990788bb3329c7c3456b91ce15ac114822d042a418a2b5c913042e563a20bc3d1107d008eb159192803f39147de4019819e0aea008c011003e17cc2f2841b082e348c06c8419241d004600f837701b2179420c80230022106c4d688750ad60bac00c879b1b3e1bf43b0876d040a5c440988d872a6a150200cc56b06ee27542ec80d90bda006420d89e5125a176c2ba8efb129e02d4b67456b9a56007a109c3bd1dd5007e2f985e50d120ddc4ea801f0ad60364109456b99fa268a00fc0d90bda179400f97350cb2084e3da856a803f17cc2f286890d92036420c841722024484876911b0896007c4578c732139007e2f280230032004400f82df0426081483946c98cc603644c686c90f6a1bea4c6c2eb0d9125b612f82592139243e3329384915f03642f985e528a5215e0008d5290ab0e94457456b85d61bea1bbc85501b30ddc4ea80d90f66166c1bb89d50ad61b8e2c085c68ad70ddc4ea856b0afe036442b86e3247515ae2b5837713aa324429c957b082e24b44dc890f138634d44d649318eaa1bfa493d009202a087c71d4913a09a086c84147bf81be00122b5c37713aa14fc648447589a2041423a883c86ef03641bb89270b1e244c2b5896d0f7e0bac6c8879b121e24c44968d8f27022632206c7b5081925b6346892712260ddc6c88d7907a6331a2b5c0d906ee17646c8856b12421e6c6cf456b8bb603643538913124e163c346967d282215ac3c449418f42558a498c79b12370ef4b10491386ee333c4dc47e3a99e5c823dfc5d91241175e80e90450442404a2d7c9b124490dde69580d90bb20ddc490879b0b5e0064008841b082e26b443a89e5125a163c2ba8d9f121e01ec03987bf0b6639d43708761113a56642508e8f0ff6270c04284e503650dde2d780d90836105c1bb8db90b0e5adc24f86e30dca428488f822d19023de21bbc5af01b21764346841b082e27942c7892d0aea35e42db837707a622744a787fb036e06d4042849f0aa2160c8a88cb28b5f106c20b87e3093a5adc25085af25e6175c06c85d912621a3420c85db257a244c481c0b526f5175e042856f01b2176434685db0bad217e065885e8b5f03642ec89e5082e1f8c97985af0f361284042841b2d6e03642ec868d12360bac49685db1205249e06c85d913c924864f2891b8f422682483c08501d11f8e06c86e10fc626b2481c5750bae27944b6894f07a61e841db89a1036e1fe48a29141039a1e2c09e872707aa0dac6c545d793ca253ca0888e912da1fec6e040d981b2175c4a04669890211fc75845d78cd2036464985d71206249c49084bf1235175e2eb88569207324406c8669120e14fc6498419082e26b425f8539120655ec78684491e1d241e4d989a70a7214fc4838c93082e26f4abd8d35820a34d22ebc5f30bca198c340857f004e175a334cdbd0cd20364008841b082e007c6e28c931b6e05340594dc9879655226dec6690be617943414db78be61794341877d0b3a36dc2bf86c91fbd36de2f985e50d06106c20b915f094a34c4364c9dd12da19944dc466981b225046de8c91082e36dc2f985ed0bca1a043348fdf0d9219647ee4dc787920fca6decdbd1b8b275420e80d89b7b03642ce841b083212cc20b8db71b7a26cc2f985e5082e1a046dfcfc11d563f7a6dec0db1b7a269a6dbc0a92319348e341849c81b303642f685f30d6a179420c841b082e033c95e849f093a02a434145cd8f3a348a06cc5ed0be61ad420c841b01b2166c2e648af80020a1a06cc9d51b2222bc2f685f30d6a0364346894f13ca348e1e9832899fb130c25e89b2939b515c87d4837876e20da06cc419083616a406c84b292eb0ef42014941883a275244bc1791e091076acd841d28951a162ba8d8e8cd75c848a38db4883b253c335841d0d0a243c0a289cc8d0b1644b0394c50b4e19ac0118019083a05bc3cd873b07c21df434291451136225c67e94e70b69225e3cd876b0b6a0d3c2b7839f22bd1a162c885bb039a0f3c4ba441d883a106439d85a30a561a143b3879b0efa225c2b7813d1281225e20c841722be225c4d649418832106c2598979016a09a44a049798fc6106420b8fc11f9a112c7ee49238aea0ec487b48b3a4a2578a335cc911b6e176420c84170a7a566c491866b129236444a789cd134227744d688b30f460f2c7df8fcb29d6142c3a88fc88cd7248c29e85ad0cd5) (q (ReplayFast.packedGroup 6 0x840f595a502dd38c671893c91b4226244858929020642844df4e319b42003c01094010a7204dc67d89b51312368448585e7001e10dc4df81071e1a10844d4498783ca3894702922d1c6213944c35177a2ee27828dbc1e703ca44628c9c5ef0bce196288cd1192b6e3e4410c8f7ca323079c0f592889b43262429f800f0042477c2be8581137e04e46d08928a31716649e051778f3e27624a8c3cb079a2542850c90b12522624af187fd0fe642846b489a89bd316540a28de89e5745dc8c58f3108ae3caa8c5c44d08a23cb28bbce0b1c1211247065165932210844c7516182be49e28afc829292d45461da9624a29b168cb1d5143801e00840f581e5065e0cb43908132a1ff079c00b802103d643fa89ec1e703d61d041a650958f360a1a839d0732129442eb068842a1ff0d2cb2a834ca1c343147bf82591f4d431612f825d1ee14286485898906b6267284ac1e703ca41d67b98f8b042a3e6a839c1e703ca5a0c7c44deb996a46da3a2c7451bd5418e032806d25790af615e8cc3056d413ea4f81cca08735cc8cd952aa02f0bdc9e950098b221a1279ec2f706ca0cc2782c59f1b513ba61e482c7204d3b6e3d48ecf8a661722762c59107ea123c6de4ebf828a53aa755c0cd20593a3e34684b49cff1eec7d64e678842117a728d2e91085072609e81c8802302fc0084df1877a16049a78df107ed392e2d48e45a296559c6724e238b1a36f26fdc01b002a363a6fcc48f0b6937de2ba8dda9be3435c6ea930e9bbf0d6c6f449c38f421f9a3d8c7a11bbd1e5612382b722d2270c14246958b3a1ec41ed8794817b02f434a4cd58762335420d47f583021fd41f84def827a45142dd4deb8b461e426f4c3cb1bcf56c40e64de58b024dc2275c4eb0369377e1e68d4e9bbb1604a0748858af204344424dd9828a406a140c6af0d5217ea138c27105020ea26ebc6810d0609f43844db18e82057cab546538c56180c2258652898b113c2628db1253d375603f803d0021374e8a58dd18716070a65bc5e906ce0bdc2f585df196d373e8f096a90941373639d91e29b97197432085fa9b8b12841048f789b7b15c42da4db98b2e36e2068c0d107be45b26dcc3d3228a45048f28789016a1a34a374db789a2163428743a187420e4c000832d0e4936a62bf85c69b3f05440ad8b70900b164440285b29b3b1e8ca7548958b4e11bc35484b690b322542858858802300448a6432580220c92415c0111055365600896b49b2300447284d8f80225aea6c5c0112949361e00895709af70044a8a4d778022599a6b2c0112519357e00893e89aa70044a704d4b802253ca38ec0110e39351e00895bc9a6b00449674d2f802258c2695c0112c95348e008963c9a270044aba4d0f80225702356c0110d59342600893909a0f0044a464d0580224a7206ac01101a92c4e0088b1299fb0044a724cf3802254c2672c01124fd32d60088cb499bf00448f34cc38022330a663c01127a132de00894a68d37004434d4caf8022526264bc01128fd0496008812499170044a424c7f8022462a5a8c011276d269600891c892b3004490445fb802217ea012c0110049215e17182ba899b113c26694888ddb00ec03184470a523214219418589ee061475f461f81ba070a2b4c011255e00ec4d24565807610c2143c2870c3e32bc1188d1289e71b0402a42879a5e350414386f309e61d3c30f87670eb6159442b8da9042e35da2b2c00107420e4c19783a50ad20e6c2ab863d01c2204432c828d069e184c28384a516a237c42afcbdb16b619945f844f39a5e35042798767192d13ce30f80011a0a08bc68942879a5e350414387670c3e365400084f3191608a463f44f3800208ac11a8d4a850f34bc30f8d4100020e4c1d082870eb60cba143cd410c3e34bc2af87670eb60e4c2ab8565050e184c01d9037234a14040c18ce324450a1e008839b0726100c3bf8cc700021e041d285690aae1df465b87bb0dda195c32a8287093a256428385fb09e60fdc00e968c996f155c8ef455f9a82187c1cd83930806157c2ab877d19be1d3c65b4cdf8ece3502663c76706061d6c5a880370726155c2b2874f198e060c07a9223026e338c81b84fc998f0e6c1c984030abe155c3be8cb7996e170c3dd4cb78aca157c29292f50ad21b9c2584b51800232dc6a58d5f0626337a4accb5112b2582c6834cb799e60c4418a8ce4909f183c42744f3800213cc6a38cb704be3672427c6ed0d05187e427861f0002342410d8d04909f213c6974ca19a8e086c6b2461f998e350430f8d0f0dd6328230fccc71a1e5bdc30f91b8999708b410a8d7a89e7000466584f31ab9332e12d82591995125e00083a507260a1424b8854998f213c6638d2e999f00041d285690726155c24f9490998f08b4657c0011a09213e3b48d4089e7097465740d1802216042cd80d109e60e6c1c981d7109e45341fb44f3802211a42c081a70b3615b427980ad01aa03dc8b0838b07ed13ce2c081a70946127c279913499670d6c3354ca789aa14b427e41b3820a06ca649c4a309e61c22389c01107ba091c17b915b29fa06b41d18713004a5a14afd4c9188824aaa639c39d071e0cb231cc6390b83170432c426583de09925b8c01101325ab24f2c011013e475a4eecf3d1c4605cc78549d585a20b5c5b849c38022186c66147ef801a1fba4dec9bd1386) (ReplayFast.packedGroup 6 0x4932794c7412bd13b1e79481731cd5123e2dc848f2a9125b64b68ec69a1f0d9c687529d858e4a72724c2c31c913a96752898687431dfc1d04271800209c2659c3ad196506ce2bc81b2a49b057c92652b980024ae2481c2e91205244e3ce8912a2c30db48b04dfb801a37ea496c3d5125933c61b38cf0a5c7113ca4441d18b2e07421d2c39707494b3e00092e2a5671854af9485587262152951c677298d35760008d5c9ac300046b042a187a20a82186c3b3061906e61db81b8a53f0dfcb0244238066108a182c1a30609343e1ee8d0e9a131684684529d879250ca82ad67720a936461e08d909b0f341c6c3528d84ee5baa697c3e11a5d33ce1b38cf2a517536499b528980024c6a6a1c53d1a8549fe9b995768c23183c308525b86e653a267ec36d2c450e961d28cfca4b3321449e81ad0356110c5b88025085647a2928c2ff0e1d48b6af88842a3b30f6c3d591d8a43f46e41a85213834e48361438c848023496c00888c8a413091ca5f4eb1aa5647846b942c186820b026d3cda70b69242e0f581e71215332e17e8151243d240e054952490cb0e2c6ad42b79206219415b496f83d207ac3be83db0751219616183bb10ca25963da9620856f0adc4a5c99d059625f215bc2b7120524ce1f283a8856f0b0c665894b277e0adc4f04877878621da15bc2c3056d240e16181df12ba0b5c165896512a6332c4c4893312de0ade1ee82b685733ac46da42b783ce07a415c82b70d1a240a773d1e50532504214bc1e71f3207947c38297053a3eb477380df043238d28ffc6db133947de1ed920ca2ef45dc4ce48658bea179c0f481e5050a2194b714f958bea17bc0f38f990f1e3e528f9d2e5244d175e0f385d723e6416c10d90aea3e708541169078a3cf079c0f2876923d539260f381e5124e08541158e48a1c312fc68e484d859e2134a0a50c587620434a78498983ce07a44c450a183ce07947518ea0a0970ec4a784f81879a1e84b85439b871607a40f2839b051a03844df4d0183ce07947ca8f8104363fca1cdc27d1a0217d42f7878f07360e642f384b5259603943768dd6a0770db4af7502d876215ec0da4e318d1e54726cad02d0bde005c07284b5088e003c00b815900f5340606f89bf83ce07944df49c9a09650424dfd1190ed250a24c4c3e51a01242eb2e836d069905ae71889290762079c6ca8575137e2624af187fb108a22746c689c902d658941f8890b06ae4582718c6db13a238c43cd8929109e1e8c4e489bf1312276481d8cf9129540eeaf187f9228a079c0f597210b76242c09e836d2d5538c63cd8d95109e1e8c39c920113b136564e886db9b2a40ec36d83e91c62450c1c5913c82d70f2c1e6894b02d627826cac3e906ce38c2653c5f50bde179c2fc857d1b2a329a81dc6db07d2079c718837322c13a963d4859d0a7e40ec9ff8ea4a07f1ea43cb503b801e00840f2853f0a7204cc6e64ea5a286003c01081eb03ca14e43b294b4866b0cd43b2832c9b9b1d643a68332910b134444246db8db625463d48dcc8db7254436d835f12151b6e4a8892903ca0fa4718952b0a7e0d5c1d881e703d627244f089bf0b260f342bc937f129640fc75286db07160d2c09e901a8db70f341f48e31076207ac0f2832f065a1d2407e81b50ff245148a081cf0f1602d434686da9d4b079c0f581e5207525464948ea526fe25440f283e91c6254ac1b983b1139227844df894b0b2615e481f90a1027a07941b9853f03ce3eecab496ff0e921722850d04f0f3e50944ec503f8b26079c0f581e50e4e40ee1a8834d027a0e2c0e6832d100e03f4af04ea587d238c40f381eb06ce450c1c5834b0042005c0b783e91c62450c1df896912520fa4718903b22860efc007801d1d4a02cc753503b811e3a944da4f1b83ce0d9c85083509e0b1674a184eb1908645148a08d0a918f03344634ea58b3e003c01081e50afe3c142e1876b0a721d74b764e078ff648926ccd0e11d624314750825b1d4935f616383ec9aaf0ec49ce95849a174794ae4941082d70f7c0f381eb02d635f2680c6a50571332e0f381e907c640ea650c58f0f11213e3d089e08813079c0f2901d207e421a149d141106a0a4c3c441df87aa077a1fec597082d077e1fe83930812213c1fe876903bd213e1fe83930805077e0f381e503be32846cc41df83ce07940ef8ccb1aad1f06703896887fb1f041fe800f002e01ea1fecf1b109e0ff49c6484f92d2213c0f481eb07520794680825b1a15478e0078021031a04c278dc40b0f6a07940f391930ad5381e4ec866513691f063e091e3077a0ee4703938d131224a4081890a9c0f003c010938d026225a40f381e5131207bc78e8f1b043e381a8f1c4090f83079c0f481eb03ca478c3e083a8a3c70ff40f381e5285141360f381e52d7140ee06582b69f1301cc7034e57a01a088481d45d783ce07942eb4e1f9cae0864826484f83ce003c00b884f1c3e3e24839821906ea388603d8e209c3f079c0078017042a08a41158e1f1f160dd403d484f83ca079c8f585f5001e005c7b78f7f1ee2087c4278e1d271a01ea8ebc1e703ca50a40f281e722321db47bd81e703ca44643b68f8f043238aa6d0c57f2475261e71887b727de38c46d091c9130e242a8e4c7b7135314e42e449878042003c09885e70bf21c944d485e7001e005c039807b234a261a850c1e7002e))) (q (ReplayFast.packedGroup 6 0x69c1de896e851f04f4ad3427f9aba35fc10b8dae8473079c0f28f7f1f263b8c10d829d1fe21ba47fc422da28a4504aea822ba7561e1a110c84f133907760f381e5124e392470f40558e3a01520c9c52f0e82492a0a0d1e101a7010c281409389aa14bc2d084412abd01764dc87691f5a38d410f8f9880ab161463f9148808f1ecc9b8403381e2014c3de403180a601f43e2402b80563f240198ff5006211547f14031806238cc7f180331fea08cc7c282271f2e08e47d580470d821b2c7ff8ffb00ba0024a01404781a63f5c0198ff504723eac023802b1f9200b430180550ca63acc458809322fe18d47fd40d380663fd411d8fbb04723eac02382331f0a089c7cb802b1f92180c69d8d3d00de4a9c02e827f1ffe13cc759409380663fd41198c811f09011e01984b91fe900c60188fd7008e3e5c0198ff500563f240698f85045a024c7d540d380623f5c0238f9700c200cc7fa803901a617447d540d380663fd40158fc901274c0407080df1ffe3acc7728fe30d8232ea018c0471f2e01840198ff500623eac7f6822d0b9e00e47c24031808e3e5c0188fec809b0bf4a0f404b806e141c01280f70a4900c607091b901a60aa41488649051e3b94460806103ce00cc7fa92b50a363c647a580f100a600c47dd8cc905fa009401c82311f0900c60708eb300fa00ac7e48031081e34ec9448f8503ba1f12023c0331fea011c7c28039044a3eec0258fd700c601ec0c98fec809700ac7e480471f0a00cc7fa82211f5632a47fd804b1d660c6c42891ed01be08aa025c0331fea03841108faa808f00cc10d8ff48067011c7cb80331f0a4e3c10b8fba80673fb43b6804b1c663fb49888f4b01263c64078802b1f9200cc0268fbb02ea10ec9c24093809638cc7f69311008e4c8c1a84091a5664d1c30a81e525ea18ec32c95731b0d01367f6804b1c6601347c2803901223f5c031863b2e5601ea048c02b1f9211247f1404d8eda3eec02382171f2d012e9dd8605008f024c7198fe3009a3eec023831d1e3200ac7e480931c663f8c22b804d1f7608bc7c2847f006649a467b8ee51d66012c03e848100ea1f648bf87df084a02442e98422809b024c71983411e9601340158fc908ae11fc18e8f19006601d43ec917f028213d223fc0931c660c7478c817902e63eec1a08f4a812700ac7e4831d1e3200cc69d92cf1f0a11fc75984c71dca01f47f184810c163eac9808fff0c1a024c12f86268c1b120430687e1117a44b4313c8111ff5182e16180e8898f018406791b288ff036c772803500c20c747f184c708fe3f5c97a807b06da49ea23fc0611fda4c5403d8d3b259e3e1418e8f191f76066423f9384898f018469c81891fd911fe0158fc908920504428822923da3eac31893011ffd0c7618e84c71c650c767f1802b1f9200b422b831d1e9601343138f8526464cd47dd900302ee182c03a87d922fe109423f84811ff632047594627845e4eea18ec63d06820c74a7a44f58ec6400a18ecfbb1a7634f411782351f0a3eac02192e126ee0aa418e9156898f4ad47f64047846a3eaa015c02b008e3fd49428fec840b184c022843280bb08e446f8faa808f00ac0238fbb00ba3e14119821b1c66131c7cb405d8c4231ea023c02b008a08ec11882251c663e147cb933b0c424c9c0938206805700ac7fa805d1f563fb40238fbb047608c41128e331f0a3e5c01d9249267618849938205040e09cc9c444b98c5612e47eb404780ba3eac69d8d3d09ea3e5c3138f85008e188498b93188c4f13d47cb8fed0c4e38cc01582331fe9189e01d8193255913d60158ff522ce011c02e8fab28061884102802b1fea089c71991f52052466a25cc62d0c4e3e5c7ff806f11bd08ae7f192e31dc901760158ff509ea3e14023822b09723b9402e85d19fda173e11b866c845708ac71944b989723e1427ac02b045a3fd225cc0b5058612e4074422b805608e47fa402b9a7634f40158fab09ea3f5c6448e3327ca34f469d8c891c6601bc9f4822b1f0913d627a802b1f56184c35d86370fd600ec81b91a508e6138c32d8f97042a3e149a392b30cb2378412983030e421adc7fd90030ba2173c45c88cc8cb740dc01d865a8fd713d401580ea8d7713d4448465b992a03a403081e700f60db46cf8198805713d43098d3b1a7a00ac7198c8925d900ae78c84f51fda3f8c772802b0cb63f5c22892f10c261db432c8fbb0dd24e4442d8ffe8cb734ec31d876d1f76088c1178f971f0a01bc945460584463e5a27acf1909ea019402e80671e9638cc7cb817301e200ac9db8f85043e3eac7f6800926ee0c0c970825328063fec92b8767264e466c9479003200a138c2398fff0c0a1aec087926d11721faa27ad3d11f0a011c7f69327233613d4801865b1f5634ec95c8f97043a087c719866da62a3eea32dc47309c6500c94792e10ece4ddc7fd8fff04a6401418186050cb61aec33688cf11754fa602391ab2066321499353e5843e3e5a9e8d3b71f2e033ca0653bba71e3eea9dbc2151f56037c10c8e32a72305e47f692851e314e3e3b68feca70b1d84801528980c200e4944537b89ae23429a1c2dd22d137460ea81d30aa237420a5c0f102ea052a99dc03925590ce61a0833901f54a3e31b8615251d4cde0d58b5107454c863d08a2ca6374894987d17d1b194c1692984a0a5f30ec48e9524d8b46) (q (ReplayFast.packedGroup 6 0x352a2ebc00f0e3917560078d468ba7003c69a45d1801e34ba281c00f1a5513ce0078d228937003c6894495801e343a21ec00f0d5910ee0078d08884b003c6834409801e341206ac00f01a90e6e0078cf2863b003c67242b7801e32d2154c00f19bd08860078cc6842b003c34d41eb801e32ba0f4c00f2935079e0078c96824b003c09241e5801e322a0efc00f18fd07760078b5082d7003c4d24133801e1c1a012c00f0bf50086012800f82d6003c8f3816b026600848394133a32205ac0f381e50ad61d3c0074021801e1e6c0b582b71296094c0ef401d8aa2075a00bc35f2d79003e0b5800f115e077a007c1e703ca00840078017003a08741149012803b079c0f2902b042a41a200bc01702d6079c0f2800f0ad6008400e813311fa126c4c781dd00e608741148e368267003c00b816b03ce07942b59425232500760b581e703ca0fac83a40178042267416882cb056e07ac4be400f933a04cc010816b03ce079416882b703d6261c36d800f092a47aa007c00f03d2005c00e877d07ca357a0f5c16b08760882099c94b00430aa4281831d03d605ac0f3801703ca13cc18e842503d605ac0f3800f002e00840f287630eda49dcabe82210b3210f465388b702650c7621281eb02d6179c0f3800f03ca10242b585d104421664299843d0866126c2ea839b227a0e2c6f2831c8737261c1cd812722ca264a2e8c16b03ce07942b584250bde179ca1b865889e749dc71c4425884a07ac0b581e7002e00840f282a90ba205bc2e98987044213cc20445d382d6079c0f283671e3615acab4874b2dfd1746154850382d6079c0f2836d081215ac110853f209a126e2f785e7001e005c32c942500f510960b585d10812126c0f585d102d6079c0f2856b001e00842cf850326c604cc2128b4c8ba305ac6a48367130e08842e885d689e749dcabe41eb8ba613cc4c38367130e05ac0f381eb03ca15ac196833307161d2c1a645d382d6175c20485d18eda42a22e7c3ad1f01172e1e8914e8877262421d4507913636f2281c39b1339126e1108cf908750aa61f082a8892b08843b685c888ff50fc23f907704323a6a23fc2330436394a212c00f002e00744c387610eda363a1fcc3c119c50e6e4c3942b0db50aa6969873b1a92242a0b5c5f50bce05ac154839b0d060b9423f439b85521b9417582e907f205ac3cd85f50bce1a2424a839b247608821cdc469002e1df42d3879724020c6c25883991bda4a52154c3f902d6179c007850305520bac1cd8221234a0c6c06e92dc87370fe42f3800f08650aa6281816b0876109416f82e5055225a41cd849b13b10e6e0b585030876109416f85ef002e141c95880dd07364764223450787f2179c00785832349140e1fc816b0f36179c00785cb24750fe60b5879b07f20bac28193ef23fd140e1fc82eb02d61e6c279d44b0441131e3348ea887ff0d64b5e43f987fe0fe425080e123ad0fe61ff816b0f3611fc1fc83b9130e512c212449b936a25f441b892888ff1e6c8bb843b0b924fbc75243f982d61e6c2fa85ef03ce079416f82e50f8234c44b786b5084a106491d916b25960fe406f9010884b10944e8443b88fe27421ffc3ff05d20b940b585f50bce131c340847f0afe27421ffc3ff01c2079c0f29495093610ec263c5f50bce375a1ffc5f50bce131c06f83ff0d11131e2fa85e703ce0794341843b8dde4462211c08f29f2521a1ffc5f50bce1c2496586e50d050e6e2fa85ef1b02489a13fd0fb139a447c22c8e928473029c2c385a9019a374a0fcc0a72a6d05ae11c85f50bce079c26385cf01c205ac0fc82e507fe0fec341842325621f04698827f22d507e62e780e1073607e421d439b8472131c2e7816b073610ea25ccdbf0cd217f221dc5cf01be08e417684b9098e05ac07085f50bde179c0f381e50d061eec4c393a70f8209fc21d878f2dfe1d74471443b801e07a400b801d1abe47fa1cdc0df0bea17bc2f385f903d60e6c16d843b0d6a1eecb8d8d8b130d10ee1cd81e703d6553a0b5c5cf01c2037c26382390bde179c0f3800f0bf207ac0f284010ed210ec283877d0972169c27982ed03f245ac6c5827b23c61d7c4c3876b1dbe05ac37692bd2576489c280843682d74bcc281816b0ba107e60f481e5072207e2283c239098e173c06f843b0802141a2e8c999132e13044c84507a3fe1eea21dc4010a0e1df425c84f308760bb2279c3fb09e5173e4df84c68a0f1daca0087ba89e70e6c17644c78472079c0f291931f0e3fdc10d8f98852f07646aa82ec84730b8c4be823903ce07947cc8f87052e086c80086e91fed08e626384f305d60ba417182c303ce079437586f10de64b2cb8d8a33096a141c07092b12142340476f8edd0b9e17442e985db0c0608e414e84831ede097c4b0460392a6409c4bb45db87920f2c49a45d385c6247448a8483047117464ae8917011e26422e7c5ef0bce003c00b8021034e070c0df86ed07164a1c2e788a509fa1d7c87f45cf83ce07ac0c1818d0695141e37991b6898f356c27981e5098e03846ca868d0dd61ba47ca8f8704363fda27ac5db1c02404c113904489e7037c263c1e703ca176437991188973079c0f483e52ad911fe4ce87a313b110ee0d383c322d5088611089d0884b27843ce89d88847155c2ac916a863b450c4c3431b8d465482115d141228a165c11581cc8553) (ReplayFast.packedGroup 6 0x19b43fb888d8f36251a3fbc66d10d61fdc3cd899f0f4225346a489e28cdb13bc435892b0fee22344e0894d0cda267a446c86b082210542c6850f0f9e227c2da857309de24ac3fb888d138225344db887b1191223627789c110d6163420884150a1e24ac44687d513c60f343f3880fa6e6262a3fbc411082a1634287888d0fee203c0d18935039a0e1445e856f125607341e783c7133e4c3407e817d06ae25d416f897e916f077c91f487b818a25da336c3bd07b219b2315c3bd07b218aa435c3e713a513be1f384ef13a5219e01d93ac8a53018cb8385288a1b018c97244ef8a1a15c42c984ef081e1054208886b113622744538887137621fc3ea93e10a1e0e0c1bd84e90e4e04f407e810702ea219c1f4891910de17cc49c486f87b20074986486b8ae2376c4a68d55133d219e4cf87eb8f420fc2286c4ef0a19189e1b3931c8b8b0bac8c3450d87ce105420889d313c625342c6850d1b7a226c443850f027a4972286c79b1a9113be1f384150826068c2ca814509de22343e7880f039a0e1443d857113a50f9e1f385c5132623e44c8899d0a1a24bc2c09179261a021407e89b5081e1054209886e8a1b264c4c8869507b61434313875927d5189e1f3892a8a1b0f9c4c98ddd12550f9e4cb89cb0b8a0f9c4f18595133a15e44c8840f082a104434a87270a1a222443f88b7121a13a4a11810d13150f9e4a685c513c60f9c47c84111f9917164c8899d081e105449285c5034215e44dd887d0c4e266427484e7027a03f4086871121ae334449c4627924a164c3bd899d0b8a15e40d087eb100e26ec3fc899313220f4c6b8862711fe578c9fa89848c4f17141e989250b261dec4ce857903421fac4038d71137621f443381af11f2264420784150822117c4cc896909d201c409e872701fa23d41ba81948b8b264c6d085c5124a23e44c8840f082626dc49591790c4e02144a68489034626ec43545c5924a164c4c98991133a15bc2bb859b1b42171448f862712860f4c4d2853f1201251e9fb892a924b265c4e548f993221edc47c856f247523e64c887b7135623e491d4905827a580247cc905124923d64c8899d11ea04342f988f8924b15fc4db84bf13c62644485d58313b524164858581131e26444cb89050b26165c6aa8946920b1dec4c8899d132e103c20a841310f622042748905027a435c4df8925122255bc0a288f4937f267420a840f08261dec43d888109ce1c4427480fd13220414086956f19a223e2482c991133a265c4cc89252ade041448249bb882a104c3bd8593107926d66d089ba92d310542088968934b05140e688090f9e13ba4cec99123922702158c0fd056126663bd8593117921be2bb848910de13a24cbc533243226424c9c7b71323242c4cf498f8342068c48cc9191aaa244245ec415082222f24c3c98703990f9e46484af07cd25de05f81df19f52586234921509aa06b40d5896102ba110c9c94961824a008421584fe924f10ac010490b92164f642bf89769217242c4bb857f12c1242e493859f1216262629c8056930f473c2874927924e16044b0d44f12c1249e4938239136d25f63a0882a92ef249c4db496f81fa40b24a5c3572785249e4a593a9124e276a4b6c0df033925a63f5933292c324344e589351299252e29c894a92bb10c421780092e0d252e493894b13b5254e98484e89297254c4a587b3081e2534239859f1fca171c7e5919f26623ff42418eb492a7252c3cd853f0a722534371890a929714fc299890d126a272a493c94b0f3e249c2cb877b0796068c20784150822104c4d584bf12a624ac2bd83b1107a1fac421886711d20fcc22e86c32821254e4a9894b08e6249c3cf85810b3649fc4c5944f0b86272c29f8cb31219254e20789ab097e3f024a5c95113c524d62ca84ef239e5c82494c1070fe9249e4a683df1ab6253248ed59b1299245e1d8835b25424de248ac84305ae0fca485c92b1382243420784150c5315e408286292b0923f607e8107272e262a467c6630de9233617b953e918b0bdc1b29412917b1fac444850e8dc7167c37148bb9b72210a45cc10509d122de2ca84ef111a203c0d187eb070a35c2277c4150822051428744ed89da151427748b186860ab43cc48af991e395a448cf211cc5216e1e6877b048a0ebc8af4851a28a4504773484f859e1e8c4914811812616140d388109057024c2d08585034e14bc26a85211023110c143921508de11c400747eb8826105441c47e1875a040c9ce81b08fbf0f0c05293428fb31b7446294108f8b01a48d543538c160d4c04144c79dae25b225cc4b9098d1f062cf85d503ad1ef61d794bc8f1f163c2c88b2a8e971604941471d875e3e02389d2cb0b8d1c1e731822320b51b6e126808284331b6c735821920411b6e10b82231c7d1aee806822f20c11ab61e181c28d37166c954405580aa1a6c4f6810d14611a6e0818107154d01565448a19020a2f2a007c00f00a9012e007804a8cdb003c7254669801e4cda32dc00f24b1004600780108ca7003c6ea4637801e37aa31ac00f1b3d18c60078dca8503003c140462d801e32da315c00f1c89034600780d08c4f003c6f84569801e15a2306c00f0e25182e00789e48c0b003c5b84325801e0c92301c00f105517f6007960a8bf7003c6c845f9801e361a2fac00f1aed17be0078d648bcf003c6a945db801e)))) (q (q (ReplayFast.packedGroup 6 0x4cc43e1913480ff0f0403f42dd85ba482247ec3c9176123e62ba8ac488271e9c209479587b61eac9fe4271a2d20a143ca82ff04e11f063ce8c6680ff16049a783f7007a0f7c3e0807f22d923d63d5938c919b003427048bd86e6541243ec7b71b4121be1e682cf22764ee2435c2cf0792475220ac7ad08274804351873119ce08842fc84118cae1bd20a0c20126820502207c36b2be10e2644d92c4870b369496242d985b20dc4902437d900e23a43c395d50e4e0c9609e85f28023104c4f1959b129a0e24008886b0aea164443788bd0b6a0e1444e94eb0ff604f4192899f06fa24340a293791396262c3a385f286fb00444358575071222f420a853d1a510c96008886b0aea0e2445e837d0b2216d41c288a110d2103c208832523a626ac43e8071046e118243ec01110d615d41c488bd082a0df42c885b5113a1fec0da80fd070a53ac09e832502ea24341ab9612882b00444358575071222f41be8591070a21f48e9841505a225aa20ac01110d615d41c488bd06fa16442da889d0ff606d407e89c1119a262c43f8415081e139c3889007121a0efc79e487d802221ac2ba8389117a16442da889d0ff60df44e0887f082a103c2738711119a262c0da80fd19a2267a437c41313c5153e3909388882721ac2c78389002215d420a84130ef606847604389aa0e0e244f1449b8e4233421c4c86b09362704437879b0f3a276c3f4854f100600440d08413082a21ac2ba877b0b1e20ec486922513160ee41b887210e1625fc1e893c512d60edc12281b5291e0e2224dc01110d615d40d08415082623d43bd858f107a21f447c890d020a126a47cc86b11ea1e744ed87e910dd23d6a8389e28a9f0044435857503421054209877b0b1e153a437c86f133d23ae3b8865724a2009246cc5d70ee2195cafb802490df1e6c435944b10dd233643580112bc604343fe88810935188629e83731ae654ac39086210ee60adc821869725464782399c73d0e66009245ac0850cc64ac2446c4d52ca11fde3a085f28cdb0dac46c462b81aa452a301c5310b0625821f3c3c3014a07121ecd4650d4102b604d80ad00410e0e415881128be148a0acc11f20ba501c305815d00ee065a008c011139624ac0ac83e710d6163c3bd81a7070625341ec89b7111a1dec45e920d0ae227021ecc3e710d61dec2b9888d11790e0e20785a507b2180c3158c8703ae03f44e086530cda45ec3e18d1482b305641f3886b0b1e1dec495899f121a1e8445a89b70ae60e0c3fb8325129a262c1ab88cc916b1e842c788b52426270245ac58711fa22d224dc40f082a15c4274415990d60f9c0ac879d11d6267c3f489da82b323ac1f3886b125600444e588f5023a044447c894d02b2126a47cc8f5024203f42c7877b034619b44e048f58b1e1dec20a8413133e4bdc986894d0ade161c0d189b7107222742d884bd135523ae1f3886b0f42163c3bd892b0022272c47588f5138215c41c18325129a0d5ca9748f58a6248f4a179373231e3c4c7f7820913163dec3af830f1f6923ae3d0858f01fa04844e088b5881e10542b888b51b79180e2d2840f0822321c1ec843f00fe075c30180411f86146c7df488987b61ebc2e243e7925600444f183e7111122f620a8413034616447604889939647644cf43e7939650dc4ed873907ce274c3d1891d0b2220ac94c89c112fe15c4167838306fa48a243dc0cd05d235ba0b1c4dd02c6045c98341ad990a196c0d681ab1a2e03244934185819e196a00ec0cf1f050046495801d002204846ba918f287614241b68865032a036c0c2486582a2056c305418592d6262c8188db2802300740088185023a04441bd894c901f03546e84185929a203c04f80950309203e43281bc830b174c7554011803a004420784150822104c0d1859510d621ec0c289c1136e203c21f8085117a143c4cc888913c621b424484c1121522f621f813d04260da40708194901f03f4336877b1292278a0c2c011003a21ac43d85950346103c407896b078602940de89c101fa04740c2866c90f715c42b989ae901f0044435859510f6226c4cf8ddb0b6a278c1f0880e90f716540d18415082620f443d840f1a3232ac9978d032cee097c699487b881e027c0c2c4311a31004600e83e70b0e365c9f380a722aa070c67d953d071a0e2c4e9818500210dee06a94728023163407e840f082a10444a689c1133e00442b884e913c621bc43e877b06f6221c393850f027a0db41a741858b1a03f4284840f0822068c4e0866d1a32347c694818503223ab2407c79b0f461e5c4ed466d881e1054209857112a5007600e890c89df0ef4b1b4353818a0f7c2c281d3229605842ae860b06a622da062c0c528d90e0e20a841303463b021bdc58d082a10449f089690f9e0e0c475401d8cda051400e891107be53da192c415082616d4192889b06fa0dec41e401d90d619b42778145003a22f409e880f1d562512407c145027a203c4a6925d10dd203e0a2894d0b1a203c3fb8573027a0f7c0e9887b136d22f609e8eab127521be3d089e28fef0eb41ad8325882a104c6d38383070a3b0200ec3bd028a04f400e83f70b0a21bc4a2401d827a051419283bd025600f44a281c307b20072192c13d028a0c94985894c864b04f43fb83251eea25123fbc13d002a01a403387f7198204da3fbc40f08223efc27b8fce8cdb) (q (ReplayFast.packedGroup 6 0x2c0c6048137153103cea3b878d28ba00a428485b711362274450914510d203cc3bd83d11af2353434686930e4e35fc0d18b512baa02d409e813f255610e435084631072301c5fe87030e5a2354269842100e6117a079c78d184100a63c69477005234241e489f90b2259d42db80b51136229c8a287d5039a169409e8a55141a239c4288a510b9e248c50f89ef025a27641fb40298f1a51dca2e8a2511f628bc4f985a10ae61dec1e88d791a9a068c2db8b510d1a1a44349889b113a228405a80b9016e45144368869146612d43508a23039a4ba421c8463107203cc381852f144e1084243848908be117401485ff12851e363c68d8b0b220f2c5e58cf30b6e226c45391450faa073409e8a130fce33c45c64bcb9b161e345e58a3f0e723654b50882b2cd536561e585910b6e226c45391450faa07343f38d91827a33c45ed4bcb8f1a362c5e585910ae6363e6c385b697970f2c2c885730b6e226c8a281cd027a50dc6788a511796287a6c5d47715e21e34a3b89f90b72361e45387d5101d1e363c68b9c9b0304f4678478dacfe51dc58583cf0b2216dc44d9145039a301c09e85910b6e227443f8a2d17fa453467892d30b462f1c6078107084213a426787070f1a49e23f6c7ed000d35fea3b8b0a81a70284144919b01a53346ab98cd0947715cc2b88a3a993f041482549bb858e282a0f3c57303cd203e16594a88b4b0f2416395b283cf023c64f41d5820a2f020b1c5a502c6203c04f809501aa079c0ea480f8b4a058c094880f03ce03544dd4129878204a40de49bba2960e5c4dd8dd29aef55cc38f80249aeb486c3184d73ad16335c91b4d6fa4fa06da6b2c7530ed6149a639cf7304123eba007c093001d1c1e3a9876b0a491ad601c803718e6552a10fc6b5210e41a410f8e728d6b1c1c11a86b49abf16848dc8343068214aa6a9c5a10126354a21bc03b086d1e362d091b92a3e190ca7a878c996f15cc65b4d2b986634ac8de4d5d8d1e32c26a9d4f50325352e3c095c49a93130c5a84d479c6a3ef41118f989a7b1dfc11088548f1b168c3c6852a9a77183caf640fb873a03ec4ac4d3591ba5a3a699c6c31fc108de11b823b1cb934be98095969a57190c9554d058492020a681c03b006e13fa301c5a10c0501360b2804c96e3168425a84b324ca11bc31f9206915f22bc80c90530436428a35dcb7120a208d468242199a06086435d4d298b5a597c61d45c18e7a1702691d5811a460894aab4d239efa085c7c84d019a02317268fd2331c5521862ef886089cb3c4c7f584e51f85345e90d91629a2b427c689911b0d864482689c6bf0d9a4472687d35d0511197e32f86a09a1315cc51f40b18b0e02c4a9c8d07a75a1c22682c21d1c99340e10c8e4e9a031e7462f4725a436493c392933f0ee11ad610e8e548c370a2c30d828481571354055424ba49e1ad44ed824a99f3083c0b6927899e715cc5d34ce5967e239c59d4cdfa3721d9c31e94f524e9335e1da8aa0916715d44594cd18c3a0e0a664ccc90f46397a3a2c6af0e893326610879d183d331e297888c9977135429787e4996f13044734cb58dfa1bec32a8220995f0bdc3a083dd06ce267498e83312bae4772655c553296132a62128441255126fe38f86570ef11876217861d20a91c8e39189be994f1354290806d2495325e6a08d3f190921664898b3e8c6718cc42c4c958aea2a82647c5750ae22a6a5e4cc111792578c5514c8b97ea317caf18ace9913163cb994c87a28a4504337d1e50cde504204ec15302ba17e44ac809c885b10b4643844b19ad321e7e884591c4d10b67df8fc508a63892057c9db015e12bc25092a3085a009263fc1ab2b6931ee022813897970eb4435424b84960a2a499c77d048e24ca553caa71d5d2dc6734905f043e41fa5a8c5912ce52d3695d852a954f069c2c380b1146311a46494a1980e206024f6c16d02ca00824f1c9e3285d27962a992fa8cc3198401249e3a74a48f24f0c39d29390d5617b835493b719fc33b802484e74e5413949c3879a270a4ecc3c3234641524e9c75d0ed60cc24e8c7490ea60cc24e6c0012ab5272e94a85229383110439e8526937f10a4b7d49bb8aaa020a4d6c4db0e1d26760af89ac9023135440885228bf305744ce43f7aae60e0c39e869f19210e0e11085f90cae5b8209bc52f09aa0e0a055c3c30aa6137435683f7015604da4dbc35b1b4d26d62b88573163526be26a85831a8526ae2218526934b12f48e8499f8d4a470a4cec1530041266659f89978f3a2cea4c9ca550f3a29424c8d1c71225263e10a86fa931745141d6835b29752616107916e90e3005422341a5834a0bc442d448b8ae610842d98871091525fe15b94808617222c1d683c9048a0c2cb2341f783ea07dc4a14337866e001a4bbc36725fd25ae64d8c4892d30ed40db49618bc649ca4a6c68f0fb1251e29d805691fb0f3447e49458786585a4a1c7c9111d09ce92984a484d709ac13983a881ef03dc8d3493b8cca4a7249cd189175d24d63bf91b0925f03ec010492b879a0f2c59948cda3e651ba019c8cd2349004600880328063004401840078022001a447c011111d177600885dc8f9300443e4492784921752492c3cb07922baa48fc7c50df9247627888d0897312e46df4919820604145ee4911a59648ea486c71b0e3e1092485c77f087924061f0903e91ff) (ReplayFast.packedGroup 6 0x3c0f389ef05d630f41c18a0d290e28dc587c7fb097a4ada1c1ca430b1e1e6c1c18a1f161e28da0f3c00f00b20f441738c890b1e1e6c1758c9114d62b8458b8b29097a079a648c3d50e820dac9c08965071a0d3c09e95d5100a201c25e87fb155630bcaf18bd09913003c02c8c3d8f3630b62d082eb0a5e0f543a0836b12ca1ddc653838d23660d32587c4bd11650e0eab9861d196a1a7c1c148db9b7a45f4364405980b2236c5d34b0187760b94ac648db801e476446d805918a5236e46d8059189e244c477884113e716e44ecc4c3185525568ec8c5291b7003cac1805911b6314a482c36b2c421d0448248db801e355446d96812cd604dcb5048db801e355402c8b23001e1ed4175872a90c726fc212472b8b1e16d42b1889a80b3218c02c800f05d61cac3da82c51f59016602c84bd17451cae395886390720162395c00f00b212f41738b6c8b5f1d041b5921f24e901662d7800f00b2355457845af801e01648ec8bbd0ae616442db889b07a6003c1b589f28ac70f541b59621071a4d5222fd1d91aaa2cfa202c56313f5016600791d90e8251dc202845f00b2003c3a0836b07aa15cc4aa813d069e0e342034059801e1d04a3b840523b2016422fc57319c90166007874128ee10141b583d50b7247642b98509079e25545a8813d0be649e41a7838d13b20b943438cdf237200ac93a852f0eba16bc8cb845f0e56236c43180591f623f4c7ea8f770622157a2d7d1b9016a15cc2d78c3f1a56002403084310859276600783d50e820dac2b98955027a0d3c1c6958c8b5f239c5f88a510b5e2b2a202c36b07aa15cc3da82eb27021714202838d069e04f44aa89d893e708ac8dc81688c87190ca7a49f186ae05fa4ecc9f9139b2bf42d78a6a91ab199450648118cca2b822b1ca6d0b5e2bfa276c4bd098230f222fc16911350a3e571948714d905a68a091450b422c04aea87870ac60a3a0b1cadf290e29a2079c3d113e100a688a909905323c02007c8d508be003c3d187a11912313a007c9f308be2354014800f185a058cb3580f32d01058e6298ddb114e1f544078ba6801f27cc143800f2cd6058a007c1a70b0a20444e68d4b02d211c4007416391aa27cc0148c53185a117c2768ddb114e1f543f3816317b500a64f9802908be2354616959b11f650dc39c8aa5105659ac4ec835b1b2253aa4ecc9d9189d2a9659084c3161d27ce22f88d513e62a943d08c89a86e314a552c45f11aa173cb508c2d154a13b4a3b835f1911109e0ba842699130fc442588411bb62c942c88da6954b50dc4f9c45f11aa27cc508c7a3189d27ce22f88d5005251dc47d8aa5142227cc50a4aa588be2354a3b88fb185a5a840148aa522a230ac2618bd9164231466c094ea954b2acc2618aa4985b235451f4c298dce345a408c52f10211fae1e687ea90df1e7c437484d8f3e21323f0c35b0fc122c61f288b091ab11cc46a4c23a49e35d25e5c6d31a2527360d39648864f0c9c4e649e1877e2782310c7a70c412ea63bf937a92431e844904ba5999247325d0c3ad19ad1e561dc87948c5b0f743164b4d8796413a512c3cb1b3918361df860c942b30b42618c5094232e842618ba493e7163c4f984c31642279c55949f398522a941d8886e93cf15d41d8841c93b3130c5d08b0f18460b3c76248fb87920f2c57448d58052130425e845f11aa1e8461d9437187d23de421880e91ab00a422f883910da235425e8ba311d715cc6c38dda91ab50dc467c4bd187d21b625e8a36907313043c6c4bd18751c0e1e483cd07962bca34cc3c907962bba2ffc0c3019217ea2fac89b114e21449ab45cf87622ad2276c3c9079a2ea2269c5750762369a243c59108c722742da445f980e00a422ec4bd17f9064e2d08b4c805300a40c9845d0f421e8c5de9437177111765ce8193805251dc0c987a108ba314c59f8a550f4216842c8857319920f2440285b3027a226c44e88a1113e4514436887f10d21fcc3a081cf016a117cb0c8c5e88bf04f43a08c3f0b421e6c210845f0e22118c2438bf506b6133e0838d68832700a4a3b8a2d2cfe134ca2e8c0716160f3c40285b3027a226c44e88a1113e4514436887f10d21fcc0e780b50b42064c66485a1027a1e6c607874117fa108422f871108c61a6434f8487178e041c27484cf11d60d5c6b4445f827a139c27684cf02e614ac21c845e890f1d04ab98367084a195c3b844638e821a845198c9107b2118c23788eb090e1db446744d3805211763cd92d28297521c5b54029a8ee14243c6802908ba33cc0a58a1315e216441e585b7114e1f543f38bbd171a2e9c0968cf319121c9c4a0868d079616442db889b228a0734b3a813d114e1f544508869016a2eb417b8367263a0e5c2e78b4b075e36d40bb92ab09a62e8a2e7c7270d1a02d4052955325564ecc22185f4829733cc0a58af10b220f2c2db889b113a229c8a287fb0faa07341fb8a82829728540a589f0866f0b5ca54414b8796164450888f713ce15cc2db96751136227445391450ff61f540e691372dca106c0788053029600bc043833688bb2e74014c78d28ee00a42b996812d4259ac079c13718a500a6079802908ba163c6c744d38872399a244c3bf0ff6106cac2913706ae03f49d887211651117607980290f1a51dc59f85911b1d0fde1d8913702ea36d2079c78d28ee03cc2ba85732dba))) (q (ReplayFast.packedGroup 6 0x594a204c601171102ce33282d50165094616a902680b3003c0ec805881670ebc813838119ad016602c80b313f104ae04985d680b3003c02c82510166016409591d910ee10242b985910b6e229c3ea8a2d14a23724506440980b24efc007412b801e267c02cc0b314aa04ac0598993025602cc00780590f3610240074685941a521c4f7405980b24c82095c0b314aa04ac0598877016604ac3ef889b22821e1c39391452baa04f445387d511421f441e98685001e227c49a897713fe1994aa482d30dbe288a4ffca01130227fa49ac8a70faa0f4c5058dad1455227e059812b0fbe226c8ca800e8d0b04ac0598a550d0a21de25e84c114691a163ef889b0d0a003a436c96928c2042407f80308d0b0f5c16f962b048e1644342836b12e91a163428a0c8fbf1644392c5730b6e4b1425e8a348257362c0598a55016621b41e9800f05c616442b985b71a9a226c45387270faa4514aea813d232a25dcaf88a2d246a04aa342c5730b6e2274b4d89ee8c031e845b4446f879a5522095c3570fd502ce007812b0f360afc09586850b5a2e9409580b308de003a038c07101cd11be3cd822108130b8c2d086a727b61bf437d846f0cae1a22138c3c3014a0b6c8b482710d010f6619b8b3a84e30f0c12380a50c3504de1238876825704dc00782710256367c2b9899f0b7212f46ed8b1884e3229c3ea812b066e04ac45387d5026e02cc0078271075e2cec4cf8b3f06be1faa138cb3b15c2088617183dd034e0f0c12380a522d2186c49a8221042a544a095c1371b7d04660958119081104de2c885730b6a04dc1e583d90b2202cc007889b114e45143ea85bb039e1f9c09e80b504ca1d044bb8dad066e2d62132c3dd034e0f0c12380a505b609c443a408d84ca023401841378d0a003c09b94351841152e1e18247014a0b6c9338877272a45a209bc59101661a142b9800f0b6a1d0444d889f228a1fccaea813d026e25dc5fe8bc7181e041c39243d981661a1400783d90b2215cc3a085b50796164444d88a7228a1f542dd81cf0fce04f405a89770a9648dc30043d98b2215cc2da899f18421d0444d9141228a0b8caf895d523ca504409e80b50d1a168451983d90e0e1db437e454b87ba0b8c0d383c3048e02943ef89350c360af21fbc3dd05c6215ca3d820f03bd02ce059868507ed123658587a1167d0fde0078d910f360afc66440b38d0a003c6a083f701663744a1a8d7f091a163c536448d8ae635fc2a5858f15c62cf4147808f0cca13042464dd1913a1fec6d7ca6b290e2b82059c00f1a8236bc171858b019e02ca6d7c00f0d0a35041fb8b0b1afe267c44e88a70ff61f541478a6b1b3b0d7c20d43f78ae6164469c8dd10b6a0f2c44d889d114e45143fd87d50b761f9c09e83f71b3a1d046d792fe9ba316442b985b51542372e44e87fb290e2da26d7c35706ce36d41d78a709a83003c6c88daf1a82367ea1a8b3f0b1e4b1459d4d41801e50d46e58daf1b22003c16d8685114e1f5444e85ad0f762cfc6cf8d41138636cc52d4dcb9b5e36fe3428b0a9b670d9c3064daf8d0a003ca1a85910ae616d43a086269b4b0ec45354d9f8ff615cc9bc96e5010a0e8c1cd8afc8c4f0f7444d889d114e45148ca87fb0faa30841e585bb0fce04f41fb8627152d36761e587e71b2b29c46e48a9281674f6c07480eb08e202ca6c8cd39001d363e1d78a568297052c5514d3985c6033c35380eb01d2515469c4685801e0b7c3428d13877a5632342c00f23b2344c6c5899923b21a14482cacf0f3a2b2a342c2df0b220f5c3cd862523b224146388bf509821a12482c79b0c4a1e745f892250ff2451448295d49a574de4a438b5a9a27476400782df1b16344c59f82df1a2629ac2c78d2a9aff15cc2da4d2b967635fc96282d9113a381c57e4d13a3b2344c56785910ae631c41c292c51712227416c87fb26f22fd2689c3d71b1e34ac1ce859115964b14689889a9b1f0f5c6c7962b073a344a6c7c5910ae61fe444d9379290e4b145f882d91709362e616800e9aff2cec1c28ae09aeb4de4a438ad29a5716442b9962b1a2f226c2da4d1386d64d52679d379290e2d72616c2df07ae51044b2491b8d4e51ec0f3c0e901d602ce01a80b280b30f5c1239438801f003c8ec81e7174e079c02c891b161f2ef43ce8bb89237079c5de800f05d6079c02c879b161e246c5414b0f8b1e003c0f3857305ce2d2c5d18b0f290d079e00791d900b2079c2b9879b001e59ac629879d185a313a672c6651595337ea438b8888bf109437d41e783ce003c4aa800f23b2016422f81e70f3617146388b89106e4fdc5674cd7a90e023cad045c58f36596222fc5c5001e079c22f4c89858a594a2e2c00f03ce01643cd83cf1912164417591d907aa1d041b589650b8a0e341a7813d039a16bc40387fb290e2ab2644d1d905ce2e224cbc5af187d0e0e25e900883cf079c02c879d0706313a392c35d1ad10e0ea3b805903ce28fc00782eb0f362c8c1c195d510121fcc6448c450e4a598c0be472585d6041c9e38bda870704f41ea8741070516be25e880483cf079c02c800f0f3a1e6c2d78d55132d16be61d84bd0b1e16cc44d914507a21e0c40291e5027a02d43a0836b0b5e17cc1a8852f23721c949554c918a3649e20f3c1e7001e01643cd8c3d87aa17120f3c00f1aaa079a1c1c36b2c0225920f3c58f00b2) (q (ReplayFast.packedGroup 6 0x32c47586268c0f598457185a515e50e6e2b986070b1a16d444d88a7228a1f54b908671034e155c1cd872a8aaf02941e195650d5a06f40628557022e2564a5c472b901e2bca338c6070ae616342da889b228a5c84338826501962cfa338c6070ae616342da889b228a5c8445387d50ce25b043f34671acc22bfa303c0a50ce21cac3038beb299631646de88a70faa203c19b8bb1044231a2395c8fd1256032c1324671acc25c9a303c3ad06b615cc6d34405857e2b3c15f808d001e101463585730b1a16d444e87fb057e337a23dc58d08f510162028c6b0ae616342da889b228a5c8423d8b3f03520e6c5de447b9b0e16d2202c47b0ae631ac2c685b5113a1fec39582db11364514b9086710c0e101426089948ce329b49bc8afe880b11ec2b9858d0b6a22743fd872b11364514b9088a70faa101419b867111c9265635388e597e64894566472b971e4894542447b8ae60f2423d858d0b6a229c3ea87e717e911ee5f59151158d0afe04685731bb6229c3ea83cd1b5a0afc23d85730d561616b308ae088f70afc046800f0ae61cac1e68dad16f90f66407833715dd0afe15f82f7011a11ec1df8573001e239435587b11bb61c9c45387d50b0a02941b3950b2aa60f644758d0e87b30efc00083d92972249e4938eee8b0b15cc6ed88a70faa1614475c2c329512396472833718cd23962b9872a88f70afc046800f08f516162b98ddb114e1f541e683290d1a1aac407858488f70bdc2b9847b1bb6229c3ea87b10e4e1aac17488e504420d9caa9880f15e23bbc0b080d50c4d239617485731bb6229c3ea83cd06521a34475858586be106c541860714d511ee2b9847b06be1614395c84b1082376a2c2c41b158a08845d7447b85d20d7c1659540857f02342b9800f057e376c45387d513861aacb308afc857f0afc25e8c34881f0eb416881ef2bb60e1c18b42bf8b1e15cc2db88a70faa270c5f4428f8be624b43f7806b243a570a0b1c87f0ff615cc2688105036651f423d84e8811b058c0468c211aaa003c1de866d18d615cc2c28b3e811b0a3c15f800f2cc215cc207872b0982163c2b98b07132a0f4cabf92c511ce2d44393889b113a2e5c8a2888b232a57545b1813d027e19941698977011a2f0a207cb090d56304a147c163057e35541de800f051e19b4260857311ce103c3558af0881f13042b988e7175d0a3e007857318ce1aac59d4163acc20afc0078163081e30842b997270b6a22743fd88e5167a0a3c26082e526b61012472c5730b6a22743fd805911ca2b3c2b9838526f22fd45de82d9171123965dd8acd05be4de49ad8bf2881f5c9c2b98c69182e2b1c9628385113a2dfc3fd82e526f24d6c5f54163801e5c9c15f8573081e1aac58585730b6a22743fd86ab02c6130447388e48cdb0b7cac6416394d2058c9bc82e526b62bea207d7270ae6103c3368c13160e0e1426092c511ce2d8c44d9195172d103eb938b31139a0b7c63392c5081e226a4e6c573139a0b9463384c1258a239c44e8a7f2d362d1a4e6c57326b6319c26092c511ce227453f9635171523962b986ab15e20b7c9ad89cc914b4dcc607462787be452c45281d2881b1a7c37e42bf801e0afc31382e311ca1034065885f1be622962a880c506a6058430588a501c600dc0df440d881a308420685730e5523962068c148c4f0afc00785632cc2189a44fc5411fdd189e2b98627182a1cae3558b0a8ac70bac18fc3bd12c90afe00782bf063e30b4550431f985a0c7c60a8dcb1b190c7e338831f182a363444d889d228a1fecb5785e502950c7e2b98c151b1a226c44e8563232a308215fc00f063e59842b982bf0cdb2a8c54e86ab14b90afe2b9866d057e15cc53586ab87a63afa336c7b505d615cc532872b158d0c7e0079661063d1976175866c8c4f2c345cf8059182d0c7eb93831f0ae631ac6c6889d0ac6161602c8bbc863f15cc18f8d8d113622748a285e50ac71fec58582eb0f6a0b9c9c08d74863f15cc18f85b489131ddc1a7834d0caa53d218fc89b113a1feca438c1505d61ed4173856315b90afe5428a6d00b30f3c75f400f80b2003c51f413787360e9c6d9400f80b2003c15f800f286a01642448627001e04dc18f454b898616e218fcc5303fe27fc3a0964d063e20acb35835f0b1e369a18fc3cd07962c920ffc74107ba069c1e083670c5a0bdcab9897719f249840128165092a56ac0ff8021065e09341934271849a0e3c2c281c507ee031c0ef4137801e122409b899f23861aac1384137801e122444f82210b5a1eec12380a507860b6c14582710cba17a409b8001034e0f743a0915b075223942a5831f067a32b43b849ff875e0eb45a9448980b2003c24482bf8f360afc31387a118a51226244964d001d1226313800f00b212244ff9435156d27fe21394351649109e1d885750b220f2c2da8da7084e53aa244c48900b22ad2244c627113e364400780590b5a1e0c3dd83cd0aea45443a084890d0e3ff42af83672a6512262ba878305b612246ed495589862fda313c059113e301a244c955079a454444e88a70c4e1f542448af692ab0f741238a99160658acaa387f9041e4de4334839b177d24d61d783b114e9227e00781d900b22554007889f05be344a44fc0591646003c02c8d8b05be1f7cb50858f06d621deaf88d168fbf1e7462746df827e0224018460185a6) (ReplayFast.packedGroup 6 0x11c51f44778a664ea2023ca0d279611dc9b289ef13f2521c3fc914523ca510c05a80470d4e12d4460885688ef3c1452a41c387824e5c08b860b038506e652682510e26167c5168a0d142628fc1e48245058e1d2c52a877b0f664ea44c486e30b8e28dc2998a4313de15bc2108a470342108ca4389370372164c26887f906ae287c41e96cb08ee3f023a5c7ad0e96476c46489ef0d1a02d477094868e27293412887b3145a28345098a3f13f20f2c12282c712a229542cd93ef13de521c49b87f906ae45148f280b505421a3438949ffabc60d6495049cd811e5644a43491b85c6246a4cbd1b9132b02d4747495990a2210a0dcc57b011e06e449b49538af65b92493c0cd01d124863638ff291ab27ac513810d142d120683e907f09023b0a42fd0c11d9a12048684251949a09443db8a51147e596442f425184a22544526487bacc227e2128c25114a2293451f939910bf1a1c46a8a37097e3f7a128ca5510be294451f8a2d13de29341e683b104a2283449089f926ca51dc509887b148d24861e6859710de284c455d195122921ee2c9886e90bf29542e2ca510f3e28b22d5ca11180d13beac28c4482530d74094437983b6541c18e41298b8a4de206ac12901a90c7643d84ef063a076c038800f0e765354a66868d189202fcb3589191136229c41187d5180e16ac42f88c9016a313c1bc8ba690f7076cace84ef89de0bdc18e83c103b6003c39d8cf1194a0d9c035816f243a37ecad5871b09e5158eb9096971ae113be18e81db00e2003c2778c490ac65a04b3f8cb317b51ebe3d78a8b020e2aba3d7c103020a2f5218ed6a1001e01c418e8c491232229c3ea87af189e0cdc60347af83b65354b508563801e01c418e8c491232226c8a2856287b31e9c1ec456396465c84603431dac0e076a170c7af05c21a9418e41db80e2076c62945578aea1aaa0edc55703b659ac05f96a083b7155c03881db0fbe003c624891911364504627891303b22e9a2abc07103b61f7c2c7800f0aae1514b408c4f189205142f2951d10121a3434787cf174e143c21c80cf0969155e03881db0fbe249a0edc07118a601c40ed966b1156155c05f8b228aaf003c0388c490bca4514421937317b6270c2b141db83b601c462941db83b61e8449041db80e2314c49088ab00e2003c43d89531892246445387d50aae076c5b985a5174d254e0388927801e31243558b2290f701c443d8919114e1f544e18bda924322ac03885638ac6301a455c8ab00e22ad4629835f124122ae038865d180d21ee0078071189102361ad83ad07d901c6046879b289601c234bc3af079235f2038c08d00e21e840078c6b0d2e1f06b308b3e8d2f1e842b983cb028a265a038c08d00e21a5c1c185ad2b362e9234ec48108f2254a193c7f9064e1ff234bcd550705189e3cd937c8c0f0ef49b743838c0e0e0a312d231194a190c678461f85be1892303d50701190e0e03883828b8b040cad74383811a1e6c2d68ba527ee023400785af2e4e17144cc85ad174a1e6c1c185d587724df21c1c1450ae60e0c2608acb18e20f4caa88bf0870715cc2d98805113a0f4c1c145c5811a16b42e28ba48b5f1f04635448987b61cec9be836b2c0111d62ed81c488bb1e5c1c592010d46169c25a9133241e0adc32b861f0df901c603894c901190f6617b83e10e7648841b38ccd0d2e1a7446c854109110d4e162959e863b346c4558d9280e3598403841db81960b8c31340bf818a0d4c05f831d116e077c1c6809f0c1617549cf416387a63082038c00f011a01c42b18c15091a30840a285730b5d01c6038808d001e076c6aa8162864f22041934163a8ea2a842048573011e0edc0db87fb113a058a193c1a108e9076e038808d001e076c2048aa1182a1234a4387f9228a179461041db811a1e6c00781db05d631ac9c08327167d0e0e3fd8cf3159d0c9e175857312ca0f541c78acf19e61fe48a28d71079e50e45de41dbae4e1e6c17581db270215cc19385b3097a2c5c2f288070ff634ac5554327913622748a287fb0bca36ba0edc2eb16622b149c08be9070630d2038c071011a0f643038c2080e3003c04683d90c0e3054a3a887b154215cc038816388ba16ca038c071178e22740b18c0f0e420efc0d483df06ce0bdc9d895d7065e5434a85832703d6249a038d22502061ff43f985a9019a0ba41ef81db027a059c0b0817b03ba01c2303c79b1acd0f66007808d0ae60f64173848d184205142d7c3d30b5e2ff21ecc2e718290236007808d2a760f64acd884b108215cc48c895887b30234acd800f011a181c1ec953b0ae6273448c889b228a5c84a628994939b319c5be8dc916612656570892b8b4a2bc2492cb7d0b4a2eba1ecc08d2b36181c0468573001e104c492858d0b6a226c45391450faa5c84a6283d8924b104c9df8925109621044ac4925924a1f9c495895998ce4b142c88b3092572cc444d91450b7604f46788be8923316342da48fd875e130416a90f68d5b2bbc16a8ad08ce30b3c53b43398672182a303c08d2b361ab4303808d298a19c2356c6070d5923ae48c8a8f020e2ae2472c76b0ed2534a395c05916151ab60078c148ce315cc58580591739181eb03808c880b0eec17287ab2c410e6e38187e6857f0ebc1d68b5c811b003c04682bf080a0e6c2b98c6b0b1a16d444d88a7228a1f54b908607167e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47ec1d447018156494c38784b9184d18ce055855d027600ac39d8ffb05b61d8c8dc83410f221d7c3b58e971ed2442489580730e0218ca3c8d23111ba03923b1c0ab0ec51576a62855c8ec738bc7f882271f251d5e036816e8e1f3f7c7f884551f8d1576176813b8aba1bcc055865702764802330ce3b08a2407a2aec0ab0d461e9c37a43a9a37234d425a427b899a3de2137c7a70dea1d8c3ab86550cae1e4c3c88395072e156c2ae870f0cc102ae3be866316a62d1c13d826f04ee009c1f0833d07520ceca2587690b4e288c34682e905b60b0c76f870701562fb2383cc03183212fc5fc40ab8f3600ac0b8835707ea21143fd8a7f0e0e45340558aaf157640b45644a7f87ea21243e88a7f166b2cd46598c60971703242234b81a7f644625a9cb4705d221846568b4705d221845a94b6386ba0d7c5e24b5385b609dc5a991bd00c248ba5a9c2771a45133681184cd203d2d1e34386e524421a1a586c55d03ad2b36ac4834a958f0ec44374ab1959a2b1a557caaf15612b3616b82cb17652b1e5cc82cd18312b0e99784b8955f300c47d8aae957300240984959879625643f34aaf9aae310a54cc57b22a114ae2d085f90a552a3e6058bc52bc62a7a542c2e51dd5299e17481f294cb004498945d380f2174a48dc3dd123528c6ae8819480330b8c353801894330b440434a018412587248dc0cf1235250e40383072c8d199e17e8115273d07d681887be817309141d98cd7139a479433381f5017202dc4a149ff98fe18124e2ca1901d5262e915903101c51b7e06785a10dbd254e1b6823c928b0edca0b44eb8af20bdc75c832f01fa1c4427548b5a1064d4c80a48198f362092120c81904811b7e2348f830ada136c21e4167819636142d48df308d212dc0b391f2861735c41858c6517ca27140e781cd0f3e1b7c3f0488f8856127a2b1cb1f0ac6311a3ebc7d714cd129610493fb09490986aed88b504c115261f791f1079a2eda18cc8430b490c5eab98630861b03c408580308617165cb08425f848a2eaa0d8c7fb1b8206c42a4830a84af20b43fd81b503620c5c18c854904be095c18646b38b4e033c35948338b42029c0d38a308d671acc9374829848a169496d95da8faf0f2c5488ac3131635c20f9c14f00f207ca15ec39d05f60af23e4d22d07e111e61ef955487873de424190248057313460d802b2cc22cda015c02b078631b43c187bb174a11e416d82d71f5911e63c187bb174a59121e1c02b008e31b42cb8783174a11e41e18d9b0f8f0f345da8bed282a44e44c046438192008223cc7830f762e9434396430c850f0e56483b110de2ed214dc0770339001e4198006847f11e423e8546829f356c7558397029e05542e981dd2765022e0d1808a847b057caa641f39d5603340a7815503ba038a051c2d1204d022e1d8879f079a1dec20d88450e5e028a043c3b113fd01d616583b10b2e0f343bd83f30372210c422884912a640b48a291411032021c04595d5039e50443c380f100a60044349869105360a743e480070fae20a4382888f0f8e07cc1ac823f047a193c03a40a38b2e0ec42bd83cd0836028c5a68cd51086022c07891450062073a015c02b1835092606e92ca848714f4a1d812110ca0662015c047049200ac6378c6d277e541c5da82cf0792198c1218ac907620fcc42288490ff61f444a984830b4e288c3468a650db9090e16783c926be0f0c6cd80a50aa22fb40de83ad13020d6407e8843108a208c41683e10e760db4511868d253e0c5c0f6828d0486580c968402b98de31b49df8a012a0e00aa088c3c302d6251405281bd022228d60f1802114170324072402b86da1cec015835914162fb2015d03b18c6165439d836d176a0f2c16b8a3510921f445428ac907622d34015813d0a160d448dc8fb0950b4d7c2a88a230d1a29fe36c8a658ca230e251ad1f113020ec45f68d9b1591288e1f09638849331bc1248c6c942f01dc0104249a98a0922508c2f72b9d2806acd8b368493590c12496430d0e011c1b682ed05ae42141ac8a009417169c1c04a0195922fb43ded40710ca33c2321c2ed05ae42ca1c0c3e123524c74321879884cf0b543ff87fb103e211413383810f79072605a81c9032d27a60898123004109261248b8108462eca124cb83106e2ed20f1c249276507860f081e3106926ee2ca950307e503ce1e980f291931edc76748578f8e001a428c7b3275214cc2e387b99d56033483192cb25ca4af23d6c447241d1c4e38989bb14551c4e16782c914010c1633283048cf7023c40e42518f56209209dc13b056d034e3e284b6808f011c526825105d60dac3dc404784a2011c20a80d28ceb1a9c65a448186b227a220ac24707ba50e2069c0d3147d07ae32b867b0dfd034e5168a4d04a2011c20a887b142612041ab87ad05ee542c1df87b327320ba40f586750a721c8406984332d3119d622f87350e2507ae17b950b077e19d40f5885124161c4a428c2f72a1619d40f587b3196a330c370835125a2391c3bb954b24851c4e17b87128f5b0d6450f4481879a4e6417489ef0f5a15ec1d882cb05ee0d9c1f6950b108621148a287fb23ca5b9405a808501ce4f2421b84808f5b27bc50f83b105960fb442287fb2bc64f24521474b884a32d2389c71b29be4ec4aeb96fc882b105452a41b9879a1fe43fd88512a31011e52682510372) (ReplayFast.packedGroup 6 0xeb459b83cb07de211444587fb108645140d1805118da00ac56495e318b6160c0d88bb503de08043dd8c6f1ac2575409e818504c207d41858387149a095c07e853d06da066a100c2c3005601440988b37159206c40dfc6b3176906c61d683cb07de21143fd95e318b6160c5c181a318da21340d88c6f2a46021423492b10e1236ac2d3841f242e1a0c25881ad24de17a45c5413180a202aea838ba480cf161c419405197da598460d82e9246a019c171802b05860d640288549108621148a29141111631bc5c18bb5166e07bc12282610aa219ba028c35900ce571c174923505c600ac35b847305861e6c5c181ef18de2ed459b81a30b2e01445008f7901561a3437481310a1233f4526885b07da132c179884310e6450461c824111a61e2c326872c826300ac174806717060b0c1718bb500a2280459b95c7246a318c0fa813106da06fa055c02b05d2019c5c182c305c631bc5da805114023de43cd86f50c9630e41208a4d20760db40fa86610f0a46e43aa821880a3091491a82c30cc60142033cbed18361e9c05582e9170607bc1ac806700560ba4500821b205502ae01586e50de219e4339863680cf0ba45c181ef00ce1e0c05541318fc62932055c02b05d2198c5008f790d6e11cc3d288f310f2132a033c2e300560ba4033835716c60d649108a2916ca1ba437281ef140204c2033c2e305d20b0c60d8b83176a48d40f7824500a3098c44588450d2d00ae033802b05ca2e0a015c06700560b6c5c1402b80a200ac5b180ab2cc231bc6368c1b166e21345da406780ce014405582530d0e590c10082df04be2fb416f82532c861a1c0f78d592092080c200835d008e04c43ad8767208e0c2413d947302ae25b213dc3b304f331bc6368b3707fa2ed2098c13120761efa12fd03126a220949a984010375080e82484012049080612996430d0e00ac3dd8b6321be080482481ef17d908069ac935320623ce48988e9f02e6089c7b6834120f5019e02880ab0f3620945d24051acc20ba4028935300ce0bac5f68b8303de596c7b9405185d6080402880e105d240c413c806717da419c8158eb70de20f0c626405185d60144100cc1b06b22fb2028c06705d20b8c13c8bed20ce014410482030402177c004825f008e30e40398e691cda1154732425fa076111c12f405185c6403c8dc86b72056408c71d8f7904f6407c3788dff00a2037475b83c3098909e603382e305d60ba435b879b17da2e0c0f7965b04f240c406f80051ef23bb43a084cd0eee46e4648427985d21e6c033827904124fec9a082010dea1dc40048741054909e617482e300ce0bfc023900f237209e217fcbed170607bc3cd903b037e08249fd82010dea0024152d2e504bf33a461c41bfa04638ec7bc845b1871019e174806720622fb45c181ef1ef203840df8c4d1efe120c75041bf80ce0ba481880ab05d62fb45c181ef01be00141d982c305c60d5c1b6804701c2198c3728cdd04be2e641228263259610eca2a88210c2e186493b87d3230606fc547425f97da2e0c0f7825f04ff14bc7bd406785d60ba405582c300ce192c1ab836d008e306c120cbed2b8e48d45c18c3903de0fb403982411091019e17482e300ce4d448dc827906da011a13cc2e905fe2fb2033c27900ce0ba4152922b041230e413f876b137a3132152c27911ca13d213cc2eb01560b0c174836d008e4464104922b04064d0410093590bbe306c5f6879b06ae571c91a8c3904f21d043b7852f07da211c62d87f3099d09e6004836d0fde111cb6f8f2b0eb21504081826d29a21f5a12fd2352b8e0fb4422888b1706097c13c406785c60ba43728963054a46e48de806709690bfe5c18c3903de01cc7bc8e41089e38f2152c2e9170109e6ae3923517060fb4422888b105a103a136c38d2015097e131810704bd094606487ac8157566c055413b85d60942055c0ab0f5604ea0ddc2ff0376089411d8e52837741dc1118e9a826304c40dd822f04623a6a0ddce6f0466436209dc0ab05d62092098d025208208ec72140ab827600ac05580e116c606ec09882db0d0e590c7dc96430d0e1db461c80731d2d04c605581bb19ee04ec0158b6302e203843be82ed014a09e4050826d054a46cc00a806b026227743b4833d0ac24fe2152c3a9285106ee09d802b16c602ac070877d09e60b6c3439643245634c488c8fb905b603743be82a5055a083c458934b0ab60f140dd833889e70384176827904da09d488c84f3067a48ba279cd2d1a2231e2137c7a7112a0adc900421b8d4609ba055c13b005602ac5b1855d04360b6cb218fb88437157410d813b01560bb427991b30c7a53d400483e126ee1cec1a7838d294113ce09d82ed0aba086c05583e10e761d0c968834d071a0a3430a84f28abb086c1d4c7692895086e10d813b00562d8c0558fb91d4e3edc7d986cb0906312a17fd0d91cde089c832421b8aba0b6c2b183a90ac6037c10d855d02760b6c055944b0ebe1dac387879b0e7600ac0b8863316e2018c03d803b0c4613cc17f89ac8c673b7c0028ea309062f5c58f8c031966311a2b1c13b0aba00ac5b182db05861d8c8dc83410f221e6c3b58d650c665a5438383f517da2cd442184bf228a158a3b1c0ab22321c3e92984b918991c06b978e888c6730c458a8bf919662f3a10dc6330156157416d8ff10e023dfc10d8f930753)) (q (ReplayFast.packedGroup 6 0x450442c47398e720a044f28daa813b02742d68777015e5a742c885ad0fae1eec7f284c30fc745644378c3e8faf36045124777a41a1f1c3dd8d3e813b0b3c1e48777013a05643eb8da507e51f5e421884b22822104489854b1631027604e85270fa7212c42087998a962c5a04dd05d0782161ca33811f038a026c05685f913551dde16783c90f3202bc27e86dd0eed1e663e380af16520b3c1e486dd93f2327c53546a98ae22ca2293c5a515c11276252966116161274b3f852718421e144734527acfe003c29b837320ba0f3c2c887390f0a16dc44d88a1228a1f440e6813d1382149c22186a903ba078c4f4802100f2066a354c7390a6e0dcc34387990d1a1aa46bb87750c960b3436e47998e72168429b83732ae61e641ca838b072e536c6bb80252d921dd23dfc4211f851276b3084a51616127427ec72109aa14bc2c184fd050e1b9620f81ac893b1efc2d687bb2d8a3f942618d5d17fd02be1e086e5094d0276ab9853706e641743e383bf015e1abc35482811aee276c0fe94fb013a1272057c0a903c611a47c194552a6a008422080ae8acf1ce43be84690b4255cca758c8d027a02d44e089e50a4a3e0c3b788951aee159c14086050eea324cae547bf8f7e1f1e39c877d0b4255cc39084d50a5e024c6428893194e1c8ca5980248f7f0f3cb628c508f7b2da45168c0f11b62a823d6c68f13911e9605482888f27164413c8ac48f230a1c301478b818612ca3c2c4c112a91dde5318b2b0f1e2b1a3b7c5a128391d8e5be893b18911c1e6de8c5c8dcb161c14388328bb3176416782c715bd176658482c915a912961928b8c891744643b485d8864b1294b3086e50ec62c043f48324887f0dcc29b957310c63e0a192caf1087e2ef45dc8b0f0aea1c1c2c885b72afe226c3939145064a575221fca830b223d3c08f81c1087e2e9c5d68b4b17720214332848b17451d8e3ca86e489472194518449d86e61ce43ba946513ca128c24e95b92d8d1b963728b9d0ec61e6c31284008ec71294b308af1077e153c6cd8a8312f62eb481d8baf1c461bde2ba83cb0b22226c44e91450ff61bda3afc2d712451bde2dd81cf0dee44da372c4a51d622e74372879b28961002372d6610dca2bc45ce8a8316961cb61e5859105a209e237bc30d2dc9122e25e848a8dcb12945ce86e50f7a1002372c4a52cc22bc45ce83cb0cc2047c1e0837329d604f417b8a3082b314dc0ac44a5971a12943728d270f2a2c3a372ca132cc212943968af10dee16441b88bbd15061b943a1c5751a2d1cb6b3084a52b06284c3ca8af106e21bdc2c88bb9177a2a0c3728575113616dc383c4c317451bde9f3831c8dcb0f544a744a58dca12942008b9c894b1c3c2528b9c8dcb284cb3086f70e0e0c744008af10b220c749b986610b6a1c3c37288a70faa0f2c6d68b4a8dcb19845cf83d30d562e5c37283288e1f16b41ecc7a725a60f6237bd6610dee1c1e5788b9d084e2a0a37bc31d2cc22bc42c88d210cc216d445387d5173a0cdc5dc45cd8b9a1b96ad68c8c8db3130c5734671876e20fa330c571175919361d7863785aa15c4914463385aa27f2311ca6f05aa2a0230bcbf10f3a2fd230ac89d1c4517a616686510db9174e6e7833287030d9c39d838089e70b2427945cb8ae222922d4c4d12a89158e3fd8c5f0abb1b245c4440f835216a420797308ab71a34b9845499ab60e5c7558d6b2766174a279c58f0d1e1994a0244cd815219f4a9489028997284c0828bac898b3ac41df854e894b1e8c5dc44298c825c5a05dc0bb023603e4948440f8d3e11a45d4842503ca10a4acc44018f422ef21fec3df05ee0d94aaa43fb8f4629421f0c2c70ce10f0e16382cf17090ea61d782c72b3d0e1e1b9832c867b0de452a4155a41a31aa066d3d5019a16a47558155244e4b9493743398e6a57da185c7a117e90bfeb45969d23a50bc62c7886f054b0ebc506427b8e4256ea13cc57525f1097e204835f0d2d095e054867d260a240a01ed223007a00dc071424187961f8a05cc5970ef60f3c12283b3290e1fe48a29141106a57548f282ef05e60bc409e834f0e4e1e2c3498691053202e210dd50126a9086605380e8840318d43338604831b0ef48cb40878796021a09dc079031a24ba098d3fb26a61bda028c8b5202a192c81893511c8d00ae5f680511aaa01441728b8300a20bac01582010276086441283fb08024f9cb2782df05ca0b0c1d98bb5166e31bc13c824503de165c34794150b9623a447680b51116209c1a9929f010a1d04098421980a20bac636413b82760142101cf7927f63712100c05105d62062028c051183507d68148ba913b506fe2348583235e485c38441b187c21cec1b6818582a2586a098c1f501c901465f683592cc2014463683ad026200ac1618b3707960fbc4218845109245143fd87d1030a0b6c3e38c6f2a46169c0d88c5b2bc6200456441b188d202a42c190290e1230e4331841f0ca2009c0d686d90ada318c3468d63146506161618131075a2cdc1e583ef108645040288c6d00562e0c0c280a70b0e06c45da81ef037e1eec63794110d1a11a40678709096a129499e8f790d8241120dfc02b00a204c459b83cb05860eb41f78843228206140df81b18b0e029c0d38c6d282a31bca91846903f2169c38489610ada485c93780c9018633ec0ef8833265506165c182c30262) (q (ReplayFast.packedGroup 6 0xa9439c937319921c8a152c2a507f70fec51642a58e26159c1e78a2d054a4dcc52142a58b1a15c415291d28e73159c9b995070e4516a61e78d71100e21fc2c384a7014e03f4b628c0f0b521c22391c3cf1ae2451444d884300b2388cb6285a516f1159e2b3856326e61aa22b3cb3b0f462c2a2b1c5d91232229c3ea966d16151446606954318210e0e07e83cf0b1a142402c81450a8a379c28883570e4e4c74b8f91a88137321c44d40818136349c2529661013602042b1838318ce366c47c82e506de102c3cd917107b61c8a1c1c3e90ace11cc1c1456798ce0b942b3879b1dea1ce22b3c56727ce23e43ca8c6b11ce130c61a47239aba31aa2b1c0810ac611cc3438c6716fa130476543838706291a2b1d661094a026c0408b310ac61c8c3cd941907b616ba39cc79d18d51c8e6248c6716fa4f9c1b783b90f2a2b1463583b70aea16440d1868f1226105ca8e88e905de04f43fd883f1461158eb3084a501360204598856318ce1e743ca8c6a8ac7159c2b18b7d18ce15d41e78d5d18d615d42c885b5191a227405a87fb1b82021452386c908d2169c62b8707837e12da2b1d3e7158915763ce88371711092e3ef8c52825b03ac07480770c09020681d80808127130c55540818136003c096809305d602043cd95730c42109432b86790dfd0206096800f0136024c9f384a5079e02041254519884a1882125c00f2d3a323405a83710f6a14620d6cc5f0aba2b3a049c00f094a092c26a85832ae614bc3f280930e46107c01287810359092e12591d91a02003c9f3824b079e4764b4e837113261e6c2c889050ac613f440387fb0e0d13f627e81cc8e0f1b245c282e50815158e1e78d290986201427ec13d0fed092e00791d909fa0ee400785a127ce164438380b51f06489cb4e868d088216d4658889d159e29542b182e50152092a383c3cf0b22073c646880d0aea15c44778ac1282a2af228cd5730b423e0c913851908491bbe0f292b08dd3195437486ef08d60092350c2e5015203b40f1868b80f2285a337c4c31fb504b604d84a52cc2349c09646218df61bf432a81e48bf703f413d412da3b204b428ec999013904b6354812d092102069068c97074e02041a2865a88bb168c3be84690b0606b432d920d18fe107c064860523d1027659d8d5d167d026e2529661013a026c28e8c150c422cc4337845d0bf61a843d0868a8d4317ec0b881a3138e2b1403a868b882631aa2fdcb7d0bf61e6c3d0862518d511763378d9b16fa19bca0391550ae60ebc16392290f361e84635845d0d464b2c124891e8cdf01c452346218136147462445fb9dd22b122b3c31d1479147604d903b001d12c61e7841d24520b1c5ba409b813a12942b3809b182a12c43d0843f18d512c62588c14887f1e9c21f44b18962348447c8ac5084e0ec45238d450c4231ac0dc8c87036e210c04295e7124912c62c881c509622b141d883cf191a107405a831b18d512c60e2967b1bf2249221fc46906361a8c2d3920119ce03242588731235614720e2c57118ad026e2b3809d094a026c3cd81c52ae610fc3d094370b4217ec5678c5f076219bc05a8f83244e10941b385198cae3e3428c89be8cdf0f3c2c881cf100e1fec803903b14a910fe0e28aa10bf6303c266843e8bf711a42d0957309aa14bc2c180930e4607940128425114510fea1b879b0812091493e8bfd2ae630842fd80b51f0610fc346869f084a4c840f28657200e041437f87f90ffa0b0c3f98d6906ae0a822fdd27d079e16440e788070ff6401c81d8a2c8a3b079437a41c5825a519c057c58703f2029c683409b813a12942b3809b015e13f426681c4893b28342138a78838b13f41e7859105960bfa04dc09d094a159c04d8c95286e168427e81c50a6e0dcc1e78c8d016a3e0c21f890d0dce1d043ba41c58b2213342da889b113a45148a087fb0cde30445b58aa30d9228ba04dc4a5079e069c1e0812d0b0e5b142d08469050e15b463f85fb06e614dc08f809b038a147424e45fb8b42161c646868b0bf602d4a0e4567813a59842b38b31286e12322b3d661166213f404e9661094a2c2ca1b84cd0a4e1aa442588411bb62cfa24ec0ad2cf2489a248c57514d505668e982791b1d02c62ba857114c5027604e81590162319a0acc7a3182a02c63cd92d31991027604e8c67013a1294b3080b11662124460a81591589124660a84911b36501c042876289230c745234159909e13042618c2481630274252966116620f3c60a82cf0f260f046909467094e045c05880a70b0e069c23481f9093e36ac4b0868309c21e0462b84910ae2169c1678d5d24520ebc5bf409d894a598404e8c1f093a2cec0ac82cb2d4216446fc87be893b5984252809d183e2cec05784fd2d3a127405485670f7e0b0c07480b528e1159e2c8884b10821c1a24ec3c92ae65a2c24e905d06e614dc4d7969d0d420b1c20e8567170d1a8623485a10b220f243df8843228a45040e785bb016a04f435084b30d1a110ca0886050e7231c224ec5ad0eee1f4c24e83e08fa716441e482fe8f7f0f241f983b1159512762138712813b1294b30849d013a003c3e98159208620b4007853706e65b2c41087bf0982173a416c8c5001d2086b5082cf21ee206626089d88f7f5afc167892311ce2b0455687bf156d1f4e0ac82cf079229ac1d887d307e505660ac800e8faf) (ReplayFast.packedGroup 6 0x3cec08b946707a60c0c12f94eb191a353c09e80b50e4e5734010835587ba083c1aa449b8f4e227a236c165070616b423683d9167d11b61c1846d26e61aa42c7838307122c2c57083cd075e0b448e9446d88da0e0c59f870f02c911b61c48383161629ac248858f0b6a229c3ea8d9c87130594108c3030e16097a0b2c38302ca084415ec37907f611b42c68d0914a227e45068a2d147e0ebc16a83cb09824752108c16506f22944181825f02ca0de410893ed132508460b2838308da0af42c6830304be0f5c1bc8a3f04220e2215ec37913f105961fc816484230dc417b96070f7d0596181825f02ca1e6c15e9189199105961088a510422059424d8acb084e307a24dc383167508461088165070627e451689ef141a0b5449182f1898628da108c2f10422059424d849d15422b1427b8a78893b0c0c12f838302ca10f421387bd18421c841b38ca519e201ac05d816e89370f4c24d849d154213dc562449d8aea109c3558c1485e3059410882f0887b1accb9342f187062cc45358b0b1b1a229c3ea8336842308442c882f1087a12742138dc9159e210c6f78cf0887b05943de87c718410bc610881650606097c1788aa114f23724421837d87ba0bdc3e542f1842216440b285ad084e1ddc3de42118606097c1089435097508460b2838316162b8416a85ad0f060f343dd86dd192e2ca20b2c16514a205941c1879504222cec6338acb0aae31c2108c1650f2a31c41c1816516760f4c2c88acb170a13f440387fb0d921b0c2fd8c5c82cb0e0c3ca816505e227e452a830304be0e0c1b883b913de283417b837d04221fec36182bd01fa2742178c79502ca0e0c4fc8a550f260f4c2e6416585e2059421e8b8907a6126e5be8a790aea3afa21ec165087a187c5678c6b0aea246444e87fb0c12126a30fcacf18d64c3c0d6443d82ca0bc41b88383087a0df424d82110ff603f439386c324820514562460981fa1b0a21ec5910606097cb4e82df10ed0596ab9830304be18b43a08609004a1e040b242f1870610f4570972709222cc4535891905e2227424d87fb0ce110f6181825f0976163c21e86098e820bdc1b883b90e3e5b24657852f235914163fd889d1b7a2ca221ec383087a1e0417885830dca32ea178c4910b6a22743fd82f089770e0c59f443daae60094181825f08d211042d0843d019e12ea27bd72109af451c6e4446d86f2003c52342bd87ba187a126c24d018211b404c8082851f031c15e421185ee0ee4147416585ee0b7c1eb83b9125a17cc108820f02ca2c4c3028608892b2ff43d08c3e842b1c7c38d82150c4111ae56787a1154110ae3d08c5e874b4c8452a411b8c5a1c7c38d8495074a079410a846a8177160c26c811b017613dc282412f8b0610ac09788330a0a135c0f244f7a3c213dc199483fabc22272419c42b025e56e4ae9482d88a2441a410c76106651fdeb6494dc8fcb00e499c46c3876e15d40da46bfa14e1f9435f86c322491f9689486cd224d1f4e16d8247077e32e21c1c30303b2097e12f83830fa61f9469389928fcb1e5412f47d384be349cb3084a50102097c1c1879506e216341ea82f70fca1e4c4fc87d30b691f969f38a5114aa32dc51f47df876e335a3e9c89b0f7f4d5452a47938aea27ba1c1c25f0772189c1c147398e36243431045418b0611a406480c30c0a223c010447b912e38621c1c08104be1294b30831d08f601641ea838309364f9cb4e447b84be598425283b927e6581c23d93730922027223dd6070d520272178ca6b16521b2457042a58efa169c92f425f8b5a0a9412f82f108f61e841ec8a5488f70bc412f82a50102129423d85410e720f2452a937313ce27ba39cc70f05491506a9d83c9148629542b88e2319624e84a3894eb0bea1a3439380b5027a0d5cacb835088f7097c43d42f1945a097e1528081094a5984178879b08f60f243d0873926e61c8412f83bf0a8235c440387fb06ce18949d889b1159d097eb3084a501020a94178847b079215046b8914510861c3c12f47398f420f242d685411ae2201c3fd87390f26104c567958518bd1e4e1ec81ac8e730f242a087a106f21e6c79d80fd0b5a172c395c5710b51172e1ec8c5e8b5335c440487f3100e21fc2d445418b5a0f64246447b86f22c2c23d90d306f24dcc1e78145192a35c440487f3100e1fec5b48aa1076e06d40db80fd010a1c848918bfd23c201cc4f8833288f72c2c1e782f108f6303c6b888090fe6201c43f8dd915421c9cb62879b020a150223dcb0b08f60de22d4cdd90ac71c9c2a0c5090b5a5854a2683570e22149e2a0877288f70f042d442f185e20f2423d8d71228a23da23dc2f10a4e4dcc248847a8a4f0bc41bc86a91232227445387fb0faa149c4008b292b0a29aa293c52705e32c2c02c85cb19290a9604084a52cc20a9417883fb145a158c52883c90b1a0b3c13c89ee8ac728b41fd937313f229445218571144a357409e873885e30bc43cd862519910bc62b182f10e5601642139721228a2b2c44d87638b72130cb79472b8b1a2cec1e482cf04f229aa2b1c2f1192a1caa178c80106f10a96040858d094a598415285630e260fec51683c92d160fcc421914513f20734528813d05e21ce66788a548ac70a942b18723aa0e33222b3cbfd0986307a2b1c5630aea124464a8a7907860f3cb6197208ac701642b142a58ace)))) (q (q (ReplayFast.packedGroup 6 0x18b4914470b9aba0a2a374c3cb0dcb16441d683591b4d1b7652b8a6d093629a2364c5b5058622743fd89072dc91a1604a8afb15a6126c57f464d812a2a4c5468a710c9a296a338c3591b6918b64d384a48c4702540588ad308222bfa304ca5d2bc62c1227dc095178d0f861d9877b079a1c7496f87ea82af25e40ab437baa92521c5ec415786da0f7c0ab819d2aaa01e417e837a864b0f8431142f99676130459142d985ee1d5432a87610fee0e2c304931c853711a448684fb2596127a080d409094102760d584d90549025604e80952cc202ecb408f4f0921027e44e88a70ff61f542d296b0813b0c0c0808081064a598404a809f013a16342da88a70faa1694585409d812a0c0c0809661064a02ec3f487950139027e2c2809581760a6ca87830301760a6c08f83c102020c941e7837329d604f4a038a31012a027c2e582f9142d0a6e05d829b1d625a7214dc29b0606040419283cf18a10a6e16c830302020c94040829b0b1a16d445387d50b4a2a842c685b5114e1f542d2889d0ff6091493e8d6f0112308417fc3cf29d6051c64680b70ef60bfc9d0429b82020ee41818325079e02ec1b994eb027a17cc660934d0ea20a6c61942d98606040419283cf18a20b6230fc7ab0c490b6616c830302020c941e78b692d1610745c442d985ee0c0c05d8373020202041dc925b05b2388c5bc42d987aa0bdc16c889a8c37169496d83a88c1353d41a642ff8e520bfa080c0bb1d6204022fdce231651172e69b81948ac71e9ca1641018176040427ec365142113de1e583af0b2216d425dd2291b4e269c44d449da90e02cc3fd8b3d113a37da24dc2d5071111b62608cbc87cb227439786f68203076408083e515c110aea9693da87cb0404b4e80bb14f22de49f18b6924fa0f945c4842b170a0b8c1e585910b6a369c4d1889a8857259c14886f70a962db21f2c10101764f8c5b483cb2d3a3142080c1d9020229ac1f281012d3a076405d93e316164f7459f841185a20e221f2c1012d3a076405d8b3b27c62c2c05982d516460f661c486b3167d0e262c783cd02b10406b4e810101764f8c5508383875e0df217fc5910b6a227444d81a329d63234397883500a6215a080d69d076e040417f837d85a248a21aac9df0ef61cba17fc0bb27c616442da889d0ff6521c44d914505fe30848f280b509750406b4e85910b6a229c3ea80bb02022b2c9f18dc915410406b4e85910b6a229c3ea80bb27c604046078dc918b904062c885b5113a1fecb81810101764f8c6e08089076e229c3ea889b228a0a441b9835506fa48a46e482c32be231c21becc2113360a2a1aac5910b6a22743fd94871136451417f8d810b750bfe05d93e30d66301a00ec6a700390b669aa8b88851f1d044ce428babaa00c48f242378aea29e20a5c14b181108d62b88e2309a24a920d6c237213608d474540bb81760c0c12f82db026d059605d830304be05941458379077e091c9c181ad19910a2e0b2879b01760c0c9b6825e82cb02ec181825f063a05940d6c77d07ca53f41df82db015206b41d18932835b0efc12382db015209343e9828b0c360a3c0104165863a02ec1df830304be091c9c180bb0606097c16c85ad0f76544205dc30304be05949ee81ad02ca02ec1bc830304be1c2c1d241ad82ca0c0c12f93dd01760cf405d81ad26e60e0c1bc89f906ce0bdc181825f07ba09ee9aa87f90d0a28fa0d6c1650606097c9ee80bb06f2295405d837914760c0c12f80bb001e0e0cb9383790b6a226c8a089f907a653ac27b878682c70ca46a78c8d2c1e53aa05dc1650606097c38580bb02c61e6c1c483a482c70594181825f02c61e9c1c4416381760e0c181825f02c64dcc3c982ff02c609ec07e830304be05944cf80bb07064dcc4fc8a55035a0df43fc416382ca16b40b1849b017604bc181825f0706058c17fc43d0b6a226c4fc837d14a9058e05d81650606097c3858383133e07fc4fc8a2d02c629520d6ca0d0d8627ba0b1c12f0b2216d444d83d32d160bfc4d38da6825f15c4521411b8856303a05dc16506aa1e6c1c1830304be1c2c05d93731e7603f41c4848d03fe046c3d083cb18be1cac236411b8606097c1c1870b26e63cec07e879b071212340ff8c0f182a5b140b185a881770594181825f02361c841b3862d025e093417180bb0042031c80b805f01d5046e208816506aa1e6c181825f02360f643d0846d2e42201c3fd93dd035911b61c48c6a87b30c0c12f816506aa104408d85ad0e1611b41ec81452d3a16443cd846b0812303c08286c90ff21ff444387f31102158c8ae446d8606097c3858c1482371e6cab983670c5a046c3a081e5195e1dc41c786570dd2263a208c38302ca0c0c12f870b06aa1e6c246838987ca1a9466691cb0e6e0794938841112fd0d562368389084e0594181825f0b5a0d5424e93731e7613f42b885ca89fb109c24e83cb28e253ac05a813d2b9a176c17b836727a512769ee8ace86ab0e24236830304be12749b983550ae22de40ff83af18ae0d7c33543558606097c2368389093a3cec1e587b128e253ac39380b5027a57341aa85da893b0f2cb4583dd05ee0d9c9aa835f25cd0e261c481650b5a12741ec8c20893b11b41c484fd26e65b1424e44fd8712325423683d30606097c6a794eb09ef1c9c09e8976897716d444e87fb1b82021417180e8893b) (q (ReplayFast.packedGroup 6 0x15d40ac4201acc258b48ea4159acc258b40ac41638b06598404a8a5b14ae29641d682c7048a10442d2414b816200c417180eb01d201dc10040b18162307c0b1847302960c3c058837b08da10f460f446d8b2215d42da889d0ff602544ad8b4f168225a4a3083cf005e3234a7580b714c910f6187859106f615d42da889d0ff600c42c18dc1010a10f49588dab112a1a0a21ec30f06f60f640588c2087b316442ba85b51aba03c20dfc1510041052e1bd8575061e164405885b5113a1fec0a581bf07132d9ca438c04837f052c0b1c37b01622da42368c0682971acc1bd8575061e16442da889d0ff6226c8a28291016202540b1814b2baa4794078895b10da2d3a078c89b228a575444e87fb0aea0edc3618dc1011203c20b1c03101620c3c1bd85750b2216d444e87fb1ade02140df926f096a54b461083d302c503c6078914503460a2e3bd83d303c20a2a1bdc0b115410c3eb3080b116150c36422892a821f1c0caa488430fae2bc2058c0b100625a8418783cb0b2216d444e88a70ff61f54087830d23de0d6404a837b16b1043e18785910b6a229c3ea889d0ff60f2ca75947109c605c4aa4810e861f5984364830f15be2c8424e94870ff622746c6924d165d0c962ba857314c10c3eb308ae10d920254b3085ed016626cc4258841154a16e2058c031012a160c058838907960c3c1ec8575064a2a0453b8a93048a0ebcad98411908a222c0f7826087b300c41ec8388861f138c18784110c121d8a208c4e3061e15d42084389acc202c424d80310922598417f83ad0712229c21e87d51b8e2b421c4d6610d920e246c687c10efa196c598443dacc2229c3ea892a816300c405883d9087a15d4565443d87b210f411b46098796229c3ea8980887b0f642ba8411087a16e426186090d662ab2304c3cb2a92210c8a285bb027a450465194110e4e1a3493784b52a5a45ba1ecc59109c616d418786e9012a18245ac430f8b2216d445387d5113a1fec1e594eb28e205c46e4810f8dd2014c04a8d9512ae44dcb72802f01e2043c03e87ec8163598424880312cc22cec0589661061e0b5436386b32e022b8a187d66107b102c605885750d9102c62dc88a70faa22743fd85832cc2025405886b30d0a1b741d691372dca021438482091ef20c3c3f583f505aa2b8a058d661012a2bec4d98ade806300c460780310c46164464780b08c475984585461b94ba2b545848b03106e2b92058c5b5113a1fec04a8aa12bc62f1a018c0b1079600c430d85750762188c2c5872d0e5e1b9420e8b448e5f15d4086835919a91cb6395953b16f51cae2ba87298b22578c231c7fb08c51b961d882e307961ab61b683590f91134e1ac8d6c84ab0ec42ba83cb0b22068c04a827909a653ac2da8357027a226c44e87fb036a06dc07e8307061e09540cd883520623542311c72d0c37188cb5f86ad012a1ba4538448383de0b1c30d848310511ab62c884110c465afc21e85b48c4729e4b4e86230c9b16442da462d908626ca311c43d063618b22b1c2d721ed0c36374809515262a2c47e8a70806300c40588563061918261e58095114e1f5427d95b28ac70ec42ba83cb0b22134ca7585b506ae04f444e87fb258e06d227dc2d105ae2d62186c30d016110f6453837d8faa26ca186d6610e561932058d661087a0df436480b105fe0c343978d8d1652578c3fd8563108a2bc42d2943715b90c3627d95e30ff622746fb830d15c517b657d8ad315ee02cc52d437d86fa10f62f6843c8b471684b8c45638ac6168c59845edacc20c6c3948622887b598417f843d0d92126c39785b90e6e043482585d987922bc224dc5d90d5910f6b3080b10d661b7421e8adb15c617b4af1443d81621b741868b2709362caa186d5e30ff621144d94031acc2025401896bf061a1b9430485910b6a22743fd843c8c132bd430487fb113a14dc6c68b068dcb0c34550443d887a2d84af18b4e887b521c3618c01021a2efa186c031061a10f41e596bf0dc910f6b5f8591012a104421e858b812a2d6a21ec5b5113a1feca438bda8823025454a430d861a00c4b5f966105fe1044364872f1b1a16d42c58b292cc2578c3fd88450ac62bc42d2877688235afcb308411087a13ee3c78b1b0b6a229c401948715b510f6af187fb113a36346fb853716650c3601896bf087a16441e5947129d61ba4b5f85b5114e1f5444e87fb2cc20254326837b04f244dcb728b5512ae2d64167830c887b00c41bed66106fa1b2439782f90b710df604a8afb0c9a2b4c0598af6806300c46479661161616442da889d0ff60df408584fa86fb2a84018c37d0e5600c41be831b2cc202c4364872f1b1a16d42dc8737087a1dde29b8adc8e6f2c9c2618b10887b578c3fd88450b4a14dc21e8aea8e5f227445387fb0faa578c4d98ada8d935984535437d8e1e16441e586c90e1e02545468a712d1615c41be470facc20bfe04a8afc8063598404a870f191e51742da889b113a1fec5e480311542042eaf18c0e806345048a28c8f012a2bd45e08a87169e260ca0891e52baa1b0c6e083b70d1a03c408580311f06091417f8bc28e1f1c3c394872bad3a1ba2394d6610162104459f8ddb113a1c763fd95e316511046b308a57082229b2387d6610c4616441e5862d0d9315d436482788c5b0f2c2c88095151a29c454b85711b7a0ebc20e8da71136) (ReplayFast.packedGroup 6 0x2dcc26085710b6226445a5430d80b60bfc009894917110bfe02d82f30b161cac53c410b8216502a179c05b0b090a661098f7a84ab0954764825d1d79095681e893f2149084e9ac9031033d080e2ba85910b96067407e813d24c61b0a078c8e701e1042e1c7810a831b1fec243414b8b2220fc2da405b80b6004c0c6814b20750636009805b024314dc1ba895302be1d048b08db107aa33fc03c81852a5a46d2085c0cf26d5016e00987e90026016c4a4818d0026016c0a582030b22068c09083b3021615cc6388c6718ba2ee43bd84d104260b0c0f78255134a30ea12ac2451136227441e888b04c611f41a9418d82161994009805b024211cc3438095031a07bc7bf420380b6042c009966112925c9c0a582028243016c0098949012a59840858afd00b6004c0a581210949052e1de83752815048604a83cf17e213cc5fa405b812a004c08596610296016cb03812115960dd4090857304aa2b3a02dc05b04df1634598405b94d615cc23982f900b62ca2101c473167e0be459d890f15e1052e57e8a95024316442b9814a80b7016c9b4410b80261fa4085801327ce59ac009894900264f9c10982df18a6313c6ae8ba68217004c3f48013012a0dd4085820307aa04842c8969d04de16d444e87fb2bc6322c1ec8c5c84df0dd4b4e8acf159609561e983d50b222aac26183770b622a0c44d82df281645148a0838d071e338465080b50d1a4daa101c01306ea080c1ed8120846b101c1c6873b246212241a6815b11bd080e0858095152a2fc41ec8bf48217004c1ba83d50216048639d87ab24624e34244934d02b60e3446f834c8217598458b96610e1e5c9c535969d012a2c8c5948b3b098616c444e87fb26ce021411582028027004c29b810b02422ff425e8fda8027004c0908235046e303a11ac10b0ae6048404a8bc7182a0db411a842117f908d6711889d10fe134404a823509d20c4c18a8c72821704840858c0682430a64137825502422db42b98095246a164425e85b7114e1f543384299812a04845ad426f8242042c5b94255acc22b84090c12105320484b30809515fa26cc4258841162e12f42dc41598b1e0562090c26f0216004c090810b2cc209545914121824250bc91f804113c509be009823704dd0a662b9838284df09bc085825484df042cb308b231662042cb3089b5012a5a4c2c685b7114e0df457e4255acd60e0a05ec3cb075e1072029c77b0796068c71184d1113620f420e947106521ec4a75846508ce014c31780bc848717ec598423786da090a115c1ef15f905661e68da68217027c00940b1a5d6285c072409faa7a365c057401382b2004c05a809f016208ac08582370b221e9c3cb83c7039e201c5b487fb290e301a0acc09f01620564085c22b0162027c00982370216079c2a0410b821601d4610410b816a02548f288070ff6042c5e3422b8162027c00980b52cc208ac067861b0b2209541e781cf100e1fec1c480132cc2027c058822b019e186c2c880b504aa0f3c2ba878516a109565c98b41070a2e6a115c09f183e08dcb308013013e02c411585830aea02d40678541013a08046a48bfc846f598404f8b0a8457025458580b5019e16445e38c0f2bc61fe45ce914529fd07de2c8857516a216dc1e7889d0ff607da100c3d3079e2e7a0fbc4a52bc62e52087d11b21d6121476a40b19542027e04f80130162164405a83cb039e451442191ef0762033c1ac83cb228a210c1f982cb094902c62c29661013e02c400980cf15e23ba459140b1821e01d4b308ae12cc2027c05882ff0e060ec42ba81f70f225c9cb1691d283ef1c7418641e782a2199a087c09f0762004cb308095019e126c0878adf15a62b441e483f32096210c086914115b6244c2c18541013a2b8a087c0cf021e1c3c06796611256211442587fb1082578c594845d1b1a2cc2087c5752cc214740878bb88163033c009409f80261b242c880b50796073c8a28843019e29e42d28a8280eb50dc21f40318f4e0b8c3528ccd0e621882009c031016201d4009809f154205665b485752cc25174603814b88c6521a04fc09f2cc200c40098b0b0f2230841e98575182a3634194889b06da1a3464385a30455027e5508013816200c400980758d464b2c519853d0f4e09bc32b94830de9004e009814b0062027c0ac81e7046e07dc77483b10ae6068c0b88201097a257c03a41f79dd22e220f3ca8303ce07dc0f383ad0ae629ec53984bd040359d487b8299128107de1d68573058e120c87b41e78ae602545448a71097a0ebc16390f682b324d40ac857509622d0c252853d04a90566b30870314ea29f455b85a51086450465194110e4e1a34af484b511820db4115409f80265984381814b00620c940f3809f076205647748ae315ae163c25e820082b312945798ad115ce163c25e8158813f0c9452f8a5714b229b425e809f2dcd079eb308ae914c22b6404f8d8d1e522c720b1c0b70d261a4417981f682b316dc44e88a70faa1fecb7291370342521c1f08b24802702c40a582e300321a9c0f384b5002611c43248efa829702c418d8031029605640b183b10aea59843818237083a14f404a8bf504aa2e2211bc53d094a09545a541638062052c0ac87912cc21c0c04a8d73159e2a0c20e8237048a1694163836d10860a84115868d2e310566b30814b0062058c38187912e4e))) (q (ReplayFast.packedGroup 6 0xbe04a8023002600bc1378136805f02540178023048616440018c0f03ef308445985a707022f1a04ac02f0046000c12180950a6e5a9c2d083d30b2215d42db81f71af2226c05a868d14664ba204ac2430b22000c3a1836d012904de3c28c05097a2fea017c0030486008c29e81370f0a00bc1218591000615d42db88a10fa2008c5ce8bfd1842169c511868d0bd100be2c885750b6e226c8a2888d005e575209bc023026e307c011801304df104c61041378006090c2c8857506da3ca468b809587a645148a0822d039e5044460899480fb0f4c2c885b716a235e444d80b50d1a5c64116402f8b2215d42db889d0ff6226c8a09415094a25c45cb946112d2051c084830c8047090c009802f00fa0e2400982db082a4efc12382910b22000c2ba81370046025418e85b713be1bda04ac5910ef6025496289f28047317c62284c107ba008a09bc013082a4efc62e8c7100260b6c09b80030e5e2fc204ac3cb076206841f2407d802600bc12183890026105403e881904f101f6137878d189d00be0178243000602541d8857500fa0b3c914407d80fa152c5d1409580260a04203824300060ec42ba8bb9059648a2017c0130502101c23982430b22000c0d7809d005e025426187e31745025600183b10aea2ee41018c70805f000c04a802e8503090c14982811072276462742938026104c1408293056e233c62942b7800615d41d8820285272e8c25e8ba68503004c04b80030b2215d449185b70502000c2c885750b6e229c3ea91ef06ae22743fd913701fa226c8a285bb027a14f40cd807700f2079c0104281859601f644e87fb226e12940868bac805f0f2c1d885910aea0684b3a85b7113622748a287fb0b765b9489b807d005e1f343ee8355002109e63af800284df14f42c880030aea16dc44d889d114e45143fd87d50b7644dc4a591ee84870a4c5858293002609e416d82e90586000c184826f0486142421e424380060ec457883c907e6212c420824284df004c001809d20760be4137409d8b4e02a42c19029013a36ac33b8541056e49bc357828103ea0e7c905426f8bb215d413797088613000c13c82c300260ba416d8293061215d428e841c86130ec42ba8f81167d0a4e088801284f309e400981f3161509e600982790712004c13c841503e60be400180cf277e15d459f83cd1af21a341ee887484f3004c0f98b0b0526004c0f980030612133421f800315e22cec1e482cf04f110fe2c6843d81022bc459d8b2915fa0f2416790c48613000c009829301520e8c0f9920d080e09bc184441d8db22bba184caf1162e2cec26183088527004c0f982931615106e1df925a8527000c00981f30526106c57882f916762ca41e48309059e16348258081021a2bf220dc01303e6104c59f870315e22c8c2c78b17000615d425e82cb2e110a4e001801303e60a4c57882f9061216347948b308527000c0098413167e2bc42c78b23076215d40d08b17208612f457e85b71f02226c44e88a705261fec3ea9137060e106a184c3b10aea070459d414f861220d2088c14f01421522011c58f0aea008a001c01302220ba4001841182d659a2203c67d20521332149c3d10ef60a4a1ffc3650c190ff61d682cb2799000e0098111082604443f480031541049e821861c8007044400982e903e610540018acf024e2aac54184bd05963e82093d6a114fa173c1018a60800719f4481831b099a02a497991af0006049c29e970487c319f4481831b01521c521ecc0970c85044600982f307b2044400943d995422b2c1ec83ad00261b242c883e10ade5a74b5080a907fa2a0c4378acf205236ac33b82b72bee17421fec01307b21b241f083892d410f8604983ad0ac50f6656586c907b215cc2608a9507fa12941ff83e087fb1644962889b00264efc0099195159d0f6654a86c907b212941fe8013077e169c203856f2d3a5a846a1809d024e496c814870d0a8222f427c863124dd101e04983ff879616442db889b228a36040e643fd80260efc2a7969d06f62b3a1f0c8e7159d0f660098ab5071302a41c1c2db25810df6163882886f71e746ae4379876a577a1bbc3cb07d90ca61e583fe864b0edc4e6431d89da2852135c00104d50c6e12b9628813b160c04e42018796080218acd9b09f90c4e064876e85ff25e41fe42f387762a12155cd09008d0256129809482cb05c40b2425f8606097a040c3030101076e0b881da83c705c418e407188e601c204bc09703c5084e0b8837884070f2420e41c18f4621aa025d2870095069616381a480b70b1c42d40138026016c04a87e90a7a2e143378b6c81e30e3cb15409580261fa4009805b0626025402d8213038203c45e880130a7a050461d81ef06ea14f43008c3f07a6080c06f8f29000903c60e0821300b6025429e81412e522fc42ba8591098616dc0788bf48383004c02d81c11556016c04a82f304124d649a082aa85e7004c02d81c10426025454a853d15960b4c2618651159e1f643478a8305be0bca109c2ff0426004c02d83138a7a1eac7f742138426598459d42138026016c0e09661012a0dd429e821309222bf430082df0a3a2bc2187c4690b0602742a0870685e707bc169901880b7016c1798b78861b16442ba85b51136451438542f385e60bfe3f4801285e7016c5c2805b05e6164417f801306ea0ef4a0593e7061a) (q (ReplayFast.packedGroup 6 0x1024134811b0a7a050612b81412e5109a6a83802904ae10245e3810f08d6565424685750b1a142426895e3021a1fe43fe87fb228a220444e8c2109d216cc8f280b5063607bc24a800508ae3872014d507021e11ac60380292086089ca4384090457046c24a861d097a3472113c7fb113a541c087846b0aea16341154029aa0e043c2359595091a2f1c134811b04c22e842c684150a7a0ba41008b9d044e15d42d9889b113a45143fd81cf036e02d4042909901ce00a414a80770d3e46f483842698aea06842c684d12bc604343fc87fd0ff6220444e8c2109d216cc3bd881484c3541c087846b0aea163420494870ff62274115c5b3044f12f424a42198206041c54d417d94f207bc54a4125828a2ee460f8bf102fa0d6c1d680fd04823abc1e1410f821e04949f3872282fb307c6ef8bf0824b043c092817d077a189c0bec5ab00e20fea092c10f0f36541c66483bd2699043ea838125021e097c10c80a727ce161c12b83a50812089c185923508020d6c163869704822114423848d10fe1fcc05f8ce319f6046c1c580fd0ae21344274817d083e04f4586849e844f541c092810f04be08649f38bc70f36095c20483b3074a161c0538227017e12340d182011ae2201c44581f91b56198c1548c21173a1dec122964705de482c2128621058607bc1314227aa0e0494087825f04324f9c5e383a50f36046cb6281070472123410085a88433541c0ed810f0f3630f41d2410f813e0c5411382372a0e08643f4812508121e846298495023610845fa84bd021d086604f83150fd2541c6038495097a2f1c10c918f0a7a10240a0946284330864113c16b05d259a210cc7e92a0e301c24a811b08422f1c25e81250812043e08793311f81043e0f78f7904124d4481893fb26a6043c83582271ce904963cd91890249071e0a892fc824b1e6c30385091992006600c80cf0d4e5c6205ec8a70faa1f9c1e48a8280b3566c02982391aaa00c42c68053000628b45288a55174221bc0b38a128063071c05e81252cc205940298afd00b22a544448bc72e424514421803104ae12942d28b5a80b305140b28575084e01641348bc7094a02d417041c7817a04940b28053038e4f9c5e381c7017a0494b30816500a6163457e8bf5028a5c84355951d101245142a2868d0f9e210c287967b08722d6c2d284b5019e12920e3c0bd024a59840b28afd152a155c5fa417f80ea014a0bdd31b043216342da88a70faa4c6c35589c314b904960298075017a014c13793e7024a07040e3805304de04940e093e7014e02f40bd8b0b07ba05141e98ebf2a3a5b143468271287105ee05e805304de04940e082dd05c60c0c6598ae1063608ac1688272824b014c13793e7017a04940e3812500a609bc9f380bd0b1a1dec1308b9d16160f440d181451d7e17942a2880710124514b3d87f30f9e226c5b48bfd0a1e16e4b23845102fe0c1c0bd4261817a0494029826f0b0e0c0c1d68cb313862bc4422967b11162b84163824504560982092c12504df02f498d826f0cba2a82137c0bd26361634029835b075a32cc5678a6b0ab6530a10ccaa3196629b20e3cc2119662cfa05ec003038e02f4ac1821884370dac8434219817a30b40018053017a4f9c05d8a5513de284c3bd81a1076a0f4412b8a0d048a35544fc83d506d6086c10c40bd800602ec50f805300ea000c51680bd00a609bc16e82e3000602ec506831b05a207bc139c4d320321dac80e426f80a6000c50981f92cf6198c50681ef06f902f6b3080bd05c6000c3c983ad14aa27e44f782730433226c6c640bd80061e4cb30821914aa27e450980bd1419086600180bb04ae014a107c00313dd070617180cb0431049611c8053824a581c029412583c6000c52a8053041e0b7c0e08d1300a60b7c09281e3000628fc2c8826f13de28341c28a5084df0f5c2c882472c56226c392420f83c6000c52a800303c60704509800303c609bc51f41c180a60bac18f81e30006295402982eb024a078c00183d505ce25941b5838d04f5014e00181e3145a0704a6280528383078c00181c1038f02ec50f41c1838e000c0f18125142628fc2c883ad03c60aac0e08a50838f54ec029407d800628b2029c00303c6295400181e3145a000c0f18a3f000602ec0f18a1f00a6000c03e8125038e083c15e424f858609ca107c3ad024a4654421867080a7000c0f180bb143e000c0f1800f148e01f413c8281024a16441d6800303c60aac35b805305c6003c10782730c59083e1ee9439049e1a9c0678a330032083c17186b1096a4b2c50391ab0bae0fdc13892ef25910a0613c891b00f909e620a807c84e7268c0ac407d8006078c03e8a5484df32dc528407d8006078c516800303c602ec50f800303c60aac092807d075a080a03ec00300f9090e1d6886e838313040e0422d8cae1bfa0fbc00313f104de32a840c824b000c0f1887a80fb078c509402f815203b2009c58305ca0eec1ba8403072a106c1cb80a9050a1a84234800d04e5000e00182f30025008e0cc819d00ee0492001c013005e0e24009802f082a4efc01182430b22000c2ba81370b6e30848ca889a805f004c017840700fa008c1218003045a101c2c88c0f0ace07da116c575173a357460f407d802600bc011800304860a1c3018407013a30842ba836d0ace01f204ad145228208b48f289972821) (ReplayFast.packedGroup 6 0xa43cd80b1081600a4007807100a2001c04040b18052003c038805106e2185a040c2df0102185a007c30300e20144014800f27ce241405b899306ba040c01480b106d60f543a0800f27ce1e6c205937d1e160b7c1c681351aa60d3205bc0290162003c9f38120801f02c4014879b001e4e3416f903a8163014400385af00e31974014405180e200a48ec80070f3602ec5f480b116fa014449c40b1880a00a2028c0070052476402893e7158a01c452392250ff2208c47c83db0f360d7416281ef2c660dac918873b0d1a4a7a038c0b10051014601491d9000e01446248071148d014601483db23b2001c3cd87e912924e34a0c82c305ca0b7c5628baf18922df412287df0abe09140f7832480531c8c0149507000e014405b80072a0e0144014853722c2057c6d8874128ca10aa05bc01d001d00a605b950708d602e4a8383a5000e020401492250ffa1fcc081835d030201cc24a40b78172541c05b800f000e020412b840900520c6c0f7827f2a0e001c04080b70172003c12b8409005207bc1d2831b0b0e029c08d8107015e1c2424a803b008a3e2205cd03b016f001ca838051982a1e8463540078f36001c02882df1ce1001ea8380b704be001c30b8007021e541c4828575016e264c58780511b0635544cc40b780a2001c087879b01721e7405b82f30baa2c3c4828bf5171215740f7824b2c523de42618d2881731e6c0288007021e02dc179934d07aa0da42ea838d075611e4587890513322fc40d083cf01e61dec4eb8b85048a07bc05c824b2c523dcc14c853d1a02578c442814f0ff103ce0038c71016f0144058c3db0f364e341ba823481130e340e540518e46001e00387e90422001c1738007185a043c00382eb06d6022402885750162259405b814504260eac3cd8129094a0f3c6b888070ff6401c0db808517c24b7433982a9026e2362028c17d01e601441ae8a9481e72a0c1628a78816f12445358afd26f20d7408187fd0fe606040398b168113001c3f4808907aa0dac08789ef016227e450f80b705d625941c6858d0a120c6c4f789f9143e02dc0d0879b14aa1dec0798a13141a07bc16280512032050409e87ef244607344a18f1c82830d3c1548930816f068451f833d1426242405c8a0c816335540034089ab06001a008c8d504320752003d507000e02ec008802986162f1a008d507021e11ac00383a50022084c2ba8509081e006424682012aa10046a83810f000e0e94109846b0176095c2048d730236401c3fc87fb228a2114008972106be123434b951708010046a83810f08d6001c1d2811b0176084c12b8d73200e1fe48a28bc718421794246835d07be53dc88b400780221314a838011000e1e8401484cd0456314a014c79b2a0e004400387a1081200a4629810f08d60dcc04487390606142400c84a5019a12341e5858d016201dc05b87f90ffe451440f81cf016a03a404280990752179ca8d40b78aea44dc6e080fd010a174a058d5070112046c20480070f4200a4629879b021e11ac00880cd091a0f2c24a858d01621fe48a281cf016a03aa058c303094a0b441e58373076215d489b8dc101fa021407381490d7641fca0681ac8113541c20480070f4200a4629810f08d600441b980cd091a0c0c1d8858d0a120b8c25280b100f2038406f808881630c0c17184a50796163405887f90ffe451440f85bb039e04f405a8373033a039416c8085245e07b41d440b186060b8c25283cb0aea0dcc1d8858d226e370407e8085028d00a6a83810f08d6089ca434011aa0e001c3d080110a7a00a412b8a6718a6123424a83cb021e11ac2ba858d097a16cc402889d027a1fec15891368053541c008853d000e1e845fa840904c205046294011800e1e84a838bf5021e11ac2ba811b1916134408687fd110213a4008825718a6108424a4011aa0e046c087846b000e1e845fa840904c2314c00880cd091900461e58a18800f09a42628029099a09a4014879b000e0b8c35380cf2bca08543108a3305524942003d507021e11ac93e840904d20dcc1819595091a06842c684a50402066c3fc87ff228a207c0e681cf016a02dc00380eb058a02d40b880e91f4634347cd8085031e07841b083531e1220c40f88010800f541caca848d04021634087846b03361fe48a281cf016a09a418184a524fa10241b980290a12001c03c80e10113373c04481130536538c0584007aa0e565424682010b1a043c235819b0ff245140e6813d0ffa2204003826902361254268857506e606540ce80fd09d2115422b82d91c59066e284858d2a0e5654246810f08d600a4134840924fa0c0c25285751b8202140da80fd01110526162824506e616340738149016a073c403880b1116209c131829f06661d84730414989a216340cd813d039a406c40388090e4e21fc3e787731b6e1c4422484e6811308041b9879b028e373c199890d0e3618841b983330e36243404480df0ec212d437a96d31a45051e1628245032a039409e80b5039a201c405888b104e098c14f820b285102261b989bf033e3ed49a2807701be001410b82311f1e46cc7f34007aa0e10241348303094a56542468201021e11ac93e837302e215d40d0858d0b66201444d889d028e05248a287fb039e370405b8089000d098e0f693272bd6098a003cd251f660784003836084d300a4a838bc704ae))))) (q (q (q (ReplayFast.packedGroup 6 0x36f407940ad834e1a9c05640bd805202f207bc11900f902f602d807100fa076c05e80070062007460a40bd817a016c07b964d182903de05e807100fa076c0d38007028202f4585812900e201f40ed800707a6307cb6285cd182902f604080bf02522c2c03e856701ed020603e850900e205c400385ad0f76227a03ec05b000e000c040807d00a6161c05381a703b2033c6d589f71f06242c36f407d80fa0204003814280fb04dc03e8081000e014c001805b017a294406bc01d003102f60038003025e0f3402985cd148d020600380032cc227e40038031026e014c2c3800300b60f4c05e807d010228dc5288a0d0986123a05ec007026e014c2c38003017600a40978a2d26be48d405e805b000e13dc50340bd80b6001c711889b049e48a2056c5a11f06035c05640b9913a229c3fd87d5244a270c55040ada552161c234828718fe11042b680ad09b61bba04dc0070135016eb30805a813702e4af1405b80b62bc402d80070006097c57e809b021e02f402d800700a605240038a6b26362cc204dc0070006097c02d8afd021e026c02d800700a6052408d80311661046e2c7811b075a21bc59d411b80522c2a087c0bd0136016c003800304be043c5358afd0b1e001c2829224821f02f404d805b000e000c12f8afd00520f442c786a9021e2c2a05ec05b000e07da04dc10d00b7016c2528007017a046c02d809b017a0494541800700a6052405e809b00b600a45d784a5000e00c465980f71736130c5c841258cc20f4c2c88a83094a00a40878b9c817b016c00380031425026e05e805b800e000c12f805b024a053c04d800702c600c4029815502922fa208dc5750235058e00380310287014c0018149148d026e02d8125029e001c001825f0286001c01880530b2205545f4809b17c105562ba80070235050e00380030285053e0a78575000e000c12f815526f22fc447384c317a10556003818c829f15d4003800314a20bc447341438aea001c5218729143d049602d8575000e000c12f807114aa2fd408dc3b50206052a02dc05b000e014c08d81250062053c00380530062164455f809b15890496003811b00b6014c0a18125029f2b140a4d20d03560e9c2a0865a824b001c09281452a3a1a3c5654143ad3a0dec5654125800e083a08dc05b013b01c4567405b800e000c12f809d023604940d3800700a6029c0a48029006205042c383cf0b22068cb3d92b1241a2df491a8663138e2fa41be835b169a530cb3781a500b6050c0b14149800e00c40298003241a291a0a0d20d1829049604e811b0282001c001825f029e04940298587014e069c2c892b1241a198c0a483ad10de319a0a4cbe7179a130c2a34141800e069c0298141241a00a460a414180fa0496003805300521644001825f028a54743478124821f0eb4087411b8b220f3c003809d0236000c12f81410292055402980712cf6168464388430b4a0e6c5ad4155800e00c4029800304be59ec91a81c5021e2fa20a4c0070006046c0a0803100a6291cb3d85a1141a321c18c4141800e00c40148c150b22001c02985a1181e321c283411b800e00a42c8800304be05040a4814f023605545f880070006097c48988ef108236f45f04155800e0f3c2c88053075a0d6ca6195ad2cdd046e0aa8bdd02362f9a0aac591000e0eb41ad886f0bea36f462a414f800e16440018a51048602c20a4c029183e5b141bd407d800e00a403e4141800e000c0a081490d5632cc0a285712a3a1a3c5ef4149800e000c0a483ad143d05262c8800710de29042b88202828301c400381410d5646142b8880d11de14420a0ca2b144e046e2b8837a813b069c003805300e2027401881550281027601481a7000e000c12f805300e202740a0811b026e05249068bea8293001c02981a700e20e6c4258841028f4834038800718d2152c61b4141800e000c12f8071025204dc5fa80070b2201c41cd884b108236f462f4137800e000c0388a54813b001c0018071025204dc5108bf3013a130c5e94137879e001c001807119660eb452982cf07e6212c51c88410a9504a6014811b80e2308208cc0711002076a04dcdbd0b42026a087c007136d04360388b3e81ef001c4d040f380e2317a05ec071177901d63d3862480e3001c0bf8075000e01c204ec3cb000e263203ac075000e5984001825f15fa001c001825f00ea2fc4003809d00ea1294001825f0162109c2c880530792581c16780bd246e0fcc4219145039e02d454a8587014e2254b2b81f8817b001c2138075152a001c02980b78efa169c55340b1800e000c50f409d80ea581c003800304be2f1a03ac00700ea078c359809d00ea001c2ba80b722a2566c05840b7ab36027403a960702060ed42ba800702962c2a04ed59b000e01d40f186b3013a01d405b80f3000e078c05e845d158902f6b4e800714d602f432640f3800e32cc53540b7813a581c5504075ab36001c0bf809d000e000c02987930d6602dc1d689ef142602c452882cf07e6412c422810d0ff6290c4b4808500e902deb03800700f902760038053014e02dc03ac5a7013a01d418740b7800e000c02983030b0e029c0d385a700ea07e405b87091d5e485c51140b98ff6185205bc70901ee0a92058c3cb0bb102061f3811904c901c6359805280a3001c565931b18cd00a600393e700a5003e02f816e800f) (q (ReplayFast.packedGroup 6 0x14cc60d40cd8006306c2c091df0006306c5fe8539181e03343d980d1183e301c47f90e0819b000c9f78c1a811f000c60d857f0afa4cbc20f85811542301c217843126624704b3b85df001200ec0738b69011e3b646fe845b0199039e14482db237a534a06bc003284a306a066d0e926623b4a012c77f0f020092065c3b12542561205fc38b248902f603184468177000c5da40b9800631b2058c581272d014e0148031800600c402980b115922cdc0018bed00560db41ac82d7010e316c29e90808163566c00180530d6e00c40158ba517da318c5648c6f075a0f342c980b1166e21bc3568bb48163000c6318c6f0b260eb435b80cd03e607646269643170619ec5da40ad812a210a029c031000600ac5f68c6d00322ed41ac82cb06da3e6a018c53f276a14fc056803102ae2cfa018c03100a602b429f8bf519360ca462940ad8062014c29f80b9015a1e7c16a83cd204e25aa056c79f075e14fca128593015a166c64d91df128e15bc05880bb26ca2c8c594808f0cca4da41ac82668177055c05f40b184a62bf4058855f26ca023c40e8b8c815b1e7c29f8dc9108645148a091e5282202d405640b199362f6a029cacf0a7e014c0ab8a6a80a714fc2e4879b079a509454a8acb016214fc64d8a83060a2ad2018c03100a631ac05e80bb16fa044459840bb8a7e1e7c1d8859710de2ebc06780bb11c60b6c3468b5706b2530a05ed42518cd014e0298b89006202e402981110a7e02f45fa83b10a7e1c0c2cd85c9128e1e6c5de8c5f059e589a029c0b9006214fc029808b8f72477a029c53f1936022c570879f0b260f341d8853f0196033c05d88e305860abc15382ad00a5032e1d8886f1695022e29f80bd0a7e022c57e938723be15bc05fcb230f3e164c3bd81a115e22ca4aa184d111d223bc41d87fb047e4d9a045c5930a7e02fc05e83b110de2e9c1d8886f06b2022a05fc593076221bc29f8b8d017b0b6c05dd1df019e4af447180eb00ee4b9205cc0b90a7e0db41ac8fb4817350945f84031a6fe2b14535853f284a2a5401883cb15962b3c3cf80b19302210c8a080cf282202b634688e28063509454a8acb159e2a0c3cf80312a85027605493a681370ba40ee80ec8127352c095408180062cda03ec00318dd01c60018b8280b71c0402d911108ae43ca02dc45b2ddd01660018c3880a7442c1f9405180062fb2018c8f10faa0ff2014c003183500760018824800f033c2d0831308d227fc0744003800e007400180ba803b016400e8c2d00b5007602c805b003a0144b26800700622fa200ec05b00b2001c0298051000600a4018801d000e2be450d842717850166b30805115fa01445f8805900e2001c014857507a617340294071800e00a42ba807100b21aac0288be880e30144058402980a200a454a405981960146003807d0b1e01442ba85b5000e016c14881a10aea0ed444d889d0ff625a4a30810901fe01c4912800313f20164b268a4680e34514145405180e201446aa802914d5014602d807105be01f42c7800700a600a4028836b2be2226c2da969d029223e2028c05b05be163c003800300521424018836b2be2226c2da85b90f26024c0284071813a01c4003809a80e301c403e8007000600a447c8081153901c6056800700a601f402d80290172059c0148071000e12440bd40b9800e32cc64a86aa815b01f4003800300521e4c056409d80fa163c003800300525a74040809d0b69026e0a4805280fb001c029805b013615d403e80bd026d01f604d83b50aea001c001805b00e201f405c810302960434b268c6a817b48943fd889d0b6a0524003805300e2059cb9340b9800e000c0388a4514921cacb2689fa815b02044f5409d805202e44f5409b80520272040c3ad0052001c0ac835b090101f603880072636026c5224029805202fc056808100fa059457e80bd01ae0f34014808100fa059403881db000e039c5f89549108605248a2972117d1039e07b808100fa05945ad402980fa02f40b28081005203dc91b805b01e201c40ed81c101ae163c57e80e717c103c6014807d02ca020407b923701e602f400380f10b1e0f3427d91d281e303dc05e808100fa059403881db047203c2079c57117c103c6038800715fe2fcc5ae82bf0c6e2f8a073c3d300b6001c2b884bb1b79035e040807d02ca032e0388bf481030204056c07d00e2076c06b805a810302f403e80cb1386212c4208007010202fc05687991675032e04080bf00e202b459f4081800e02f4040858f00fa0d6c1d694c30d1a0fa403881db00b616b43dd80e707c6032c0e98ce31f7a0e3c16040e7800e01f4040858f017a270c42588411b7a02b45944081815a01c402d80812c9a2cfa040c071017a0fa40408c6a815b02f41d6807d06b601c40ed805b000e16441e58db52cde210c05a95cd021e03cc05382e301ce02b415c806103be129c1c580f0815b01c403e81db021e001c02d80ad00e201f400380bd196631aa087c07100fa076c0538007017a0d6c1d68db5108645042c8810f279e1c9ca61868d079603cc02d966f016a57345a6813d130a22da087c07100fa076c0798007017a0eb41ad8db51096210465981a7028d03ce038807d03b6001c05e835b075a36d42c880f329861a3442588411b7a0f2cb3780b519663e0c62b40f3800e01f42c880bd06b60eb46da884b1082) (ReplayFast.packedGroup 6 0xbf40a881e70f762e94218809b01b200c400540d9850e05c41df85e706620ffc0cc81630ec21d347a9908f215e0d4485a92472372425a04dc0770056037cb4392bb25ca28ca024c0970d1601e40b5807700460bcc01782e900a60efc2f38d7b066205f44868cb513a605440cc4023805e025c2d0804900f21a2c82e84dd0056008c220873d0a55012611e802f805e01241b983750822014a025cbcb1a2a1b1c36b912e805f00bc0ae818702a6077402480ec805f00bc024c373005500be29b802f01d60324024809b09ba19a407680a50026065c291804b088234f2024c02f0026025c07680eb0142029406480210cd2012442a804b0a6e065a025c4dd022a06442c489ca809300bc07580cf01da0a0c05080970192008426e8d5f01f64462017c09700ee1a2c93b804c8047025c03c85f924f6025c34580790bf2004c0b580230b1200bc26e80770cd2012c0c785230a0621542b684a90df61d3c37c402f8a6e025c03c85f90d16137429185252de2004c04b80790bf2008c34584dd0a4606640b5858901f601dc334856b0002081c2b680490bc212a415d802e804714c4011402f82f6025c34580fb005e03642b540fb8b8250f206cc0970d16137403c85f900ee19a40b58013000257e4afe82fd283e04540c785890a4615b425486bf017100be04b868b09ba01e42fc80770cd205ac00980e9005e036400095fd0092507c07d962e8093137402440d9812e1a2c26e80790bf201dc334816b00260a240d08619283e333c024c1150096063c2c496890a4500be10380d88027025c054802f00ee01e434580130bc617c4180818d009217e4a0f8733009501262348097005e1a2c00984df0efe02a402483a3080e05fc0c6856d00ee0c0409d85f10bd6027c223920f00a60eec8fb8402831b1a2c26f80770602178c03c85510e12469408a85690e321402009c0490152004c4ed93af0319004e017807902fe0124054809f0bbe066c3848497234a180c009805283430e34701413b830e04ea0cdc09708d200bc03c8553033602a4024817f0bbe081c04f805307760a141ba88c283371104295863f2a6900be024802e831b02a41d181f513b602a40c684a082ff012405480ed012e02a4024846900f21a2c0cd817f03424eb424f8ef10aa63784b4381891fce016463a8c8321c5068604b80a9009203a406480791af6106a0bfc0970d1602a402480e9074612b40bf858309b21c2424b88d082ff025c054868b20ba11a4294849f0aa60544b4340498152025c01580490246044c3458a34809300ac02483bf01520bdc1b2832d04ee07ec95892bd01be5a7c1ec4049809209dc0bf4049834200ac1df80a9012e069c07281a5019201244f48d7b070d069e03b807901be1a2c2f38d7b14665a1c966832c834b0ba499e80a905b60b940d091b901ca12b45118ba50f7613d20d0c02b0152025c25780e500ee1a2c82e92e482ff05fc0548097205212849d7922701ca03a4345852920ba00aa0bfc17f033702a4a45418da64e1e920bfc0c9012e00ac4f4902901524a341b9952682fb0bec1b988be82f701dc8de4167a05a051a08cc35f06ba03c42ea811882cb05c40d7961e8007000c576416380062ac2015c0030055011e001804682b3000cae341578006590a0aac0031411053e00189ce8297000c5a44147800631320a1c003159105060018c5a826f000c596412f8006318a095c00318c904a60018a28824b000c60c411d8006287208dc003178904660018bee8223000c527410f8006292a086c003149904260018b6481ff000c54f40f780062a42079c003173103c60018c1c81af000c59c40d180062eda066c003184d024e04991488017000c60d808f001614cc60a400b8c46000c0668c1f1836034400589011841002e60380cd183e035c51685e50006033460f80d7145a306c403887f27922ff4607800b09a210842bb88b9154103460018c1b019a307c28480d10872166c06b8019080e24049549227145a2e741008b6918421a3405a8145048a07444058827058a0a8a068c00318361654047853f12a228b4610814501a2473c2f240cd8006023c60d853f0006033460d87a9000628b406680f115421e6c0a2808f183630842f2951d0a72201c346868f181e1fec5ce9007019e0f7443a927c81e3000c0478c1b17fa14e400540cd800628b45fe8c1b135236849f78c0f180e2a8406684bf08421f0c7e040d18006306c28784d10a72303a047c0d101e2023c60740f1800604f460d859b01e230542e18eab01e62c2c60f814501ae28b2047c00317fa138c0058aa11836166c07893c10b86301c079808f0f72108460f90e91eb6035c8318003145a04145858c1b0b36305490e816f19de33ac67680f9015e4a5c60340f380062ff460d857f0afa301c60784bf0842023c87440f18006306c23b8003183616645fe93c1180e307c073c4bf1fb5034600186d5183503360828f1119b602be082857909a216540d183270d3a06ca005c003181e306c9cc8b69001602bc6038431084203349e58c1e815f002c05740cd8d6e12fc332868721d9002e00180e7019a2c2c0688c150b2a0024006800b1836160430588b7226a4d3c6078037023a0e341c580e5145a1fbc05a8145250230840e888090f9e4574393834f0ed64fba073c0032802306a068c003183616042cc85c30006))) (q (ReplayFast.packedGroup 6 0x511a09bc5390a6610bc8d28da100121fbc3b5875106a246e446f869a8143022c00f83bf05ee14e41b3950b0142469499380450669028617b83672a16022c00f85390a660efc2cd939900860ba4050827d04ee463419a88610d024a6caec844722650286174801f01160bdc1b3950b027214e41df859b2732025c02182db013a059c3cd85bf0ea21d744e98287065e575c66280a12bb25bf409b85e70ada0394255842d1855059e1b38533247604cc0b39713257a2374aae416782660d9cb89920e8273166c3b3865902d62812092cf491c5e05cc78b41199e8e05cc78a40e78d961ae47f040a18086576416d80a101ba47741a891b911c1026e7048e0d08aa3842045c2e505d202ac01583670116026c65287bb1a8d026e045802b077e010c16d809b014a09d4073409b85ca0ba405582db011600ac1b380e5281a34d43dd809a811700ac17482db05ca037c0458d2f06ce32943dd8ba51f7a3e6408c835f044a085c09280f31fee3e1c347928f200104de13a827703fa07ec21984b88267037c95e850d2595033613a82771585023e3b3900e803f0b94047801f01be0334471868d0b921e6c2cd805719364e6402182e905b60b0cb3081330b9e313c47d83f3108621148a087fb026e29841008a7c826f13bc02341338b921e6c64d80470b36015c099835f07ea21143fd95850f360fd442287fb205a132c62e8b29109a1ea462f413386be1e6c1fa88490fa22a0c565818715550336b3082e905ca02ac16d80bb05ca00a4021801f01c2037c01581390116203c4219141019a04cc09b8063025e3e0c03d803b094219fc18b4137a44e12d42d385a10d1a04dca08812a8267203c42487d1108a1fec421914105b6000c1af80df05d2050c0408d5702ce03f40de84b5127a4af495d868d28220504097807d0a0213fc2d08b710a421d146a58132837b010c0de8063028204bc26a8d0300f506f617480df25961a3405c814700b2061e25f85e882730efc04b935f037a176c03192bc819b0d7c0a183b10cd60202045c0430219007e021801f008e326c086401f803e17243d4801f23be172464d808b05d20b6c06687691852362490781df263d033616d801f23be04e40c380430b36015caec80cd011655741919118819b46e446f920e803f022c09c82e505b60ba4021818706ce03343dd8ba503921c8419595d9013646cc00f41c98ee618e43bc41878272022c04b80a51416176a00fc7bb174a007a09ccd1f06ce022e021802b2732166c8ef85c900ae15643cd81351a3e022c19d833f068209ac089c48b2851039e17b83671d720cbc0c887212bb1022e7898e2b02e63d12021c0e705d2044c0c381f50026326c62782e5011630345fd84212732083c1b6819f033a03d409c80430f8640bc73b822f2175022e073818705d231740fa80130406022c0fb82db022607d407380131936078c1748c4f058607220fbc1f701ce0ba4089818703ea004c64d8c4f27322aa4107c37308e6108430e90bb1cee088c11d822f20da43cc96a902e8407044c4a941c98d322cec1d88577039107de16182e505d2061c0738013273200c49ea8bf115962cec0438c5c81cf004c0fa82e5011e039c0fa91df0ade17243cd81f72732044c16d82c30796080c1d881c987e6210c42291450ff60722101c79b19362ad454184bf0ca21ea44a68ace840350543d48ab681cf07d4b3081f71936039c59141f7a73207d408982e5058659842e491df0f3615bc58b808f079645641f98843108a45143fd8aab03930f2cb7281b5010a03f40e480e483eb14fc00941f39c5a3f7422b8fc4830f061c29d8012830f061c2be8012830f477c009416b8aaa3d32089c01301be038429f81f11a0a1a2c0c3811302d60b6c172903b0062023a0c3c0df002614fc03b80e1030e066403c81f11a0a17e40f941f18aaa4c0a0c3c53f0b9201dc3a9818703e207ce45692e511c507c64f2938a83cf15fc38b93c083c74fc400941e18f5216749b141dfa4365414a858611049227820eed42b07f2011a0edc35f1bd107565f881071579074e16b82d3021107460ee8d3a838b071408482cf0295072e01482cf0175071616482d501e50706041868a83671d6cb7f41b1a7aa022a0d7c3cb29de530203fcb8500e22df42c9807f2d1621bc5a581af26ca2b820d7c59310de2d2c3cf83cd05ee0d9c1ee9355122901fe5be8071285628342c983cd016203f403f8ae1028a0d7c6f341ad8d0e1eec0ab8ffc834f1edc9f741a586b6041c6f441a18356332c1a3818483370b7c05d419786e200720c8d429236648ba0c7c4690b36235c61184b6831b177ca57417f8afe4f7a0bec9dd1c2605e4781415d88f63d5a0a9cb8918e21994629413b90222c8a093ca7719ca2aca08fccd918f205cc67a411582ae56a2077cfb91c5e05e478b404985ee501c08f8d9b0782128a017c6872139008e0b1908680270bcc01180130822014c0098049005e025c07580ed019207744f4969e80270ba417980ab00560ba4179801305b603663dd80cd8b4e0e02009c2db05d20124017809b002609d406e801f237218f425a86592896486a04dcff71f7a08ec71a4013802600ac09382db05d201240178d891f7a38d475a8fcb1ffa088c2428f99019a0efc8dc92d51d320a343b094e28093012404b868b01de01e40b5807700460bcc01780130362) (q (ReplayFast.packedGroup 6 0x5740ba817c81f307cc0fe80f884230ec4335415d9d8e0572107c6490c7a0592094c12900b1016e02d80588407075416b8010840312fc02c417582ea05dc70741fd8dae34ca0fbc4b9189e07dc7d38fdf0dae3fc20fbc1f703f71b2c3668fa083ef3f147d28fdd03eb1b4cb9141f39f4a24847ee416f80ee480a04dc059013646ac795400d80120034463816e83cb0a3c81d406b8d6e1eec0b193bf03a5015635b83670f7633c428480e70fde0154035921d028a07940f9801f25320bb20f9cf091f3605e471041e5832e0794346951d0e7601f20f2c1970d6e1cec3dd90011fde1d547fb86c11fc9076e3288058832f1adc3cd819728962e920cbc6b70f36065c3cd840b0f361754015401182e200420cac06b069904e663e81391d76096c768413984b2097481c412983ca51647328451216d005e03e802900e2051c1e6801680e701cc02c4101820204e4094408b811601620b2c42d00b105562108058823b165c0d1868f282a105c16488ed104e4a7a08ac3c108e9043e0f78050821713c465540f99f421b047d4405981f201640858bd080b301643db85d48217042c5558115185e043c51b830306d60d740b24115a7920162087d56f00b1042e02c93ef0f6e03e65fe80f912a2016207ccc3f021e2db408e811502160ec407c879f079a22aa08ec0f902160ec408a859710de2e8a08ad661162d043e08780f90f3e042c0598c2a821f03e4b3083cd0f3e552442180591b722c5a085c059155616049ec810f021603e4b308059008e04544fa410f80b22aac08593990b02280c8ef853f00b1042e02c8aab0b0259848ef853302162c5a07cc0f900b211dc61d40f9987601649d4811d00b230ec1e6853901f230d46178a37034a35c40878807155645646d140f9962e03e402c411d80b2509461d411b9b42011a08ac79f117611ba085c1150216016208ac35f186a0164335811b22b1042e08d8aab07a61e7c08a801f0f360ec41af8c3b186a35c40a28241100e445c16587fb185e2e8c2be853907c219d40858c2b0e3225bc280411ba73204561af8b6d075e0b441208c34821f2f442c0939701fa076c61a410b8aa65a4204dc09b02163cb422d8f2e8217116422b8f3482030d7c1ae811a81ff4c9cb9640f98f661ee491d40f7845a1462071c0e302360ec407b40e3875a0ed407f40d9ac32050204ec79b0e4e1d243c3832f2b4623a40f691e111160402045d69501160274740400585be00143db8e70800b1b1402883d705be19b41c783bb00e2001430094390171001633683bb0d8a014400282df26a64d6481889b906920d0c0ca810d06ba2772055d0ab0d7a42b2002c36b000900fe3f7807a800b0b7c002810a807b1e6c3b8400585be102c16f80ab01b20f744ba86c528160e341c8839307760d341a782b51316045412680f901c600f4002803f00a20d747b98f0b03de040c53c403f823a0554300810e800b262c37380eb01d200d44f6803f0009038e31a81850d16038a07cc0e90c0a03e40d6c57f08d2214a08ac7b705be502c1dd88170f6a055c36283dd071a0d3415a898b1efe3e9c1148fb881b30f749cd40ab85664b42043c029010e04bc05c82d706be02dc0408241075e01c41e580ab1ae245144218337277e2e9205bc0e7017102ae05c80bb0156039c04040ab80520f24043812f017235c48a2884301560cda043c11500520d7ca3b8081017206b405d884d00fa0b5c05581f325a6051c06c814900a202dc0a08087028507cea3b808100520d7c05c81ad0176213403e83cb05ae0fd442387f325a61d1c06c80511532050c41581f2822b06b401480b905ae07d41768114835b00a4a3b808101720b5c1af943500fa2e941fa8843232a06b40fac02900e20ebc05c82d706be039c040837710864504120812f0b4211a40fa805103ee033ca1a84b700fa2e94adf41f7817200a405d884d01b24b4c03e41f580e20c0c01596290c0107ce0a084cf00b100460088219150d07565f8810303a907ae2be921483cb42e4861844d1cd1078e0f180f307a203c20f1c3cd079203420efc3cd00f9072633c8ca903c906f62078140830f1dec03e416783d61d2a09cc3590239039e0ec80e71aaa00a435b813903961e7c3c18e7e8273007c35b8296826f007c8b940e7ab3601f2066c1452a39028686780a121ba1b2c86d40a1a19e028436090d881431af4867409d889e3a52045c45b1059015665287ba8087154c96c402da472469200fc0a10116166c9cc9661003e010c17482db0a6614e404e81370272039c01680df1a5e04cc2e3876b0ea20d44027c7ef248500b609a842d00aa3c3478a8e051e1e00b46dd885d046645fc783804f251a0332073c2e9003e022c09b8139013a028402193990a7204d4299966105b646e40b38641030e1dac91d8da10266092402388612232081c3f781250972313c61580e703e5061e0b384450e7e0b6c8dc82e9003e022c09b81390142010c299966106a21fbc103807b201d059e16d91b905d2007c0458137027214cc05084470012018c1039118826f022c4a8801f0a660ba416d85df243604dc3b5923b04a24b2a09bc533026e46e422391bb06a203243a88910826f166c90784b50b8e037c06487672dd102760458951003e14e4299859b2cc2010c17482db026e177c90d8619013a2574218920f00121fbc2e391bd0ed6) (ReplayFast.packedGroup 6 0x38e1ee8247002650e404340858102000c0a183b1028e01f42bd859703725b9400b8013010a043407480b506be02da02ac2cb0175014e0ab8687038a42ca001c0292a0e54eca6280b900aa0864073805319e204f400181430762020409781cb13750156a628054816f0c848f74075810219ac09740558432043405b8075002e02e40cb80e7010204bc0e580551f5902de08080b729aa00a40b780510286046c0818081043237a409740b7816e00a40cb816f01c6000c1f88843228a08640a8808082df050c03a80b9032e08640738029021a0204108812e82a302ec0869185025d04b634381572165006e0b781510036030c096415193d207240a886350d1603b20e4c36505ee28c41c58acc81ef072407b41bda19642e411a90c28377423c84b82391cc506d67e68fc1046a3f720d7ce93047244120d1c1fd0219066e2bf859b13120642055c7130156283a0ccca55023704343d4811a83231c246d591f501d9061e1438c7e82d3428c84682352125053e73d82331d090526877910304723a4209fcfdd049a3f02095d2bf025504ce2cc91a0825723041a841118a6e257206bc3ad1251031606b8017018a1edc0b5801f11924fbc6d0923b026603548fe88dd01ba0bac2e485390d0e0b7c08891e1085e470490d86950eb2403a088c4b9189d035e00f82eb018a005c3db85c90a7223246d0923b0d0e313c907824912ba12e206ac641095e111c068d6f501c9031600b87b71b420bac00f80170f6e26a49f7923b119255bc09985d5018903363b087f6818b011c09a836b0d0e03bc2af807306ba39a43678e728167166c0cb40ad98d630543cf8c66813b14e49d6405fa3c205346409180809301cc3f8402b96762b2c1e59026802f00ac00b804900be0fa40688147013a0b8c06b80b9062a02ca04ec049028e017c1f480170056007c04e80c50199027602f80bb079203441228049028e053c1d7801700560c0c16180810346409c2d2814310860c548a29141008e5c8409782190b42061c03e883523ca57543c3941102d202d414e813d027e1c9c382862f0d1a1a4422084431466149417a85dd237a02743b5876d045e41e204ec0ad0b49017e00f8071003e012406a81570d0e02e4073802b05ee005c16181470102002c16f83b903360d8c1e7809d02860c542ea960700fa1a3ca0a87ad11da192c413882f0416330449681bb13a2017c109409d928a187c04e40d585d6002a059c0b30285034600f8070813b206c8a0941500f9012600b802b003e0b0c068804903360bac038836f07720bfc0408f4f02860edc1ea934d0f2a0bdc05c8071048a01f404e811c809300ac06882ff01023d3c0a1801f00e20edc00b82c300165a8c02483cb108602ec8a282f707ba0d949aa807d043204bc6c094b68093007c038802b01a23d3c0a180490af2002c00b85a5108a1fecb728085076e06d407e888b108645141e482c301aa04bc0d794b7016a04f401580d106ca0bdc00f8071048a0a447a78143076e012427182c301ca28c40cc8d2f04c6373413640d58016005c00f8071005603442d288430b42321c462807c81a300ac08680d507f2034206bc2e3010d0346005810d0092005c161814306be034206ac01f00e2012400b819b05d64f9c05c814301ce15e408280812e061fe48a29141230a5054097821900f90346a6b9584819b002c05d80711dd2050a024c02b003e012406683b906e20504390852f05ee1d043fb820c819b0124015801f01aa0504a3b821900fa020400b82c3198e210c0a48047295200a2024c02b003e0124068802b0f2a066c01580490172039c00b801f02823ac4097807d0102043434780cc81a3050475880868093005c015801f05860bac17180492cc2002c06880d59d620502068d68b00ea078c1f98843228a034409780810bca0432068c12b01ae03448c28110809300ac9b98140802f065c17182eb0f3600ac00f82c3001602ec1e4862500920bfc086835f018a050c06581bd002d03161ef80c5038615440eb914b02c2037406a40498056065c171879b0c4a01f405d801f00e209141b382eb00160f241d782c30102165c12c835f021a07947588049025e05040a181b704b602d406f80dd0192073c0c8880703da222c1928263028d06de0a08579048a0d9c346890d05421fe440d94872e0606dc0a380fd010a098c199425b89a20794171801f096a10e48dc825b027a261a12dc36706a255a439f838b088e13ac00492e128061bd212cc0810056065c171879b0c4a01f405d801f00e209141b382eb00160f241d782c307da210c8a282a123ca1a3414e80b5096a46e47c540bf872e57fc05f425384a63f9a12bcfc304863f6a129cfcf046a3f0a128cc9b189d093e2cd878a80b3118402c424d88b20162125c45700b1090e22a8058847f114c02c423d88a2016211dc44f00b108e62268058846b112c02c423388920162118c45b00b108be32780588023004446a41c98b4207220e8c01f03a108b63cf846e80630fa40184025804a1bb2115c6e11131089e00f87a484470f4c3e44015802a2ae210ccedb286a40ec8ec9437010d052e16882cb0295021e043810c842b007c1764197832e02e2109c741243907f643e804683e704ec59d40ab8e2618ca025c04b1a2a02ac68a86c10d9642c20bec6531a3d00fe02f803e82eb067c68f804682bb)))) (q (q (ReplayFast.packedGroup 6 0x210cb51879b0166171a027c04f002e022c29c801f013a037c3438083011e05142848109016205c47a487ef06ce477407740b1810605c40848017016249fc08b8f490eae05b2027c0170116007c04e80df0d0e020c04781450a1205c408480e122a603940278f488117027400b808b01c2454c072801f01be1a1c7f440e581be031c04e808f0a12020c00f80e702a603ccb90807f100e45143fd8843290e08b4627408b81be0274041808f028a14240b88109002e03d404580e506ce0bdc07f8cf70b92347c3ad874f243a5bfc0ca40ff81be1424041808f028a027407a808b021205c407287ef2066007c343801722a626f46278509013a020c0478145018e037c07a8367003e1a1c07f81050142054c35e951c8143028474b4105a77a005a07fc01f0d0e020c74490c9222605e407381530f3e04fa07ac0f500b618ecb8b8f5b1eca092c70c40f5836a005a072cf611eca08f470c40df818a002c00b809d07f2023c041801f05865c84b45914510865a8c3cd8da081ab1db441040c792a2005a04ec2c30106023c00b801f018a0272050c23d2211027600592352e4209048a2835b10862fc45ad8951045a2fd2047c0c5011e0274063800b02122bf400f8b3b01aa164c041801705860f3491a879f06b60fbc421940127de45043b587672a861e24578868d019e51bc34380a081ab005c08493d7167d031e0848a6a813b023c0418109003e005c59d8a6b07f2454c0f98b2301c203fa047c09d01ce03540478367018d03063cf8b3e811f020c00f80c524fa042404780491651023e041835f003e031493e8109011e2cec59f879f079a030206ac083003e031493e8109002e14e459490070ff6211459d8ae1045a254459f40c78106042400f80fd020a2ca439094ec813b042404e8b290af2020c084801f0586039c57e835b122e0dfc57081ef06f1030603987f4813b005c29c8192811f078400b4083802e030429f8199002e020c6d08083018e005c060857f003e023c8c68dab274e14cc04e9175031a0024223869a811f020c0638469002e1e0c060801f01ba0384a3780d5031e0ab402f876b011d035600b859b0106037491380e1018215fc9ef85330a721dac3b388c12e49031e23480170b36368437886eb274e037425b40c1802e326c041c0470106035400b85c90f3607c40918115018a007ca12836d042a0f140ad80e501be030406385ef01e903961ee80e50db61a2c14381a082b7005c070938701e9048e08a812301c2254c01880e68247031400b85c90de608541ee801703e217241b6874f2bea061492a80df038103460688233047a39f2068ce870496439a041c017008e034429f807701c2037c00b801f008607c4041868b13d2071a041c36505ee020c36d8397071e57440c1958a81a3011c00b81dd01aa0d9400b819d02b605d44f481f1049e0d940ce81750246057c06840d582de011a068c8c1002e007c06884470b36035432280c3037e0d42068c06901a100ae0158b84836b1b544ae41938afa477c00b417d8ed2016a08dc11b219905be29f801682db38bc7e382391fa504fe084801f0586039c0f980f32d160f2c1f98843108a45143fd85430399049e12590f4823739bc12590be822b500400b40d581ca0354a8440f5833a05d402d80f518f5042600b859f10a20422024c35f0091042606281d9042903fe239820103b601cc7468e8b099232b2079c12714f2199455a40e7818a002a066c13f1c51029655f810301472f840828a94812f15442a985332585019e7e58fe504663f62029d3310aca03b2026c0db02f900e6062932c8047095c7f34021836a00847e282331fa10086121823b1f7d00060008219062a0f0417b937306ce07fc1fc80ff0046008419795d71bf6028c99d820f19a246e40734021843200041b381ff004655cc38f890d28aa10ec06180210bb60132010d573043200041b381ff00461c7c486843b0186515430580208047005c9ad81970f76008a010c31507f2011c0ff83670002005c9ad83c105ee014c22185db00423ae4aa980390fca46e425792790a363c7c0a590d501e5014e1e0937305ee0d9c07f87410b42014c0b680c90325014e3a0836707820bdc2ed8021022a3ae4aa980390aa6059406685208003014c18a801726b607fc3a0937306ae08641e082f7065e4ec4aeb8dfb0002028c033932f012e4cec1078cd12372046a04bc7bb25aa1dc2029c31507f2011c00b935b03fe0d5c10c83c105ee1c7c08481970f76014c05280972aa6343c0b189ed266a224499d927880a7065c02980b88213005c9ad871f03fe55cc1ab83c105ee2434a2a843b0186176c0268eb90042554c01c811b237249e428d8f1f029603cc162810882371d04ab9835707f2005c2d080e7121a1c7ca9a91330d12117cb52926481cf0f049b982f701fe0c5419795d71bf6028c99d92e102c9028e3a0927925a205b44f6860b27650256001966102b202140a18071010201f404a85a1014602ec2d28ee91086321c0a340a3812a005c1d883dd019e0b4405183f3028e210c7c19145228258ac1598d0a812b005c1d8809505a20fcc42183672be1025605d85a5108645140a8836501290216b3080e7010902de03e8051021a165c1ad80b681cf02040a183b10006004c0548383017601f40868597037221bc80380b921a60502042c0850176) (q (ReplayFast.packedGroup 6 0x42aa00ec01b27ce011c1de80171dd5006e086808b002e048447a807d002e3bac1d5803900264e3400283d506da000c02a819701725984040807100d602ec08e8751252605a41048030802b5984040400380a2013c31e8055002e000c1ea800506d646f4a7a897500ba005400e863d29ea5be400d81a280bb4e043a785f280371d9c3b4815c800701440018101011a006c02a81971f79006e02a819700a2000c08086d100364a643dd401b80a2000c080808d00aa065c00b8163210e1d9c8404003809e18f402a80032df246e4a7a8cf10f760172001c0e300361d6c04682f700060f043fb401b80aa038c041801a811b1db43b48055032e3fba02ec04f0c7a01540cb801702c6196430981ba80a301440678051281a013a028c04f0c7a005c028817b01d5014600294c50001013e046805d009e4acc00b935a809f01540468097009e1da400e404f812e014404683bb00ba015400b8137017e013c0548d88812f023400b913f06e206cc205408d80a2004c043c055010d000e02a80030f75014602a8197011a014436880970ed21eac0028351027a021204bc017012e01540cb80510436023204bc05501720b4c038405180a208a402e9347043a3dba028c05d268e005c7b88357011a01540cb821720b61d6c82c831100a20ee4b7f8402812b005c689401b832e006a046c0550106065c04680030f76006a046c08d03f201543ed408d80ba4d1c00b805501063dc40cb81570d0e42cc82b8769042e4212045c0030001021602a819701725984040807d1c6202ea035c055017201c416480ba80bb01540cb8113002e017410f96d701720b3400b806b010a481405d4085a6a6471405d406b80aa01ac05c4075802e03aa02ad53b0cba0002018c01700a23224038401b802e3eb200cd1ab001240ca000c00100a2002c00b801b00620154009809f028e026400c814b06da08dc0a0815500a60d6483e4055821a01d40008051001659840408031013a01f40ef8017010a01544ac897d019602ea02ac00b00fa077c0008051003600c403a8085002e1e6c02a86a7044204c406240858e8216841ad96610102165c0468843108e45143f991e5039a02d409e80d9002e041c4e2407580020144005835b00360274b308081002e04bc03a808b034a1e6c0a080190672059c0a5403180360004028800b03be59840408143006204341ad80b70f360214097801900aa022a042c05102860434081835b002e34e404281350672059c07b8071029624dc0a34085802e01547844031812e00c200dc00b002e02e40cb87bb012a021400d40958f76000403e81970172014404e96610102165c005801710de02ec0678265003701c416a8fac8003006c043801b021a5984005807d0102165c07a879b012a00049b9812f028203c40a284d1101254743e7868d0a1e10e425a920f0bfd03d600d801701fe059c07a40ff86ce1cd438d95730672149a07ac0f500e1006e03e800b062a004c0a1809524fa1e6c0cb80970032052c0098071012e006405d80170036410c0a38315028659840408017084606dc66940b7821a0144b30808103be005c05b94510fc103d6005810d06ce005c168835f1f3503ceb6380d7802e00ec06b40f1ae42179407840ef8afe48ec3cd84690b360c4c0c3860481cf186421b40dd89a218a2068c255137a2dca04bc09902be025c9c5409992a6005c068809920760f744b94099802608642d0839d05fa1a2c23880c32766026425980dd27b646e48b040dd832e1eec041812c81a3005c1ea836d08060e344b9407f81a201fa06bc04101d9032e0ac807d02820204039835f01ae088c1b38050818b01c4168810f1ee1029e00b840a813b0eb4014408f802e03b2041c1d3017100be017908a80ff06bc878404f87164dd2024d0e91d1208e487e402f9cba08e4848401f834e007c005402b814e005c0cd401fa792005c00f80a70335007e00f858126be005c47f802b189208040aa908b05aa2df2015c6b716ee310416a8665040200ba00fd3cb18cd005e00b859b13120314005802b009e04245988049013a005c024808322a6037404783cb0b0200ac02780c5003e0b0c10a9281015a01fcad98843228a450463595d528221e1c09e868d0e4e261203fc07f16fd020e041802b009e2fa2041c0cb0796020c161810706b6023442387f3030201cc04140cb8056013c62b404981ce032c00f968b0106013c015804918ad032e027802b1589031e118812723824492015c0c7002e4ea4063801723be007c0778687018e3fa410c855301de031c00b9401019600ac2cc8109018a007c161813b01e6039c0a983cb24fa39441f940ef802e031c8c540cb802e031c9de402b818a002c063801728022b2c084802b16761e6c077808307960b0c0658c5c8057007c08480c7002e0b0c015825081df005c2be80c72841039671282431c590386708823b1c15037e07080df0496090c73640e1a17239a412690ca81bf399411890bc818f14cc00b40b39fba046411e851b1fa102c61258fc4811f16040e1404f81ce013c17180830212007c00b82c3011e4f243d980b1165202cc06380cb86be032a063c3c70f2e1c0a059ca6b01635a2c1af8240813b4f2c00b408f802e4f2c027408b875a0902027c5090106007c00b82c3011e027406380df009e039c0a980e52e4201fc2c09145075e) (ReplayFast.packedGroup 6 0xa688d823f220100667e980019c5e00041258fde800334c402b8029003200140008469010e013c48e851700a9006602b8019005337d46e186130bf9006600c802921da049c02b90f924d63d74016804702ee1db408d4019810e00a402b8d3100c2006407d87c32382446c06380b300990066698895d003202142b684f1224901868cd80611182006423f40618aaa00a402b844100c246ec04c9325009a470479b81731ed50186698912523820814049402980ae39e474d8613005210bc2198085001246ac04c80a88053184c64e8d31010e11a401480f90082469427881050176458c069405780c239e400280570a3601a49928125009901a602b8513193a34c407c4057993a192c69880571182466c23f40619f8e01cc1189113046234c40268de300c2144c07c40619a6201346f1805780aa13c407c4055805203e402091a50bc6177c43884e0809b011c04b81108093018c02a404381c2383201cc149029e092c11e90e4804f08fc11d8e0c8047443c1188e86800b021c002801700ae03bc0294005802e008c03b8043000a0124075808f015602a404f804f0e9e1da4292865302e90016087800501b603dc03b8027137a008c00b809104aa0a245b94005822601dc0118005002e01340748091006a3bcc95687691dee085c77c4005800a018401c825300c6044c9b04005800a082c01c8017115d00e60028039002e01a48df80770ed201bc7b88217210101be01c8fdb016a01bc0788071045607d47f4406f807201a48df8005205e01dc3b48217217501a605a863b25e1018605a8074800b3f6c03082431fce001405a80750c7602447c780390226005c9568659195a00d469d84a101a1018600280b5002e41b4075806f002e4234089806121e64cec46540618226005c95691b3006a4b02002c039002e094c024810d022601ec83692d50c7a01848d992ad0cb232b400280351a7612844de825500d101ee03d80490226005c0868253007208cc83792d50c7a01848d992ad0cb232b400280351a7612844de813900d101ee0248113002e0434129803921d241c496a863d00c246cc95681090cb232b40028035098e34ec25089bd00d327545af404d9dfa3bfc1198f00806f3d0c7a082331e7d00c69a4803707be058431540278106005c43080b9004e00c4045844700c601a40754031810e039c01180430e9e1494055402780fa218405c80e723765c5c01187690c1e009c067808c804f218400b91bb0152308c9658687010e00c4b8b8027008e147c036804d01da01ec2a68d890ee902e607380b90ece008205cc0e70172094a073c0d725ad02e6115810080f71ad403d408d8d024a6c32f40498092023473b82331d0102ae00b92f50f8a03aa046c049047a092c871405b989e055462e4027817202ac0738115011a027c08b802700b5045e0468077010602e40278d8881cf023405c804f00ee020c6c480ab0172013c046811701ce008a08bc0b9009e02acb3b808d033e05f403b4115808a4672089c087004d043e7e18fcf04663f6a086d093213208cc84641099ef208cc81a400182fe000200fc01f0001017e02f8000820b04cc0004103829a0002080d211000103fe8fe800081f707ac00040f9835a000207bc1e7000103d60b580008087010c00040f191c60002077d3c10001038e47f800081b34fbc00040cba5020002062c6e30001030e46b800081833684000405780ae000205fd46f000102eea34800081734e2c00040b7a26a0002055d239000102a68ef8000813f1664000409d8b7a000204cc52d0001025e29d8000812b14e4000408d8a6a0002045c5330001021e2cd8000810b15f400040838f660002040c59f000101f63d4800080f31edc00040778b92000202ec5c7000101462c08000809f15fc000402d8a7e0002013c001004e4f0400b8fcf128e3f6c02982331f85009e000802725ea11dc00080270b921e6c02181f125ea48e40d8863b278201e4819807701f61704656875b0cb21ea4345852503a2030c09e81831df613943468fe9165254740a9402780024f0400b894700a6008a012ca5100a2005c07c8001008e11a401293a7004e036c077850d23f9009e0128051002e00b4013403b8b8a0662016c001008e00949d38075019e068c02740279f4e07ec7d240258002011c2bf80170cc6009c02e8dab0e1203b4000803b004a235c064802d00a90096320802480bb0004023849900fa017403180ef00a901f602380510932005c8fc816480e3326c000406b80aa018c02e40558002006c64d8055231a017406d806a800f000400d859b0afe005c0678007119901ae972946e805700ac000405d800215fc38480db11ad0156000857f002e166c02a88d701b60d1448e819080ab00042cd80630a5207a448e40518002011c2cd93c10ece36a2027c6b7008e02a40554039a7520002018c989000100a69d38000803b12840fb401b80020a1c3cd8418802b4e8c0004013a4760002001cb0b01822cea000c00316020002001c00302e2021a000c0130002001401440138002002c05d8055017201c41648003032e005c7d680950f56050c1db801500fa02141ea836b028a04743a0812e8003004c000821900e2000c0b88055032e02e4b30808109ae0542009d4c500030fa40004003821a006c04f8013003a000c02a80b9002e055c343808303b6))) (q (ReplayFast.packedGroup 5 0x1fc1f58018803f00b4023814500163aac04a8031165100560088767005a011c0458095018a007c0a28b29002a00c60aa8b22802b00443b380c5005a011c045801f028a002c59180070eaa022c00f8767018a02540a28b290aee13443258351011200c4274888310d200cc95a8014806704a401c81770a160162018c0fd002900be0058eab005a011c021802f028a2c2a017c04301163052008c0070041002e005808b00224d2404080308023005c005802d008e001c0218095006600bc3b39311006a035405b803b00221ebc7d8885f18ee08cc7d9403b9e4e3c8c1198f248067005c005803b1f42001c021802d012a00847888767262200d403380d5016e00ca01dc00b000e010c0168095004201a43b39311006a019c06a80b707d6004478782331e1900d63b380f500a1002e00381650ece01fc094804300320fac005403387d60042015c0351c29009602b8f6304623d7a003c095000e00ac071400f8082011405b4003807605140014007812a005c029804f0026005c04a8053009e032c06b93ad11524c9c113806101e6006c0078033008600b4041809d004a001c0258b851b32124cb7e83330079001e90d8007018500f65f881d52c82307a007c1ab03520254993808b005a00f43f7800f2d8e326201ec561073215641cf834f0ea20172019c08b005a2304019839f073232fc1a5403380ca022c04a895d0066002492b96c7275a1dc484a805480670194045809512ba013c8d5844725ca17ac2ef80bf006610d494a8287074200f2032c08b012a25743a880c0808701e4053403f81460c0c08380a4806b386c11d8e16804f010c0138f33047a3cd2013c043004e08c47984029a65217dc4ae818b017e1454027801b2529003600692af012a023c02091a50bc61454998801701d6006c0328b6f01f1003604a8017006a059428d971700da230404386470bbe00b490e800d013600fc1b3876b06d6081c014840d004a080c71c403f802e5c7201ac0170312204c01a8927031200fc28d802080df033411880b080af08f411f8f66804701bc0118057047a3a72037d11f220a08fc74940578476008a017c0570379006600b8019005d01a600b8fa11f3e08cc7ce405780ae08cc12190c680c3035c8d24057a17a08ec85b405181b603fa026d2e50df900a6028805c80330064119824b1cb5006672c823d2111001e064800680030064000823d1fbd000600080291d1a028402687671d3d013602680011d1a028464e802902da34c402b879b009a013c9d7805c80af0104b63810b01f10136000816d00523a340508095238100a600080291d063a3411d8e9a805300a4118823d2219) (q (ReplayFast.packedGroup 4 0x304430400380020044003876b0eda02540068165275a467c007805d0102001c3b68165008a009c04a93270ed6008c3b28759011600b43f7801306d600fc00196652891004e012802a801b0004003876d012a219c01040018026001c3b68001012a00342b2802080270004003876d02ca02540069331011d000600a8011000e1dac3b6808b005a025400d80130002257400c80552332047a000c00101ea033408186cf189e005c32380d900b6319c62e8acb167634640574013802e14a4031801d25ca004c06d92ca803310a40144015800e1dac3b6808b012a00547f28ff7048608c47e585291c690056003876b0eda3f947fb823b1fb100460168047001b013c005c0070ed6004a003c00b000e1d9c06040078116001c00681651182002c04a900f1c8e4a34234805e801b002c003808b00d5002e003808b005a011c005800d0022005409580df02ee03947144003800602b2006c00b24d60032008c011002b022c055800a8023002c0458011118200547aa82431eb1005600a8f67044a3d4200ac2431e8d00460038f3e8017002c003803700221d54005802d008e00bc00a801f006200cc1a880070ece022c00c802d012a4cec95a80d511d60d7c01d4033812a051459480dd14d500c60058eaa803f022c00f809518ae055462440198252) (ReplayFast.packedGroup 2 0x14000808b0006001c3b6876b0012003c00b806300990026003876d0042000e00080070ed61db400180170dfd000e04a919f00150006003876d01160254000800300124eb4006800f819a01bc072400d817a012443040098116001c3b58009088e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39098 : (runProg 6 (evenMask 217) (s39098,get4 s39098 0) p39098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h62 h72 h80 h84 h91 h100 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39098 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3456,(R (R Z7485 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z930 u84 84),Z4955,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1650,Z5718,Z1650,Z1650⟩,⟨(R u49 Z2524 49),Z6737,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3710,(R Z7636 u44 44),(R u65 Z232 65)⟩,⟨Z1139,Z5111,Z1139,Z1139⟩,⟨Z1937,Z5978,Z1937,Z1937⟩,⟨(R Z2781 u126 126),(R Z6849 u44 44),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z466,Z4087,(R Z7771 u104 104),Z466⟩,⟨(R u93 Z1299 93),(R Z5258 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2185,(R (R Z6294 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u49 Z2895 49),(R (R Z7145 u44 44) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4416 u62 62) u126 126),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1474 29),Z5499,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2359 109),Z6436,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7407 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3533,(R Z7515 u44 44),(R u65 Z31 65)⟩,⟨(R u20 Z996 20),Z4990,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1723,(R (R Z5752 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2558 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3761,(R Z7666 u104 104),(R u72 Z285 72)⟩,⟨Z1170,(R (R Z5146 u62 62) u126 126),Z1170,Z1170⟩,⟨(R Z1973 u104 104),Z6020,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2820,(R (R Z6932 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z498,Z4156,(R Z7808 u104 104),Z498⟩,⟨Z1344,Z5281,Z1344,Z1344⟩,⟨Z2236,(R (R Z6316 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u124 Z2988 124),Z7237,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4548 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1495 93),(R Z5542 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6488,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3274,(R (R (R Z7426 u16 16) u80 80) u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z7552,(R u65 Z68 65)⟩,⟨(R u20 Z1015 20),Z5038,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u103 Z1808 103),Z5796,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2613 113),Z6800,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3823,Z7696,(R u72 Z329 72)⟩,⟨Z1200,Z5177,Z1200,Z1200⟩,⟨Z2044,(R Z6072 u104 104),Z2044,Z2044⟩,⟨Z2846,Z6957,Z2846,Z2846⟩⟩,⟨⟨Z516,(R Z4216 u100 100),Z516,Z516⟩,⟨(R u91 Z1394 91),Z5420,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R Z2290 u100 100),(R (R Z6348 u16 16) u80 80),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u124 (R u91 Z3035 91) 124),(R (R Z7298 u16 16) u80 80),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4667 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1532 93),Z5601,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2482 u104 104),Z6550,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3319,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,(R Z7581 u44 44),(R u65 Z117 65)⟩,⟨Z1116,Z5064,Z1116,Z1116⟩,⟨(R Z1842 u44 44),Z5853,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2731,Z6823,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z391 72),Z3868,(R Z7733 u104 104),(R u72 Z391 72)⟩,⟨Z1236,(R (R Z5220 u62 62) u126 126),Z1236,Z1236⟩,⟨Z2133,Z6182,Z2133,Z2133⟩,⟨Z2867,(R (R Z7076 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u91 Z550 91),Z4334,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R Z1436 u27 27) u60 60),Z5457,(R (R Z1436 u27 27) u60 60),(R (R Z1436 u27 27) u60 60)⟩,⟨(R u109 Z2321 109),Z6400,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3092 124),(R Z7363 u44 44),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4730 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R (R Z5636 u62 62) u126 126),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u113 Z2507 113),(R Z6610 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3378,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,Z7490,(R u65 Z19 65)⟩,⟨Z934,Z4961,Z934,Z934⟩,⟨(R Z1656 u80 80),Z5724,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2529 49),Z6754,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z264,Z3718,Z7643,Z264⟩,⟨Z1144,(R Z5117 u100 100),Z1144,Z1144⟩,⟨Z1946,Z5986,Z1946,Z1946⟩,⟨(R Z2785 u126 126),(R (R Z6856 u44 44) u104 104),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z476,(R (R Z4113 u62 62) u126 126),(R Z7777 u44 44),Z476⟩,⟨Z1311,Z5264,Z1311,Z1311⟩,⟨Z2189,(R (R Z6300 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u113 Z2928 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z600,(R (R Z4462 u62 62) u126 126),Z600,Z600⟩,⟨(R u29 Z1483 29),(R (R Z5508 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2381 u126 126),Z6454,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3235,(R (R Z7411 u16 16) u80 80),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,Z7520,(R u1 Z36 1)⟩,⟨(R u20 Z1000 20),Z5007,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1755,(R Z5757 u100 100),Z1755,Z1755⟩,⟨(R u49 Z2577 49),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z289 72),Z3765,(R Z7672 u44 44),(R u72 Z289 72)⟩,⟨Z1179,(R Z5153 u100 100),Z1179,Z1179⟩,⟨(R u103 Z2015 103),(R (R Z6042 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2827 103),(R (R Z6936 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z502,(R (R Z4182 u62 62) u126 126),(R Z7823 u44 44),Z502⟩,⟨Z1351,(R (R Z5296 u62 62) u126 126),Z1351,Z1351⟩,⟨Z2240,(R (R (R Z6323 u16 16) u44 44) u80 80),Z2240,Z2240⟩,⟨Z3011,(R Z7241 u44 44),Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4582 u62 62) u100 100) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),Z5558,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6508 u44 44),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u124 Z3296 124),(R (R Z7430 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨Z87,Z3617,Z7560,Z87⟩,⟨(R u93 Z1076 93),Z5046,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,(R (R Z5805 u62 62) u126 126),Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z6807,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3830,(R (R Z7705 u44 44) u104 104),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1205,(R (R Z5185 u62 62) u126 126),Z1205,Z1205⟩,⟨(R (R Z2053 u8 8) u39 39),Z6082,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2851,(R Z6975 u44 44),Z2851,Z2851⟩⟩,⟨⟨Z530,Z4232,Z530,Z530⟩,⟨(R u91 Z1406 91),Z5426,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u45 Z2300 45),Z6358,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3079 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4686 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),Z5607,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6564,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3325,(R (R Z7451 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3656,Z7587,(R u65 Z127 65)⟩,⟨Z1121,Z5069,Z1121,Z1121⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5859,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2755 u62 62),(R Z6831 u104 104),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z3882,(R (R Z7741 u44 44) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨(R u72 Z1243 72),Z5226,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R Z2158 u44 44),(R Z6204 u104 104),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2873,Z7082,Z2873,Z2873⟩⟩,⟨⟨Z556,(R (R Z4362 u62 62) u126 126),Z556,Z556⟩,⟨(R u91 Z1445 91),(R (R Z5462 u62 62) u126 126),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 Z2325 109),Z6408,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3096 124),(R Z7378 u44 44),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4908,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1606,(R (R Z5641 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u113 Z2511 113),(R Z6624 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3390,(R (R (R Z7469 u16 16) u44 44) u80 80),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,Z7496,(R u65 Z23 65)⟩,⟨(R u91 Z980 91),Z4970,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5737,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z6758,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3735,(R Z7652 u104 104),(R Z269 u8 8)⟩,⟨Z1148,Z5122,Z1148,Z1148⟩,⟨Z1956,Z5996,Z1956,Z1956⟩,⟨Z2802,(R Z6861 u104 104),Z2802,Z2802⟩⟩,⟨⟨Z486,Z4123,(R (R Z7797 u44 44) u104 104),Z486⟩,⟨Z1322,(R Z5270 u100 100),Z1322,Z1322⟩,⟨(R Z2212 u44 44),(R (R Z6306 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2946,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z607,Z4518,Z607,Z607⟩,⟨(R u93 Z1487 93),(R Z5532 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),(R Z6464 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3258,(R (R Z7417 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3581,Z7525,(R u1 Z42 1)⟩,⟨(R u20 Z1004 20),(R Z5014 u100 100),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1760 u100 100),(R Z5774 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2587 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z293,Z3794,Z7678,Z293⟩,⟨Z1184,Z5160,Z1184,Z1184⟩,⟨(R (R u103 Z2024 103) u104 104),Z6050,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2832 103),(R (R Z6941 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z506,Z4188,Z7836,Z506⟩,⟨Z1356,(R (R Z5301 u62 62) u126 126),Z1356,Z1356⟩,⟨Z2272,(R (R Z6330 u16 16) u80 80),Z2272,Z2272⟩,⟨(R u124 Z3026 124),(R Z7257 u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4596,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1503 29),Z5576,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2456 u44 44),Z6524,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3300,(R (R Z7435 u16 16) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R Z7570 u104 104),(R u1 Z92 1)⟩,⟨Z1091,(R (R Z5052 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1825,Z5813,Z1825,Z1825⟩,⟨(R u20 Z2647 20),Z6812,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u103 Z341 103),Z3848,(R Z7711 u104 104),(R u103 Z341 103)⟩,⟨(R u20 Z1212 20),Z5208,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u45 Z2084 45),Z6132,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2855,Z7004,Z2855,Z2855⟩⟩,⟨⟨(R u91 Z541 91),Z4250,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1410 91),(R Z5433 u100 100),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2313 109),(R Z6375 u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3084 124),(R Z7324 u104 104),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z750,(R (R Z4702 u62 62) u126 126),Z750,Z750⟩,⟨(R u29 Z1568 29),(R (R (R Z5615 u62 62) u100 100) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2492 49),Z6580,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3335,(R (R Z7455 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z141,Z3675,(R (R Z7605 u44 44) u104 104),Z141⟩,⟨Z1128,Z5089,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5871 u62 62) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2760 u62 62),Z6835,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u1 Z408 1),Z3886,(R Z7747 u104 104),(R u1 Z408 1)⟩,⟨(R u29 Z1260 29),(R (R Z5233 u62 62) u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2164,Z6212,Z2164,Z2164⟩,⟨Z2881,Z7086,Z2881,Z2881⟩⟩,⟨⟨Z565,Z4377,Z565,Z565⟩,⟨(R u124 Z1452 124),Z5477,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2330 45),(R Z6418 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3100 124),(R (R Z7399 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u20 Z895 20),Z4923,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R Z1629 u16 16),(R (R Z5648 u62 62) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2515 113),(R Z6636 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3433,(R (R Z7474 u16 16) u80 80),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R Z7505 u44 44),(R u65 Z27 65)⟩,⟨(R u20 Z992 20),(R Z4981 u100 100),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5743,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),(R Z6772 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3756,(R (R Z7660 u44 44) u104 104),(R u72 Z277 72)⟩,⟨Z1158,Z5139,Z1158,Z1158⟩,⟨Z1969,Z6006,Z1969,Z1969⟩,⟨(R u103 Z2816 103),(R Z6868 u44 44),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z492,Z4147,(R (R Z7802 u44 44) u104 104),Z492⟩,⟨Z1330,(R Z5276 u100 100),Z1330,Z1330⟩,⟨Z2223,(R (R Z6311 u16 16) u80 80),Z2223,Z2223⟩,⟨(R u124 Z2975 124),(R (R Z7200 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4538,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1491 93),Z5537,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z6472,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3263,(R (R Z7422 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3593,Z7534,(R u65 Z64 65)⟩,⟨(R u20 Z1008 20),(R Z5020 u100 100),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1765,(R (R (R Z5781 u62 62) u100 100) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z6794,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z317,Z3813,(R Z7689 u104 104),Z317⟩,⟨Z1196,Z5172,Z1196,Z1196⟩,⟨(R (R u103 Z2028 103) u104 104),Z6062,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2841,Z6949,Z2841,Z2841⟩⟩,⟨⟨Z510,Z4203,Z510,Z510⟩,⟨(R u91 Z1388 91),Z5306,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u124 Z2280 124),(R (R Z6338 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3031 124),Z7286,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z696,(R (R Z4616 u62 62) u126 126),Z696,Z696⟩,⟨(R u93 Z1527 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z6542 u44 44),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3310,(R (R Z7439 u16 16) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,Z7575,(R u1 Z103 1)⟩,⟨Z1107,Z5059,Z1107,Z1107⟩,⟨Z1834,Z5842,Z1834,Z1834⟩,⟨(R (R Z2677 u84 84) u100 100),Z6819,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u103 Z346 103),Z3855,Z7718,(R u103 Z346 103)⟩,⟨Z1229,Z5213,Z1229,Z1229⟩,⟨(R u109 Z2116 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2862,(R Z7016 u44 44),Z2862,Z2862⟩⟩,⟨⟨Z545,Z4318,Z545,Z545⟩,⟨(R u20 Z1424 20),Z5439,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2317 109),Z6381,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3088 124),Z7347,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4714 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1582 93),Z5621,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2500 49),Z6600,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3352,(R (R Z7460 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3694,Z7622,(R u72 Z178 72)⟩,⟨Z1135,(R (R Z5100 u62 62) u126 126),Z1135,Z1135⟩,⟨Z1928,(R (R Z5970 u16 16) u80 80),Z1928,Z1928⟩,⟨Z2772,Z6843,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z447 65),Z4071,Z7754,(R u65 Z447 65)⟩,⟨(R u93 Z1286 93),Z5241,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,Z6246,Z2180,Z2180⟩,⟨(R Z2889 u104 104),(R Z7121 u44 44),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z579,Z4400,Z579,Z579⟩,⟨(R u29 Z1470 29),(R (R Z5492 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2336 45),Z6426,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3104 124),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z908,(R (R Z4935 u62 62) u126 126),Z908,Z908⟩,⟨Z1637,(R Z5712 u100 100),Z1637,Z1637⟩,⟨(R u113 Z2519 113),Z6664,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3451,(R (R Z7479 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3458,(R (R Z7486 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R Z931 u84 84),(R Z4956 u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1653 u80 80),Z5720,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2525 49),Z6742,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z3712,Z7637,Z244⟩,⟨Z1140,(R (R Z5113 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1940,Z5980,Z1940,Z1940⟩,⟨(R Z2782 u126 126),Z6851,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z471,Z4088,(R Z7774 u104 104),Z471⟩,⟨Z1307,Z5259,Z1307,Z1307⟩,⟨Z2186,(R (R Z6295 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u49 Z2907 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z593,Z4425,Z593,Z593⟩,⟨(R u29 Z1475 29),(R (R Z5501 u62 62) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2360 109),Z6444,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3211,(R (R Z7408 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3536,Z7516,(R u65 Z32 65)⟩,⟨(R u20 Z997 20),(R Z5002 u100 100),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1734,(R Z5754 u100 100),Z1734,Z1734⟩,⟨Z2574,(R (R Z6782 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u72 Z286 72),Z3762,(R Z7667 u44 44),(R u72 Z286 72)⟩,⟨Z1172,Z5147,Z1172,Z1172⟩,⟨(R Z1974 u104 104),Z6024,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2821 103),(R (R Z6933 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z499,Z4164,(R Z7816 u104 104),Z499⟩,⟨Z1347,(R (R Z5283 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2237,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2237,Z2237⟩,⟨Z2992,Z7238,Z2992,Z2992⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4556 u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),(R (R (R Z5549 u62 62) u100 100) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),Z6492,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3284,(R (R (R Z7427 u16 16) u44 44) u80 80),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,Z7553,(R u65 Z69 65)⟩,⟨Z1042,(R (R Z5040 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u103 Z1809 103),Z5797,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2614 113),Z6801,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3825,(R Z7697 u104 104),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1201,Z5178,Z1201,Z1201⟩,⟨Z2047,(R Z6074 u44 44),Z2047,Z2047⟩,⟨Z2847,Z6971,Z2847,Z2847⟩⟩,⟨⟨Z517,Z4219,Z517,Z517⟩,⟨(R u91 Z1395 91),Z5422,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 Z2297 45),Z6350,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u91 Z3038 91),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u91 Z3038 91),(R u91 Z3038 91)⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4668 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),Z5602,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6552,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3320,(R (R (R Z7446 u16 16) u44 44) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,Z7582,(R u65 Z118 65)⟩,⟨Z1117,Z5066,Z1117,Z1117⟩,⟨Z1871,(R (R Z5855 u62 62) u126 126),Z1871,Z1871⟩,⟨Z2734,Z6828,Z2734,Z2734⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3875,(R Z7734 u44 44),(R (R u72 Z400 72) u80 80)⟩,⟨(R u72 Z1237 72),Z5221,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2136,Z6186,Z2136,Z2136⟩,⟨Z2868,(R (R Z7077 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z551,Z4336,Z551,Z551⟩,⟨(R u91 Z1440 91),Z5458,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2322 109),Z6402,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3093 124),Z7364,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4731 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1593 93),Z5637,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),(R Z6612 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3382,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,Z7491,(R u65 Z20 65)⟩,⟨Z936,Z4962,Z936,Z936⟩,⟨(R Z1657 u80 80),Z5733,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2530 49),Z6755,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z265,Z3719,(R Z7644 u104 104),Z265⟩,⟨Z1145,Z5118,Z1145,Z1145⟩,⟨Z1947,Z5988,Z1947,Z1947⟩,⟨(R Z2786 u126 126),(R Z6857 u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z477,(R (R Z4114 u62 62) u126 126),(R Z7781 u44 44),Z477⟩,⟨Z1315,(R (R Z5266 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2209,(R (R Z6302 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u113 Z2933 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z601,(R (R Z4463 u62 62) u126 126),Z601,Z601⟩,⟨(R u93 Z1484 93),Z5515,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,Z6456,Z2382,Z2382⟩,⟨Z3237,(R (R Z7412 u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3561,Z7521,(R u1 Z37 1)⟩,⟨(R u20 Z1001 20),Z5008,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1756,(R (R (R Z5759 u62 62) u100 100) u126 126),Z1756,Z1756⟩,⟨(R u49 Z2578 49),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z290,Z3773,Z7673,Z290⟩,⟨Z1180,(R (R (R Z5155 u62 62) u100 100) u126 126),Z1180,Z1180⟩,⟨(R u103 Z2016 103),(R (R Z6043 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2828,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2828,Z2828⟩⟩,⟨⟨Z503,(R (R Z4183 u62 62) u126 126),(R Z7824 u44 44),Z503⟩,⟨Z1353,Z5297,Z1353,Z1353⟩,⟨Z2241,(R (R (R Z6324 u16 16) u44 44) u80 80),Z2241,Z2241⟩,⟨(R (R Z3022 u27 27) u60 60),Z7248,(R (R Z3022 u27 27) u60 60),(R (R Z3022 u27 27) u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4583 u62 62) u100 100) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,Z5567,Z1500,Z1500⟩,⟨(R u109 Z2424 109),Z6510,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u124 Z3297 124),(R (R Z7432 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,Z7565,(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),Z5047,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,Z5807,Z1821,Z1821⟩,⟨Z2628,Z6808,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z334 72),Z3842,(R Z7706 u104 104),(R u72 Z334 72)⟩,⟨(R u20 Z1206 20),(R (R Z5188 u62 62) u126 126),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6084,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2852,(R Z6984 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4246 u62 62) u126 126),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u91 Z1407 91),(R (R Z5429 u62 62) u126 126),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u45 Z2303 45),Z6360,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3080 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4687 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5610 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6572 u104 104),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3326,(R (R Z7452 u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,(R Z7589 u104 104),(R u65 Z128 65)⟩,⟨Z1122,(R (R Z5071 u62 62) u126 126),Z1122,Z1122⟩,⟨(R u109 Z1905 109),(R (R Z5862 u62 62) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2756 u62 62),(R Z6832 u44 44),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),Z3883,(R Z7742 u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨(R u72 Z1247 72),Z5229,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R Z2159 u44 44),(R Z6206 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2875,Z7083,Z2875,Z2875⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4363 u62 62) u126 126),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u124 (R u91 Z1446 91) 124),Z5463,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u109 Z2326 109),Z6410,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3097 124),Z7383,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4910,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1624,Z5642,Z1624,Z1624⟩,⟨(R u113 Z2512 113),(R Z6628 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3415,(R (R (R Z7471 u16 16) u44 44) u80 80),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,Z7500,(R u65 Z24 65)⟩,⟨(R Z985 u84 84),(R (R Z4977 u62 62) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5739,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3737,(R Z7653 u44 44),(R Z270 u8 8)⟩,⟨Z1152,Z5123,Z1152,Z1152⟩,⟨Z1957,(R Z6000 u104 104),Z1957,Z1957⟩,⟨Z2805,(R Z6862 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z488,Z4124,(R (R Z7798 u44 44) u104 104),Z488⟩,⟨Z1323,(R Z5271 u100 100),Z1323,Z1323⟩,⟨Z2217,(R (R Z6308 u16 16) u80 80),Z2217,Z2217⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R (R Z7195 u16 16) u44 44) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z611,Z4526,Z611,Z611⟩,⟨(R u93 Z1488 93),Z5533,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),(R Z6466 u44 44),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3259,(R (R Z7418 u16 16) u80 80),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,Z7527,(R u1 Z44 1)⟩,⟨(R u20 Z1005 20),(R Z5015 u100 100),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1761 u100 100),(R Z5775 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2589 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z298,Z3795,Z7681,Z298⟩,⟨Z1187,Z5161,Z1187,Z1187⟩,⟨(R (R u103 Z2025 103) u104 104),Z6052,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2833 103),(R (R Z6944 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z507,Z4194,Z507,Z507⟩,⟨Z1357,Z5302,Z1357,Z1357⟩,⟨(R u124 Z2274 124),(R (R Z6331 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3028 124),Z7259,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4608,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1505 29),Z5577,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6536,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u124 Z3307 124),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3633,(R Z7571 u44 44),(R u1 Z99 1)⟩,⟨Z1095,Z5053,Z1095,Z1095⟩,⟨Z1828,(R (R Z5816 u62 62) u126 126),Z1828,Z1828⟩,⟨(R Z2649 u60 60),Z6813,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u103 Z342 103),Z3850,(R Z7713 u44 44),(R u103 Z342 103)⟩,⟨(R u20 Z1214 20),Z5209,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2107,(R Z6142 u44 44),Z2107,Z2107⟩,⟨Z2856,(R (R Z7009 u44 44) u104 104),Z2856,Z2856⟩⟩,⟨⟨Z542,Z4314,Z542,Z542⟩,⟨(R u91 Z1411 91),Z5434,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2314 109),(R Z6376 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3085 124),Z7342,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4703 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1569 29),(R Z5616 u100 100),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2494 49),Z6584,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3337,(R (R Z7456 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3689,(R Z7607 u104 104),(R u20 Z161 20)⟩,⟨Z1132,(R Z5092 u100 100),Z1132,Z1132⟩,⟨Z1924,Z5954,Z1924,Z1924⟩,⟨Z2763,Z6838,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z421 1),Z3891,(R Z7748 u44 44),(R u1 Z421 1)⟩,⟨(R u29 Z1261 29),Z5234,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2171,Z6224,Z2171,Z2171⟩,⟨Z2884,(R Z7088 u44 44),Z2884,Z2884⟩⟩,⟨⟨Z567,Z4378,Z567,Z567⟩,⟨(R u124 Z1455 124),(R (R Z5479 u62 62) u126 126),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2331 45),(R Z6420 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3101 124),(R (R Z7400 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u20 Z898 20),Z4926,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R Z1630 u16 16),Z5649,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2516 113),(R Z6642 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3434,(R (R Z7475 u16 16) u80 80),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3527,Z7506,(R u65 Z28 65)⟩,⟨(R u20 Z993 20),Z4985,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5745 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6773,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z282,Z3758,(R Z7661 u104 104),Z282⟩,⟨Z1164,Z5141,Z1164,Z1164⟩,⟨Z1970,Z6008,Z1970,Z1970⟩,⟨Z2817,Z6869,Z2817,Z2817⟩⟩,⟨⟨Z495,(R Z4152 u100 100),(R Z7803 u104 104),Z495⟩,⟨Z1335,Z5278,Z1335,Z1335⟩,⟨Z2224,(R (R Z6312 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u124 Z2976 124),Z7202,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z615,(R (R Z4545 u62 62) u126 126),Z615,Z615⟩,⟨(R u93 Z1492 93),Z5538,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6474,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3264,(R (R Z7423 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3594,(R Z7546 u44 44),(R u65 Z65 65)⟩,⟨(R u20 Z1009 20),Z5022,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R Z1788 u39 39),(R (R (R Z5784 u62 62) u100 100) u126 126),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2604 113),Z6795,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3814,(R Z7690 u44 44),(R (R Z322 u8 8) u39 39)⟩,⟨Z1197,Z5173,Z1197,Z1197⟩,⟨(R u103 Z2029 103),Z6064,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2842,Z6950,Z2842,Z2842⟩⟩,⟨⟨Z511,Z4211,Z511,Z511⟩,⟨(R u91 Z1389 91),(R (R Z5308 u62 62) u126 126),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2281,(R (R Z6342 u16 16) u80 80),Z2281,Z2281⟩,⟨(R u124 (R u91 Z3032 91) 124),(R (R Z7293 u16 16) u80 80),(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩,⟨⟨Z714,Z4619,Z714,Z714⟩,⟨(R u93 Z1528 93),Z5583,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2461 u16 16) u44 44),(R Z6544 u44 44),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨(R Z3314 u126 126),(R (R Z7442 u16 16) u80 80),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,Z7577,(R u1 Z104 1)⟩,⟨Z1108,Z5060,Z1108,Z1108⟩,⟨Z1837,(R (R Z5845 u62 62) u126 126),Z1837,Z1837⟩,⟨(R u49 Z2682 49),Z6820,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z380 72),Z3856,Z7719,(R u72 Z380 72)⟩,⟨(R u72 Z1230 72),Z5215,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u109 Z2121 109),(R (R Z6175 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2864,(R Z7017 u44 44),Z2864,Z2864⟩⟩,⟨⟨(R u91 Z546 91),Z4325,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1425,(R (R Z5441 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u109 Z2318 109),Z6382,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3089 124),(R Z7355 u44 44),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z776,(R (R Z4715 u62 62) u126 126),Z776,Z776⟩,⟨(R u93 Z1583 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2502 49),(R (R Z6602 u44 44) u104 104),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3359,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3699,Z7626,(R (R Z191 u84 84) u100 100)⟩,⟨Z1136,Z5101,Z1136,Z1136⟩,⟨Z1931,(R (R Z5972 u16 16) u80 80),Z1931,Z1931⟩,⟨Z2773,Z6846,Z2773,Z2773⟩⟩,⟨⟨Z455,Z4077,Z7758,Z455⟩,⟨(R u93 Z1287 93),Z5243,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,Z6256,Z2182,Z2182⟩,⟨(R Z2890 u104 104),Z7122,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4413 u62 62) u126 126),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1471 29),Z5493,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2338 45),Z6428,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z926,Z4936,Z926,Z926⟩,⟨Z1641,(R Z5713 u100 100),Z1641,Z1641⟩,⟨(R u113 Z2521 113),Z6672,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,(R (R Z7481 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3460,(R (R Z7488 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z932 u84 84),Z4957,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1654,Z5721,Z1654,Z1654⟩,⟨(R u49 Z2527 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z247,Z3715,Z7638,Z247⟩,⟨Z1142,Z5114,Z1142,Z1142⟩,⟨Z1943,Z5982,Z1943,Z1943⟩,⟨Z2783,Z6854,Z2783,Z2783⟩⟩,⟨⟨Z472,Z4099,(R Z7775 u104 104),Z472⟩,⟨Z1309,Z5261,Z1309,Z1309⟩,⟨Z2187,(R (R Z6296 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u49 Z2908 49),(R Z7181 u44 44),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z595,(R Z4431 u100 100),Z595,Z595⟩,⟨(R u29 Z1476 29),(R (R Z5504 u62 62) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2362 109),Z6450,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3216,(R (R Z7409 u16 16) u80 80),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,Z7517,(R u65 Z34 65)⟩,⟨(R u20 Z998 20),Z5003,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1735,(R Z5755 u100 100),Z1735,Z1735⟩,⟨Z2575,(R (R Z6783 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u72 Z287 72),Z3763,(R Z7668 u44 44),(R u72 Z287 72)⟩,⟨Z1175,(R Z5148 u100 100),Z1175,Z1175⟩,⟨Z1975,Z6032,Z1975,Z1975⟩,⟨Z2822,(R (R Z6934 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨Z500,Z4167,(R Z7818 u44 44),Z500⟩,⟨Z1348,Z5284,Z1348,Z1348⟩,⟨Z2238,(R (R (R Z6319 u16 16) u80 80) u104 104),Z2238,Z2238⟩,⟨(R Z2997 u126 126),Z7239,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4567 u100 100),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1497 93),Z5555,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z6496,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3285 u60 60) u62 62),(R (R Z7428 u16 16) u80 80),(R (R Z3285 u60 60) u62 62),(R (R Z3285 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,Z7556,(R u65 Z70 65)⟩,⟨(R u29 Z1044 29),Z5041,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1810 103),(R (R Z5800 u62 62) u126 126),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2615 113),Z6805,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3826,(R Z7698 u44 44),(R u72 Z331 72)⟩,⟨(R u20 Z1202 20),(R (R Z5181 u62 62) u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2051 u39 39),Z6078,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2848,Z6973,Z2848,Z2848⟩⟩,⟨⟨Z519,Z4227,Z519,Z519⟩,⟨(R u91 Z1396 91),Z5424,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u45 Z2298 45),Z6354,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3042,(R (R (R Z7300 u16 16) u44 44) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z722,Z4673,Z722,Z722⟩,⟨(R Z1552 u126 126),Z5603,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2484 u80 80),Z6556,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3321,(R (R Z7447 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,Z7583,(R u65 Z125 65)⟩,⟨Z1118,Z5067,Z1118,Z1118⟩,⟨(R u45 Z1879 45),Z5856,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2750,Z6829,Z2750,Z2750⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3880,Z7739,(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u72 Z1241 72),Z5224,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2156,Z6192,Z2156,Z2156⟩,⟨Z2870,(R (R Z7080 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨(R u91 Z554 91),Z4354,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1442 91),Z5459,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2323 109),Z6404,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3094 124),(R (R Z7370 u44 44) u104 104),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4732 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1594 93),Z5638,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),(R Z6616 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3384,(R (R (R Z7467 u16 16) u80 80) u104 104),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R Z7494 u44 44),(R u65 Z21 65)⟩,⟨(R Z962 u27 27),(R (R Z4964 u62 62) u126 126),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R Z1658 u80 80),Z5734,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2532 49),(R Z6756 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z266,Z3724,(R Z7645 u44 44),Z266⟩,⟨Z1146,Z5120,Z1146,Z1146⟩,⟨Z1948,Z5990,Z1948,Z1948⟩,⟨Z2787,(R Z6858 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z478,(R (R Z4115 u62 62) u126 126),Z7782,Z478⟩,⟨Z1316,Z5267,Z1316,Z1316⟩,⟨(R Z2210 u44 44),(R (R Z6303 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u113 Z2939 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z605,(R (R Z4464 u62 62) u126 126),Z605,Z605⟩,⟨(R u93 Z1485 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),Z6458,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3242,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,Z7522,(R u1 Z39 1)⟩,⟨(R u20 Z1002 20),(R (R Z5010 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1757,(R Z5760 u100 100),Z1757,Z1757⟩,⟨(R u49 Z2579 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z291,Z3774,Z7674,Z291⟩,⟨Z1181,(R Z5156 u100 100),Z1181,Z1181⟩,⟨(R u103 Z2021 103),Z6046,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2829 103),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z504,(R (R Z4184 u62 62) u126 126),(R Z7826 u44 44),Z504⟩,⟨Z1354,Z5298,Z1354,Z1354⟩,⟨Z2269,(R (R Z6326 u16 16) u80 80),Z2269,Z2269⟩,⟨(R (R Z3023 u27 27) u60 60),(R Z7249 u104 104),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4584 u62 62) u100 100) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),(R (R Z5570 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,Z6512,Z2435,Z2435⟩,⟨Z3298,(R (R Z7433 u16 16) u80 80),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3619,Z7567,(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),(R (R Z5049 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1822,(R (R Z5809 u62 62) u126 126),Z1822,Z1822⟩,⟨(R u20 Z2638 20),(R Z6810 u104 104),(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3845,(R Z7707 u104 104),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u20 Z1208 20),Z5189,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6090,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2853,Z6991,Z2853,Z2853⟩⟩,⟨⟨(R Z538 u27 27),(R (R Z4247 u62 62) u126 126),(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u91 Z1408 91),Z5430,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u45 Z2306 45),Z6362,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3081 124),Z7310,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4688 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5611 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),(R Z6574 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3672,(R Z7590 u44 44),(R u65 Z129 65)⟩,⟨Z1124,Z5072,Z1124,Z1124⟩,⟨(R u109 Z1906 109),(R (R Z5864 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2757,Z6833,Z2757,Z2757⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z3884,(R Z7743 u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨(R Z1249 u84 84),Z5230,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2160 u44 44),(R Z6207 u44 44),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2877,Z7084,Z2877,Z2877⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4364 u62 62) u126 126),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u124 (R u91 Z1449 91) 124),(R (R (R Z5471 u62 62) u100 100) u126 126),(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u109 Z2328 109),Z6412,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3098 124),Z7391,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z883,(R Z4911 u100 100),Z883,Z883⟩,⟨(R Z1627 u16 16),(R (R Z5645 u62 62) u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2513 113),(R Z6630 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3417,(R (R (R Z7472 u16 16) u44 44) u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,Z7501,(R u65 Z25 65)⟩,⟨(R u20 Z990 20),Z4978,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5741 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6770,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3739,Z7655,(R u72 Z275 72)⟩,⟨Z1154,(R (R Z5125 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1967,(R Z6002 u44 44),Z1967,Z1967⟩,⟨(R Z2810 u39 39),(R Z6863 u44 44),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z489,Z4134,(R (R Z7799 u44 44) u104 104),Z489⟩,⟨Z1327,(R Z5272 u100 100),Z1327,Z1327⟩,⟨Z2219,(R (R Z6309 u16 16) u80 80),Z2219,Z2219⟩,⟨(R Z2970 u60 60),(R (R Z7196 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4529,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),Z5535,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),(R Z6468 u44 44),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3260,(R (R Z7419 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R Z7532 u44 44),(R u65 Z62 65)⟩,⟨(R u20 Z1006 20),(R Z5017 u100 100),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R Z1762 u100 100),(R (R (R Z5777 u62 62) u100 100) u126 126),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2591 49),(R (R Z6792 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,Z3799,Z7687,Z300⟩,⟨Z1193,(R (R Z5163 u62 62) u126 126),Z1193,Z1193⟩,⟨(R (R u103 Z2026 103) u104 104),Z6054,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2835,(R (R Z6945 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z508,Z4198,Z508,Z508⟩,⟨Z1358,Z5303,Z1358,Z1358⟩,⟨Z2275,(R (R Z6332 u16 16) u80 80),Z2275,Z2275⟩,⟨(R u124 (R u91 Z3029 91) 124),(R Z7266 u104 104),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4614 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5579 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6538 u104 104),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨(R u124 Z3308 124),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z7572,(R u1 Z100 1)⟩,⟨Z1098,(R (R Z5056 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1830,Z5839,Z1830,Z1830⟩,⟨(R u124 Z2659 124),Z6817,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u103 Z344 103),Z3852,(R Z7714 u44 44),(R u103 Z344 103)⟩,⟨Z1216,Z5211,Z1216,Z1216⟩,⟨(R u109 Z2110 109),Z6148,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2857,(R Z7010 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z543,Z4316,Z543,Z543⟩,⟨(R u91 Z1412 91),Z5436,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2315 109),Z6378,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3086 124),(R Z7345 u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4704 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5618,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2495 49),Z6588,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3339,(R (R Z7458 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3690,(R Z7612 u44 44),(R Z163 u8 8)⟩,⟨Z1133,Z5093,Z1133,Z1133⟩,⟨Z1925,Z5956,Z1925,Z1925⟩,⟨Z2764,(R Z6840 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),Z4051,(R Z7749 u44 44),(R u65 Z434 65)⟩,⟨(R Z1278 u27 27),Z5236,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2176,(R (R Z6234 u16 16) u80 80),Z2176,Z2176⟩,⟨(R Z2887 u104 104),Z7089,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z568,Z4380,Z568,Z568⟩,⟨(R u124 Z1458 124),Z5480,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2333 45),(R Z6422 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3102 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z900,(R Z4927 u100 100),Z900,Z900⟩,⟨(R Z1631 u16 16),(R (R Z5652 u62 62) u126 126),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2517 113),Z6656,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3437,(R (R Z7477 u16 16) u80 80),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3528,Z7511,(R u65 Z29 65)⟩,⟨(R u20 Z994 20),Z4986,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5746,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z283,Z3759,(R Z7662 u104 104),Z283⟩,⟨Z1167,Z5142,Z1167,Z1167⟩,⟨(R Z1971 u104 104),Z6012,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2818,Z6873,Z2818,Z2818⟩⟩,⟨⟨Z496,Z4154,(R Z7804 u104 104),Z496⟩,⟨Z1341,Z5279,Z1341,Z1341⟩,⟨Z2229,(R (R Z6314 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u124 Z2986 124),Z7203,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4546 u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),Z6476,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3272,(R (R Z7424 u16 16) u80 80),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R Z7547 u44 44),(R u65 Z66 65)⟩,⟨(R u20 Z1010 20),Z5023,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1789,(R Z5785 u100 100),Z1789,Z1789⟩,⟨(R u113 Z2605 113),Z6797,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3816,Z7691,(R (R Z323 u8 8) u39 39)⟩,⟨Z1198,Z5174,Z1198,Z1198⟩,⟨Z2041,Z6068,Z2041,Z2041⟩,⟨Z2843,(R Z6952 u44 44),Z2843,Z2843⟩⟩,⟨⟨Z512,(R Z4213 u100 100),Z512,Z512⟩,⟨(R u91 Z1391 91),Z5309,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u124 Z2284 124),(R (R Z6344 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3033 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4660,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5586 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2467,Z6546,Z2467,Z2467⟩,⟨Z3317,(R (R Z7443 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,Z7578,(R u65 Z115 65)⟩,⟨Z1111,Z5062,Z1111,Z1111⟩,⟨(R Z1839 u44 44),(R (R Z5848 u62 62) u126 126),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2708 113),(R Z6821 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z382 72),Z3861,Z7723,(R u72 Z382 72)⟩,⟨Z1231,Z5216,Z1231,Z1231⟩,⟨(R u109 Z2122 109),Z6178,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2865,(R (R Z7068 u16 16) u80 80),Z2865,Z2865⟩⟩,⟨⟨Z547,Z4326,Z547,Z547⟩,⟨(R u20 Z1427 20),Z5442,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2319 109),Z6384,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3090 124),Z7357,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4716 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5632,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u49 Z2505 49),(R (R Z6604 u44 44) u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3372,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3707,Z7633,(R u1 Z195 1)⟩,⟨Z1137,Z5106,Z1137,Z1137⟩,⟨Z1934,Z5974,Z1934,Z1934⟩,⟨Z2776,Z6847,Z2776,Z2776⟩⟩,⟨⟨Z459,Z4078,(R (R Z7769 u44 44) u104 104),Z459⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R Z5245 u62 62) u126 126),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2183,(R Z6266 u44 44),Z2183,Z2183⟩,⟨(R Z2891 u104 104),(R Z7130 u44 44),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4414 u62 62) u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1472 29),(R (R Z5497 u62 62) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2356 109),Z6430,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7405 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z927,Z4952,Z927,Z927⟩,⟨Z1645,(R (R (R Z5715 u62 62) u100 100) u126 126),Z1645,Z1645⟩,⟨Z2522,(R Z6724 u44 44),Z2522,Z2522⟩,⟨Z3454,(R (R Z7482 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3462,Z7489,(R u1 Z18 1)⟩,⟨(R Z933 u84 84),Z4959,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1655 u80 80),(R (R Z5723 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),Z6750,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z256,Z3716,Z7642,Z256⟩,⟨Z1143,Z5116,Z1143,Z1143⟩,⟨Z1945,Z5984,Z1945,Z1945⟩,⟨(R Z2784 u126 126),Z6855,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z475,Z4108,(R Z7776 u44 44),Z475⟩,⟨Z1310,Z5262,Z1310,Z1310⟩,⟨Z2188,(R (R Z6298 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u113 Z2921 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z599,Z4442,Z599,Z599⟩,⟨(R u29 Z1477 29),Z5505,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2364 109),Z6452,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3234,(R (R Z7410 u16 16) u80 80),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z35,Z3540,Z7518,Z35⟩,⟨(R u20 Z999 20),Z5005,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1736,(R Z5756 u100 100),Z1736,Z1736⟩,⟨(R u49 Z2576 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3764,(R Z7669 u44 44),(R u72 Z288 72)⟩,⟨Z1178,(R Z5150 u100 100),Z1178,Z1178⟩,⟨(R Z1976 u104 104),Z6034,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2823 103),(R (R Z6935 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z501,Z4176,(R Z7819 u44 44),Z501⟩,⟨Z1350,Z5294,Z1350,Z1350⟩,⟨Z2239,(R (R (R Z6320 u16 16) u80 80) u104 104),Z2239,Z2239⟩,⟨Z2999,(R Z7240 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4576 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z5557 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6504 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u124 Z3295 124),(R (R Z7429 u16 16) u80 80),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,Z7558,(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),(R (R Z5045 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1815 u100 100),Z5802,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2616 113),Z6806,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z332 72),Z3829,Z7699,(R u72 Z332 72)⟩,⟨Z1203,Z5182,Z1203,Z1203⟩,⟨(R (R Z2052 u8 8) u39 39),Z6080,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2850,(R Z6974 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z525,Z4231,Z525,Z525⟩,⟨(R u91 Z1401 91),Z5425,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u45 Z2299 45),Z6356,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u91 Z3044 91),(R (R Z7301 u16 16) u80 80),(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨Z724,(R (R Z4685 u62 62) u126 126),Z724,Z724⟩,⟨Z1553,(R (R Z5606 u62 62) u126 126),Z1553,Z1553⟩,⟨(R (R Z2485 u80 80) u104 104),Z6560,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3323,(R (R Z7448 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3652,Z7584,(R u65 Z126 65)⟩,⟨Z1119,Z5068,Z1119,Z1119⟩,⟨(R u45 Z1880 45),(R (R Z5858 u62 62) u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2753,Z6830,Z2753,Z2753⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3881,Z7740,(R (R u72 Z402 72) u104 104)⟩,⟨Z1242,(R Z5225 u100 100),Z1242,Z1242⟩,⟨(R Z2157 u44 44),(R Z6202 u104 104),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2871,(R (R Z7081 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4361 u62 62) u126 126),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u124 (R u91 Z1443 91) 124),Z5460,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R u109 Z2324 109),Z6406,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3095 124),(R Z7371 u104 104),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4907,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1595 93),Z5639,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2510 113),(R Z6620 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3385,(R (R (R Z7468 u16 16) u44 44) u80 80),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3467,Z7495,(R u65 Z22 65)⟩,⟨(R u91 Z979 91),Z4968,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5736 u62 62) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),(R Z6757 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z3733,Z7651,Z267⟩,⟨Z1147,Z5121,Z1147,Z1147⟩,⟨Z1950,Z5992,Z1950,Z1950⟩,⟨Z2796,(R Z6860 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z483,(R (R Z4116 u62 62) u126 126),Z7786,Z483⟩,⟨Z1321,(R Z5268 u100 100),Z1321,Z1321⟩,⟨(R Z2211 u44 44),(R (R Z6304 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2942,(R (R Z7193 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z606,(R Z4514 u100 100),Z606,Z606⟩,⟨(R u93 Z1486 93),Z5520,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),Z6460,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3246,(R (R (R Z7416 u16 16) u44 44) u80 80),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3566,(R Z7524 u44 44),(R u1 Z40 1)⟩,⟨(R u20 Z1003 20),Z5011,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1759 u100 100),(R (R (R Z5772 u62 62) u100 100) u126 126),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2586 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z292,Z3793,Z7677,Z292⟩,⟨Z1183,Z5158,Z1183,Z1183⟩,⟨(R u103 Z2022 103),Z6048,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2830 103),(R (R Z6940 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z505,Z4187,Z7833,Z505⟩,⟨Z1355,Z5299,Z1355,Z1355⟩,⟨(R u124 Z2271 124),(R (R Z6328 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R Z3024 u27 27) u60 60),Z7251,(R (R Z3024 u27 27) u60 60),(R (R Z3024 u27 27) u60 60)⟩⟩,⟨⟨Z671,Z4595,Z671,Z671⟩,⟨(R u29 Z1502 29),(R (R Z5575 u62 62) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2443,Z6516,Z2443,Z2443⟩,⟨Z3299,(R (R Z7434 u16 16) u80 80),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,Z7568,(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),Z5050,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1824,(R (R Z5812 u62 62) u126 126),Z1824,Z1824⟩,⟨(R u20 Z2644 20),(R Z6811 u44 44),(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3847,(R Z7708 u104 104),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1210,(R (R Z5192 u62 62) u126 126),Z1210,Z1210⟩,⟨Z2083,Z6120,Z2083,Z2083⟩,⟨Z2854,(R Z6994 u44 44),Z2854,Z2854⟩⟩,⟨⟨Z539,(R (R Z4248 u62 62) u126 126),Z539,Z539⟩,⟨(R u91 Z1409 91),Z5432,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u45 Z2312 45),(R Z6374 u44 44),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3083 124),Z7314,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4701 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5612 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2491 49),(R Z6576 u44 44),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3333,(R (R (R Z7454 u16 16) u44 44) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3674,(R Z7598 u44 44),(R u65 Z130 65)⟩,⟨Z1125,Z5088,Z1125,Z1125⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5868 u62 62) u126 126),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2758 u62 62),Z6834,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z406,Z3885,(R Z7746 u104 104),Z406⟩,⟨Z1254,Z5231,Z1254,Z1254⟩,⟨(R Z2162 u44 44),(R Z6208 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2879,Z7085,Z2879,Z2879⟩⟩,⟨⟨Z560,Z4366,Z560,Z560⟩,⟨Z1451,Z5474,Z1451,Z1451⟩,⟨Z2329,Z6416,Z2329,Z2329⟩,⟨(R u124 Z3099 124),(R (R Z7398 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4919 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1628,Z5646,Z1628,Z1628⟩,⟨(R u113 Z2514 113),(R Z6632 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3427,(R (R (R Z7473 u16 16) u44 44) u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,Z7503,(R u65 Z26 65)⟩,⟨(R u20 Z991 20),Z4980,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5742,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),(R Z6771 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3741,Z7659,(R u72 Z276 72)⟩,⟨Z1155,Z5126,Z1155,Z1155⟩,⟨Z1968,(R Z6004 u44 44),Z1968,Z1968⟩,⟨Z2815,(R Z6864 u44 44),Z2815,Z2815⟩⟩,⟨⟨Z491,Z4146,(R (R Z7800 u44 44) u104 104),Z491⟩,⟨Z1328,(R (R (R Z5275 u62 62) u100 100) u126 126),Z1328,Z1328⟩,⟨Z2220,(R (R Z6310 u16 16) u80 80),Z2220,Z2220⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7197 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R Z613 u80 80),Z4534,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1490 93),Z5536,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2398 45),Z6470,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3261,(R (R Z7421 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,Z7533,(R u65 Z63 65)⟩,⟨(R u20 Z1007 20),(R (R (R Z5019 u62 62) u100 100) u126 126),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1763,(R Z5778 u100 100),Z1763,Z1763⟩,⟨(R u113 Z2602 113),Z6793,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z314,Z3811,Z7688,Z314⟩,⟨Z1195,Z5164,Z1195,Z1195⟩,⟨(R (R u103 Z2027 103) u104 104),Z6056,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2840,Z6948,Z2840,Z2840⟩⟩,⟨⟨Z509,Z4200,Z509,Z509⟩,⟨Z1359,(R (R Z5305 u62 62) u126 126),Z1359,Z1359⟩,⟨(R u124 Z2278 124),(R (R Z6334 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3030 124),Z7278,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4615 u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1508 29),Z5580,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2459 u16 16),(R Z6540 u104 104),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨(R u124 Z3309 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,Z7573,(R u1 Z101 1)⟩,⟨Z1101,Z5058,Z1101,Z1101⟩,⟨Z1831,(R (R Z5841 u62 62) u126 126),Z1831,Z1831⟩,⟨(R u124 Z2665 124),Z6818,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u103 Z345 103),Z3854,(R Z7717 u44 44),(R u103 Z345 103)⟩,⟨(R u20 Z1219 20),(R Z5212 u100 100),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z2115 109),Z6152,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2859,(R Z7011 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u91 Z544 91),Z4317,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1413,Z5437,Z1413,Z1413⟩,⟨(R u109 Z2316 109),Z6380,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3087 124),(R Z7346 u44 44),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4713 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1581 93),Z5620,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),Z6596,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3351,(R (R Z7459 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3691,Z7618,(R u72 Z172 72)⟩,⟨Z1134,Z5098,Z1134,Z1134⟩,⟨Z1927,Z5960,Z1927,Z1927⟩,⟨Z2770,(R Z6841 u44 44),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z441 65),Z4065,(R Z7753 u44 44),(R u65 Z441 65)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5238,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨Z2177,Z6242,Z2177,Z2177⟩,⟨Z2888,(R Z7100 u44 44),Z2888,Z2888⟩⟩,⟨⟨Z573,Z4386,Z573,Z573⟩,⟨(R u29 Z1468 29),Z5488,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),(R Z6424 u44 44),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3103 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z901,Z4931,Z901,Z901⟩,⟨(R Z1632 u16 16),(R Z5708 u100 100),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2518 113),Z6660,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3439,(R (R Z7478 u16 16) u80 80),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3531,Z7513,(R u65 Z30 65)⟩,⟨(R u20 Z995 20),(R (R Z4989 u62 62) u126 126),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1712,(R (R Z5748 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3760,(R Z7663 u104 104),(R u72 Z284 72)⟩,⟨Z1169,Z5143,Z1169,Z1169⟩,⟨(R Z1972 u104 104),Z6016,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2819 103),Z6877,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z497,Z4155,(R Z7807 u104 104),Z497⟩,⟨Z1342,Z5280,Z1342,Z1342⟩,⟨Z2235,(R (R Z6315 u16 16) u80 80),Z2235,Z2235⟩,⟨(R u124 Z2987 124),(R Z7231 u44 44),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4547 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1494 93),Z5541,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),Z6480,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3273,(R (R Z7425 u16 16) u80 80),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R Z7551 u44 44),(R u65 Z67 65)⟩,⟨(R u20 Z1011 20),(R (R Z5027 u62 62) u126 126),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R Z1791 u39 39),(R (R (R Z5788 u62 62) u100 100) u126 126),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2612 113),(R Z6799 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3817,Z7692,(R u72 Z328 72)⟩,⟨Z1199,(R (R Z5176 u62 62) u126 126),Z1199,Z1199⟩,⟨Z2042,(R Z6070 u104 104),Z2042,Z2042⟩,⟨Z2844,Z6953,Z2844,Z2844⟩⟩,⟨⟨Z513,(R Z4215 u100 100),Z513,Z513⟩,⟨(R u91 Z1392 91),(R (R Z5312 u62 62) u126 126),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u124 Z2287 124),(R (R Z6346 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u91 Z3034 91) 124),(R (R Z7297 u16 16) u80 80),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4666 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1531 93),Z5599,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2473,Z6548,Z2473,Z2473⟩,⟨Z3318,(R (R Z7444 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R Z7580 u104 104),(R u65 Z116 65)⟩,⟨Z1114,(R Z5063 u100 100),Z1114,Z1114⟩,⟨(R Z1840 u44 44),(R (R Z5852 u62 62) u126 126),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2713 113),(R Z6822 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z385 72),Z3866,Z7726,(R u72 Z385 72)⟩,⟨(R u72 Z1235 72),Z5218,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u109 Z2128 109),Z6180,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2866,(R (R Z7069 u16 16) u80 80),Z2866,Z2866⟩⟩,⟨⟨(R u91 Z548 91),(R Z4329 u100 100),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u20 Z1430 20),Z5455,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2320 109),Z6392,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3091 124),(R Z7362 u104 104),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4729 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5634,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2506 113),(R Z6608 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3373,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3708,(R Z7635 u104 104),(R u65 Z221 65)⟩,⟨Z1138,Z5109,Z1138,Z1138⟩,⟨Z1936,Z5976,Z1936,Z1936⟩,⟨Z2779,(R Z6848 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z465,(R Z4083 u100 100),(R Z7770 u104 104),Z465⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5246,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2184,Z6270,Z2184,Z2184⟩,⟨(R Z2892 u104 104),(R Z7138 u44 44),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4415 u62 62) u126 126),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1473 29),Z5498,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2357 109),Z6432,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7406 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z929,Z4953,Z929,Z929⟩,⟨Z1647,(R Z5716 u100 100),Z1647,Z1647⟩,⟨(R u49 Z2523 49),Z6734,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3455,(R (R Z7484 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39098 ok39098)
