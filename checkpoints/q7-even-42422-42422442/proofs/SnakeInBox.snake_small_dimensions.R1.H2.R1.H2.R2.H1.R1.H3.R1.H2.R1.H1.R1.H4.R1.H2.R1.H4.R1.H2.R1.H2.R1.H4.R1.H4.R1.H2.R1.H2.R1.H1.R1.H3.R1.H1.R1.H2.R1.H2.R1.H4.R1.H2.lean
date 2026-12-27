import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s13747 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1130534361507938372) (lf 90119) (lf 90119)) (lf 31339772796967) (lf 7584211053) (lf 8855301932278463594524)) (node (node (lf 1171471) (lf 107763145932836) (lf 1171471) (lf 1171471)) (lf 1564735) (lf 1148555359906676926) (lf 9371864818334892130348)) (node (lf 999903581552459918) (lf 8707854109071898083468) (lf 3178833) (lf 12885688384)) (node (lf 8707709976289488437388) (lf 7852564549) (lf 1597536) (lf 1130538755796418572))) (node (node (node (lf 4630618117) (lf 8707502788712033533960) (lf 4630618117) (lf 4630618117)) (lf 3825655861) (lf 132507192107217) (lf 7527046288075924013086)) (node (node (lf 10035389090457605750796) (lf 129754720993336) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 17114325175) (lf 3244301) (lf 7527136368864564609070)) (node (lf 88859811120685952352403462) (lf 12544308438262509879316) (lf 3244397) (lf 1144026463994544204)) (node (lf 7010555477762724118670) (lf 16577798375) (lf 94564442800144) (lf 1130500273559961622))) (node (node (node (lf 13355786375) (lf 8707610875103090622472) (lf 13355786375) (lf 13355786375)) (lf 417835) (lf 9224480056519836713138) (lf 7527136360068471586846)) (node (node (lf 819742003734659206) (lf 9003056034351061729318) (lf 819742003734659206) (lf 819742003734659206)) (lf 1614019) (lf 3375405) (lf 1144009971320143918)) (node (lf 7046750217) (lf 6241820701) (lf 1335312) (lf 1144046255204073558)) (node (lf 62125695672337) (lf 9224444023324234301610) (lf 688144) (lf 16846258284))) (node (node (node (lf 1155085) (lf 82472901722126) (lf 1155085) (lf 1155085)) (lf 4362575925) (lf 2023657) (lf 95669054717996)) (node (lf 10478164998020038606868) (lf 57729259987013) (lf 3440955) (lf 1144013269855109172)) (node (lf 8633859947400709554314) (lf 106994141370981130044981282) (lf 13087653934) (lf 1130534357481406472)) (node (lf 16308953267) (lf 13503521126143666995246) (lf 774704903586414620) (lf 1130511270421233712)))) (node (node (node (node (lf 1335429) (lf 1130531063107223622) (lf 1335429) (lf 1335429)) (lf 93694038668630720082395158) (lf 62129856913489) (lf 9371864809538799108124)) (node (node (lf 783713206178758790) (lf 134151425392676) (lf 783713206178758790) (lf 783713206178758790)) (lf 4228309039) (lf 1040449) (lf 1144008871808499756)) (node (lf 1368227) (lf 53331750363153) (lf 3424599) (lf 1080969471202164800)) (node (lf 61026184060943) (lf 16443547845) (lf 139648916504672) (lf 1130500273023090702))) (node (node (node (lf 13221568645) (lf 96766150443016) (lf 13221568645) (lf 13221568645)) (lf 12416639157) (lf 132507057856721) (lf 6715398556030482104350)) (node (node (lf 7748434236364146507923) (lf 6789149506826970382372) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1581121) (lf 3391773) (lf 11677532206)) (node (lf 1035923583015338118) (lf 1827037) (lf 3309935) (lf 786516)) (node (lf 8781505959783715618958) (lf 16040911047) (lf 95663954444304) (lf 1130531059885998102))) (node (node (node (lf 11208417415) (lf 7305703361494888349704) (lf 11208417415) (lf 11208417415)) (lf 1548459) (lf 16443547829) (lf 1144001175227007006)) (node (node (lf 1515671) (lf 8560226107782356140102) (lf 1515671) (lf 1515671)) (lf 97926681079912863791333380) (lf 3408175) (lf 8855256909476329340980)) (node (lf 7046733833) (lf 14832738461) (lf 819744752848519196) (lf 1130484879457419272)) (node (lf 106114751783085) (lf 110016382146554406048989228) (lf 17046683664) (lf 828752495148040219))) (node (node (node (lf 42334217805837) (lf 91268994875406) (lf 42334217805837) (lf 42334217805837)) (lf 4094074909) (lf 1908921) (lf 810742497369554988)) (node (lf 846763051944411276) (lf 57729796874309) (lf 3408193) (lf 1144014369366540342)) (node (lf 90671650296583557193433100) (lf 1876131) (lf 1144013272338382900) (lf 1130484879725854732)) (node (lf 64325255864341) (lf 132507192058031) (lf 783712102841171996) (lf 1130534360165761072)))) (node (node (node (node (lf 1335431) (lf 1130538759688732742) (lf 1335431) (lf 1335431)) (lf 135802102669479) (lf 7584194665) (lf 1144000075715477532)) (node (node (lf 95668115988614) (lf 127554489745446) (lf 95668115988614) (lf 95668115988614)) (lf 8523341871) (lf 794689) (lf 1080958476085887020)) (node (lf 99517413499013) (lf 101553901350691461164236816) (lf 3514795) (lf 786504)) (node (lf 91277957943850287122169894) (lf 7449944167) (lf 774706000279355408) (lf 1130531059349127182))) (node (node (node (lf 13221798021) (lf 6125057697579801018376) (lf 13221798021) (lf 13221798021)) (lf 1515703) (lf 1085498367919587536) (lf 9371729702649489375262)) (node (node (lf 12147990677) (lf 8560118002699601379364) (lf 12147990677) (lf 12147990677)) (lf 869299194305118384) (lf 3522845) (lf 11677646894)) (node (lf 3825524773) (lf 1827019) (lf 3449251) (lf 17046683734)) (node (lf 35737416622125) (lf 15503777959) (lf 12214255632) (lf 16845684774))) (node (node (node (lf 4899086345) (lf 7674737322161552801800) (lf 4899086345) (lf 4899086345)) (lf 2056383) (lf 17114783987) (lf 86867861733406)) (node (lf 1515657) (lf 125357547602052) (lf 3391797) (lf 12080185396)) (node (lf 7046897673) (lf 6510338079) (lf 819744752982736926) (lf 1130494775062216712)) (node (lf 105564995961004) (lf 132507057823917) (lf 6346391615862070296604) (lf 1130512369261789222))) (node (node (node (lf 95118293049477) (lf 114358739402766) (lf 95118293049477) (lf 95118293049477)) (lf 499741) (lf 2056427) (lf 819749696624312364)) (node (lf 8117414155484147122316) (lf 59928820162629) (lf 3178821) (lf 100062001266742)) (node (lf 90673421238059478307602444) (lf 1990891) (lf 13087801408) (lf 1130500272888872972)) (node (lf 103916265447589) (lf 1144046262788374758) (lf 810733701276532764) (lf 1130517868027969592)))) (node (node (node (node (lf 1597579) (lf 1130538761970434152) (lf 1597579) (lf 1597579)) (lf 9076653869361651925142) (lf 7584161873) (lf 1080949679992864796)) (node (node (lf 44533509398543) (lf 114361021104176) (lf 44533509398543) (lf 44533509398543)) (lf 12953575583) (lf 3482023) (lf 100067235512366)) (node (lf 1026915284114751620) (lf 1966289) (lf 3211625) (lf 139646433230920)) (node (lf 97318524477583) (lf 7449927751) (lf 10603446288) (lf 1130531059751780372))) (node (node (node (lf 4765048839) (lf 9002749773083725561864) (lf 4765048839) (lf 4765048839)) (lf 1581241) (lf 1085497268139327664) (lf 7084369466302363254814)) (node (node (lf 47832447049751) (lf 8560081975002093977638) (lf 47832447049751) (lf 47832447049751)) (lf 106115624272048) (lf 3473695) (lf 95663954755630)) (node (lf 3288653833) (lf 9224371956932425629850) (lf 3441021) (lf 6443155540)) (node (lf 35737416622097) (lf 16175145189) (lf 589840) (lf 16845930564))) (node (node (node (lf 11476770955) (lf 90169349013516) (lf 11476770955) (lf 11476770955)) (lf 2056363) (lf 16577781943) (lf 1144001175227121694)) (node (lf 1286299) (lf 13356253318) (lf 3424567) (lf 98962489638964)) (node (lf 11745468587) (lf 1585320401457348688) (lf 819749701120606252) (lf 1130512367248523272)) (node (lf 3691421747) (lf 1067481769849749676) (lf 86871887822876) (lf 1130534359494672422))) (node (node (node (lf 918820095354028164) (lf 96766955749396) (lf 918820095354028164) (lf 918820095354028164)) (lf 12685058221) (lf 14093884494345342271550) (lf 94564443029548)) (node (lf 10551960982613777399822) (lf 8707854109071898132676) (lf 3162439) (lf 1144014369366736950)) (node (lf 8707709976289488486564) (lf 7315726437) (lf 1080976073842098252) (lf 1130531059214909452)) (node (lf 9002857885867424759972) (lf 1144046262788341934) (lf 100066027552796) (lf 1130512371275055172))))) (node (node (node (node (node (lf 1106053) (lf 1130537660042870852) (lf 1106053) (lf 1106053)) (lf 65424767508503) (lf 62129856946257) (lf 85768350007324)) (node (node (lf 25840603766799) (lf 108862657576996) (lf 25840603766799) (lf 25840603766799)) (lf 4362592311) (lf 9408965512754617893054) (lf 11543429164)) (node (lf 8191210140077751713934) (lf 1712209) (lf 3211601) (lf 131954281152576)) (node (lf 1433647) (lf 15638241477) (lf 16107462768) (lf 10403037198))) (node (node (node (lf 4630683653) (lf 9002650693891923230728) (lf 4630683653) (lf 4630683653)) (lf 4362543159) (lf 132507192074449) (lf 94568603549726)) (node (node (lf 10035389090457605750792) (lf 127557308317776) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12819226783) (lf 3408145) (lf 105564793733166)) (node (lf 127005875364007) (lf 65426780905495) (lf 3309933) (lf 112156629188684)) (node (lf 8781505959783715651750) (lf 15638257863) (lf 864786790262095888) (lf 1130504671606538262))) (node (node (node (lf 10134610055) (lf 9002758780282980319240) (lf 10134610055) (lf 10134610055)) (lf 11584834534455200006170) (lf 7852433461) (lf 105563719991326)) (node (node (lf 10134659209) (lf 8560118009296671146032) (lf 10134659209) (lf 10134659209)) (lf 1630403) (lf 3457325) (lf 1080959575597514798)) (node (lf 7046832165) (lf 761933) (lf 1597456) (lf 1144046255204073568)) (node (lf 4362477585) (lf 1941613) (lf 704528) (lf 16846274670))) (node (node (node (lf 24740957921293) (lf 6789077437138304417806) (lf 24740957921293) (lf 24740957921293)) (lf 4362575901) (lf 2023609) (lf 783720899605282860)) (node (lf 10478164998020038606860) (lf 40136939708425) (lf 3506491) (lf 7527136373262611120182)) (node (lf 1417261) (lf 1892581) (lf 1144009973803499566) (lf 1130537656016338952)) (node (lf 8929043885775664726162) (lf 140203907735787) (lf 9371720694350722990108) (lf 1130512369932877872)))) (node (node (node (node (lf 1597573) (lf 1130533262130511942) (lf 1597573) (lf 1597573)) (lf 93696104730989123407855654) (lf 62129856913457) (lf 10469687324)) (node (node (lf 86871016292486) (lf 96768163708966) (lf 86871016292486) (lf 86871016292486)) (lf 4228309023) (lf 8523751521) (lf 94564443144236)) (node (lf 1400995) (lf 62128917192721) (lf 3318163) (lf 13690830920)) (node (lf 61026049810471) (lf 16443547813) (lf 139651063988320) (lf 1130504671069667342))) (node (node (node (lf 10000375941) (lf 101164197019656) (lf 10000375941) (lf 10000375941)) (lf 12416639157) (lf 132507057856689) (lf 7084333437505344225310)) (node (node (lf 46732801187861) (lf 8560036937906308562980) (lf 46732801187861) (lf 46732801187861)) (lf 11806208975238779568176) (lf 3440925) (lf 1080959575597318190)) (node (lf 1035927981061849222) (lf 1810635) (lf 3482023) (lf 16107044948)) (node (lf 8781505959233624260750) (lf 16040911015) (lf 12080021520) (lf 1130534358420930582))) (node (node (node (lf 13355901063) (lf 8560081958509419560968) (lf 13355901063) (lf 13355901063)) (lf 2056381) (lf 134706416615604) (lf 10603888670)) (node (lf 12416360585) (lf 97926681115941660810297348) (lf 3457327) (lf 105565196386356)) (node (lf 3825606665) (lf 14832730268) (lf 13087506460) (lf 1130485978969063432)) (node (lf 132503030849709) (lf 132507057873101) (lf 6443139088) (lf 1130500274633703462))) (node (node (node (lf 81000834017446539126980612) (lf 96766553096206) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 499765) (lf 135256306679992) (lf 8855247897879028072492)) (node (lf 990878240020267148) (lf 57729259970569) (lf 3440961) (lf 918834385984782390)) (node (lf 90673421238059478307651620) (lf 1925351) (lf 13087719478) (lf 10403020812)) (node (lf 93091568025198314593337380) (lf 140203907735727) (lf 783712103512260636) (lf 1130538758212337712)))) (node (node (node (node (lf 1597575) (lf 1130533264412213352) (lf 1597575) (lf 1597575)) (lf 135801968418967) (lf 62129722695761) (lf 85768350122012)) (node (node (lf 9346855575561) (lf 129753513033766) (lf 9346855575561) (lf 9346855575561)) (lf 8523341855) (lf 7584096321) (lf 1144008871808598060)) (node (lf 125906229502117) (lf 1712332) (lf 3539297) (lf 16107044936)) (node (lf 91277957880799342247591950) (lf 7986815079) (lf 783713199668314128) (lf 1130533258372415502))) (node (node (node (lf 1105927) (lf 6789140484234552836104) (lf 1105927) (lf 1105927)) (lf 12953526453) (lf 8892402629997261095088) (lf 98966650126366)) (node (node (lf 12147925125) (lf 8707908128071660404772) (lf 12147925125) (lf 12147925125)) (lf 869299194305118384) (lf 3359007) (lf 11677728814)) (node (lf 2617548809) (lf 2056415) (lf 3187075) (lf 16107044960)) (node (lf 26941189365777) (lf 1908841) (lf 100062001020944) (lf 11812429872))) (node (node (node (lf 9195012228) (lf 8560226073697495678984) (lf 9195012228) (lf 9195012228)) (lf 1466539) (lf 16577880247) (lf 1144001175227105310)) (node (lf 101165137297544) (lf 12027736542807803314182) (lf 3424565) (lf 12080382004)) (node (lf 10920724719606016802824) (lf 6376054815) (lf 10940039198) (lf 1130500272620437512)) (node (lf 131953275027628) (lf 132507057627309) (lf 6420178592157042720796) (lf 1130517866820010022))) (node (node (node (lf 112710479093893) (lf 127552879132686) (lf 112710479093893) (lf 112710479093893)) (lf 12953559221) (lf 958573) (lf 9371765739143089799212)) (node (lf 1302559) (lf 44535388872717) (lf 3195205) (lf 100062001283126)) (node (lf 97318390243469) (lf 1925283) (lf 112163272884296) (lf 1130504670935449612)) (node (lf 101716973625493) (lf 9372026984762366017710) (lf 8855247889082935050268) (lf 1130531062167699512)))) (node (node (node (node (lf 7158066364012550996100) (lf 1130534364192292972) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 9076653868811560468630) (lf 7584161841) (lf 1144000075715575836)) (node (node (lf 26939175837705) (lf 127555160834096) (lf 26939175837705) (lf 26939175837705)) (lf 17114341567) (lf 3514795) (lf 819750795464851502)) (node (lf 1026919682161262724) (lf 5839167571) (lf 3228009) (lf 1144046255204073544)) (node (lf 131403519221927) (lf 7986798663) (lf 86867861291024) (lf 1130533258775068692))) (node (node (node (lf 9597689991) (lf 6494001586253917896712) (lf 9597689991) (lf 9597689991)) (lf 499755) (lf 7986913395) (lf 100066161770526)) (node (node (lf 10671546515) (lf 7674674288259443916838) (lf 10671546515) (lf 10671546515)) (lf 106115490054320) (lf 3490079) (lf 1144009971320127534)) (node (lf 7046832167) (lf 6510321749) (lf 3473789) (lf 139646433230932)) (node (lf 4362477613) (lf 131957033582820) (lf 131948912115728) (lf 16845946950))) (node (node (node (lf 11476787339) (lf 91268860657676) (lf 11476787339) (lf 11476787339)) (lf 2056347) (lf 140204310421687) (lf 1080950779504492574)) (node (lf 1302683) (lf 126457193447558) (lf 3473719) (lf 98962489655348)) (node (lf 11611234443) (lf 843877) (lf 11544059948) (lf 1130517864806744072)) (node (lf 12282405043) (lf 1957999) (lf 711654509474201628) (lf 1130537658029604902))) (node (node (node (lf 918828891447050372) (lf 91270471270436) (lf 918828891447050372) (lf 918828891447050372)) (lf 12685058205) (lf 1148555360443678942) (lf 1144008871808401452)) (node (lf 86441664369572064459407374) (lf 8117504253868195217548) (lf 3211591) (lf 12885491776)) (node (lf 8707655931444491223180) (lf 7852597349) (lf 1597524) (lf 1130533258238197772)) (node (lf 9002857885867424759956) (lf 1144045712696983726) (lf 819740900531290140) (lf 1130517868833275972))))) (node (node (node (node (node (lf 1138821) (lf 1130538759554515012) (lf 1138821) (lf 1138821)) (lf 30239992635415) (lf 62129856946225) (lf 1144000075715379228)) (node (node (lf 96217938911371) (lf 114360215797796) (lf 96217938911371) (lf 96217938911371)) (lf 4362592303) (lf 1040497) (lf 11543511084)) (node (lf 319523) (lf 53331750395977) (lf 3244369) (lf 139650862661696)) (node (lf 26941189316623) (lf 15638241445) (lf 16107724912) (lf 16845488142))) (node (node (node (lf 9463472261) (lf 90169080578056) (lf 9463472261) (lf 9463472261)) (lf 4362543157) (lf 132507192074417) (lf 774706003769131038)) (node (node (lf 12013723795) (lf 129757942218856) (lf 12013723795) (lf 12013723795)) (lf 17114325167) (lf 3457297) (lf 864786791604420654)) (node (lf 819750800901554310) (lf 12618104422856248672278) (lf 3162479) (lf 1144026463994560588)) (node (lf 8781442908838841073806) (lf 15638257831) (lf 918829986595848208) (lf 1130511268676403222))) (node (node (node (lf 11208351879) (lf 6789194527430081380360) (lf 11208351879) (lf 11208351879)) (lf 1564861) (lf 13724904574675183108148) (lf 864777995511398430)) (node (node (lf 12416376969) (lf 7674737355146901635140) (lf 12416376969) (lf 12416376969)) (lf 1728707) (lf 3506477) (lf 1144009971320225838)) (node (lf 3825508361) (lf 6241755165) (lf 734173611149213724) (lf 1130480481410842632)) (node (lf 7583703057) (lf 7584194605) (lf 786448) (lf 16846340214))) (node (node (node (lf 42333143965709) (lf 8559964868217642598414) (lf 42333143965709) (lf 42333143965709)) (lf 532541) (lf 2007273) (lf 9371729710346070769708)) (node (lf 85837127663780156267462668) (lf 57729796874311) (lf 3350935) (lf 105565330604086)) (node (lf 59926672416781) (lf 1925349) (lf 13087703092) (lf 1130538755527983112)) (node (lf 1482805) (lf 132507192090799) (lf 7084333436405832597532) (lf 1130531061630828592)))) (node (node (node (node (lf 1138823) (lf 1130534361642156102) (lf 1138823) (lf 1138823)) (lf 93696104730989123407855638) (lf 7584210993) (lf 10469769244)) (node (node (lf 95667109314694) (lf 101166210285606) (lf 95667109314694) (lf 95667109314694)) (lf 8523341879) (lf 925793) (lf 1080958476085805100)) (node (lf 1466531) (lf 12396716465226405969936) (lf 3375457) (lf 1080976068271767624)) (node (lf 61026049777679) (lf 15369543845) (lf 711654505045000208) (lf 1130511268139532302))) (node (node (node (lf 11074117765) (lf 127552476479496) (lf 11074117765) (lf 11074117765)) (lf 12953526455) (lf 132507057660081) (lf 95668115193886)) (node (node (lf 10537312403) (lf 8707610890496253411364) (lf 10537312403) (lf 10537312403)) (lf 106115691389105) (lf 3473693) (lf 1144009971320029230)) (node (lf 8486322024707295297670) (lf 2056413) (lf 3309941) (lf 786518)) (node (lf 1450033) (lf 16577781959) (lf 1080962874132037648) (lf 16845668388))) (node (node (node (lf 13356032135) (lf 8560117987306438590472) (lf 13356032135) (lf 13356032135)) (lf 1564851) (lf 2023543) (lf 10603905054)) (node (lf 1220745) (lf 125907840311429) (lf 3506479) (lf 864790090944610356)) (node (lf 7046897713) (lf 1826911) (lf 774708756708950046) (lf 16845438984)) (node (lf 132504104607919) (lf 132507057873069) (lf 131948912312336) (lf 1130504672680280102))) (node (node (node (lf 95118293049483) (lf 101164599672846) (lf 95118293049483) (lf 95118293049483)) (lf 4094009373) (lf 2089211) (lf 7084369473998944649260)) (node (lf 990895282651873428) (lf 13758980235) (lf 3522881) (lf 9371864823832450269238)) (node (lf 90673421184014633310388236) (lf 1990887) (lf 107215269199936) (lf 16845471756)) (node (lf 93091568025198314593337364) (lf 140203773485231) (lf 9371729701549977747484) (lf 1130511270958104632)))) (node (node (node (node (lf 1204363) (lf 1130534363923857512) (lf 1204363) (lf 1204363)) (lf 7010591510958326464662) (lf 62129722695729) (lf 1080949679992782876)) (node (node (lf 26939175854093) (lf 130853024677926) (lf 26939175854093) (lf 26939175854093)) (lf 12953575607) (lf 3318163) (lf 98967723868206)) (node (lf 810742502000967812) (lf 16107839692) (lf 3342691) (lf 17046683720)) (node (lf 91277957943850287122169870) (lf 7047274567) (lf 819741997224149008) (lf 1130494775867523092))) (node (node (node (lf 4764852231) (lf 8560027915313891016712) (lf 4764852231) (lf 4764852231)) (lf 12953526453) (lf 1085498367919390896) (lf 810734800788160542)) (node (node (lf 810733704834072708) (lf 9003056033251550101540) (lf 810733704834072708) (lf 810733704834072708)) (lf 106115624304824) (lf 3408159) (lf 131953073193006)) (node (lf 7046750245) (lf 1826971) (lf 3219847) (lf 17046683744)) (node (lf 4362477615) (lf 13282160193960349040712) (lf 12885426192) (lf 16845766704))) (node (node (node (lf 1006739467) (lf 8707908112678497615880) (lf 1006739467) (lf 1006739467)) (lf 2056371) (lf 17114783975) (lf 86867861749790)) (node (lf 237595) (lf 98531217821732469624815622) (lf 3359031) (lf 131953475846196)) (node (lf 1400875) (lf 8523603999) (lf 13087522846) (lf 1130504670667014152)) (node (lf 131954281685166) (lf 1080994218402152652) (lf 7084261378811794538524) (lf 1130531060959739942))) (node (node (node (lf 112711552966797) (lf 135249460641806) (lf 112711552966797) (lf 112711552966797)) (lf 12953559213) (lf 1711431637323710524) (lf 864785692898099244)) (node (lf 10551816850382935736334) (lf 59928820162573) (lf 3227973) (lf 1144014369366655030)) (node (lf 130304007577765) (lf 1990819) (lf 1597512) (lf 1130511268005314572)) (node (lf 134702591025317) (lf 1080995317913796782) (lf 9371756723147742019612) (lf 1130533261190987832)))) (node (node (node (node (lf 872488965) (lf 5534662808028219293704) (lf 872488965) (lf 872488965)) (lf 1515577) (lf 62129454063665) (lf 6420241643651337650206)) (node (node (lf 44531361882121) (lf 107764488110136) (lf 44531361882121) (lf 44531361882121)) (lf 12819292335) (lf 3547567) (lf 819750796135940142)) (node (lf 1368103) (lf 133055068520594) (lf 3309929) (lf 13690912844)) (node (lf 131403519221903) (lf 6912794663) (lf 783720896249823248) (lf 16845553686))) (node (node (node (lf 10134560903) (lf 6789149491433807593480) (lf 10134560903) (lf 10134560903)) (lf 516147) (lf 16577880275) (lf 819742000042917918)) (node (node (lf 10671546503) (lf 8560118003799113007142) (lf 10671546503) (lf 10671546503)) (lf 565315) (lf 3326247) (lf 95663954772014)) (node (lf 3825524745) (lf 794717) (lf 3383707) (lf 131948912312406)) (node (lf 3288702993) (lf 7449976939) (lf 139646433034256) (lf 16846028880))) (node (node (node (lf 13624270987) (lf 101164465455116) (lf 13624270987) (lf 13624270987)) (lf 9224227824150015983770) (lf 140204310323383) (lf 1144001175227203614)) (node (lf 1269907) (lf 126457193447558) (lf 3359035) (lf 1144013269855027252)) (node (lf 11745452171) (lf 876647) (lf 13087637548) (lf 1130531058946473992)) (node (lf 12148170899) (lf 69826572574767) (lf 9371657643955939688476) (lf 1130538757541249062))) (node (node (node (lf 918828892453707914) (lf 96768029491236) (lf 918828892453707914) (lf 918828892453707914)) (lf 12684992669) (lf 1148555360443678910) (lf 918828887755554860)) (node (lf 855771350710796430) (lf 8707800064226900869260) (lf 3227975) (lf 112163071557696)) (node (lf 8707709976289488486540) (lf 7047258181) (lf 1597526) (lf 1130534357749841932)) (node (lf 9002839869819446395028) (lf 1974385) (lf 9371765730346996776988) (lf 1130531062973005892))))) (node (node (node (node (node (lf 1204357) (lf 1130517868967493702) (lf 1204357) (lf 1204357)) (lf 65424633159703) (lf 7584211049) (lf 918820091662532636)) (node (node (lf 96217938911367) (lf 127554355527716) (lf 96217938911367) (lf 96217938911367)) (lf 4362592287) (lf 1040481) (lf 94564443127852)) (node (lf 1351843) (lf 53331750395921) (lf 3539285) (lf 105559559405632)) (node (lf 61026184060967) (lf 15906676901) (lf 17047249022) (lf 1130494775464869902))) (node (node (node (lf 11074084997) (lf 91268592222216) (lf 11074084997) (lf 11074084997)) (lf 106115288719541) (lf 132507191877809) (lf 9371720695450234617886)) (node (node (lf 14161207443) (lf 135255768875116) (lf 14161207443) (lf 14161207443)) (lf 17114325151) (lf 3375389) (lf 864786792409727022)) (node (lf 1035927981531652258) (lf 761939) (lf 3244399) (lf 1144026463994642508)) (node (lf 8781505959783715651726) (lf 16577847527) (lf 11677319184) (lf 1130512368188047382))) (node (node (node (lf 13355835527) (lf 7231916385199915925512) (lf 13355835527) (lf 13355835527)) (lf 1548467) (lf 16443662517) (lf 8855301933377975222302)) (node (node (lf 1237129) (lf 8560226106682844512324) (lf 1237129) (lf 1237129)) (lf 46734412161093) (lf 3359023) (lf 819754094670823476)) (node (lf 7046897701) (lf 761885) (lf 783715955829489692) (lf 1130481580922486792)) (node (lf 62126769446929) (lf 7315497005) (lf 16107044880) (lf 747687700647411739))) (node (node (node (lf 42334217707533) (lf 90169483231246) (lf 42334217707533) (lf 42334217707533)) (lf 4094074925) (lf 2007225) (lf 98967589650476)) (node (lf 121508719730837) (lf 57729259986953) (lf 3375425) (lf 864791190456238134)) (node (lf 59926403915789) (lf 1990885) (lf 98966986031156) (lf 1130481581190922252)) (node (lf 31339638464533) (lf 140203907735783) (lf 95667980976156) (lf 1130533260654116912)))) (node (node (node (node (lf 1204359) (lf 1130537660177088582) (lf 1204359) (lf 1204359)) (lf 93696104730988573316399126) (lf 62129856716849) (lf 131951865233436)) (node (node (lf 95668115988618) (lf 114360350015526) (lf 95668115988618) (lf 95668115988618)) (lf 4228243487) (lf 925761) (lf 1144008871808516140)) (node (lf 3557138469) (lf 12396716473473078722576) (lf 3408225) (lf 1144026463994478664)) (node (lf 91276186993368266130636814) (lf 1892455) (lf 10469212176) (lf 1130512367651176462))) (node (node (node (lf 11074183301) (lf 129751499767816) (lf 11074183301) (lf 11074183301)) (lf 12953526455) (lf 132506789224625) (lf 783713203023888414)) (node (node (lf 10537312389) (lf 9002758795676143108132) (lf 10537312389) (lf 10537312389)) (lf 106115557171377) (lf 3490077) (lf 9371864819434403758126)) (node (lf 3288653861) (lf 1827027) (lf 3252619) (lf 16107044950)) (node (lf 3288719405) (lf 16577781927) (lf 864791188308672528) (lf 11140382747))) (node (node (node (lf 1122313) (lf 7674728314962298044424) (lf 1122313) (lf 1122313)) (lf 1564843) (lf 69826975031351) (lf 10603986974)) (node (lf 1515669) (lf 125358017388738) (lf 3375413) (lf 8855301945472603127860)) (node (lf 7046832137) (lf 6510338135) (lf 783715955963707422) (lf 747672307484549128)) (node (lf 132504104607917) (lf 132507057823949) (lf 139646433230864) (lf 1130511269750145062))) (node (node (node (lf 112710479093899) (lf 108861181181966) (lf 112710479093899) (lf 112710479093899)) (lf 499757) (lf 2056435) (lf 100067101294636)) (node (lf 990895282651873420) (lf 1679437) (lf 3547567) (lf 12214599734)) (node (lf 90673421238059478307651596) (lf 1892515) (lf 12886237248) (lf 1130494775330652172)) (node (lf 101716973740197) (lf 140203773452463) (lf 98966515908636) (lf 1130512370469748792)))) (node (node (node (node (lf 1335435) (lf 1130537662458789992) (lf 1335435) (lf 1335435)) (lf 9076653869361651925158) (lf 62129722499121) (lf 1144000075715493916)) (node (node (lf 44531361898509) (lf 101166881374256) (lf 44531361898509) (lf 44531361898509)) (lf 12953575599) (lf 3449251) (lf 810743596881182766)) (node (lf 1026919682631049378) (lf 16107839692) (lf 3178857) (lf 139646433149000)) (node (lf 91277957943850287122137102) (lf 7047274535) (lf 864777994168942608) (lf 1130512368053829652))) (node (node (node (lf 4764917767) (lf 8707601867903835865096) (lf 4764917767) (lf 4764917767)) (lf 1515701) (lf 1085498367650955440) (lf 8855247890182446678046)) (node (node (lf 1237015) (lf 6789194543922755797030) (lf 1237015) (lf 1237015)) (lf 106115624304816) (lf 3440927) (lf 139649654702126)) (node (lf 3825606695) (lf 2056395) (lf 3416479) (lf 139654083887216)) (node (lf 3288719377) (lf 16175145191) (lf 105559559241744) (lf 16845832248))) (node (node (node (lf 9597722763) (lf 9003056017858387312648) (lf 9597722763) (lf 9597722763)) (lf 1400987) (lf 17114783927) (lf 1080950779504410654)) (node (lf 253979) (lf 15436669122) (lf 3408183) (lf 139650057355316)) (node (lf 3154485291) (lf 17114587295) (lf 783720904101576748) (lf 1130511267736879112)) (node (lf 131954281685164) (lf 1080994218402152620) (lf 7526983236581629083676) (lf 1130533259983028262))) (node (node (node (lf 774704907278172292) (lf 90169885884436) (lf 774704907278172292) (lf 774704907278172292)) (lf 12953559197) (lf 8523800687) (lf 8855301941074556616748)) (node (lf 10551960982613777399830) (lf 59928551661581) (lf 3293509) (lf 1080963973644025910)) (node (lf 130303739076749) (lf 8929278100447367282850) (lf 139651063988296) (lf 1130512367516958732)) (node (lf 6936804533563976614036) (lf 1144046262788374702) (lf 7084369465202851627036) (lf 1130534360702631992)))) (node (node (node (node (lf 4630585349) (lf 78074452492296) (lf 4630585349) (lf 4630585349)) (lf 35737953558581) (lf 132507192107241) (lf 7084324430306089467934)) (node (node (lf 44533509398541) (lf 127555697705016) (lf 44533509398541) (lf 44533509398541)) (lf 12819292319) (lf 3195149) (lf 9371765740242601426990)) (node (lf 3691372583) (lf 64327135043605) (lf 3195245) (lf 131955086458956)) (node (lf 131403384938639) (lf 16040927463) (lf 864785690750451728) (lf 1130494776001740822))) (node (node (node (lf 11208302727) (lf 8560036922513145774088) (lf 11208302727) (lf 11208302727)) (lf 516139) (lf 16577880243) (lf 9371765731446508404766)) (node (node (lf 12282224791) (lf 8707908129171172032550) (lf 12282224791) (lf 12282224791)) (lf 581699) (lf 3375401) (lf 1080959575597432878)) (node (lf 7046897703) (lf 6510321693) (lf 3506559) (lf 139646433230934)) (node (lf 35737416605713) (lf 16040943787) (lf 1144026463994478608) (lf 16846225512))) (node (node (node (lf 7453250302387237781643) (lf 127552744914956) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1548349) (lf 1144050111280365750) (lf 7084333445201925619756)) (node (lf 1269899) (lf 44535120453701) (lf 3391803) (lf 1080962874132398132)) (node (lf 15772016811) (lf 942183) (lf 11678277678) (lf 1130533257969762312)) (node (lf 16308936883) (lf 110621361578709332567834670) (lf 94568469331996) (lf 1130504673351368752))) (node (node (node (lf 918828892453707908) (lf 101166076067876) (lf 918828892453707908) (lf 918828892453707908)) (lf 864795044384964764) (lf 1148555360443547838) (lf 8855355984270085161004)) (node (lf 999903581552459926) (lf 8707854107422429315212) (lf 3293511) (lf 12885606464)) (node (lf 8707709974640019669132) (lf 7315693637) (lf 1335392) (lf 1130537656284774412)) (node (lf 9002857885867424645268) (lf 62129856946281) (lf 864776896805077020) (lf 1130533261996294212))))))
set_option maxRecDepth 524288 in
private def p13747 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x24ea23cc3550526113c23c495d84e625524adc0450249256626981ea92af0a6c15a4511816203a2266c43d063911e605c84790a2203ea0b5c4dd098205aa0cac4cd0329255611a82b4822f0e1c08b495388ae11fa4a8c4d909bd133625d84cc929f047c0c7494d84ee24b229cc53903d519262438648929709dc15a4343878e0d0c23a494987d623c21e6c3d1079a0dda4a3c1cf1241251626c84b692870eac093450787d60a940d18045034d12c62588506928308e415a493f816207ea105c11f041524f60e7893b8472091249cc4cb09b500be0f9802f023524de14a822f056124d60ec84dc81cb02ac0724933874a049a498c02f022924be1c28116925b0a5411682b48143019c04181b301f20284252c4a50971249e0138118833f01140cf4923808e249a0f4c31f03d113fe02284fe923f108c1dd491d805a04621c6c38b022d0b461c6803105a123ee1c5811a91df0d8c16e48d984f22362471c385023122261c6811a910710bc1dd488182e60462195c02702290c06058827b069203b217ec2fd06560c020cfc19f075623ba27fc19f09fd14061be85b905950d6e01082f3061a140c28084f309f20d6a0afc15f06ed21de28c83b4877f244c1694059877e01640b045b991c60ed229ec37908260ed228ac2a707070d5c08042cb804214520f4c381059500a606880cd070600a429e846503d114f6012852f01a221fc443813f10f514de13b80ec8a170a6407e4383910a0e0c28545358d6202e434c452f807e014a1c1c029004a0e0a014c885005214bc285c50b11060b7c440402980520334068889b03d307f4368887f10ee07a4444450b80820b62014c0290707142c1c182d08a630d5c081450b910a14c4020850a8a63221416c850a85db0bb402f435b85920d6c169452f8b72219c04b88588a570e5420e82d311f60c3a28ac2f30cb5142e44382e5110514160cd84ff875604a2096c109025913be1cf892285ab101448f42bf857e0b52070c0d501c103d606b80f481f3035c07c40e381aa038a072c0d501c913b610f84ec81f7035c07d40f781ae03da090c105024112c627784b089c7142c27f44a58a561292269c53109a50e7629b839c89ab14f426a44e18a5e141224fc535093d0d8628a83608487138c12144df89c2090a1cec4df04850b1601a891c83ff0b0c0ff40a7858a029a01cc039073923d61d288f481530374054444188de11020b0c10b02c111ee236847a88ff11b423f448188da1202093c109024d03a606c80e881d7036407540f181b203c208dc1070235045e08381168233041c08c43c188e20f020f1c10d03c50c76162831c822b041c08a410381b6040a07ec0db01f90b3e16082ce80ff11b403f41818176006a0bdc17b04920602495c3ff076924a6020892787520b72469c29d11a5139601f812a897b139425e412b821204aa46bc8d705550b2e15e82ca924b0e54169412b875e04aa491c4250775147e29a851e888b0e0418f84448a4f14bc293491f82ca0dfc17b891e89bb14f426e824292430a6c15b42d185820b4248fc3bd079124761cc82d289ef11441bb4495892a13da108c18707c104ae108812a923712a425a491982be097248bc10902552456153835701fd244e27f83b50a161472476c04d11d9226e1c4889a85ab0e6c19182d485b7009448242d785860b5a0ffc04705b507f60ff824703f924461968329054211fa478c45711e1243e4878911110e051444f49118292054443f490f905a20ac0a38824921b041c01681148a7714ec261c52b0985242e0ab819492130a7410a490780ae0232482c05700f5136629884d880f3015c03c49038216056c00d4901852e0ac247fc01106ed0e761ce82d3857e0b4a47ec10907560dda053c0a7063923ee27c850091370b0401482d08a670ddc237843d06710b2615e82c889f314cc27c41439136050c448812f110d050e0a1813b10f5226e43e889b026a222a32dc2bd06fa0ba4164407f86ae0a9c240407d80fa001403f40a1860e02821fcc29f07f103fe06d80fe864b0c9424b84b685771974242865a8573041c013838b03ea046a122c2bb048a0ae247cc46d08a211fc197844091ef0a9424148f5870a0eea094c109025123ce08483b1025123c6150847c8a5b076c10b448388da120a092c109024914962998524892b125429640df8a1613da02fc0df00bd0b6616182d891db0b0c47844b391da12ca096c46d025a0eac1d7848291e30ec416d48ef821204b2476c53d0a1923ae0ac81a685bb0b0c16e40ef81b203ba474c2750569128629784a08a4314bc29044f38a6a13ca473c5210a5e13d2284c4a90a1d125e24b850881df0d2413b80ee895f0d2425748e589a614c4255447d88da11f2471c4f30a6a1462470c0db01be022a29cc4d30a6214e246fc15903452376087887e86cb0d8c1b283f0919708cc46548db8216043412e48d982b205f2276c28309d9126624c84a50141235e27484a98a6e12a2268c53709a1235618d832491a7076c468c15904f20972467c27b016203b2276c1d904190fe606d80bf01fd0fde1fb836b07f10246041886a811f023c0068090893b127427644cb8a56132a263c53d098d040606d8100919b139c29fc53d0965144629f84bb8a2212ea465c273056112be06c807504fa03ba24dc49b095d128e05084a90a6e128a076c0d901d9) (q (ReplayFast.packedGroup 6 0x1d540a6875c8a0f1d4c3ef81510fc913a63ef87cb027a1d4a0e5c237039504a61d7812886ab0d544ce84e7840621d226ec03b120d131e242873289031b0c24286c488bb1bdc24286f888b7116c0a2813d10f5116e413813110490f461e8813f027a20b21e8c89102a2209a0e5c1cb04a50e0e411847310410d5640e886302a22192167c14710f50b1e022804910c109960ed8457042d094e02c8700841f0a5415a42019286258c23e41cb84f20ad20d8c19b042d064603f83e311fd04b615383570259016611b88d50912016203ac44704d901660d8807500b2064439a83eb03b609b413d80b103ee0e2c22d800b0231064602c819104ca1cd40e1898507d612041a6864f0dde094c39682ab017214c20d8c05909120584244807500b206444c28679094e14fc39a83eb09021bbc1a6864f131203da0c8c4a50e6905864a4873480eb123c39980590322122403a80b101b209e40ed829d0a0e234c13681f70b12162c23784710716048a03ac48904f202c403a81b102c21be20d8c1cb02b208020c8c1c300b212240d881cb032106c60e581590362080615283eb1256261c1d788de8363099430d86f9044606c414188d68363072c0f4896b00c21c9c1e988d883231ed40c841958396263a0c8c7b311a504a6022812880b301640ad40f581ae14fc26380f509b906061aa897a82c3265439387190e760b3c16382231139056e2448734817b02f40c041558076014a03ac0751101016646a86b3119a05540ad8195011e25e41f381db05ae0a844c183e308da064406c827b016209b412e88db03ee01640b0838b01e2006422e8910832321ac4378427084a193c438887311ee0b940c884b4832b0a840ed80bf12e1056e359815502b61bbc4bc84e703610646254860282b725fc0aa8983119a0f6c1ab82a7132e1bbc35982650cf21a1430684a70952055c06a84c709ba13a40c882010555055646683db08da09e410781db0542056c1c18979011e1acc0dc878304ba193c0aa819511ed083e10783d111992656089844903f9233647888cc89cf26542734499893212e20d8c2650c9e035c47b84b90976132c0d88684932b14fc32788f788b21cb2470c663068e17aa468c9950ce119e634283470c19180e30183470cf1233603f820f92f2083a298c8cd01ed083e377808f044621b20eec28f01f1037606e81dd11a1021e0c78241041d021604380848223044405981fc88b7076c06c827b016209b40fb838b08b6046447b802d11c11166041828f08b1056e150846d01b625bc05f825d0a62056c022808c933b21b44ad888c9337047c4464999898612b24cbc97d0a2126561a385fa91d7044403c43d1854e0d5c47583d0932710ec222497d8202015c4bb43d187ce0f8c13c82a706ae036c080897712fa015c0bfc27907a2044c0bf499186ae0fe2475c10100b7016c4bb48e791ce0f22470c32901e1141e0ed83eb054a11b40e5815911a223ac28388e0931f24ac22a83eb11e20a940ac898687070a14143862e825b04b40228382931b01840f4498b8756095e024812884a7088c377415f84a6092412b815e83f3094c12481f8810b021400d4445888a008a47cc1df088e23e24c4c0b90e590816224846a81eb063c10280f491030d24078445d88ba22024c3c1a3122e069a22dc2a508da117422d815e9147228c4428135111d057e46d815f04b9261614382830c79260e0dc81bf0cc5238e01688e292ff0a144bf4917808a245a4c0c11f10d125fe141869c91d70a94475497d88da0d5c153810112ee236c00c805b06ee077c12e497b810603e24bcc6b30106193a4bbc0ff0202010c0464975919a0aaa4b6c8d50e0124fe01f8124838f071c0df869083df07bc12e448386ae0a9c24148f387de0dda46ac48f0e65220622d837682df0f1c0b7445986a603e2229c02d11010fa605c835301ed0d1e1a3885282470ddc1f48123042d0fa6229845906ed05be033816e87cb09ec076435b87ca0fa41bb40a1851e028216fc2df06b5127e04c849e880b0d3c46a43e1872223ca136c27b127d01a6136806883d309c44b64023804607a21a1c26f06850afe01b82be868b10141cc8189077a0f82034c34500d125ae1a2896a92e70a7c0ed80bf045225c622b8218894b0fac03f4325864a03da051c0f9094a028a23fc357054e11fa4b7c0bf053e08524b6c34701c525ae03280e292570a941f5847c89ef115427b48ff854e0d5c03f847f07ce13da298c2a70a6106c614181b102ae0aac1218201031d0f7e1de83de91e70de449548c7831a220e10386988c5b004c47f449586fa0b220bbc02d02ed111624a844482ef0e1c0bb81188a6b063429a862c8aaf0e1444145478a8e018c2ab48b3833a023a295c35501f1140e02688f2893f0b94295406b823e1ba2000c2f305be0084186835b0a06000424f806a915b107c1ea4523873e0fc21ddc4770e1d025621483ba80ab015404a806a879f0bdc17582c881bf148c06f82c880d301a407143cb87960f3c1bb44eb89b213aa11dc33f10a505c614f80bf01f905b60b8823b02d9214e136806301c520de463885305c623220d4c8371166050445641a58352093c0d2451184f614424b4c3eb09030a94240496785362572267c4d5099d25960fb84491239258e1d7812683db110c0f642b185360ac24b0c297129708e44a5495f835a) (ReplayFast.packedGroup 6 0xba417581050eb6034447687f1027e1f4a082c38b070e0d8c1be82bd04a209540ff88ef0066012c02680410e961d443af87630e8e0e5c3998761077a0634082876508c608541d64105820a10ec1038361097a0482401c7bf0433041c1c282188e6711c423683a90e66117e21383f0875b11bc23683ad08bd0056238846f05860052399c47104b2094423683a9124606841fd421988e211bc161821887af00b40b98904879f10b41eb401d803a0de41e7471985ee0b221ebc47102ea0f5a384c70905ca0ba43fc4709900e0b843fd46df872a0e5c3e8437b86fa0dec40146cd806a2492361c03f087d1a9e11a86e68d4309dc074469183e62432336c53b0292050443d42b784ea073c15b465f854e257230cc02d02e604641b1825683eb07d438442d582e6238a06fc2f70042037c16a45ff88b6175e43f888d026620aa2e8c167105d074e0e5824504ea074a2c7c0af0b8914c62848358854b0a9423e4507867e163a132c22b04c9127e01a849e81f70a2c07d43e584ee072a0a3c0d903e60f940a3406980d219b20eec08303b909e61aa85e2802b0ec41bb4007802a001c03d417984f205e4475817c86a705043e542bb8a0e14c40a5814f0fe5082e15d83528377082c0e181ba8b470e1c1ec43058b7e0c142de402b8056241215dc2bb0b4604ec0a6883c8b470aec41f81371099167e03285d08b3b0e1c49344eb8d4217944b585a2837716440dd820a88bb117443f44e7808210fe013805281ef12cc07b41f180ce018c2eb41ef804e05520a3c1f103dd05160a284e7087e04d40a4814689cf05140a8813f028d10fe41981411151051621f84e7026205140a344e7917a04cc426443f916222ac09e883486a70d0c45b88b902a220ea1a1c343109604fc4224343828204f446140b5826221f2007c0b5001e197c0de85a2816b070c05a42838686070c14143438b2606d42cb4283836e18aa105c61f037a165a0e3c289041502d60da81bb0b39003e0db81af0b3d000e0078003016903ee1a980b901f5029606d80a5020502be39980af091e1c02057c239015d03ae486893101d102be0e380eb04ee255a044c82101120dda052c0a504b901c603880af01d1084e40e83c4814b084c052426d850613aa0e0c00504d902263168019011103ae4b68239038e03ac13a8956832f0a2c11081d90e31029605283c481d703ac1a180eb0382065c27385fe832f01640cb810f0da50f1621f81e281d71b340758684856b07640d8c28b0e3103ae07586c300b2071c14d8239056a09141e2824703a6088435388f108ae06c2075c6c300b2186436f869101d6065a1e2c3c5021e228408b887e81cb09a41a080e481a7049449f804901a501ce1a480af00e50a4604180a283030a440c0482d8442266a075c10f0d2101ce03980ea8a670eb4299482782ae099c1ce447584d611d2107c1d9041d087e10f897489d7087c2754823870e0f52410c0170022022240ec015001e02323d9c27512591d0e14489348cf30f6c0c944df84d2038447281ec83d707640f543a392b2137a10cc3a306ed079e123821882e3079c44b412982e202fc094896e84a700b411fc3850235065e12986788327065c11f819289d713ac27641ed815607b2275c4eb05551c9e212807e81c309a41a080ab01c10fa614583e88def02ec0f1467980c619e41a346a780b21b1c2fd86f70ce223441e2810f0d4d00c601888888e3302e41a9820d128a03da373c1cd12011b3602c86d28447088c36382250dcd088e11082230d991c2601688fa88bb117444f43ed87da23ca006c00d000601ea33ac51505460adc0ce807e852f09ec0fb4253878a1cca0fbc0b103ee144202cc253046a094c02c8273052e0ad2176c29712b905763b184730ebd01be0ae806f05d9131e14182aa838f131c39a41c1838e19d40e087088b170edc2c54209928a08221ebc38707ad048e0ed8449088e048a0fec471123100ae015802d03f91b0e0de81c50d2114ee4168827026a209225dc2a712f909b6001808c80b308dc02c41f784da24740fb40b38542254a02cc059016509b60fb838b03f502ce059870084870604107c4bb048502ce10780b304da09344ae40b3816614ec107461b82ae0b1a29dc27b016214444ae824d12c914ae0ab816889cf123c30c420f841e094a1a1c675091e1a42163c26f068614ec0b7428d933205a2107c2730396083a094c1290431083e139820f04e6255c1464147907a20c40a3883e851b023c0598979051a186c4c0812512c621b427382c6851b1a74362828d0d8a18bc470891b0a551a9e0318679895a130c0b6461b91a21be431e8603894e0a4429f818087a30f44415888d0282227a060c0c101a5162e1d7846a8a370c6c192c35306491206290851a88bb04d444643f3838606dc35341cb85320ad2036c3ab07e5017e198806d00bd02ce02c81cb01660a5c380435584e225aa15dc14b029e04e445e40b380b2072c059829b0e0102ce02c8701046a09140e58299052a073c22e80b3023a049c4b1895b024a24fc1d2804906aa0aec04184808167072c14a8299039e117405988b30b1502ce0e781cb053202cc2c5c2bb0902100604189808167073c0e58295049a09e404084c70d8a1d0c08f899d112a1004449817508b607dc01d80b300a50f9619683e48b130b84428404381fe010c08045318a0e))) (q (ReplayFast.packedGroup 6 0x42ba83cc8003002c0bb801d007e01ac238838707b2058c000803d02060bcc3b8814d029e04ec3b987450ede00bc15c8027075e02543bf811b0f0207944c94103803a026601f803d0e1500063bc87e5013e000201dc01d007e002c2188033807a11c42378107070a05d41c2803d08e20e941db83d5006e00cc229877b05e61c2a019c25904a2068c019403785e2100c38f40338fae040c3f3400b803a00fc01e847108de11b4083803b0ffa0e1400587ff07aa107c400857506ee0e840ff8804801700ec3fe801d0ff611c4236800b07fa100c29188008017002c4008399003a026401d87fd0ff600fc01e870b04060bd4294877509c6015c01c82d30f9e00cc01b83a5122e1e9405f808a801702641e1803b0ffa0e1400e87fb007e11c412c846f0496041c1cf8377001604640bc877502fa0bd4212857882f300ec3fe8385020e11bc238839f06ee002c08d8119003a00fc12c832d08a6233c0bc420380761ff41c2801d0ff600fc01e81070e160bd43ba84530fc2080c1c7839f074a20043e783bd0421080e238846f02eb15d41bb409980761ff41c2801d0ff600f4083878d040613f4270809902ea1f842298774840711c42378039058a1f3c400857511f9026604c847108de11b42708527061e0d14400839f06ee01162438586807700743fd803f007a0e5401d878d0d9a138c28e80450fc201ac29e87fe82eb0bd404b830c80d711c41c3817507b1011601e814d029e10743f6875705720dec1da403b872a00743fd803d008a1f840a6814f027610743f687570f9e00ec15c812b06f620141da851709f20afc0354045866601143f68151027e1d5c3e78199127e0fe40474045807a11b4068875702821f3c022812b09fe201440081ff88ee1c520f7c37d0702205a0c4c01d0f7903260108718812b0bc4179879b02ee1da2035c0c50f4900760c4801d0f6e054409f874d0d861ec200ec01d08c61f12023c37b072a244a00ec047003a1ee41fe806b019202520e2c03d076902563df803d07360df41da851709f20afc3ce40478312025400e83fd073601ac01e837d008e07141da85190a2e13cc27c8525057e1e8c06387550576007c0a083cf084e12543e687f50fee0bdc1ef8773030618620e2c3fd073600f40a883b50a2e13e415f81c50e99011e1be83fd073600f40f78151076a145c27c82bf038a0aec213804683df0df41fe839b007a11dc1da87f70a2e109c27c82bb057e031c3d141c5818e1e7204ac06b0ffa1fb40a8813f0eae1b0c3e7401d831207141cd803d08e20074400837d03de206c0bb8387079e0f543be87e905de008420d809483df0df41cd803d08220ed428c851709e613e415f87ab018e1d8400f82c905de0c5a0eac7930ffe00d41be83be80db11c4236819b00d900761cd803d08e211b41fb836507e20eac00e851703aa1f3c1be83b50822106c3eb83cf0f9507561cd803d04b2094409d81d5076a04fc208814103fe080c0f781a084070f3c06887f483ff1d7c1e7875283ab0df41bc81fe803b01ac01e84f9057e00741be837906f61f3c3d287ff08ce04ec06383cf0685007601e84f9057e0e6c00e813b027e05040ea80c701a21e8a0eac7530eaa0f3c233815c803b00f43e7879f018e1d440a787cb079e114c3eb876f082216e400e41c58312101c01e846d08ee1c6a0c4c06b0f7d06161e787c0819b11cc40b40958b720b22035c18503aa03341c28121007a0964128846d012a118447a81a30312013c23682030e3616f40e284e90f9608c4035420387ba16ec0db84770fd502561db8385007a11c4237824b04a211b40838377012a15dc1298237056612242b641d5870a04843e140cd885e033418a4095870a11c412c846f0496041c1bb8095001605f408c4185830a10a418c41898d5a12143554185830a0e14238846f004e014c18c83b70c590616232815c808f11dc3b0403d85a200f402387bb0e9a0b8c3dc4121873e247a066c03f066e0cb41e782d505fd00fe19b832d05f605dc17c403d808e009c21f803d047e00fc0c48808807f00f40188027047e10fc01f80cd05c21efa066c7fd0f9e034409f87ec807b011c01e82d10e12092c12a87bf01a2033423281fa8207103c0c386b4807b094421f803b007a00fc009804708e209642378255020e040c3c787d10f4e0754404838502420ddc0d087e30742061410d88831021075621f8047031300fc3e8813f01a21fba081c43f007e040c17081d5043a04fc12582550f9e03340c441d58496095406880cd0fda062644d81fa8207040c3df8121887e00fc01d8259049609441c284ef085e06ac4a081d4820710fc128803b066600f4081803f04b209540d081210f7e0e841cf821b046e06243f487890f9614d43d0418984a2095410d8333020606243cf81370f4506260c48787026e1e2a0c4c2bd0f9a1f743ec83230406062434d42bd8a6a04dc3fb412184a2096421f803b007e0684009847108de041c1bb838502261f94465800e808f011c273812084b700543ea81390fc9011e12d8219008e0b443fe425b808e050416888ed0f9d081e1de83ff079107fe3ff83cf0fc1048602382d10ead012e09f8754808f0b0c2388259066e11bc12d833304a20cb412a810710060bac09080150a660ddc1d482d90096011c020874b043606ac3a387510eca231c3b041219006) (q (ReplayFast.packedGroup 6 0x204c3ea803b006a0ec41e6400180420c0c01f8001007a002c10c87f9003a202c178870a803b000410c87f9070a0084181803f007a11c4237846d020e05dc00e8777101a0bcc2b9837707420eec408400b8072002c01180270f820b0c0108303007e11c42378107070e01ac00a837707521fa409d87d8804f0084181803f020e009c3ff838700d60054017c0470fc1009e01e8391004210241be83b50a3213cc1658303007e041c3e08177070e01ac00a80948047002c1618021060600fc238825908de094408388130ffa05dc1c3806b0ef200541bb87e505e61f541d4809f102a068c0c385a48017139c005401b88e61f6a005c00b0586008401e847108de041c3ae87610eae0ea41bb838b0ec6006c3a280270a7a146427980230e9200bc3a8813b0ea605cc48681f3009500be1d48054804f1d741cb83930ea21d94026850502560aea00dc2f108260de416584f509e6148428c83b506ba0e5c1e4875102ca013428287528017002c010875705e20c0c04c400b8042100c1ed83c3060600fc01e8107004e002c01781ad086600dc0d6804108060f6c16182590496094419680330036069c281804782761f3a00dc05700f2006c05680ec806706b41e18259049605f43ba82f502ca19fa017c033005d00de178870c805f002c013802108060f6c1e18303007e046401781730fc210cc178871e805f009c08c816306f2008401e802f0eea0bd41f08481040d00be013811902c60e441bc8021007a0bc4103851f0a3214f2005c0270042100c1de83c3007a1ff41bf82f1005e1f94019811908a6058c005877880670104477402f87b60084181803f007a06b4219870c804300043de802f004200cc023880880670e1410c8759024201b44064021805e1ef401080010066202404b80010fde00dc2ab814b0fc500de3f783a5027a1f42019c2190f7e00be01787bd0042032401984150072032c3b0809b0ea500ce1d9800100661eec065876101360aea019c03301961d8404d875311da00da065c9290f8500ce0108379000200f43ac803309e614641da83930dbe139440840c98f7a008400080c90196025e2338096819700040a887ee819300bc3de87c3013623b40a78352813711c423683a908bd00be3de83b3005e026c06582bb0f7a008401780cb07fe0e4404d80c902a21eda064c02106f200f443b875700420de41e1803d09e603243a2845307160572065c03901360e4401083ff06f200f4065851909e61ed423388ed01be1d5c3b180c900461d14066874881bf119c279802106f200f40a087cf0fb60324011876f0f2a03360b98690819700841bc81c481370004273806c812f11cc407406d804e0f6c01e825904a21b0c0aa87d10f1e06ac0c686a8805f00e4273802f029e1d5a02ac04d05b900be3de8039072200841ff8379007a037c02a814f0e8a07d43b185b9007a008c3a48105005d01560d683b3057500e600087ba806700043fc803d0572203c01180cb0f2d0086000803d00721fe44058387079e1f8c0368809012e1d64013811b03ca0084406840b029a1fbc15c81f3101e00cc3cb4021812e1d642ce816302ee1ddc010806d10120f3c3f1803d084200ec177849509ea128402a878f09fe04ec3e8409780da20241e7814f0fc501b61e787e302ee1ddc1c3847108de041c214806d0eb2026c09c87d1074a150c1bb406d8fc600f412c8251004e14bc09087d1101a068c0c3840d0d5500e608382190072204c1c383cf002a1f943ea8139008f139c3ae4039830a23b404b403782761ec201ac4710b4500ce1be8023088a13cc1af88768017239c0644001831200f4238846f020e00040058385073e05d200ec4711159002e005803305e20bcc00e881302ee1de200ec01d0002002c01982f308e211bc23680cd006a05dc1c38771012a1d9c47e8045093d00d6000801d001600cc17980cd072a0bc401a83fd007a075200ec001001600cc17882f3006a0ff400e803f007a01ac409877b08a60f5c1c58793008e1b3201ac01d007e11b401d88130ef600d41b28452806b033401a40338002002c00e803f007a00cc01d8037102600e43f284170e1900e601d881300da1f541bf803d08da0d9401c845309f61de427980c8806f0074019803f08321c7a01ac47104b2094423683f107ee0eac0d040338002002c00e803f007a0ff4019803502ee01ac3bc80370ece033627f8097812e1f2c0a7814d0ea203443e64097828204ec09f875301a21f7a04ac77102761dba01ac03307fa0004005801d007e00f4238846d0872025401a8037012e0f5c3b78141027e1d140688772812f096412887870ece04fc0b9878b121a051c03e403786fa0e5448986cc806b204c3bc845307160332019c3fd0002002c00e803d08e211b401a80370872025401988130f220dfc064819d09e213e41fd83a710320afc3d480970207119c06640978faa1fcc09e80c70eb900ce005803d006502560cd83ab07f500de00583fd006a0084000801d007e00f41c3806b00661f9404f80370f2213fc3ea40378016007401f803d08da04e409b875d0fe60ae401781ef102e1e64164831f09ea1c842708487062100d601a809705bd00ce1ca850080031f0c00e803f001600cc000803d006e00ec40984090e2500ee23888228003007401f800b006600f4238846f020e0ff401d838707b2) (ReplayFast.packedGroup 6 0x180c1aa406580ca121c3924065860e121c32c86170d820194041810a828708e413b8015129624ec12681cf03ee050c35e87230db61a2c39c84430c35050e24386590d821c94050868e80fb08e42e18299009a00840e583e5048e01f4094813d10ba050c36d82210de5050e09e84870e620d5c03b812b0772216c09f885e827b04f403380650bc104f633e80630c0d04de09b872e82770db41b8813987ea120a09bc12f0b85037e06f873e8117022c25a409d84ea027208cc1cf056104360d981570231042e25181e88213020c358406f80f201ba083c1d9038d0416183871c82070d1c1aa867c81fb124437f40f7890e037e2468740818b123432b404992b60494024850a81570ee4218409d839e24da04cc46b0772043400c4097854601e407e4091837e0042045c4a913190226144811f036e063a000c0010155004e0008012810b000404c407b8002025a03cc001010901de000809080db00040454057800201e2025c00100d9006602b80018002012c09d40178352005c45f813310a9005e0a481351081004613081048013043c1464001826e04ec0e781cd0a820dcc1b78369021200241ba80170002022400c801100ee01ec04e81030802151a04ec76b01ee0ab404e407b803204242a6854f0a8a04f42a840118a8204dc09d800106ea0da41b981cd06de022413b807b0212041c4348867027204c406f40018022150409b813b039e006414c80db039a04240048017000201dc07b81030a8e047c3d888db055e09cc44682210acd000614c80db02120002008c13b0532036c0848011000309dc1f288db066600043d880ff026603143a640118a8204ec09b81cd039e0a64004801700ee121c00c80db01ee151c081811f02160abc1398109111a088400885688217042408588db0ac6047c3d8413d80c6047c42d413b8ade12442bf4137826e160a07bc76d01ee027209cc7830f0a236a09bc541025f1234057412b9286258c23d401d803a03fa091c3e711e102661158098804309cc01040a186a20282019c22b00650256127809481eb0a2407a40878512021a04cc29d01310486130826c823709c40f6411984de05ba04ac259012904360f084408217042c086846d05360972082c287043e0fa2081c54900c6156207cc26912d5037e156886c819b0184065c0bd01061262064c46308fd02f61a881dc809709140848107009502d6336853b112204cc443401180221452046c44f036100460088017094a023203dc5530106157a00cc55b046200640848009021a041c00b81bd013a01dc03d80d9069202d405e829504ee14dc10a88db0186116c3db40b5816a033205ec109021a074448480090212004408380c90212041c06385d6813b0424083885910b604c442e40198196156c0de801901be033200cc55b017a0424083822d03ae034407c809d003210bc216866d114a059c44340198212041c00c888e81f30424083853b104a10ac2e840f7855e236a06fc1091116041c43e813301a220a2066c109020e21fc446812f112d032e0048011020e0424064c05308b502d60848107016a222a05ec1090012004408380530bad02ae04285148147076c11481fa804f0d5c013409f88aa0fbc1524037868202ac01b409b86a203dc1ac4013802602f204cc0130245025e00983ec810b004c04240958026057a048c0130321022e00984f680f3004c1ad406d80260f2a035c0131205015e009837680ab08ac296402982aa00a2000c0010f5900fe087816c80271604009803e809b0a6415b404b88d2050a023c0d70526090a022c29b08f900fe0228580807707244904035864e0c92017c53101c1005614d894a802700bc01a82a706ae004c18c82c3058203fc06385850a8615d41858015106e0b84173884e806b118423f402f8afa00bc023801308da15542c285710a8615ec185829b12960cec2a583590a1a143c29f84a907d21164070823b0ad615842b2855d01660cd4469402f8026124c2c24013805e15f41a780130aaa0a1c2ba85430af60c2419d83590a1a14fc01d83e907d623c42b5401585860b0446280151191004e01f8543005e15c42aa8047002607340d6856101060a3c05180510ae90066099888480270064009808b006a15840db8090806b0a6c1f5892b006a06940958249056100be00c802e808f0d442aa404189660d6201fc543061215d201ec28f052100ee07c80830ac100be1ab802e80730a14155403781c212c4190403587d6069a019c1db054225c2017c4a5004f0a9c4bb402383b6089c14a821480430a644aa401f8542099200ec32901d9006e13a8946802b0bac2c4400b84e61a9a000c2d1007223b400580390432000400a87d5027a040c3f94015801600040a081510f9a119c00d400b801600e400a88ed0fad005600580390432204c0a080008017002c01c821900420c0c01f810702ee0e1c0358015003a0bcc04a8778803b041c01c8387002a0084181803f00d6086401787fc80170084181803f003a1ffc035800a803b00e410c800100420c0c01f8107003a204c1c3806b04b50076000801f00420df432d84f30a3200e40008021060600fc01e800b02a2050403587f50fae118c0268505114e206c1c984090769002e00580390432000408387e50fce05041c380150f95002e01c8219058600040108303007e11bc083814f0272)))) (q (q (ReplayFast.packedGroup 6 0x6c40dd834f067a0d6428685130a7e127401340bf89221b92013c33d03b20fa401386410c3e02fc322402784c2131a007c047004e003c053834f019e036408f81e50442032c095400f801e029e248814e801f009c023834f001e033c05380d981b2039c074c33d0295029e0a08283014d039e24885ae81b3124431c40cf867a0d64286853f01760fa434c40bb892218aa007c00f04fa033c234831301d203b40b988a2801f074400780a786262262013c0d908da079403b835708fe0a9c07f836700b625dc28a80bb004e001402e84cd04ba0ce413e80e703a2003c08a887d10f203240b84095813e0254053412b862622ea076c27d02560ca406780ec838b121c339413b838a124c09d41c783b2055c08782210745071624886ce835f123431b416b835e043c0ab828903b208840b58473074505061108140829312440a44179892205e20dfc4870bb906ae24385fc830b012c0c24141851e05020c2c43508720f8c0c2406f890e01ba01bc31b006d0646124898682a30d3c0a8835880d31434287853f09520fa403440bf84ce02fa0a4c48d0ced04ee24686ce80df01bc2f1410383b20884145814881c30a240d5406d86c601b2060c0c50d2d02fe22183c7021e04ea056c32b125e0f42054c267021e08840f54097818a0384352406f821e17d2034c0690dc5009e05f86f68027009c0398097017601bc00940978546025c07f80ad003a0cbc0544095812a0f02051c10308b10216058827b01b2076c14e80850145014e11b80b10d420c04006800703220096060802500a50546286853f07d21b92033c06703e2188203dc44700f5031e063891481bf0d3c06f41398272054203dc44900f601fa042c1fd01090116243863e80330a6c46588f9046a01141f183e7084a081400c41058c120d442df81050d0106f60d9890a8357055c0d7894e833f12342488702818b1a54062819e83530c241ac40c592ce03120cfc4870d6d04e6284823a818b12443514021833e0084248813903521b2c13a8991122a02ec15383570086145423680db00b6070412e806b018906a60cf8021092224f4365419f804216ac010819f025e1b520cfc02109221b2c09c85150382264428a807f033e08e403b83b9034f0454098415f867e0d3c11d84a90a1e057c1ac41a5891a17ca0d1c6d509161b5a0afc30b0da9030e06184dd0a1504e60108127890e1b5a07ec5ab06121b42010c0210cbe12440bb802101fa008432f849102ee008411b897300ee04b41dc8915018e07441054021892200840934027922a02ec28a835708da036c1a4802700ba0ce418e836706da0dc42288077027103f61ab823700ee112425d80fc80570c040158510829302e410480fa8283076408f83e90172082209ac4db0996057c28a4133826620e445a8141115d02a612380a8826704cc09a8149108504ce460813310ad06860878624833b24e4276419b8d8a047c37c419384422372094c29f0251061e13181868323076c14b418d889a02dc28d418987d624ac22a8986806f110c01b408d83b202320c3c0e1044a235a0c2c3b9003106060a7835882ff121c3044179891a18020bbc48d0e0500ce2468646803f23c400f898b006505d624684870e6d046613a811882df0a6c22b88f1125a08bc0b7892b07ce091c12b821682df0a6c22b892d045e079a0b6c1af0a55059e0878165823e21ea02dc357054e016c28a415f8102064a01fc1bd007d0576243862682b3246c429406780ce167a07bc0f7060901b61b5806c825f0ff40974151867e0d620a7c0f50b6901a603485f6827f121c2e4406b878a01aa098c45d026204fc1674131910e04c4448414d890e18c20a5c351008202f20a3c4870d59050e24386ba827b12442da413b8a7211d209bc491024f121c382411392d61b8a086c3090df5042e185870281fb044c0fc817e81ef0c24183870e81eb0c1c37e406b80d60972036c06d07ce0112053c06d054901e621e80a6808f03d44af804680bf0a8c0ac827d00e2007404b80790026017c080401d817602b400e40e384d2038a023c0f50552011a07ac0fd0e5901c613e8070818b04ec0f1408b84720f92023c0470dfe04dc03ec1cd1275019611c86e6808f019403e86ff0b8608e406280590d7a1b6c13580f70caa020c045868b02ae011c3098347094e14fc07a81dd03021bcc1a680b30e7d011e02c86db04ee0054496873f0de60764023408b84ea0f4c0e784af05660ac4309824f0e7e05f4045818081ef016436d826b009a0f94345861302ae0d1c066c0630011031611c85c3018a121c06680f70d6219343418103017903de07b85e9002a1b0207bc239019a182c13b8015129624b418086590d1e1bd414086dd01ae02f41378157041d033613a83d3039e0ac415987170d8219641278309019a05f206fc3510c99032e093836d06c6112c2c540c584720a6402681cb0042091c09484870e620d5c28a820112ee001408a81550bfd01f637f807d018a037c07b84850e79031611c85c30536005405780cb11d20312084c11f0326021c1ed844d00890316062848d06a21afc346810583ba040e48d823a8197123430a407d8472074a032c1370dfe170c11c807d0286019406586bd0e46184c345810313320432065c13d0c9a042408280cb021617a2032c5c304ea073c15880650d7a1c8c30986550e7e) (q (ReplayFast.packedGroup 6 0x42e240098002173c32e86c503361be40418102800b1c04000c01902ea1244000801900160024002813b0066008403d823700be00ac28a4001803e11b400c800b0012001409d80330292008403d82a301ba08dc0888000803f007c00c800902f2011c0858026803f00242da4019803e124400c800b0012190a005c491001600240bb401f801204da005c009026e0024005801f1256027c2288029060600bc0258022805f25a4198892b08a20fac05580948053007c495844d1292011c004802f017d008e24880f4803f002c004801f0922043200fc005018a03a4005c13d001300240ba8967004609d40058009000a068c0d786750041002e00480050346008c13a803b001200140d18023001603140db8083008e02f425c84cb096e136400f87b3000a00a2011c0090046002400580050346011c00a815f034900a624686c880470014246866a8017001424685ac801324f4002803900160084011800900a605740208009000a00e40058021004606fc19e8047047612a428780688047008c01c804104e6001411986e7067a031405e853f0a1a011c0228029001200fa014c039039e0274020800504e608cc37380c5017a14fc286804700120cf402184b90996020c1e98029008a0c0c21a81b7023e19e2011c03900820024002827304661b9c06280bd0a7e1434023833d008600d40208005007209cc11986e7018a02f425c84cb01060a3c02380f30012058c0d981570146063c08e8053009a008c04481aa80470a54011818d00a90106004813e807300240028126801300544b38008803f02e4084400985360adc0028667000a0064319800500720314023801f001100e614d81cd00ca252401c401f814617ba004c0090033001425280208013011c2838041003e166400484b7092e00142d58019089a16c405c84050b81007e0028949003e03f2020c599069e0104004c3e90b6200144a4801f0b550016004800502e900260028009026d01362438610808b0d3c1ac4035890e19ea014c4870dd1002603e8008804f0d3c09c4009800a04dc00280090472079401382771276073c49680eb00d6064c0264027800a00240148035004e05340368045008e027402683e9044212d404684a901f21aba022c005001201b40228046809b121c34f4045800a00240358035067a214c254850f0086051a004c04501160022022c009004f009c0234009927a00140f28009008a08e44a58295019620b40e24045801209dc01a80050052079411c894b052a03ac065804d02ce0112026c00501ae0284243826702d61bb2004c029006a01340d98009008d0136002815d000a121c05e84b5095209e40824009867a00141338157009a06fc033800910a5013605180a102fd00a6002806f00520134035c4870cc901360378029021e07940268277069201ac11c892d10fe088434c406f895e0132014c04d069209dc0f2806b00520f9429b80ef018625340248469016900a60238487009a0014014406b921a24c4078402984ee079411c893b00e624b407580cb0052189c0a08672805317fc098810f085e00a2030c74f06561f1a026c04700c2009e01a800503ca08e402681cb048a091c12f81ad02520124013806f03560884056887e804f01ac002802680d70014243806b105a19ca035c23b02ae0332030c047000a0184035806d890e17b2035c00500c2009e01a833f0286009c184814680c300d4002833d00c206fc22c853f0a1a010c00284870c09018619e800500c20014243806b014600dc329406b806e1a22030c275039e0adc1e9824f02fa018407184a7095214fc28780bd00d31924021c34f035100fe24380f6806b001409f401d84260292007c0db04fa010c038801d00d500160078005033d003e00a800e805f0a2c05c80350135003e007812f008e001430780370e55003e246800e804f0d3c017400f8b8e00160078027009a009c2528991025a01dc1dc8357001e0a6c0f2823912ee00140d3402780d2003c14d8027039a248401cc2490311009e007829b004e0adc01f803900da011a01cc5950b2616442c6826b007101b62d381410b6100fe01f806982de003a01fc00f00da0a6c01f83eb039a0644490403f801e08e401f800f0232011c01380690cc21a642f3833d02b20fa2034c0df03ba12d414780d7023201a4051882703b217e2034c1410cdd00fe013833d001e046403485d30c3a18a44298063095a12ac26184d3015211cc01f406984d61764311863b007303540b54027802a003e00789491322124419e85b5021a00e4321400f801e029c2488027067a011c372847f089a12941a7806900fe0f6c23f844d00ee0d8c1b384a506b20c0c3518185023e02ec0d6813480d3143428784d5095202ec04b85e4804f011c0348026814f003c02380130922029c034c92b089a01a432140a7801e004c2488027808e1b9435181410c85003e053800f008e0d3c01384a508fe113419e826b0922053c1ac850d0a1e135425484eb017617dc08980e6817708840834069832e1b92013c33d069e009c0ca80bb092201a40c040bb892217542cb861f029e04e2013c0270922053c0a84027869e009a053c047067a26444a4834f004e029c24885b50073052c3514027850602ec05383590a2612743218261044a00e2007c047001e12940ca892b089a029c05f81d90442) (ReplayFast.packedGroup 5 0x1960e78065001d00be0e7802e80e3018c0b68999068d003e009800e801301a4004804680df0734047406b8bfe24cc487405580aa015c035805300a308f426f401580a20052036c2e7002901861728014809f0b8400a400983060022015c02b021e099c0c1804f127e00a402b806102d5010601c80bb00810196087802e8053015c08f8028806700cc00f401d803a097202fc0070bbd01660328059036a017a035c05700aa061c02940698046073400c40138026002a033c92d045a091c09440018002088a032c00107e5017e00085a880b300042db4057800217ea02ac0010d8d014e00086f0809b0004383404b80021cea022c0010bb5010e000863480830004334403f80021b6201dc0010dc100e60008670806b0004312402d80021a1a015c0010be100a600085ea804f00043494025800219c4227868a802f0004306401580021c42003c007008d00360998473002d001e004802905da00040148009046e0054013800b0a220c044678329000e0a8c080890505b600ac016844908ca02bc02b8313086e06640a24007802a00a42888301000e003411b8009010a02c40124027846e077c03a4015800200a402c80010b6e005400080090b6e0654013402980021b4c0148961001100a60008009000a00a42448035007200ec39a8001015e1294327403b800202bc01d892b0446113415a86ee8077000437c80910d2500e60008035015e001424480290012017c0ca865d0df2070c0084035800200142478489005200242d985cf0b9a0654252892b0b42166c22680b909da135c26880a90886172a014c00100120014244848f005202bc0008160805300042e689490b9d00260008009001e0164005401380020162007c0010da5002600086b3000200240ad80288013000400580290012079423680131322245428a8357054e01fc05b808107b611fc226800f0e5200040dc8285088600bc0ab82c7037a0674375402f80021a12014c0010012022c3804027891e1732004c009003f0004327400980021acc004800b04d6089401340158912173a004c001005209ac0f2800504ee24f449d894b002a08e449681ad050203ac004801f0c5e1944312863d0342110c11087c9038d007e06b801f000200d422186b90de2020c0174035806a000434e86630172076422782210152133c10640358002020c01786ee803f00042d485cb0886007a019c00101061aca017c28f01ae09ac05c81d9089e03ec23c84b5097212dc1ce84cb09b2062c0434029800202bc00085b70b9a005424285ce804f06e4142897508b1008e00086b280430004057401f800216842d98267038d0066000858e8017))) (q (ReplayFast.packedGroup 4 0x3400a82fc801b007c0c1812d00260f4c018817b0e4e01dc1c482cd0a2a055400640158032060c00d807f08fe0e9c1e98423084e0b5c0bd82d100b2005406380228037004c019808f0036007c000886d01a2005440f402788da0d5c19c402589120012011c8471092013c425401f88ae08c400c8123132202cc4788949065e0d341f1809905ae1194005808f004e00cc437802510e6018400f803d00450026004893a803b036c13f801c8053257c013c1c300090096437806d10e500260058003839e01a400781e5000609040ab800900ce017c01280390082088426b84d1023600b2004c0690006055c032800f03ca073c0e68029006a020c03788668007002401781cd039e003c0f2800300ce00a4032826b00d201c40228083011e219a001c00f03ca073c0e680270012000c014c32b022e04541c681c1002a00cc1c14003839e01a4007806504d607940e68239000600a403580710055000e092800301a500a60b28038804f07340038049004e035401487ae804f003c1358069039e009c01c8025051207644a880ba804f001c032800f04d601a40e681ad004e00a402b828903b208843a18827097e1304264815302da024c070402780ca003c1358069035a018c0b484c1098a1d0c24d80e500a50096226802508fe009a033c1cd00cd) (q (ReplayFast.packedGroup 2 0x600580290012001c00b80010026011c00f800d002200dc0074011809a00fc0088052801b192c01b80428003245405b85150012002c0098007003e00a41ab82a701b611b4252847f12ee016c4be844d00f2017400e8027000a0d2c0008055001a0484060400d8306006c00680c9023100360c1801b07a6) (ReplayFast.packedGroup 1 0x2c0108001000624ea000c0210026002c00380170052000400280250076012c0c3822500a1)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13747 : (runProg 6 (evenMask 217) (s13747,get4 s13747 0) p13747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h16 h20 h39 h62 h64 h72 h76 h80 h84 h103 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s13747 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z6556,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1362,(R u64 Z2842 64),Z5144⟩,⟨⟨Z300,(R (R Z7401 u16 16) u80 80),Z300,Z300⟩,Z1553,(R Z3261 u128 128),Z5480⟩,⟨(R Z774 u80 80),Z1976,Z3689,(R (R (R Z5727 u39 39) u103 103) u112 112)⟩,⟨Z1147,(R u49 Z2530 49),(R (R (R Z4632 u39 39) u103 103) u112 112),Z6096⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6743,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u20 Z1415 20),Z2869,Z5213⟩,⟨⟨(R Z377 u16 16),(R (R Z7439 u16 16) u80 80),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u93 Z1592 93),Z3375,Z5533⟩,⟨Z962,(R Z2159 u44 44),Z3813,(R Z5801 u106 106)⟩,⟨Z1195,(R u113 Z2603 113),(R (R Z4808 u72 72) u112 112),Z6248⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6813,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u29 Z1477 29),Z2942,Z5259⟩,⟨⟨(R Z564 u107 107),Z7620,(R Z564 u107 107),(R Z564 u107 107)⟩,(R u113 (R u65 Z1695 65) 113),Z3527,(R Z5576 u107 107)⟩,⟨(R u20 Z999 20),(R u45 Z2336 45),(R (R (R Z4018 u39 39) u72 72) u103 103),(R Z5859 u107 107)⟩,⟨Z1217,Z2731,(R (R (R (R Z4876 u39 39) u72 72) u103 103) u106 106),(R (R Z6332 u16 16) u80 80)⟩⟩,⟨⟨⟨Z247,(R (R Z7053 u16 16) u80 80),Z247,Z247⟩,(R u29 Z1501 29),(R u124 (R u108 Z3086 108) 124),(R (R Z5423 u39 39) u103 103)⟩,⟨(R Z694 u16 16),Z1821,Z3593,(R Z5646 u112 112)⟩,⟨Z1091,(R u49 Z2505 49),(R (R Z4392 u39 39) u103 103),Z6016⟩,⟨(R u93 Z1293 93),(R Z2810 u39 39),(R Z5096 u107 107),Z6456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6580,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1381,Z2846,Z5164⟩,⟨⟨(R Z347 u72 72),(R (R Z7408 u16 16) u80 80),(R Z347 u72 72),(R Z347 u72 72)⟩,(R u29 Z1564 29),(R u64 (R u62 Z3268 62) 64),(R Z5493 u106 106)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2048,Z3719,(R Z5743 u112 112)⟩,⟨Z1158,(R u113 Z2556 113),(R Z4706 u112 112),Z6124⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6781 u16 16) u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u76 Z1442 76),Z2878,Z5223⟩,⟨⟨Z455,Z7490,Z455,Z455⟩,Z1606,Z3452,(R (R (R Z5543 u39 39) u100 100) u103 103)⟩,⟨(R Z985 u84 84),(R u109 Z2313 109),Z3824,(R (R (R (R Z5818 u39 39) u103 103) u106 106) u112 112)⟩,⟨Z1199,(R u113 Z2613 113),(R (R Z4821 u72 72) u112 112),Z6272⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6820,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1486 93),(R u124 Z2987 124),(R Z5276 u100 100)⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z7770,(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,Z1735,Z3538,Z5594⟩,⟨(R u20 Z1005 20),(R u109 Z2364 109),Z4142,Z5964⟩,⟨Z1229,Z2757,(R (R (R Z4882 u39 39) u72 72) u103 103),Z6357⟩⟩,⟨⟨⟨Z267,(R (R Z7069 u16 16) u80 80),Z267,Z267⟩,(R u29 Z1506 29),(R u124 (R u108 Z3098 108) 124),(R Z5438 u112 112)⟩,⟨(R Z718 u80 80),Z1830,Z3615,(R Z5671 u100 100)⟩,⟨Z1116,(R u113 Z2510 113),Z4466,Z6036⟩,⟨Z1323,Z2820,(R Z5109 u107 107),Z6480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6596,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1395,(R u64 Z2851 64),(R Z5177 u106 106)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z7417 u16 16) u80 80),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,(R u29 Z1568 29),(R u64 (R u62 Z3280 62) 64),(R Z5499 u112 112)⟩,⟨Z926,Z2056,Z3763,(R (R (R (R Z5763 u39 39) u100 100) u103 103) u112 112)⟩,⟨Z1170,(R u49 Z2576 49),(R Z4769 u72 72),Z6148⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6793,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u124 (R u76 Z1449 76) 124),(R Z2887 u128 128),Z5234⟩,⟨⟨(R u76 Z497 76),Z7516,(R u76 Z497 76),(R u76 Z497 76)⟩,(R Z1653 u80 80),Z3458,(R (R (R Z5560 u39 39) u103 103) u107 107)⟩,⟨(R u20 Z991 20),(R u109 Z2319 109),Z3861,(R (R (R Z5827 u39 39) u103 103) u107 107)⟩,⟨Z1203,(R u113 Z2617 113),(R (R (R Z4841 u39 39) u72 72) u103 103),(R (R Z6300 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z6848,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u93 Z1492 93),(R u124 Z3026 124),(R (R Z5293 u106 106) u112 112)⟩,⟨(R u108 (R u76 Z611 76) 108),(R (R Z1762 u100 100) u106 106),Z3564,(R (R (R Z5609 u39 39) u100 100) u103 103)⟩,⟨(R u20 Z1009 20),(R u45 Z2386 45),Z4206,Z5980⟩,⟨(R (R Z1248 u72 72) u84 84),Z2773,Z5058,Z6416⟩⟩,⟨⟨⟨Z290,(R (R Z7074 u16 16) u80 80),Z290,Z290⟩,(R u62 (R u29 Z1510 29) 62),(R u109 (R u93 Z3151 93) 109),(R Z5449 u112 112)⟩,⟨Z722,Z1936,Z3632,(R (R Z5688 u106 106) u112 112)⟩,⟨Z1121,(R u113 Z2515 113),(R (R Z4524 u39 39) u103 103),Z6056⟩,⟨Z1344,(R Z2834 u103 103),(R Z5122 u112 112),Z6504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6668,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1409,(R u64 Z2857 64),(R Z5183 u112 112)⟩,⟨⟨Z363,(R (R Z7426 u16 16) u80 80),Z363,Z363⟩,(R u93 Z1582 93),Z3335,(R (R Z5524 u39 39) u103 103)⟩,⟨(R Z932 u84 84),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u112 112),Z3794,(R (R Z5782 u100 100) u112 112)⟩,⟨Z1180,(R u49 Z2587 49),(R (R (R Z4776 u39 39) u72 72) u103 103),Z6212⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6803,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u124 (R u76 Z1458 76) 124),(R Z2892 u128 128),Z5247⟩,⟨⟨Z531,Z7572,Z531,Z531⟩,(R (R Z1657 u80 80) u128 128),Z3464,(R (R Z5567 u106 106) u112 112)⟩,⟨(R u20 Z995 20),(R u109 Z2328 109),Z3876,(R (R (R Z5838 u106 106) u107 107) u112 112)⟩,⟨Z1209,(R u124 Z2665 124),(R (R (R (R Z4860 u39 39) u72 72) u100 100) u103 103),(R (R Z6312 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6932 u16 16) u80 80),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u93 Z1497 93),(R u124 Z3034 124),(R Z5302 u107 107)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z1813 u100 100) u103 103) u107 107),Z3575,(R (R Z5633 u106 106) u112 112)⟩,⟨(R u93 Z1070 93),(R (R Z2457 u16 16) u44 44),Z4322,Z5996⟩,⟨(R u29 Z1255 29),(R Z2785 u126 126),(R (R Z5065 u39 39) u103 103),Z6436⟩⟩,⟨⟨⟨(R Z295 u72 72),(R (R Z7190 u16 16) u80 80),(R Z295 u72 72),(R Z295 u72 72)⟩,(R u93 Z1531 93),(R Z3237 u61 61),(R (R Z5468 u100 100) u112 112)⟩,⟨(R Z748 u16 16),Z1971,Z3642,(R Z5701 u112 112)⟩,⟨Z1143,(R u49 Z2523 49),Z4608,Z6080⟩,⟨Z1355,(R Z2838 u103 103),(R (R Z5130 u39 39) u103 103),Z6536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6560,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1370,Z2843,(R (R Z5152 u100 100) u112 112)⟩,⟨⟨Z308,(R (R Z7402 u16 16) u80 80),Z308,Z308⟩,(R u29 Z1554 29),Z3263,(R (R (R Z5482 u39 39) u103 103) u107 107)⟩,⟨Z776,Z2030,Z3690,(R (R Z5728 u39 39) u103 103)⟩,⟨Z1148,(R u113 Z2551 113),(R (R Z4634 u39 39) u103 103),(R (R Z6110 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6745,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u20 Z1418 20),Z2872,(R (R Z5214 u39 39) u103 103)⟩,⟨⟨(R Z378 u16 16),(R (R Z7462 u16 16) u80 80),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u93 Z1593 93),Z3393,(R (R Z5534 u39 39) u103 103)⟩,⟨Z980,Z2209,Z3816,(R (R Z5802 u107 107) u112 112)⟩,⟨Z1196,(R u113 Z2604 113),(R Z4815 u72 72),Z6252⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6815,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R u29 Z1483 29) u61 61),(R u62 Z2965 62),(R (R Z5260 u39 39) u103 103)⟩,⟨⟨(R u76 Z593 76),Z7637,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u113 (R u65 Z1701 65) 113),Z3531,(R Z5577 u112 112)⟩,⟨(R u20 Z1002 20),(R u62 (R u45 Z2337 45) 62),(R (R (R Z4020 u39 39) u72 72) u103 103),(R Z5865 u112 112)⟩,⟨(R u20 Z1218 20),Z2734,(R (R (R (R Z4877 u39 39) u72 72) u103 103) u107 107),(R (R Z6336 u16 16) u80 80)⟩⟩,⟨⟨⟨Z261,Z7057,Z261,Z261⟩,(R u29 Z1503 29),(R u124 (R u108 Z3088 108) 124),(R Z5426 u112 112)⟩,⟨(R Z695 u16 16),Z1822,Z3595,Z5654⟩,⟨Z1095,(R u113 Z2506 113),Z4418,Z6020⟩,⟨Z1304,Z2815,Z5101,Z6460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6584,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1382,Z2847,(R (R (R Z5166 u39 39) u103 103) u107 107)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z7411 u16 16) u80 80),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,(R u29 Z1565 29),(R u64 Z3272 64),(R (R Z5494 u107 107) u112 112)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2050,Z3756,(R (R (R Z5753 u39 39) u100 100) u103 103)⟩,⟨Z1161,(R u113 Z2557 113),(R Z4708 u112 112),Z6128⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6782 u16 16) u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u124 Z1443 124),Z2879,Z5224⟩,⟨⟨Z478,Z7495,Z478,Z478⟩,(R Z1627 u16 16),Z3454,(R Z5547 u100 100)⟩,⟨(R Z986 u84 84),(R u109 Z2315 109),Z3830,(R (R (R Z5819 u39 39) u103 103) u106 106)⟩,⟨Z1200,(R u113 Z2614 113),(R (R (R Z4830 u39 39) u72 72) u103 103),Z6280⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6823,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u93 Z1488 93),(R (R Z2997 u106 106) u126 126),(R (R (R Z5285 u39 39) u103 103) u106 106)⟩,⟨(R u76 Z605 76),Z1736,Z3540,(R (R Z5600 u39 39) u103 103)⟩,⟨(R u20 Z1006 20),(R (R (R Z2381 u106 106) u112 112) u126 126),(R (R Z4160 u39 39) u103 103),Z5968⟩,⟨Z1231,Z2763,(R (R (R Z4884 u72 72) u106 106) u112 112),Z6404⟩⟩,⟨⟨⟨Z270,(R (R Z7070 u16 16) u80 80),Z270,Z270⟩,(R u62 (R u29 Z1507 29) 62),(R (R u124 Z3100 124) u128 128),Z5439⟩,⟨(R Z719 u80 80),Z1834,Z3616,(R Z5675 u112 112)⟩,⟨Z1117,(R u113 Z2511 113),(R (R Z4484 u39 39) u103 103),(R (R Z6042 u16 16) u80 80)⟩,⟨Z1329,Z2822,(R Z5110 u112 112),Z6488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6656,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1402,Z2852,(R (R Z5178 u107 107) u112 112)⟩,⟨⟨Z354,(R (R Z7418 u16 16) u80 80),Z354,Z354⟩,(R u29 Z1569 29),(R u64 Z3284 64),(R Z5502 u112 112)⟩,⟨Z927,(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112),Z3764,(R (R (R Z5764 u39 39) u100 100) u103 103)⟩,⟨Z1171,(R u49 Z2577 49),(R Z4770 u72 72),Z6152⟩⟩,⟨⟨⟨Z88,Z6795,Z88,Z88⟩,(R u76 Z1451 76),Z2889,(R (R Z5239 u39 39) u103 103)⟩,⟨⟨(R u76 Z499 76),Z7552,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1654 u128 128),Z3460,(R (R (R Z5561 u39 39) u103 103) u112 112)⟩,⟨(R u20 Z992 20),(R u109 Z2320 109),Z3866,(R (R (R Z5828 u39 39) u103 103) u112 112)⟩,⟨Z1204,Z2628,(R (R Z4844 u72 72) u112 112),(R (R Z6302 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z6857,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,(R u93 Z1493 93),(R u124 Z3029 124),(R Z5297 u106 106)⟩,⟨(R (R u76 Z612 76) u80 80),(R Z1788 u39 39),Z3566,(R (R (R Z5627 u39 39) u103 103) u112 112)⟩,⟨(R u20 Z1010 20),(R u45 Z2395 45),(R (R Z4222 u39 39) u103 103),Z5984⟩,⟨(R (R Z1250 u72 72) u84 84),Z2776,Z5059,Z6420⟩⟩,⟨⟨⟨Z291,(R (R Z7076 u16 16) u80 80),Z291,Z291⟩,(R u93 Z1527 93),(R u64 (R u62 Z3169 62) 64),Z5453⟩,⟨Z724,Z1937,Z3633,(R (R Z5693 u107 107) u112 112)⟩,⟨Z1133,(R u113 Z2517 113),(R Z4556 u100 100),Z6060⟩,⟨Z1347,Z2835,Z5123,Z6512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z6676,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1412,(R u64 Z2858 64),(R Z5186 u112 112)⟩,⟨⟨Z365,(R (R Z7428 u16 16) u80 80),Z365,Z365⟩,(R u93 Z1583 93),Z3337,(R Z5526 u107 107)⟩,⟨(R Z933 u84 84),(R u45 Z2084 45),Z3795,(R Z5785 u100 100)⟩,⟨Z1181,(R u49 Z2589 49),(R (R Z4779 u72 72) u112 112),Z6216⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6806,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u29 Z1470 29),(R u49 Z2895 49),(R (R Z5250 u39 39) u103 103)⟩,⟨⟨(R u76 Z539 76),Z7580,(R u76 Z539 76),(R u76 Z539 76)⟩,(R (R Z1658 u80 80) u128 128),Z3465,(R Z5571 u106 106)⟩,⟨(R u20 Z996 20),(R u45 Z2330 45),Z3877,(R (R Z5846 u106 106) u112 112)⟩,⟨(R u20 Z1212 20),(R (R Z2677 u84 84) u100 100),(R (R Z4864 u72 72) u100 100),(R (R Z6316 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z6933 u16 16) u80 80),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1498 93),Z3038,(R Z5303 u112 112)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z1814 u100 100) u103 103),Z3577,(R (R Z5638 u107 107) u112 112)⟩,⟨(R u93 Z1076 93),(R u49 Z2490 49),(R (R Z4338 u39 39) u103 103),Z6000⟩,⟨(R u93 Z1281 93),Z2787,(R Z5068 u112 112),Z6440⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R Z7398 u16 16) u80 80),(R Z296 u72 72),(R Z296 u72 72)⟩,(R u93 Z1532 93),(R Z3258 u128 128),(R Z5472 u100 100)⟩,⟨Z750,Z1972,Z3644,(R (R (R Z5709 u39 39) u100 100) u103 103)⟩,⟨Z1144,(R u49 Z2524 49),(R (R (R Z4624 u39 39) u103 103) u106 106),Z6084⟩,⟨Z1356,(R Z2839 u103 103),(R Z5133 u112 112),Z6540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6564,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1374,Z2844,(R Z5156 u100 100)⟩,⟨⟨Z340,(R (R Z7403 u16 16) u80 80),Z340,Z340⟩,(R u29 Z1555 29),(R u64 (R u62 Z3266 62) 64),(R (R (R Z5483 u39 39) u103 103) u112 112)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2041,Z3691,(R (R Z5731 u39 39) u103 103)⟩,⟨Z1154,(R u113 Z2552 113),(R (R Z4636 u39 39) u103 103),(R (R Z6112 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6779 u16 16) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u20 Z1424 20),Z2873,(R Z5217 u112 112)⟩,⟨⟨(R u65 Z446 65),(R (R Z7474 u16 16) u80 80),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1594 93),Z3395,(R Z5535 u106 106)⟩,⟨(R Z983 u84 84),(R Z2212 u44 44),Z3818,(R Z5806 u107 107)⟩,⟨Z1197,(R u113 Z2605 113),(R Z4817 u72 72),Z6256⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6818,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u93 Z1484 93),(R Z2970 u60 60),(R Z5261 u106 106)⟩,⟨⟨(R u76 Z599 76),Z7733,(R u76 Z599 76),(R u76 Z599 76)⟩,(R u113 (R u65 Z1705 65) 113),Z3533,(R Z5580 u112 112)⟩,⟨(R u20 Z1003 20),(R u45 Z2338 45),Z4122,Z5956⟩,⟨(R u20 Z1220 20),(R u62 Z2749 62),(R (R (R (R Z4878 u39 39) u72 72) u103 103) u112 112),(R (R Z6344 u16 16) u80 80)⟩⟩,⟨⟨⟨Z262,Z7062,Z262,Z262⟩,(R u62 (R u29 Z1504 29) 62),(R u124 (R u108 Z3092 108) 124),Z5430⟩,⟨Z696,Z1824,Z3613,(R (R Z5655 u39 39) u103 103)⟩,⟨Z1111,(R u113 Z2507 113),(R (R Z4440 u39 39) u103 103),Z6024⟩,⟨Z1307,Z2817,Z5104,Z6472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6588,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1383,(R u64 Z2849 64),(R (R (R Z5167 u39 39) u103 103) u112 112)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z7412 u16 16) u80 80),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,(R u29 Z1566 29),(R u64 (R u62 Z3278 62) 64),(R Z5495 u107 107)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z2053 u39 39),Z3758,(R Z5757 u100 100)⟩,⟨Z1167,(R u113 Z2558 113),(R Z4751 u72 72),Z6132⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6787 u16 16) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u76 Z1445 76),Z2882,(R (R Z5227 u39 39) u103 103)⟩,⟨⟨(R u76 Z486 76),Z7496,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1637,Z3455,(R Z5550 u100 100)⟩,⟨Z988,(R u109 Z2316 109),Z3848,(R (R (R (R Z5823 u39 39) u103 103) u107 107) u112 112)⟩,⟨Z1201,(R u113 Z2615 113),(R Z4834 u72 72),(R (R Z6296 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6833,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u93 Z1489 93),Z2999,(R (R (R Z5286 u39 39) u103 103) u107 107)⟩,⟨(R u108 (R u76 Z606 76) 108),Z1757,Z3542,(R Z5603 u112 112)⟩,⟨(R u20 Z1007 20),Z2382,Z4194,(R (R Z5972 u16 16) u80 80)⟩,⟨Z1236,Z2764,(R (R Z4894 u72 72) u112 112),Z6408⟩⟩,⟨⟨⟨Z281,(R (R Z7071 u16 16) u80 80),Z281,Z281⟩,(R u29 Z1508 29),(R u109 (R u93 Z3147 93) 109),Z5443⟩,⟨(R Z720 u80 80),(R u109 Z1906 109),Z3619,Z5679⟩,⟨Z1118,(R u113 Z2512 113),(R Z4516 u100 100),(R (R Z6044 u16 16) u80 80)⟩,⟨Z1330,Z2828,Z5114,Z6496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6660,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1407,Z2853,(R Z5179 u107 107)⟩,⟨⟨Z356,(R (R Z7419 u16 16) u80 80),Z356,Z356⟩,(R u93 Z1580 93),Z3326,(R (R Z5513 u39 39) u103 103)⟩,⟨(R Z930 u84 84),(R (R (R Z2079 u72 72) u100 100) u103 103),Z3774,(R (R (R Z5767 u39 39) u100 100) u103 103)⟩,⟨Z1172,(R u49 Z2578 49),(R Z4772 u72 72),Z6184⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6800,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u124 Z1452 124),(R Z2890 u128 128),(R Z5242 u112 112)⟩,⟨⟨(R Z510 u106 106),Z7554,(R Z510 u106 106),(R Z510 u106 106)⟩,(R (R Z1655 u80 80) u128 128),Z3462,(R (R Z5562 u39 39) u103 103)⟩,⟨(R u20 Z993 20),(R u109 Z2321 109),Z3868,(R (R (R Z5831 u39 39) u103 103) u112 112)⟩,⟨(R u20 Z1206 20),(R Z2649 u60 60),(R (R (R Z4851 u39 39) u72 72) u103 103),(R (R Z6304 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6869,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u93 Z1495 93),(R u124 Z3030 124),(R (R Z5298 u107 107) u112 112)⟩,⟨(R u45 (R u29 Z628 29) 45),Z1789,Z3572,(R (R Z5628 u39 39) u103 103)⟩,⟨Z1042,(R u45 Z2398 45),(R (R Z4224 u39 39) u103 103),Z5988⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z2781 u126 126),Z5062,Z6428⟩⟩,⟨⟨⟨Z293,(R (R Z7080 u16 16) u80 80),Z293,Z293⟩,(R u93 Z1528 93),(R u62 (R Z3183 u61 61) 62),(R Z5459 u112 112)⟩,⟨(R Z745 u16 16),Z1940,Z3635,(R Z5697 u107 107)⟩,⟨Z1134,(R u113 Z2519 113),(R (R (R Z4560 u39 39) u100 100) u103 103),Z6064⟩,⟨Z1348,(R Z2836 u103 103),Z5126,Z6516⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6732,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1413,Z2859,Z5208⟩,⟨⟨Z366,(R (R Z7434 u16 16) u80 80),Z366,Z366⟩,(R u93 Z1590 93),Z3339,(R Z5527 u112 112)⟩,⟨Z936,(R (R Z2133 u106 106) u107 107),Z3799,(R (R (R Z5790 u39 39) u103 103) u107 107)⟩,⟨Z1184,(R u49 Z2591 49),(R Z4799 u72 72),(R (R Z6236 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6807,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u29 Z1473 29),(R u113 Z2933 113),(R Z5253 u112 112)⟩,⟨⟨(R u76 Z543 76),Z7582,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u49 (R u1 Z1669 1) 49),Z3506,(R (R Z5572 u107 107) u112 112)⟩,⟨(R u20 Z997 20),(R u62 (R u45 Z2332 45) 62),Z3881,(R (R Z5853 u107 107) u112 112)⟩,⟨(R u20 Z1213 20),(R u49 Z2682 49),(R (R Z4867 u72 72) u100 100),(R (R Z6320 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6935 u16 16) u80 80),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u93 Z1499 93),Z3043,(R Z5306 u112 112)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z1817 u103 103) u107 107),Z3589,(R Z5642 u107 107)⟩,⟨(R u93 Z1082 93),(R u49 Z2495 49),(R (R Z4340 u39 39) u103 103),Z6008⟩,⟨(R u93 Z1286 93),Z2796,Z5072,Z6444⟩⟩,⟨⟨⟨(R Z297 u72 72),(R (R Z7399 u16 16) u80 80),(R Z297 u72 72),(R Z297 u72 72)⟩,(R u93 Z1534 93),(R Z3259 u128 128),(R Z5475 u107 107)⟩,⟨(R Z771 u80 80),Z1973,Z3645,(R (R Z5717 u39 39) u103 103)⟩,⟨Z1145,(R u49 Z2525 49),(R (R (R Z4628 u39 39) u103 103) u107 107),Z6088⟩,⟨Z1357,Z2840,Z5137,Z6548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6572,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1380,(R u64 Z2845 64),(R Z5159 u107 107)⟩,⟨⟨Z343,(R (R Z7405 u16 16) u80 80),Z343,Z343⟩,(R u29 Z1556 29),(R u64 (R u62 Z3267 62) 64),(R (R Z5489 u106 106) u112 112)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2045,Z3715,(R (R Z5733 u106 106) u112 112)⟩,⟨Z1155,(R u113 Z2555 113),(R (R Z4648 u39 39) u103 103),Z6120⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6780 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1440,Z2876,Z5221⟩,⟨⟨(R u65 Z447 65),(R (R Z7481 u16 16) u80 80),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u93 Z1595 93),Z3451,(R Z5537 u112 112)⟩,⟨(R Z984 u84 84),(R u45 Z2298 45),Z3821,(R Z5810 u112 112)⟩,⟨Z1198,(R u113 Z2612 113),(R (R (R Z4818 u39 39) u72 72) u103 103),Z6260⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6819,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1485 93),(R u124 Z2976 124),Z5264⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z7742,(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,Z1723,Z3536,(R Z5593 u112 112)⟩,⟨(R u20 Z1004 20),(R u62 (R u45 Z2339 45) 62),Z4134,Z5960⟩,⟨Z1221,(R u62 Z2754 62),(R (R (R Z4879 u39 39) u72 72) u103 103),Z6349⟩⟩,⟨⟨⟨Z263,(R (R Z7068 u16 16) u80 80),Z263,Z263⟩,(R u29 Z1505 29),(R u124 (R u108 Z3094 108) 124),(R (R Z5435 u39 39) u103 103)⟩,⟨Z716,Z1828,Z3614,(R Z5658 u112 112)⟩,⟨Z1114,(R u113 Z2508 113),(R Z4450 u112 112),Z6032⟩,⟨Z1321,Z2818,(R (R Z5107 u39 39) u103 103),Z6476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6592,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1386,Z2850,(R (R Z5168 u39 39) u103 103)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z7415 u16 16) u80 80),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,(R u29 Z1567 29),(R u64 (R u62 Z3279 62) 64),(R Z5498 u107 107)⟩,⟨(R u20 Z894 20),(R Z2055 u39 39),Z3759,(R Z5760 u100 100)⟩,⟨Z1169,Z2575,(R (R (R Z4760 u39 39) u72 72) u103 103),Z6136⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6788 u16 16) u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u124 Z1446 124),Z2885,(R Z5230 u112 112)⟩,⟨⟨(R u76 Z496 76),Z7498,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1643,Z3456,Z5558⟩,⟨(R u20 Z990 20),(R u109 Z2318 109),Z3854,(R (R (R Z5824 u39 39) u103 103) u107 107)⟩,⟨(R u20 Z1202 20),(R u113 Z2616 113),(R Z4838 u72 72),(R (R Z6297 u16 16) u80 80)⟩⟩,⟨⟨⟨Z141,Z6840,Z141,Z141⟩,(R u93 Z1490 93),Z3018,(R (R (R Z5287 u39 39) u103 103) u112 112)⟩,⟨(R u108 (R u76 Z607 76) 108),(R (R Z1759 u100 100) u106 106),Z3563,Z5604⟩,⟨(R u20 Z1008 20),(R u45 Z2383 45),Z4198,Z5977⟩,⟨Z1242,Z2772,(R (R Z4897 u72 72) u112 112),Z6412⟩⟩,⟨⟨⟨Z282,(R (R Z7073 u16 16) u80 80),Z282,Z282⟩,(R u62 (R u29 Z1509 29) 62),(R u109 (R u93 Z3150 93) 109),(R (R Z5446 u39 39) u103 103)⟩,⟨(R Z721 u80 80),Z1924,Z3620,(R (R (R Z5682 u39 39) u103 103) u112 112)⟩,⟨Z1119,(R u113 Z2514 113),(R (R Z4522 u39 39) u103 103),Z6052⟩,⟨Z1335,Z2831,(R (R Z5119 u39 39) u103 103),Z6500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6664,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1408,Z2856,(R Z5182 u107 107)⟩,⟨⟨Z357,(R (R Z7423 u16 16) u80 80),Z357,Z357⟩,(R u93 Z1581 93),Z3333,(R Z5516 u112 112)⟩,⟨(R Z931 u84 84),(R (R (R Z2080 u72 72) u103 103) u112 112),Z3793,(R (R Z5778 u100 100) u107 107)⟩,⟨Z1173,(R u49 Z2579 49),(R Z4773 u72 72),Z6200⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6801,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u124 (R u76 Z1455 76) 124),(R Z2891 u128 128),Z5243⟩,⟨⟨Z512,Z7567,Z512,Z512⟩,(R (R Z1656 u80 80) u128 128),Z3463,(R (R Z5565 u39 39) u103 103)⟩,⟨(R u20 Z994 20),(R u109 Z2325 109),Z3875,(R (R Z5834 u39 39) u103 103)⟩,⟨(R u20 Z1207 20),(R u124 Z2659 124),(R (R Z4854 u72 72) u112 112),(R (R Z6308 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6871,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1496 93),(R u124 Z3032 124),(R Z5299 u107 107)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z1812 u100 100) u103 103) u107 107),Z3574,(R (R Z5631 u39 39) u103 103)⟩,⟨(R u29 Z1044 29),(R u109 Z2424 109),Z4314,Z5992⟩,⟨(R (R Z1253 u72 72) u84 84),(R Z2782 u126 126),Z5064,Z6432⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z7188 u16 16) u80 80),(R Z294 u72 72),(R Z294 u72 72)⟩,(R u93 Z1529 93),(R u64 Z3216 64),Z5460⟩,⟨(R Z747 u16 16),Z1943,Z3639,(R Z5698 u112 112)⟩,⟨Z1140,(R u113 Z2521 113),(R Z4588 u100 100),Z6068⟩,⟨Z1354,(R Z2837 u103 103),Z5127,Z6520⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6733 u16 16) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1414,Z2867,Z5211⟩,⟨⟨Z369,(R (R Z7438 u16 16) u80 80),Z369,Z369⟩,(R u93 Z1591 93),Z3373,Z5531⟩,⟨(R u20 Z941 20),Z2156,Z3811,(R (R Z5792 u39 39) u103 103)⟩,⟨Z1193,(R u113 Z2602 113),(R Z4802 u72 72),Z6244⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6812,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u29 Z1474 29),(R u113 Z2934 113),Z5257⟩,⟨⟨(R u76 Z544 76),Z7618,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u49 (R u1 Z1675 1) 49),Z3508,(R Z5573 u107 107)⟩,⟨(R u20 Z998 20),(R u45 Z2333 45),Z3885,(R (R Z5856 u107 107) u112 112)⟩,⟨Z1215,(R u113 Z2720 113),(R Z4875 u72 72),(R (R Z6328 u16 16) u80 80)⟩⟩,⟨⟨⟨Z244,(R (R Z6940 u16 16) u80 80),Z244,Z244⟩,Z1500,(R Z3051 u107 107),Z5420⟩,⟨(R u109 (R u93 Z664 93) 109),Z1819,Z3591,(R Z5643 u112 112)⟩,⟨(R u93 Z1083 93),(R u49 Z2496 49),(R (R Z4390 u39 39) u103 103),Z6012⟩,⟨(R u93 Z1287 93),Z2809,(R (R Z5094 u39 39) u103 103),Z6452⟩⟩,⟨⟨⟨(R Z299 u72 72),(R (R Z7400 u16 16) u80 80),(R Z299 u72 72),(R Z299 u72 72)⟩,(R Z1552 u126 126),(R Z3260 u128 128),Z5477⟩,⟨(R Z773 u80 80),Z1975,Z3649,(R (R (R Z5726 u39 39) u103 103) u107 107)⟩,⟨Z1146,(R u49 Z2528 49),(R (R (R Z4630 u39 39) u103 103) u112 112),Z6092⟩,⟨Z1359,Z2841,(R Z5143 u112 112),Z6552⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13747 ok13747)
