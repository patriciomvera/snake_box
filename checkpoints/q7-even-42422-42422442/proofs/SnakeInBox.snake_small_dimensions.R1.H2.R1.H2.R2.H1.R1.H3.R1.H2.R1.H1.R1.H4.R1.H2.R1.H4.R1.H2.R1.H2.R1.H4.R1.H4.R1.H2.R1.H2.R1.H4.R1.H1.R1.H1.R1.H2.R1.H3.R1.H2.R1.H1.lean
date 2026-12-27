import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s26366 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195253) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 1130534357481406472) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 1071946878650286116) (lf 128106595131529) (lf 128106595131529)) (lf 9298226494919463764140)) (node (node (lf 13490069641) (lf 138548129792016) (lf 13490069641) (lf 13490069641)) (node (lf 4362461229) (lf 85222083919892) (lf 4362461229) (lf 4362461229)) (lf 121510330671253) (lf 140204310323383)) (node (node (lf 1140973581) (lf 112163071557696) (lf 1140973581) (lf 1140973581)) (node (lf 9076653869361651925158) (lf 1098969578946330662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241820701) (lf 17249050817)) (node (node (lf 253979) (lf 9297978762848117375020) (lf 253979) (lf 253979)) (node (lf 8523341871) (lf 1108013062084804712) (lf 8523341871) (lf 8523341871)) (lf 6778560549) (lf 3211577))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279761125512) (lf 882790748511567884) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 59928551661581) (lf 1153055657374416952) (lf 59928551661581) (lf 59928551661581)) (lf 16577896691)) (node (node (lf 81000834017453136398098436) (lf 98966650126366) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1089971177462849682) (lf 137998776270870) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 14564384919) (lf 16443580601)) (node (node (lf 3422740499) (lf 138552156323916) (lf 3422740499) (lf 3422740499)) (node (lf 12953526453) (lf 1130538758749208632) (lf 12953526453) (lf 12953526453)) (lf 6510338135) (lf 3547567)) (node (node (lf 10551960982613777399830) (lf 7379517383576880857140) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17248559289) (lf 630578719991365640) (lf 17248559289) (lf 17248559289)) (lf 7986864231) (lf 3227973))) (node (node (node (lf 13221798021) (lf 116557896908816) (lf 13221798021) (lf 13221798021)) (node (lf 4094009381) (lf 698140415144149006) (lf 4094009381) (lf 4094009381)) (lf 1826959) (lf 139104664576213)) (node (node (lf 7526974222789667537028) (lf 116559775957036) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103916265447589) (lf 1130504672546062372) (lf 103916265447589) (lf 103916265447589)) (lf 119311441764553) (lf 2089211)) (node (node (lf 99516339626117) (lf 7379481341585722294300) (lf 99516339626117) (lf 99516339626117)) (node (lf 1400987) (lf 1130538759554515012) (lf 1400987) (lf 1400987)) (lf 12986944728738600517712) (lf 3162391)) (node (node (lf 15101075613) (lf 116561923440716) (lf 15101075613) (lf 15101075613)) (node (lf 1026932878649892996) (lf 1153055654153191432) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 197919140266056) (lf 3342681))) (node (node (node (lf 1237127) (lf 6715398548333900709904) (lf 1237127) (lf 1237127)) (node (lf 7449468971) (lf 1130533258372415502) (lf 7449468971) (lf 7449468971)) (lf 1089988771796639890) (lf 69826975031351)) (node (node (lf 9731956875) (lf 105565196386356) (lf 9731956875) (lf 9731956875)) (node (lf 34638441930775) (lf 1107975678689460260) (lf 34638441930775) (lf 34638441930775)) (lf 1827027) (lf 14093884496544902529118)) (node (node (lf 10256777044239291965446) (lf 100066161770526) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980123837) (lf 1044953871208480856) (lf 16980123837) (lf 16980123837)) (lf 1925349) (lf 3326245)) (node (node (lf 15369281669) (lf 738675560167014408) (lf 15369281669) (lf 15369281669)) (node (lf 44535120437257) (lf 1153040261795479572) (lf 44535120437257) (lf 44535120437257)) (lf 68726792429645) (lf 3178857)))) (node (node (node (node (lf 1161938600137375748) (lf 3252619) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11208532105) (lf 1130538755527983112) (lf 11208532105) (lf 11208532105)) (node (lf 5167996939) (lf 1153040262869221412) (lf 5167996939) (lf 5167996939)) (lf 69826438291503)) (node (node (lf 9597722763) (lf 95667980976156) (lf 9597722763) (lf 9597722763)) (node (lf 167128854790160) (lf 1062934734143586324) (lf 167128854790160) (lf 167128854790160)) (lf 9003002018649834406036) (lf 16577896665)) (node (node (lf 5435957263) (lf 1572928) (lf 5435957263) (lf 5435957263)) (node (lf 9076653868811560468630) (lf 140754334040102) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305045) (lf 3162371)) (node (node (lf 1269899) (lf 112161729380396) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 1130534364192292972) (lf 12953575583) (lf 12953575583)) (lf 15638241445) (lf 3391803))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 3154485291) (lf 972862741059141644) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629957) (lf 1098997064119550032) (lf 130306960629957) (lf 130306960629957)) (lf 16577880243)) (node (node (lf 112710479093899) (lf 112160789856286) (lf 112710479093899) (lf 112710479093899)) (node (lf 64324987412501) (lf 1062934734277804054) (lf 64324987412501) (lf 64324987412501)) (lf 14967038103) (lf 17248755897)) (node (node (lf 12013723795) (lf 139652204838996) (lf 12013723795) (lf 12013723795)) (node (lf 1564861) (lf 138001863278660) (lf 1564861) (lf 1564861)) (lf 6376054815) (lf 3227913)) (node (node (lf 14966579351) (lf 9371846808334429126708) (lf 14966579351) (lf 14966579351)) (node (lf 11953940565911115726917) (lf 1152999579059339272) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 16577798375) (lf 3293515))) (node (node (node (lf 2617319431) (lf 139647641436176) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 747682759824424974) (lf 59926403915789) (lf 59926403915789)) (lf 53331750395921) (lf 16980549813)) (node (node (lf 7527046286980976582788) (lf 139649520484396) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702591025301) (lf 90168208523300) (lf 134702591025301) (lf 134702591025301)) (lf 15101272277) (lf 68727329366077)) (node (node (lf 810733704834072708) (lf 105563585773596) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575925) (lf 138003205521488) (lf 4362575925) (lf 4362575925)) (lf 1585320401323098192) (lf 3375389)) (node (node (lf 123158188507292) (lf 9372081013107238862932) (lf 123158188507292) (lf 123158188507292)) (node (lf 1892553) (lf 972854491232206860) (lf 1892553) (lf 1892553)) (lf 15638257865) (lf 3318163))) (node (node (node (lf 1188959098322862084) (lf 7527082309176361648144) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 61026049810447) (lf 1130537656418992142) (lf 61026049810447) (lf 61026049810447)) (lf 64327403610133) (lf 17114783987)) (node (node (lf 10671497359) (lf 138550545711156) (lf 10671497359) (lf 10671497359)) (node (lf 65424633258007) (lf 882796796832153638) (lf 65424633258007) (lf 65424633258007)) (lf 1728715) (lf 9445881521099734106334)) (node (node (lf 100615985488007) (lf 9371900839435329765406) (lf 100615985488007) (lf 100615985488007)) (node (lf 12684992669) (lf 1071975468972752984) (lf 12684992669) (lf 12684992669)) (lf 1990891) (lf 3260711)) (node (node (lf 1368103) (lf 828747552714588168) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 1153029266813255702) (lf 57730333810761) (lf 57730333810761)) (lf 13429720636300764741676) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 15637733513) (lf 698139315498287116) (lf 15637733513) (lf 15637733513)) (node (lf 13758980235) (lf 140748629082150) (lf 13758980235) (lf 13758980235)) (lf 16040943791)) (node (node (lf 42333143932939) (lf 112160655638556) (lf 42333143932939) (lf 42333143932939)) (node (lf 3691421747) (lf 1130538756333289492) (lf 3691421747) (lf 3691421747)) (lf 1761367) (lf 17249001657)) (node (node (lf 79724190736521) (lf 116561655005256) (lf 79724190736521) (lf 79724190736521)) (node (lf 171528109367350) (lf 138001057972280) (lf 171528109367350) (lf 171528109367350)) (lf 14832804045) (lf 3227907)) (node (node (lf 10478164998020038606860) (lf 9372080991117006307372) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325175) (lf 140754334613612) (lf 17114325175) (lf 17114325175)) (lf 16443547845) (lf 3375425))) (node (node (node (lf 10000343173) (lf 86871082516496) (lf 10000343173) (lf 10000343173)) (node (lf 11745452171) (lf 1062934733606715404) (lf 11745452171) (lf 11745452171)) (node (lf 990904631520952460) (lf 140753863868496) (lf 990904631520952460) (lf 990904631520952460)) (lf 68727329415253)) (node (node (lf 95118293082253) (lf 138549069316126) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987297813) (lf 1130537656955863062) (lf 64324987297813) (lf 64324987297813)) (lf 53332287348821) (lf 1153056760913395896)) (node (node (lf 29139004465171) (lf 1835104) (lf 29139004465171) (lf 29139004465171)) (node (lf 2056381) (lf 1130531062973005892) (lf 2056381) (lf 2056381)) (lf 17114603743) (lf 3178765)) (node (node (lf 10671595665) (lf 109963377180726) (lf 10671595665) (lf 10671595665)) (node (lf 11953940565911115702276) (lf 1153011673687425032) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16040911015) (lf 3342673))) (node (node (node (lf 9597689991) (lf 85771570872336) (lf 9597689991) (lf 9597689991)) (node (lf 846771849111306380) (lf 1130511268139532302) (lf 846771849111306380) (lf 846771849111306380)) (lf 12396644407632368042000) (lf 139104664461525)) (node (node (lf 25840603750411) (lf 109962840309806) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857885867424759972) (lf 1044925283906158628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 778333) (lf 141304224719085)) (node (node (lf 954862087519248516) (lf 9371864809538799108124) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4094074925) (lf 138004547862608) (lf 4094074925) (lf 4094074925)) (lf 1153045214564942040) (lf 3522845)) (node (node (lf 1315079681447600132) (lf 129752774959212) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1892567) (lf 1153022669206519822) (lf 1892567) (lf 1892567)) (lf 7449976939) (lf 3490145))) (node (node (node (lf 1188989885118226438) (lf 105562780467216) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 131404458746023) (lf 140754333843470) (lf 131404458746023) (lf 131404458746023)) (lf 134704738771155) (lf 17114783959)) (node (node (lf 11745222795) (lf 112162400469046) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 972868789379727398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1663131) (lf 9408965512754617893054)) (node (node (lf 819742003734659206) (lf 7527055302971760164908) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592311) (lf 140751985139800) (lf 4362592311) (lf 4362592311)) (lf 7852597349) (lf 3211569)) (node (node (lf 1324114368627269638) (lf 137997836746760) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 14564270277) (lf 747687703466000420) (lf 14564270277) (lf 14564270277)) (lf 139104127590605) (lf 3309933)))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 15637880969) (lf 747682759690207244) (lf 15637880969) (lf 15637880969)) (node (lf 44535388921925) (lf 140749837041720) (lf 44535388921925) (lf 44535388921925)) (lf 17114718383)) (node (node (lf 42333143932933) (lf 138548935098396) (lf 42333143932933) (lf 42333143932933)) (node (lf 16308936883) (lf 1130504671606538262) (lf 16308936883) (lf 16308936883)) (lf 12618104422856315822102) (lf 17248985321)) (node (node (lf 79724123619464) (lf 139651399532616) (lf 79724123619464) (lf 79724123619464)) (node (lf 12953526455) (lf 1130531062167699512) (lf 12953526455) (lf 12953526455)) (lf 14832738461) (lf 3350935)) (node (node (lf 8117414155484147122316) (lf 100067235512366) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 140753864188020) (lf 1581121) (lf 1581121)) (lf 1892455) (lf 3522881))) (node (node (node (lf 11074117765) (lf 100065222246416) (lf 11074117765) (lf 11074117765)) (node (lf 3020251173) (lf 1098963530625744908) (lf 3020251173) (lf 3020251173)) (lf 1062970472097415308) (lf 13724904574675183108148)) (node (node (lf 112710479093893) (lf 100067101294636) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973740181) (lf 140754333909014) (lf 101716973740181) (lf 101716973740181)) (lf 1549291054346977364) (lf 2056315)) (node (node (lf 10182981059645083369476) (lf 139654889193596) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056383) (lf 1130534361507938372) (lf 2056383) (lf 2056383)) (lf 2089183) (lf 3244303)) (node (node (lf 15100797073) (lf 112163608428616) (lf 15100797073) (lf 15100797073)) (node (lf 117111747289221) (lf 972852292208951304) (lf 117111747289221) (lf 117111747289221)) (lf 1908841) (lf 3424599))) (node (node (node (lf 10134610055) (lf 7379472327789397770256) (lf 10134610055) (lf 10134610055)) (node (lf 8707709974640019669132) (lf 1130522263255973902) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14295916691) (lf 9298262528114529304756)) (node (node (lf 9961448974183116652550) (lf 1425454) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424645268) (lf 1071946881670430756) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1810643) (lf 9445872513900345000124)) (node (node (lf 47832447049751) (lf 9372080982320913285148) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 135250333057104) (lf 8389107757) (lf 8389107757)) (lf 876647) (lf 3178789)) (node (node (lf 11611185285) (lf 1130481580922486792) (lf 11611185285) (lf 11611185285)) (node (lf 126458200129670) (lf 738671708118220820) (lf 126458200129670) (lf 126458200129670)) (lf 9224444023324234301610) (lf 3228003))) (node (node (node (lf 13490004103) (lf 116557896908816) (lf 13490004103) (lf 13490004103)) (node (lf 1071952929991475342) (lf 1130494775867523092) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 134704738771141) (lf 16577650871)) (node (node (lf 11745353871) (lf 1490998) (lf 11745353871) (lf 11745353871)) (node (lf 135801968418967) (lf 1062940781927301158) (lf 135801968418967) (lf 135801968418967)) (lf 6510321741) (lf 17249067233)) (node (node (lf 963870386419851398) (lf 8264952087519248678956) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228309039) (lf 1071984265065775208) (lf 4228309039) (lf 4228309039)) (lf 7315693637) (lf 3277107)) (node (node (lf 11745419399) (lf 1130531058946473992) (lf 11745419399) (lf 11745419399)) (node (lf 14564270217) (lf 1153029267752779812) (lf 14564270217) (lf 14564270217)) (lf 1135037413930598604) (lf 3285391))))) (node (node (node (node (node (lf 90117) (lf 3277173) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 1098963530357309448) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044953874296242312) (lf 1098968476817162276) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1135037413527748780)) (node (node (lf 900799099506311300) (lf 9372080975723843518480) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154485265) (lf 972862741596012564) (lf 3154485265) (lf 3154485265)) (lf 134704470204565) (lf 9372058511608756486326)) (node (node (lf 44531361898509) (lf 116561118134336) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925142) (lf 1130537658029604902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369933) (lf 141304224555201)) (node (node (lf 1286299) (lf 105564659515436) (lf 1286299) (lf 1286299)) (node (lf 8523341855) (lf 1130538761970434152) (lf 8523341855) (lf 8523341855)) (lf 15906709733) (lf 3277113))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 127555698213000) (lf 1130511268005314572) (lf 127555698213000) (lf 127555698213000)) (node (lf 100344827939109294114947084) (lf 140750642348100) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443662547)) (node (node (lf 95117487743115) (lf 100066161770526) (lf 95117487743115) (lf 95117487743115)) (node (lf 1482805) (lf 1130522263792844822) (lf 1482805) (lf 1482805)) (lf 16577650899) (lf 16443449529)) (node (node (lf 10134659219) (lf 139651667968076) (lf 10134659219) (lf 10134659219)) (node (lf 1515701) (lf 140749837656120) (lf 1515701) (lf 1515701)) (lf 8523620447) (lf 3383707)) (node (node (lf 10551960982613777399822) (lf 7822239241346715402292) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1153027620231151800) (lf 7969624018563054534664) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7449927719) (lf 3260741))) (node (node (node (lf 1105927) (lf 117657408552976) (lf 1105927) (lf 1105927)) (node (lf 3020201997) (lf 1130485979371716622) (lf 3020201997) (lf 3020201997)) (lf 1958031) (lf 139104664576181)) (node (node (lf 7527046280383705464964) (lf 117659287601196) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103916265447573) (lf 882795697320525860) (lf 103916265447573) (lf 103916265447573)) (lf 14564384981) (lf 2056435)) (node (node (lf 117108525670533) (lf 98966515908636) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056363) (lf 140750642962500) (lf 2056363) (lf 2056363)) (lf 1585320401457348696) (lf 3211543)) (node (node (lf 15101075601) (lf 9298113888429124780108) (lf 15101075601) (lf 15101075601)) (node (lf 1026937276696404100) (lf 639588118269378572) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 197919140249672) (lf 3359067))) (node (node (node (lf 1368199) (lf 95667175669776) (lf 1368199) (lf 1368199)) (node (lf 3154436111) (lf 1071941932995690510) (lf 3154436111) (lf 3154436111)) (lf 1744981) (lf 13798732086116386258998)) (node (node (lf 96216999387271) (lf 109963242962996) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339772698647) (lf 140748495478820) (lf 31339772698647) (lf 31339772698647)) (lf 1827019) (lf 14093884496544902398014)) (node (node (lf 100615985488019) (lf 109961766567966) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058221) (lf 1130531064315183192) (lf 12685058221) (lf 12685058221)) (lf 1990885) (lf 3162407)) (node (node (lf 99517413499013) (lf 1130493675550572552) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745221) (lf 738672807629848598) (lf 57730333745221) (lf 57730333745221)) (lf 68726792429613) (lf 3211625)))) (node (node (node (node (lf 1106053) (lf 3277175) (lf 1106053) (lf 1106053)) (node (lf 15637733541) (lf 140747891343368) (lf 15637733541) (lf 15637733541)) (node (lf 1486246156249423882) (lf 1153022670817132582) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 1648378493627318318)) (node (node (lf 13624254603) (lf 100066027552796) (lf 13624254603) (lf 13624254603)) (node (lf 167130062766096) (lf 1130533258775068692) (lf 167130062766096) (lf 167130062766096)) (lf 9002984002601856041108) (lf 16577896633)) (node (node (lf 1140957193) (lf 138551351017536) (lf 1140957193) (lf 1140957193)) (node (lf 1515577) (lf 882806692436803640) (lf 1515577) (lf 1515577)) (lf 15101305037) (lf 3187075)) (node (node (lf 1286173) (lf 9371900847131911159852) (lf 1286173) (lf 1286173)) (node (lf 17114341567) (lf 1099008061853302892) (lf 17114341567) (lf 17114341567)) (lf 16443613413) (lf 3506491))) (node (node (node (lf 4630683653) (lf 3506559) (lf 4630683653) (lf 4630683653)) (node (lf 11745468587) (lf 1130522263121756172) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 140751984590928) (lf 121509793800333) (lf 121509793800333)) (lf 16309182643)) (node (node (lf 112711552835723) (lf 116558836432926) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638464533) (lf 1130533258909286422) (lf 31339638464533) (lf 31339638464533)) (lf 16577650839) (lf 15638143161)) (node (node (lf 14161207443) (lf 1753174) (lf 14161207443) (lf 14161207443)) (node (lf 1548467) (lf 972885282054144068) (lf 1548467) (lf 1548467)) (lf 8523603999) (lf 3260681)) (node (node (lf 12819095695) (lf 112162266251316) (lf 12819095695) (lf 12819095695)) (node (lf 11953868503918762827780) (lf 1153002877594271752) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1908967) (lf 3457357))) (node (node (node (lf 1543626759) (lf 6641530507245635469328) (lf 1543626759) (lf 1543626759)) (node (lf 130303739125925) (lf 1130494775464869902) (lf 130303739125925) (lf 130303739125925)) (lf 53331750363153) (lf 16443547861)) (node (node (lf 1171471) (lf 98967723868206) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 137999715794980) (lf 103915996881045) (lf 103915996881045)) (lf 14564368585) (lf 14020088513050675347516)) (node (node (lf 954848892909928580) (lf 109961632350236) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362575917) (lf 127553751547984) (lf 4362575917) (lf 4362575917)) (lf 15101305049) (lf 3391773)) (node (node (lf 123158188507280) (lf 139652339056726) (lf 123158188507280) (lf 123158188507280)) (node (lf 1646727) (lf 140746884251660) (lf 1646727) (lf 1646727)) (lf 15638241481) (lf 3375457))) (node (node (node (lf 9740205138888510980100) (lf 9371756716550672252944) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026049777679) (lf 1107970730014720014) (lf 61026049777679) (lf 61026049777679)) (lf 64327135043605) (lf 16577880279)) (node (node (lf 11745239183) (lf 139650057355316) (lf 11745239183) (lf 11745239183)) (node (lf 65424633159703) (lf 1130511269750145062) (lf 65424633159703) (lf 65424633159703)) (lf 2056403) (lf 9445881521099734106302)) (node (node (lf 118208171532423) (lf 138549069316126) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091053) (lf 1130534362850115672) (lf 16980091053) (lf 16980091053)) (lf 133056612319460) (lf 3309863)) (node (node (lf 30239724199943) (lf 882790748243132424) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933703852041) (lf 140747555340310) (lf 48933703852041) (lf 48933703852041)) (lf 139104127639757) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 12416491657) (lf 698140415009931276) (lf 12416491657) (lf 12416491657)) (node (lf 1925323) (lf 1153040263003439142) (lf 1925323) (lf 1925323)) (lf 17114718439)) (node (node (lf 24740957921293) (lf 116558702215196) (lf 24740957921293) (lf 24740957921293)) (node (lf 11289920813158069854226) (lf 140754333892628) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 65426915254355) (lf 16577798361)) (node (node (lf 9731956877) (lf 123158724870216) (lf 9731956877) (lf 9731956877)) (node (lf 106115288719541) (lf 972878684984377400) (lf 106115288719541) (lf 106115288719541)) (lf 16980353237) (lf 3260675)) (node (node (lf 10537312397) (lf 7379517380278345973806) (lf 10537312397) (lf 10537312397)) (node (lf 12819226783) (lf 1099009161364930670) (lf 12819226783) (lf 12819226783)) (lf 16443547813) (lf 3408193))) (node (node (node (lf 11074084997) (lf 94567664025616) (lf 11074084997) (lf 11074084997)) (node (lf 15772016811) (lf 1130533258238197772) (lf 15772016811) (lf 15772016811)) (node (lf 1062962225558880396) (lf 140753998102608) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 68727329300533)) (node (node (lf 112710479126669) (lf 139648580960286) (lf 112710479126669) (lf 112710479126669)) (node (lf 93089501971846011145191444) (lf 1130538756467507222) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 48934106603593) (lf 1108019664322756792)) (node (node (lf 29139004465157) (lf 138553498501216) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564851) (lf 1062957274601717828) (lf 1564851) (lf 1564851)) (lf 1827031) (lf 3195149)) (node (node (lf 12953313437) (lf 138550679928886) (lf 12953313437) (lf 12953313437)) (node (lf 117111747322053) (lf 1153012773199069192) (lf 117111747322053) (lf 117111747322053)) (lf 2023655) (lf 3391829))) (node (node (node (lf 10134560903) (lf 9371648630159615164432) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674276) (lf 85221681266702) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 5839167571) (lf 139104664461493)) (node (node (lf 25840603750407) (lf 112161863598126) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857885867424759956) (lf 1130531060825522212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 778315) (lf 139104664527069)) (node (node (lf 1237015) (lf 116558702215196) (lf 1237015) (lf 1237015)) (node (lf 4094074909) (lf 130852286480464) (lf 4094074909) (lf 4094074909)) (lf 843877) (lf 3359007)) (node (node (lf 1315106069726666756) (lf 698134917183275016) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1761415) (lf 972855590743834638) (lf 1761415) (lf 1761415)) (lf 16040960235) (lf 3514795))) (node (node (node (lf 1188989885118226436) (lf 7527172381168909221904) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 131403384938639) (lf 738675560972320788) (lf 131403384938639) (lf 131403384938639)) (lf 134704470319301) (lf 17114783927)) (node (node (lf 96217938911367) (lf 116560447045686) (lf 96217938911367) (lf 96217938911367)) (node (lf 101717107859607) (lf 1130522264866586662) (lf 101717107859607) (lf 101717107859607)) (lf 9224371956932425629850) (lf 17249067261)) (node (node (lf 963857191810515078) (lf 95669054717996) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592303) (lf 140754334449752) (lf 4362592303) (lf 4362592303)) (lf 7047258181) (lf 3244337)) (node (node (lf 1324114369164140550) (lf 972862740790706184) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 15638012101) (lf 828752496758816804) (lf 15638012101) (lf 15638012101)) (lf 139104127590573) (lf 3162479)))) (node (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 101166211170440) (lf 1130494775330652172) (lf 101166211170440) (lf 101166211170440)) (node (lf 59928820162629) (lf 1153040264211398712) (lf 59928820162629) (lf 59928820162629)) (lf 1144045712696983726)) (node (node (lf 42334217805837) (lf 139648446742556) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 882790749182656534) (lf 12282388627) (lf 12282388627)) (lf 14564384979) (lf 17248985305)) (node (node (lf 1204243) (lf 116561923440716) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 1062950677531951160) (lf 12953526455) (lf 12953526455)) (lf 16980353181) (lf 3416479)) (node (node (lf 1302559) (lf 109962840309806) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 140754334679156) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449944167) (lf 3547567))) (node (node (node (lf 13221601413) (lf 105562780467216) (lf 13221601413) (lf 13221601413)) (node (lf 7315234859) (lf 1130537656284774412) (lf 7315234859) (lf 7315234859)) (lf 1958091) (lf 16980549875)) (node (node (lf 112711552835717) (lf 105564659515436) (lf 112711552835717) (lf 112711552835717)) (node (lf 99517816152213) (lf 747687708499165220) (lf 99517816152213) (lf 99517816152213)) (lf 1549287205854937160) (lf 1024123)) (node (node (lf 99516339626131) (lf 6641602571436743295004) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466539) (lf 1098986071620747332) (lf 1466539) (lf 1466539)) (lf 1826975) (lf 3326223)) (node (node (lf 15101075615) (lf 116561655005256) (lf 15101075615) (lf 15101075615)) (node (lf 125908377182341) (lf 140746615816200) (lf 125908377182341) (lf 125908377182341)) (lf 197919140266084) (lf 3211609))) (node (node (node (lf 11208351879) (lf 7527046280379342618640) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763625100) (lf 1044920335231418382) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 16309215443) (lf 2023543)) (node (node (lf 9961448981879698046982) (lf 138550143057966) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1499191) (lf 1130534359360454692) (lf 1499191) (lf 1499191)) (lf 1810635) (lf 9445872513899808129212)) (node (node (lf 47832446984199) (lf 95668115193886) (lf 47832446984199) (lf 47832446984199)) (node (lf 8389107741) (lf 138005219033168) (lf 8389107741) (lf 8389107741)) (lf 942183) (lf 3195173)) (node (node (lf 15369347237) (lf 698139315229851656) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 1153022669609173012) (lf 1646665) (lf 1646665)) (lf 1941613) (lf 3260771))) (node (node (node (lf 9731907717) (lf 9298113855443775946768) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176664260750) (lf 1130504671472320532) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 119311307415701) (lf 140204310421719)) (node (node (lf 6420178585566483398790) (lf 138550679928886) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015642742935) (lf 1130533259983028262) (lf 105015642742935) (lf 105015642742935)) (lf 8389402717) (lf 17249067201)) (node (node (lf 7896026205551422750854) (lf 98967589650476) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309023) (lf 1130534363923857512) (lf 4228309023) (lf 4228309023)) (lf 7315693605) (lf 3424565)) (node (node (lf 15503581351) (lf 1062934733338279944) (lf 15503581351) (lf 15503581351)) (node (lf 15638012041) (lf 972867685371740196) (lf 15638012041) (lf 15638012041)) (lf 1135037413930598572) (lf 3309935))))) (node (node (node (node (node (lf 155653) (lf 3162487) (lf 155653) (lf 155653)) (node (lf 1035927981531652230) (lf 1130537656016338952) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 1107975676206120996) (lf 1663051) (lf 1663051)) (lf 1957999)) (node (node (lf 1138699) (lf 86871887822876) (lf 1138699) (lf 1138699)) (node (lf 4362461201) (lf 1044920335634071572) (lf 4362461201) (lf 4362461201)) (lf 9003002018649834406084) (lf 17249001717)) (node (node (lf 1140973577) (lf 117660629778496) (lf 1140973577) (lf 1140973577)) (node (lf 9076626847213796245654) (lf 1130538757541249062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6241755165) (lf 17248821441)) (node (node (lf 1302683) (lf 7527172396562072010796) (lf 1302683) (lf 1302683)) (node (lf 12953575607) (lf 140754334580840) (lf 12953575607) (lf 12953575607)) (lf 16443580645) (lf 3309881))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 127555698196616) (lf 85221547048972) (lf 127555698196616) (lf 127555698196616)) (node (lf 130305886871749) (lf 1153040265016705092) (lf 130305886871749) (lf 130305886871749)) (lf 16443662515)) (node (node (lf 112709673787531) (lf 105563719991326) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638579221) (lf 1044920335768289302) (lf 31339638579221) (lf 31339638579221)) (lf 14430134423) (lf 17248887001)) (node (node (lf 12013707411) (lf 1736788) (lf 12013707411) (lf 12013707411)) (node (lf 1581241) (lf 140754334187576) (lf 1581241) (lf 1581241)) (lf 6510338079) (lf 3178761)) (node (node (lf 10671546511) (lf 109963242962996) (lf 10671546511) (lf 10671546511)) (node (lf 1613893) (lf 1152998479547695112) (lf 1613893) (lf 1613893)) (lf 7986798631) (lf 3293509))) (node (node (node (lf 1006706695) (lf 1179664) (lf 1006706695) (lf 1006706695)) (node (lf 7315234853) (lf 738675560569667598) (lf 7315234853) (lf 7315234853)) (lf 130856783528078) (lf 16980549861)) (node (node (lf 7527046286980976582794) (lf 1409068) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973625493) (lf 1130511269615927332) (lf 101716973625493) (lf 101716973625493)) (lf 15101272279) (lf 2056427)) (node (node (lf 117110136348821) (lf 7084369465202851627036) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056347) (lf 140754334285892) (lf 2056347) (lf 2056347)) (lf 1585320401457348688) (lf 3277079)) (node (node (lf 105563720745104) (lf 9371900864724097204300) (lf 105563720745104) (lf 105563720745104)) (node (lf 1026937276964839556) (lf 738667310071709708) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15638257865) (lf 3391835))) (node (node (node (lf 1122313) (lf 9297942718657935556624) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 1130534357884059662) (lf 7449468967) (lf 7449468967)) (lf 64327403610181) (lf 13798700558169410289718)) (node (node (lf 9731956871) (lf 112162266251316) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508519) (lf 140754334023716) (lf 65424767508519) (lf 65424767508519)) (lf 2056415) (lf 14093884496544365527102)) (node (node (lf 118208171532435) (lf 112160789856286) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058205) (lf 1062968269717995608) (lf 12685058205) (lf 12685058205)) (lf 1925351) (lf 3211559)) (node (node (lf 125906229502117) (lf 747682759421771784) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 1153011674626949142) (lf 48933166948361) (lf 48933166948361)) (lf 68726792233005) (lf 3228009)))) (node (node (node (node (lf 1138821) (lf 3309943) (lf 1138821) (lf 1138821)) (node (lf 12416508041) (lf 140754333794312) (lf 12416508041) (lf 12416508041)) (node (lf 1679563) (lf 1153029267886997542) (lf 1679563) (lf 1679563)) (lf 17114718443)) (node (node (lf 7453250302387237781643) (lf 105563585773596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 167130062749712) (lf 1071941933398343700) (lf 167130062749712) (lf 167130062749712)) (lf 9003002017000365523092) (lf 17249001705)) (node (node (lf 5435957261) (lf 139650862661696) (lf 5435957261) (lf 5435957261)) (node (lf 35737953558581) (lf 1130511270958104632) (lf 35737953558581) (lf 35737953558581)) (lf 16980386013) (lf 3195139)) (node (node (lf 10478164980977407000588) (lf 138550008840236) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292335) (lf 1130537662727225452) (lf 12819292335) (lf 12819292335)) (lf 15906676933) (lf 3522875))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 1044920335097200652) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 140753058463824) (lf 130305886822541) (lf 130305886822541)) (lf 9224480056519836713138)) (node (node (lf 95117487743109) (lf 117658348077086) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864357) (lf 1071941933532561430) (lf 64325255864357) (lf 64325255864357)) (lf 9076798002144061571222) (lf 1153056760913527000)) (node (node (lf 7748434236364146507923) (lf 138552827412566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548459) (lf 1130522266879852612) (lf 1548459) (lf 1548459)) (lf 15101321431) (lf 3293449)) (node (node (lf 14966579343) (lf 9372080995515052818484) (lf 14966579343) (lf 14966579343)) (node (lf 11953940561512800755716) (lf 1153003977105915912) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16577847527) (lf 3244369))) (node (node (node (lf 2617368583) (lf 7084252365015470014480) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884133) (lf 1130504671069667342) (lf 130304812884133) (lf 130304812884133)) (lf 1513254010118275088) (lf 16443547829)) (node (node (lf 17043571204107) (lf 100067235512366) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702859460773) (lf 972867689868099620) (lf 134702859460773) (lf 134702859460773)) (lf 15101272265) (lf 14020088513050675216444)) (node (node (lf 954862087519248530) (lf 7822338307344378200092) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4362575901) (lf 138004279394384) (lf 4362575901) (lf 4362575901)) (lf 17248821469) (lf 3440925)) (node (node (lf 123158188490896) (lf 85221547401228) (lf 123158188490896) (lf 123158188490896)) (node (lf 15503909065) (lf 738668409583337486) (lf 15503909065) (lf 15503909065)) (lf 1908965) (lf 3408225))) (node (node (node (lf 9740205138888510980100) (lf 7379562399781945344016) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96218744414351) (lf 1130538755930636302) (lf 96218744414351) (lf 96218744414351)) (lf 102762089264516544363790356) (lf 16577880247)) (node (node (lf 96217938911371) (lf 105565330604086) (lf 96217938911371) (lf 96217938911371)) (node (lf 93694038668630720082395158) (lf 91269867634726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1728667) (lf 9445881521099733975230)) (node (node (lf 118209782210711) (lf 6715398563727063498796) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980091037) (lf 1130537661385048152) (lf 16980091037) (lf 16980091037)) (lf 1876069) (lf 3326247)) (node (node (lf 1324087980348203014) (lf 1130511267736879112) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 57729796874249) (lf 1153040261929697302) (lf 57729796874249) (lf 57729796874249)) (lf 139104127639725) (lf 3195245)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 15637880997) (lf 738675560435449868) (lf 15637880997) (lf 15637880997)) (node (lf 1663115) (lf 1153029269094957112) (lf 1663115) (lf 1663115)) (lf 140203773452463)) (node (node (lf 42333143965709) (lf 117658213859356) (lf 42333143965709) (lf 42333143965709)) (node (lf 12282405043) (lf 747682760361295894) (lf 12282405043) (lf 12282405043)) (lf 65426915254295) (lf 16577798329)) (node (node (lf 9731956873) (lf 1638472) (lf 9731956873) (lf 9731956873)) (node (lf 12416639157) (lf 1130522266074546232) (lf 12416639157) (lf 12416639157)) (lf 14832803997) (lf 3285391)) (node (node (lf 14832345237) (lf 7527091332868290822190) (lf 14832345237) (lf 14832345237)) (node (lf 17114325167) (lf 1108016360619688046) (lf 17114325167) (lf 17114325167)) (lf 15369543845) (lf 3440961))) (node (node (node (lf 13221568645) (lf 95667175669776) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981860438154) (lf 1071941932861472780) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1062970472097464460) (lf 1153052360986968152) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 68727329169461)) (node (node (lf 112711552868493) (lf 95669054717996) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337364) (lf 140747891458070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 53332287348809) (lf 1153056760108089528)) (node (node (lf 46732801187861) (lf 2064508) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564843) (lf 1130533261996294212) (lf 1564843) (lf 1564843)) (lf 17114587351) (lf 3244301)) (node (node (lf 15100797085) (lf 109964048269376) (lf 15100797085) (lf 15100797085)) (node (lf 112713432342661) (lf 1153022668803866632) (lf 112713432342661) (lf 112713432342661)) (lf 16577781927) (lf 3424597))) (node (node (node (lf 11208302727) (lf 6420241635954756255760) (lf 11208302727) (lf 11208302727)) (node (lf 1062944631225090188) (lf 137998239399950) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14430150867) (lf 139104664330421)) (node (node (lf 81604190059559036492267526) (lf 116559910174766) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 9002839869819446395028) (lf 1062939682415673380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 104576584825608356753915930) (lf 9445872513900345131228)) (node (node (lf 30238650327059) (lf 9298113862040845713436) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389107765) (lf 138004682096720) (lf 8389107765) (lf 8389107765)) (lf 876645) (lf 3408159)) (node (node (lf 1315106070263537668) (lf 1130480481410842632) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1892487) (lf 140747018469390) (lf 1892487) (lf 1892487)) (lf 15906726091) (lf 3539297))) (node (node (node (lf 9731907719) (lf 109960827043856) (lf 9731907719) (lf 9731907719)) (node (lf 855780147877691534) (lf 1130493676355878932) (lf 855780147877691534) (lf 855780147877691534)) (lf 117112149942421) (lf 16577781975)) (node (node (lf 10671480967) (lf 117659958689846) (lf 10671480967) (lf 10671480967)) (node (lf 135802102669479) (lf 1044926383417786406) (lf 135802102669479) (lf 135802102669479)) (lf 1810525) (lf 141304359002337)) (node (node (lf 963870386419851410) (lf 7379508371979579588652) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592287) (lf 1062977065811017832) (lf 4362592287) (lf 4362592287)) (lf 7047258149) (lf 3309873)) (node (node (lf 10847144912193109417990) (lf 1130522262853320712) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13490495625) (lf 1153022670682914852) (lf 13490495625) (lf 13490495625)) (lf 130307497500845) (lf 3211631)))) (node (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (node (lf 127555698213028) (lf 828747552983023628) (lf 127555698213028) (lf 127555698213028)) (node (lf 44535388872717) (lf 1153051259327840312) (lf 44535388872717) (lf 44535388872717)) (lf 7986913395)) (node (node (lf 80999653353768227677749252) (lf 94568603549726) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16308953267) (lf 1130511268676403222) (lf 16308953267) (lf 16308953267)) (lf 14967054551) (lf 17248985273)) (node (node (lf 1543675923) (lf 117661435084876) (lf 1543675923) (lf 1543675923)) (node (lf 1515703) (lf 1130534360702631992) (lf 1515703) (lf 1515703)) (lf 9298167940976408625308) (lf 3449251)) (node (node (lf 52228882882575) (lf 112161863598126) (lf 52228882882575) (lf 52228882882575)) (node (lf 17248559295) (lf 140754334695542) (lf 17248559295) (lf 17248559295)) (lf 7986815079) (lf 3178821))) (node (node (node (lf 11074183301) (lf 109960827043856) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 1107970729880502284) (lf 59926403964965) (lf 59926403964965)) (lf 1663119) (lf 16443662549)) (node (node (lf 112711552966797) (lf 109962706092076) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322573477) (lf 1130494776941264932) (lf 134702322573477) (lf 134702322573477)) (lf 1549291054346960968) (lf 1040507)) (node (node (lf 117108525670547) (lf 7527046286976412385308) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466523) (lf 1130537660042870852) (lf 1466523) (lf 1466523)) (lf 17114587295) (lf 3195157)) (node (node (lf 12953297041) (lf 138551887888456) (lf 12953297041) (lf 12953297041)) (node (lf 1026937276964864197) (lf 1153040260990173192) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 1621353597059760200) (lf 3277145))) (node (node (node (lf 1171591) (lf 94567664025616) (lf 1171591) (lf 1171591)) (node (lf 1433647) (lf 1130531059349127182) (lf 1433647) (lf 1433647)) (lf 14430134419) (lf 69826975260759)) (node (node (lf 87420906365067) (lf 139649654702126) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339772796951) (lf 1098968479434702884) (lf 31339772796951) (lf 31339772796951)) (lf 2056413) (lf 9335178535360133824700)) (node (node (lf 10256632915856606773254) (lf 7379508364282998194206) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559221) (lf 17181139024) (lf 12953559221) (lf 12953559221)) (lf 1594336947366314084) (lf 3227941)) (node (node (lf 12148056197) (lf 698140414741495816) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852101) (lf 972858889278717972) (lf 48933703852101) (lf 48933703852101)) (lf 68726792478797) (lf 3309923))) (node (node (node (lf 110510650499205) (lf 9371900831738748370960) (lf 110510650499205) (lf 110510650499205)) (node (lf 1071961176664227982) (lf 882790749048438804) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 134704738771093) (lf 140204310421687)) (node (node (lf 1187857) (lf 139650191573046) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 1071947981182058534) (lf 135801968320663) (lf 135801968320663)) (lf 6510321693) (lf 141304358772929)) (node (node (lf 1269787) (lf 9297969755648862617644) (lf 1269787) (lf 1269787)) (node (lf 8523341879) (lf 1099005862830047336) (lf 8523341879) (lf 8523341879)) (lf 7852564549) (lf 3424567)) (node (node (lf 12282290311) (lf 1130533257969762312) (lf 12282290311) (lf 12282290311)) (node (lf 128107668906181) (lf 1044925280483409956) (lf 128107668906181) (lf 128107668906181)) (lf 1067481769849749676) (lf 3342703))))) (node (node (node (node (node (lf 90119) (lf 3211639) (lf 90119) (lf 90119)) (node (lf 12416508069) (lf 1107970729612066824) (lf 12416508069) (lf 12416508069)) (node (lf 7181279307) (lf 140748494864420) (lf 7181279307) (lf 7181279307)) (lf 69826438324271)) (node (node (lf 1006739467) (lf 94568469331996) (lf 1006739467) (lf 1006739467)) (node (lf 4362444817) (lf 1130531059751780372) (lf 4362444817) (lf 4362444817)) (lf 8117540287063797563540) (lf 16577896681)) (node (node (lf 44531361898505) (lf 123158187999296) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651826838) (lf 140748629696550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369885) (lf 1157564759124213952)) (node (node (lf 1269907) (lf 109962706092076) (lf 1269907) (lf 1269907)) (node (lf 12953575599) (lf 1071986464089030764) (lf 12953575599) (lf 12953575599)) (lf 15638241477) (lf 3359035))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 137998105182220) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1153055658179723332) (lf 112713566560397) (lf 112713566560397)) (lf 16577880275)) (node (node (lf 95118293049483) (lf 109961766567966) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864371) (lf 1130531059885998102) (lf 64325255864371) (lf 64325255864371)) (lf 16577716439) (lf 17248886969)) (node (node (lf 14161191059) (lf 138552693194836) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558540946620442) (lf 107762542051396) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 8523604055) (lf 3211529)) (node (node (lf 12819095703) (lf 9298059832039456702516) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 639585919246123016) (lf 46734412161093) (lf 46734412161093)) (lf 16040927463) (lf 3342661))) (node (node (node (lf 1543577607) (lf 138548129792016) (lf 1543577607) (lf 1543577607)) (node (lf 7315234829) (lf 1130493675953225742) (lf 7315234829) (lf 7315234829)) (lf 53331750395977) (lf 16980549845)) (node (node (lf 7527046286980775231620) (lf 138550008840236) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702591025317) (lf 90170356006948) (lf 134702591025317) (lf 134702591025317)) (lf 14564384969) (lf 2072701)) (node (node (lf 117110136283269) (lf 9297978754052024352796) (lf 117110136283269) (lf 117110136283269)) (node (lf 9224227824150015983770) (lf 118757658394704) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1585320401457315920) (lf 3326231)) (node (node (lf 123155906789520) (lf 138552156323916) (lf 123155906789520) (lf 123155906789520)) (node (lf 1761481) (lf 1153022669072302092) (lf 1761481) (lf 1761481)) (lf 1908967) (lf 3440987))) (node (node (node (lf 40133315338247) (lf 7084360451406527102992) (lf 40133315338247) (lf 40133315338247)) (node (lf 7449468943) (lf 1098963530759962638) (lf 7449468943) (lf 7449468943)) (lf 48933972254741) (lf 13798732086115580952630)) (node (node (lf 96217938927759) (lf 1474612) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424767508503) (lf 1130504672680280102) (lf 65424767508503) (lf 65424767508503)) (lf 1826971) (lf 141304358953199)) (node (node (lf 118209782145171) (lf 116558836432926) (lf 118209782145171) (lf 118209782145171)) (node (lf 16980091061) (lf 1130533263338471512) (lf 16980091061) (lf 16980091061)) (lf 1990887) (lf 3227943)) (node (node (lf 1026919682631049348) (lf 1130494775062216712) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259970569) (lf 1153022669743390742) (lf 57729259970569) (lf 57729259970569)) (lf 13429788191944845590604) (lf 3260777)))) (node (node (node (node (lf 1204357) (lf 3342711) (lf 1204357) (lf 1204357)) (node (lf 15637880999) (lf 698136016963354636) (lf 15637880999) (lf 15637880999)) (node (lf 15772262603) (lf 972868784883367974) (lf 15772262603) (lf 15772262603)) (lf 140203773485231)) (node (node (lf 1155085) (lf 109961632350236) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1130537656821645332) (lf 1466419) (lf 1466419)) (lf 9003002018649834291348) (lf 17249001689)) (node (node (lf 5435957257) (lf 112163608428616) (lf 5435957257) (lf 5435957257)) (node (lf 171527639580724) (lf 101165472284728) (lf 171527639580724) (lf 171527639580724)) (lf 15101304989) (lf 3219847)) (node (node (lf 10478164998020038606868) (lf 139649520484396) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292319) (lf 1108015261108060268) (lf 12819292319) (lf 12819292319)) (lf 15906676901) (lf 3350935))) (node (node (node (lf 9463472261) (lf 85771570872336) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 1130531059214909452) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097464516) (lf 140753461166160) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2007157)) (node (node (lf 112709673787525) (lf 1294366) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325255864341) (lf 1130534358420930582) (lf 64325255864341) (lf 64325255864341)) (lf 1777753) (lf 1153056760913526968)) (node (node (lf 1220629) (lf 139652339056726) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 1044942876092203076) (lf 1548443) (lf 1548443)) (lf 1843423) (lf 3326217)) (node (node (lf 8191210140077751713934) (lf 7896107283534492270646) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940565910847266820) (lf 738665111048454152) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1958119) (lf 3293521))) (node (node (node (lf 2617434119) (lf 7379400270195359711248) (lf 2617434119) (lf 2617434119)) (node (lf 130303739076749) (lf 882790748645785614) (lf 130303739076749) (lf 130303739076749)) (lf 1513262256791027728) (lf 16443416757)) (node (node (lf 25840603766799) (lf 105564793733166) (lf 25840603766799) (lf 25840603766799)) (node (lf 6936804533563976614036) (lf 1130522264732368932) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1008925627905638600) (lf 14020088513050138345532)) (node (node (lf 954862087049461892) (lf 9298077833243826683932) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389140541) (lf 129752774836304) (lf 8389140541) (lf 8389140541)) (lf 17248821465) (lf 3490077)) (node (node (lf 1351717) (lf 138003205521435) (lf 1351717) (lf 1351717)) (node (lf 14430052487) (lf 747675608838094862) (lf 14430052487) (lf 14430052487)) (lf 1908937) (lf 3440993))) (node (node (node (lf 1188989884648439812) (lf 7822284257551779889168) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 131403384971431) (lf 140747018035214) (lf 131403384971431) (lf 131403384971431)) (lf 102762974726248130400632852) (lf 17114783975)) (node (node (lf 10671480971) (lf 109963377180726) (lf 10671480971) (lf 10671480971)) (node (lf 93696104730989123407855654) (lf 137999850012710) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 2056395) (lf 9445881521099197104318)) (node (node (lf 118209782145159) (lf 7379481350381815316524) (lf 118209782145159) (lf 118209782145159)) (node (lf 1564735) (lf 1130538760896692312) (lf 1564735) (lf 1564735)) (lf 7315726437) (lf 3178801)) (node (node (lf 1324114369164197927) (lf 85221278613512) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 57730333745161) (lf 1153055655092715542) (lf 57730333745161) (lf 57730333745161)) (lf 130307900154029) (lf 3244397)))) (node (node (node (node (lf 80273610948740) (lf 3375485) (lf 80273610948740) (lf 80273610948740)) (node (lf 15637717129) (lf 1130493675819008012) (lf 15637717129) (lf 15637717129)) (node (lf 1679437) (lf 972878680488017976) (lf 1679437) (lf 1679437)) (lf 16040911023)) (node (node (lf 42334217707533) (lf 1277980) (lf 42334217707533) (lf 42334217707533)) (node (lf 12148170899) (lf 1130494776001740822) (lf 12148170899) (lf 12148170899)) (lf 12618104422856315822162) (lf 16577667257)) (node (node (lf 9731940489) (lf 138551887888456) (lf 9731940489) (lf 9731940489)) (node (lf 12416639157) (lf 1044936279022436408) (lf 12416639157) (lf 12416639157)) (lf 16980353229) (lf 3293443)) (node (node (lf 14832345229) (lf 7896026214343152943150) (lf 14832345229) (lf 14832345229)) (node (lf 17114325151) (lf 140754334629998) (lf 17114325151) (lf 17114325151)) (lf 9003074085041038983332) (lf 3506497))) (node (node (node (lf 10000375941) (lf 98965710602256) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1130534357749841932) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1153055659521900632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13724936101522781798484)) (node (node (lf 95118293049477) (lf 98967589650476) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973740197) (lf 140747555692566) (lf 101716973740197) (lf 101716973740197)) (lf 53332287332425) (lf 1153055660596461752)) (node (node (lf 10182981046450943836164) (lf 2080894) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564827) (lf 1071964473856475204) (lf 1564827) (lf 1564827)) (lf 14967038111) (lf 3162383)) (node (node (lf 12953313425) (lf 117660629778496) (lf 12953313425) (lf 12953313425)) (node (lf 125908377247941) (lf 1153029265873731592) (lf 125908377247941) (lf 125908377247941)) (lf 1892519) (lf 3539285))) (node (node (node (lf 1122439) (lf 6641602564839673528336) (lf 1122439) (lf 1122439)) (node (lf 1062952877763674252) (lf 972862741193359374) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 16309199059) (lf 134705544077493)) (node (node (lf 9961376916589078724614) (lf 117659421818926) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 9002857884217955877012) (lf 1130533259848810532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1827037) (lf 9445872513900345131196)) (node (node (lf 47830836371475) (lf 9371900838335818137628) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094009373) (lf 138005084799056) (lf 4094009373) (lf 4094009373)) (lf 942181) (lf 3490079)) (node (node (lf 12148121765) (lf 698136016694919176) (lf 12148121765) (lf 12148121765)) (node (lf 15503908999) (lf 1153040261392826382) (lf 15503908999) (lf 15503908999)) (lf 15906726059) (lf 3195235))) (node (node (node (lf 110510650499207) (lf 112159850332176) (lf 110510650499207) (lf 110510650499207)) (node (lf 1071961176664260774) (lf 747682760227078164) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 121510599237781) (lf 16577781943)) (node (node (lf 11745222791) (lf 123157516910646) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 1130531060959739942) (lf 100617327796375) (lf 100617327796375)) (lf 6510321749) (lf 141304359002305)) (node (node (lf 963870385950048390) (lf 7527082324569524437036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523358271) (lf 1130533264412213352) (lf 8523358271) (lf 8523358271)) (lf 7852630117) (lf 3195187)) (node (node (lf 12282355879) (lf 1044920334828765192) (lf 12282355879) (lf 12282355879)) (node (lf 15638143177) (lf 882795692287361060) (lf 15638143177) (lf 15638143177)) (lf 139104127393965) (lf 3244399)))) (node (node (node (node (lf 2483101701) (lf 3506557) (lf 2483101701) (lf 2483101701)) (node (lf 127554490237064) (lf 1130504670935449612) (lf 127554490237064) (lf 127554490237064)) (node (lf 59928820162573) (lf 1153052358839484472) (lf 59928820162573) (lf 59928820162573)) (lf 7852679219)) (node (node (lf 81000834017446539126980612) (lf 95668115193886) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308920467) (lf 85222218137622) (lf 16308920467) (lf 16308920467)) (lf 16577667287) (lf 16443580633)) (node (node (lf 3422724115) (lf 1671244) (lf 3422724115) (lf 3422724115)) (node (lf 12953526453) (lf 1130537659237564472) (lf 12953526453) (lf 12953526453)) (lf 1826911) (lf 3514795)) (node (node (lf 10551960965571011592206) (lf 116559910174766) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17248559293) (lf 5239505895649074839560) (lf 17248559293) (lf 17248559293)) (lf 7047274535) (lf 3195205))) (node (node (node (lf 13221666949) (lf 112159850332176) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 140754333827084) (lf 59926403964941) (lf 59926403964941)) (lf 1958111) (lf 16443662517)) (node (node (lf 6346382602072256233604) (lf 112161729380396) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134702322573461) (lf 828752501791981604) (lf 134702322573461) (lf 134702322573461)) (lf 123709622509781) (lf 2072827)) (node (node (lf 117110136283283) (lf 94568469331996) (lf 117110136283283) (lf 117110136283283)) (node (lf 2056371) (lf 1107993270875504708) (lf 2056371) (lf 2056371)) (lf 1843297) (lf 3277077)) (node (node (lf 15100780689) (lf 139651399532616) (lf 15100780689) (lf 15100780689)) (node (lf 954875284611965060) (lf 1153052355618258952) (lf 954875284611965060) (lf 954875284611965060)) (lf 1621353597059760200) (lf 3293529))) (node (node (node (lf 11208417415) (lf 9297933711458680799248) (lf 11208417415) (lf 11208417415)) (node (lf 3154468879) (lf 1062934733740933134) (lf 3154468879) (lf 3154468879)) (lf 16309182611) (lf 69826975162455)) (node (node (lf 96216999387275) (lf 100067638165556) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424767508531) (lf 1130537657895387172) (lf 65424767508531) (lf 65424767508531)) (lf 1810587) (lf 2089087)) (node (node (lf 10256777044238822162438) (lf 98966650126366) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953559213) (lf 17181925456) (lf 12953559213) (lf 12953559213)) (lf 1892581) (lf 3309861)) (node (node (lf 15369412773) (lf 1130485978969063432) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874309) (lf 140747421122580) (lf 57729796874309) (lf 57729796874309)) (lf 68726792478765) (lf 3342691))) (node (node (node (lf 13490004101) (lf 117657408552976) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959233624260750) (lf 1130511268542185492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 134705007206597) (lf 140204310323415)) (node (node (lf 9346855575561) (lf 109964048269376) (lf 9346855575561) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 1130534359494672422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8389369941) (lf 17249050849)) (node (node (lf 237595) (lf 7896026213243641315372) (lf 237595) (lf 237595)) (node (lf 4228243487) (lf 1130537662458789992) (lf 4228243487) (lf 4228243487)) (lf 7852564517) (lf 3178809)) (node (node (lf 15503646887) (lf 1071941932593037320) (lf 15503646887) (lf 15503646887)) (node (lf 119310502109321) (lf 1062939679261327396) (lf 119310502109321) (lf 119310502109321)) (lf 1135037413930401964) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p26366 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32b61ec88191959366e34c8c069033118c40c4d999802110c5e64d218b4a3482038c071000201ca6cbc021075d335666a8bfc9b2b12ac5f14d8f8d4e301a66acd8f17f616ac2e685cf07b2124466a8001003200840388bf70e5e0f0c3c784630f8212ea66accd508c6301c34c8c03103311942348bf710322f626c9c74b0ea9199e11983468cc7199c2ad86629b2300846bc4d8f8b560fdc1ec84a1093e2f8c602804700e21cbc39687250f1e1f24409880f0ed61e143a08d8f17e2169417581f29b1f16ac1fb83d9093e30142508be31b1e0b9c1078bf29b1f363c3558bf29b1f16ac1fb83d909422f8c023849f180a126c24e849115962b1c188816102be0e640cd811d17b2363c33285a1180210ec2798c070a9e06540e44d8f8c3a1a7c60143fd807e0ff41e14d1985c634640384d8d84c607c26c5c68d180d36266b181f09b0f04740ae4d639ac61db26c2c1930016004c23d814a9b071a446034d818d52301a6bfc5690c3535f62b785be9af709940f84d798afa11941d74d0787ea341a6bbc52306ee33726bac455095935ce31085910ad535c62218c009adf119c1d74d6d823604745ec8195029534262c884791a1135ae010806e9ac3167430e85710cca124424a8bfb00c616dc1ec83db07e235841fc8bf70fc61fa45d788150f92011c010879f0e5a0eb41d7806d082e11ac07e810502162f645e68bc51ad300dc6b3c1931a5535961758d4c9ac71e3c3f585ba9ac30f6c1f885bf0ae62fda6afc01f00362f126aec7c90e590c1e2d9805707b10c161828333060d356e01781111a59356602580870011355e0bb8175001e03a40414d558ece354e40487389aa312841ec4d4f801e002c0b84d4d8b3e013c0f94d4b823a0b8c0f9815f05b31da43fc874485ab0b6419582d4991714dc256497d872a322a0bcc34f06920d2c4be417582f2004c0ba4603824605222ffc6030ac217fa6a4c685180d351e2ca81e69a8b11d42794d43811202fa6a0c38f0726081269fc38d05fd34f609181729a77157c2b0861a9a731e3c3f54d378b1a31b269ac0250492074a699c123029d34c60a282d29a5f022407d4d2d8112030a2dac5b5040920a6416878d864e1e6c3c642f185e220a43bec8110ef934ae04480c09a5306240c180c09a4f115c3164d25902a2002691c22d002d348617281f29a3f00fc24448038ff2200a68ec295068d346e2d8856a9a3307cc68bc7990e493456036875b8eb62054393477390121dca689c5bd1a2307c4687c7990fc11ebe3e487ae9a1b204c3b74d0b845609d2547cb1f05562a3a3dac8110f6934261ff8d07806a0f0a682c56b0d86189c2794819807e0f0a38dc8190e36340e3e685429a03137c278843099ff014c04146cb8d760d543654cf98d8633e267ec57307be0eb267dc7350eb933e631184f299ef0aac2ba802903a933d62b983e30b7d33ce32a86d899e3048c0a540c98a7a0e5c37740c5818a00340644cef8a220ecc2184ced86b2179436747978fa21f4c3cb46db8d820e2c29886fd0dda16b41b0850d0db633ae2e98ce099d314c436086fd19cf0e2c3774ce58a2e1b6a671c4130d8a14e430686ef066a1762670c6bf0db21b6c310858b0ad505360a6800f02a1337e01f83be8e1f0024386c70f0e1933762a286e519b7208c3e54c77800231da66cc3950de1335e2c383bc99ab01cc25d8c7d0e55334e2cd85c099a315d40e94ccf893e0f6238ac47f09e51c2e3bf87830e161c5440287e7199b19942ab85be999713cc287c1cb0a1e0712654c0011951332614e8346998f144421a4cc5852a0c0265fc1a5197e03ea661c03f029d33066578780997f00540b94cbd824605da378c6c10de132ee020801699731444279473d902a1cf23f9c8130fe5298e5328a6309e532de65787e2996b165402083c08f4b1f243d24cb3832a13ca658c1a502e2005407d4caf902a1d6a656c49109751d8609283468e331c643b0408d83120232655c467194f00042b9859b194d32a62b98ca78b7e31bc1d74c77897631dc1d7493f812a025c49f4c7d8ff21ef23a9cc7d0ea532962858c8c857b0af42c986250cb1325e64b87529947181413d47238ea61c8c3e585449943163c2fe4c9f8d8208142d885b50de1327609481709937048c0b84c998c3203e413d4c97904a1f2a64ac143192704f400b4c9181f2323e115827a991b10342184c8b8d8214e430c86ee991316dc102473590121cd2643c7f90e7d1fbe40487ee990b1afc36d4c83902a1e7a640c74b0f9931fe62187cc98fb209440b471d8e3a1ee263dc7a50f921d7a63cc35f18c131de3cf88150f7531d63bd88110e991bae36086ea98e700042b98c71875a16fc637c79f102a1f8a636c5d30bf531ae115827698d31c7c40f4c67811e176c6304c65828e0ee42474c639046205a630c22b04ad317e43a8287130d317635f836b0bee1b72624c6bb1891316e626839a98b31e4c3a5c81b0e95315e0eb836304a13156097862f0911314e14a8c5184560d8c1a34c4f82fe141c0c74c4d98861e4a625c46109e5312628386cc988f16441e1479990261d8a390c7210f31311622a84889887206c40c4c418f2230fe4128752987b20ac3abc7d30ead208e41288229877023c12b4c3986c6094a3a7c823104a1e4238fc71f0e9d15260bf84fd069a063a2a3c40f085d13462a484d10a8d) (q (ReplayFast.packedGroup 6 0x35246014d998b6e16bc5f88d7b180135466a88bfa9b2b01841ec47c78b5e0f623dcc06115962b1c07e810502162f345e281a5197e02240ba8173071a0bcc007812b087a110c220827709e608ac6f54497892e13543dc88110f8d363e2cf8d8c9b1715cc2cd85bc9aef1a6c6034d67821601b26a8c1610b723604112442b807e2b2c563810502162f345e2805b0112359c00b842b084e049c6d94d3995962b1c0858bc51b72359a66ccd390e5d2ff630c8cd882c32ff46c781609a97129c6db472d80d2091c39682890f921dd23efc76d0aba1e3c3ef4d1f80c235424d1c7631026200639280688feb110427947d780c212ac1ec4663820a01a225cc60b0aba1fd440a87d682c312e45f88d8b180a16945f98bfd0b5605841ed866300ae0f646ca8491180e1a64601861d0cca202c3fc8769100121e60278d4a90971444244481998062fcc5ec82d509160abc4d1480183e607bc02682651b31198e25c8bf117e605841ed8bfd175e0124400800b00c22f8c1718d8b180a16946cf8bfb092a0f943318d4b17ee300c5ec858709060f0a400cbaf09722fc45f98bfd0b5605841ed8acb158e0f642488d950a66366c6018663180a333c251867917f60f945fb85870f0a2f6416a82af11bd1e1601f83c3078212046f44663809216946d344b997fa08446f38bfb17fa16ac0b083db00c60f642488bf315922ebc6d883e517ee161c6cd8c031032362c602861d10961814221843b179a011408280690e4e1cbc3968725102a1e3c3e4881310021f0440787850e6e12e443c80d904ba081416d86650cc6154c27d863690f305841ed8bfd0b56018c1ec853315962b1c04280871bdd198e3318d77062121a62918cdc9097362c6028baf1b362ff46f38bfb02c20f945fb858707b616ac03183d90a662fcc6e482e717c6129468f8bfd17e6379c5d78d9b1b16372416d85ab02c20f6c03183d9180a0b9c5f184a50a66081466c86b117f60f945fb8587180620645658ac7087a09b407880eb09e6370c5e2810b10f22ebc5e2810b18062fcc24085130a2a14242888bd905aa1c1c157839f10d2212c128809b10ad37266028c010b42300c30e8bfd17f605841f28bf70b0e018c2d583db07b21244332880f0f1e1d1c6f88455094a0f0c5f1803f008e37226f8cc05180216845fe85ab02c20f6c03183d90922300c30e8665100a204c3bf8bfb07ca2fdc2c385331a3e2ff4031816107b616ac1ec853315962b1c21e84f3061e0a8c1578bd9032a12040a64d9b9b362ff26f7cdc31789347e22284db081a0f0468f8cd68aaf16842ab4ded850a0c426f5c197017d1fb640a87ec9b17362c5fe4de9881a13ca6f3cd9f17f9379640987368fef20243fb4de3848e15e42108dca9bbf343414447458c161db43c787fc87fb161c1fe473984c607c43b388090e721e1c06c80870e89201e08a80828f0f04043a2cdcd17890ff623d83fc8e5720943c383268aaf17443328da5100d07d63a287f90e5505865fe85570086018c030805700ba2fc45f18baf179a377c35586950d422fec6028c0305d6169424a861d0cca202c40787f90f1e1da4395874703ea057c0b08005019e01aa6efc06300ba2f3402b8baf00c2010c6ef4de18b9a15aa6efcbf117e62f8c171810504c601c46eecd1703d9376e23484ba9b5b14bc2a84cad8b061c562e985fc8aaf2ff46568baf0e2a08642d583fb07b2124407e8bf31b5a35442558bfb180a020c108803500622fc45fb8bd91b2a16942ab4dad97e616ac1fd83d9092203f45f18ddb17f608445f880831b2a013c01a803117ee2f646d685531a95376e5f985ab07f60f642488ccf180a37645ec821117e2013c2d28d4a9bb300c40414715995a2ebc5fe8d8f17e616ac1fd83d90b9a08445f88d951bb235442558bfb180a169438a80310106045c08a8bc5179a021c131804d03ea375e6aa80d88e2b12ac60284a50a6612445658ac717b220f46eb88ef00f6155c0b38bf7002e341c20a87149bb3084424788ee9b4f348430e86651b4e1db2247c6790609122e24584d9091d155e233802b09761eec3df88150f921e7c40683af0aae19926ebcbd917e6300c16a82af11c537562108247117d374e11582549a1b34343b14dcd805e370608b80829b5b00ac233811d075e057c3ce8cd590261d02656cbfd19aa37346568dc115962b1c0448441087a370c6d64dd18aa6373e17181f29b7700ec6dd42c3863e071215cc2c305720d1a6e2c40d088906a601b819319e207140e68509035215426d8cdc51abd365617282e31b2a3012656cc070b8e173c2e6810b178a04145e6808915962b1c352869917f6300c656843d08821eec6e188151b622fda6e6c10b1789372e2e885e89b932f646e3c11d02bd35462d58d509b8b16ac5658ac70032008400e8bf717b2161c1f983c1078610ac21383d908ea36ca6a8c3f71aa1370e2c3803b07e60f041e1842b002e11642794dc1820a2f326dfc45d095936f62c1803b07e636ee21683c09b7310ac21384f29b6f128c2794db5834a05d26d9c53309e536c63cf802102162f141d683af082e119c6b38bd8999f16a41fb8cce9acf00dc07e81051ace2f326d7c193006e03026d6cc0717ee1a642be8c029b5719a42b54da98c4a0d1a6d3c78f101d369640a87d70ab9368e40988049b43000c06c4d9f8d4a301a6cec00502bd) (ReplayFast.packedGroup 6 0x48c0948d4117b200ac2338d831b861e7c3d1859b102a1fe460087bb0e7e09bc25e8137068e14fc0c5839f0399056e03983f517ee0fe45fd83db078e05842cf82db00e600140298177024605466e18bd8800b01cc1708be302c200140258bcd088630042cd815b02a22fec6f58df3180a20142dd415182b62f8c002804b179a0b842db807300aa05441ec85330c4e2b1c56584af033a2fdc01a847f01061ce40708111002e096c6df419d97c6001403982e100962f342db815100aa0f6429984431802056c0b084af0b360f8c4778dc30cf22f64256803108ba057604180e1002d056e5f1800505c216dc039805502a20f640b0862717e6012c5e682db05ce322460280eb093e2fec041815d006a0f8c5fb415182b605843138bf300e62f8c00283f917f60fd45fb83db00962f345638acb088210f42218c011956329c6698bd908c61f9c01887f90f060c3c1518151029e065469c415b82c22f8c002807307ea2fdc2b9862717e60fe45fd83db05ce056c6028c7708ca3522002c62717e601cc170805517c6058400285b707b60f6424884a317f637ac6f98c050b3a0b9c0ce8bf71a12300c30e84f50cc906760b0862717e601cc2518bfb1be630145f182e70b3a37ac17085b700aa00141ed83d909221c340188477179a37345e2802709ea3584601847d0e8206740af474185c216dc039805507b2126c2998be3158e2b2c08d8d6d002e105427944f590161fe43f385ba88ef0b840398627000a0f6c02a84a317f600c40b08bf31be630145f182e70b3a16dc1ec849b1bd614cc2488ac7159610f427984771ada13d2386c1610c4e2fcc03984a317f637cc6028be305ce167417085b700aa00141ed83d909222f6408e815f0e8e1e3c40786650c3a35da251c2e10b6e01cc02a8627000a0f6c1ec853302c216e45638acb095e0f8c5fb803508fe020c3868739022e1acc12dcbc50a662b1c56584a30f0a16345ff824704aa19e445c425584aa0cb412d473998062fcc0b085b917b20b5415788df0cf21aca386c2e100e60154313800507b605841f18bf7006a2b2c56385b707b214cc23f8c0301062fcc5f182db05ce322460284a30e1a2f643c2858d17fe045c5e282471ba62312386c12f055e0b54473470b89b6111227ac4f50b7511fe01a85911a0e0f0423f84731bd1189e039820d05c113d66db815e85c32f8c5f884f5179a0584027807305c20fd45fb857307b615362cf82631a2513d6027807305c20fd45fb816107b615cc2cf8dc91ae10b660278dc705b23532170c04f02c2167c1708bcd0886300413281f108571db43c787eb0ffa0c4630585550b750b860b08073009e015c2cf8738833b35643868742800b36045fd8be300e605845f9800517e2167c1718d4d0eda1e3c3e087eb19ea16fc5fb856d07ea341c23184bb092212541838c04800b05845f98d8117f62f8c03980050b3a1254173870b08560c3c3c782a30e8e371c0af8bd9023600c40a7846309761ef43df87f90f921f9c4068ccc800b05845f985b71b022fec5f1807300ae301400283d90ce2129c251867912323224477825d05c2057407e80eb179a301c0ce8c0119a61f8440981170e6e367a138c08701b106765e68be315962b1c564860504e210ec0d784f3114e13d40ce8cdd0a9a244a0aec07302c220f40418787006a00c45e68bf717b209cc6e1859b1801001660280730102058403983f517ee2fcc2db805715962b1c603868518060574644807f000a166c60086e704e209cc13783c7087e10ec34181af0c52189c1a384f3073e143a002c25d1b022fec23281610ae62f8c03980571b8633d45ec87e30fc21f9c002881510261fe43cf87370f7a35e41d484bb0006009c20b8159178a036c5e680f901e234ac64988aa82bb05842b982db0b8600166c08bfb08ca2f8c3f187e10fce205440987f90f3e1d043c187bd1af20c4425e8005073214fc6f8815c9b0700ac6c14d819b0205840398df3180a16746f58be317e636e45f880731be6301417381610b3a37ac2df88058fc2204c4028d611aef35dc6014df387f2127c1834df18336072a6ddc58d1b75314e1c68c529bcf048c6f34def8546053a6f5c07302c215c42b98c031a122fda6f3c2fd02ed344666982651a21376e20684349b9309946894dc3805633d46378d829b733484687cd0f0b7d36de66a87e09b4f14cc2564d9f81b2021c5e247b390361eca6c1c5731add354620985f89a8b33e4279812b08c134e609384f2890312046a2442b8b3a10aa665c59f1b9d2ebe07f806c8f73017c17e85b488571fac4078ccc80e7367c5d78d5100e605842dc821f08562f8c25284ab09520584602859d07de2b2c56387b90f1e1cbc03880fd020a2f340d28c07087a0e8466547b982c21fac6d3442b82c20fbc02387b900e236c4037842b17b11ee60b083ef1b6d10ae215802117ed07d60238db103ea371a039cd9f02c22ebc6a883ef095e16e410f80630b6e0f642018d3917c60bcc6c1878f0e5e32f45ec801d0f7201ca6d8c01d00dd360e6c181609a73018c0b083ef008e36c45ec8d391b6f1cbc3c78d838fd6360c602859d1b4f16fc2b88da69b63011c0b083ef003a01bc397878f0f82360c60284951bb6369e601869d180d367e0b085b90449366e07880169a7300fc038806f020a357c5e680890882005c0938d389a93))) (q (ReplayFast.packedGroup 6 0x1c46ae87e919a5355e3f48d5d00e1355616281489a9b16046b747c9807e1f223fac5871a1d10f621e87f49a93168c6bd4d4580da350622687090e5134e61568d389a7b16041d64d398afe075269ac5810f79349e207842a9a270a541814cc199820c3a688c08704d60362687c3f307812b2e0868aca99e70144676c1110105339e012824303a5339601582ab03a933760278dce999b0754665ccb70b8132fe26b84ac99631fa42e04cab88aa36ca653c02d0b0235bc1558c938f4e1c640ea4c898aea16f2643c02f010531de019808298cb16040e98c7b075d31766688c49995e1f8c2de4c47850220ca603c5331b89301601685750b7a1f8c6418caf075a074c20b82371ab5300e01683af03aa118c6f748118b3e204221cc0491b6110ce21984db08710eae01583aa980309cc2d882048f5b1eb43cd4bff871e0c0a5fec45f0c5204b25fdc63b0ad52fde2a186dd0f992fce14e855497e308cc2b54be389c213a42224bd989060f125e6c5650bf12f1629d81ae95971e6c20e87ba9593167c3c54ac78336244e29f81c891eb12140a74825883633f21d5c4670755206e206842e90330e441a34815831614fc0e34813809e332a408c5730b7a1f843cc87aa901f0b9c24a88f4901b320c405c7e30b8120262068cee900b15c42df479b804e1e6a3ffc57d075d1fe63cc81f28fd711ec1e147dd8a760e3c0d746d58daa03623edc0350b0e0f023c5c2630f151f666eb81ec8faf0a5c09647d38aa60eb236acd530da9170e24384e9086117062e185530b811f462c68dda8f93120c62347c580ae1c3a3e1c53d035d1f06208808c8f7f189c3b547bd883a0eb23ddc7a10e1211323d6cc6f0f3d1eae0268d8e8f53167c0f8479f8ae616f23cdc41d19f91e3e2e686930d3e128c2b5478b81b235540f84009990e00223c4c5b707b11c3e2d583d881a30344387478780b2355a3c1c59f1b911dee02c8cb08ef3016465f477780be379a3b6c0451b1d1d8e0248d8c8ea3013c6e847478d7633b23a0c6bf19e51b6e36d8ce88e7f1444632418f82fe063a0d1c181034506460bf8190831b05fc0c641a1830206820cfc181033d1b8e35e86e28dc31af437046cd8d761b32367c6bb0d9d1b9635e86e48e770f8c6c147398f361d4239bc7d30fa11cce3c7873a8e5f1e3c397440b8f92102a313c7c90c4d1c5e3e487be8e271ffc3d5471190221dea36ec81b0db91b6640d86d889ab209426a46d78ff21b5a386c7f910151c2640487ac8527205414946ef902a1cca316c8130c5915763ee855c8ddb1f6c2ae46e98fb2157226ac7c309a91b763e284d488171ea420543278f160c9a36cc789064d0a4e3bb82928daf1de414940098e26002236ac711001118b638480088c4f1c5c00445d98ad217ea2aac6c31a4d13d62bd8d34897b1afc67244a98d82339a096c1870259128e361862c88ff1b0437444778d821bb2220c6c10ddd06660c1819888571b142ec439f8d7e1b62183c6bf0dad0bf635f86d4835f06140d7426f8d7e1b720cac35b1891058629c8bfc82b716cc3eb40c98d8203220a8c063191104de28b8c5c81b70cec19a8300800b058406d8005026e16dc3eb8c050b3a01cc02983d909422fec25484a509222b1c565815117ee0f8c67a8dc30fce2f643fc803102461ef400b84bb082a118c279819519e1054606d80050b6e1f5c039805307b212a4250820d02c216e45638acb08fe1aca09bc16117e2167c0028ac700e62b2c0ad84a1094a12a45fd826f17e605445e6843d09e60bf45fb83e31b860c8c5ec8031024604da17ec443180201cc00280db00a600d404180eb04ca23620a8c0db009a05440b0859f04c63622137c1610b720c2c10e415d87c6370a0adc16117e2167c06d8073000a014c1ec85af1802056c5fd8deb02ba355c16d82651ac607ba0aec073000a014c1ec81610b3e2f340268d631b31056e06d8073000a014c1ec85af1802157c1838c0502c22fc42cf815b07c62fdc01a83c1081a05745e68445009a09ac29d826f17e610ac69042e18aaa182a137c31d02e90576039800500a60f642af8035078210346838511158e2b2c22084f3025605720adc0db00e6001402983d90b5e30040b0859f02b62f340268d1082b7036c039800500a60f642d78c01060e30140b0859f088205440ad8bf305ca16fc3f088130ec6096e13281ee82b7014c18e8d5682a32b1c0398161159615c42b98c0308fe2fda06dc073000a014c563816115960f6c1fc83f517f62fdc0a88bf102b600c40918017078e105406d8d3d1bce14ec602859d1952118c2328cf1180606546a241378c0614540a740db80e60014029815b006205445f88123002e021409b816107ea2fdc2b983db078e34f46f38177033603bc60282f3179a16745f985bf0fc21f9c40987f90e6e1e0c06d8ded01ad056e03983f917f605445f885b7026e05841fa8bf707b62f642338d830f3e20543dd84bb0922056c5fd8bf717b2119c002807302c216742cd8c05180208343dc82fd0c322064310868282b7370c0b0415187b601cc1fa8bf702c204dc2b9800500a60f1c0a88031024634f40ad804d179a0676077801682b7167c68781f282a30f6c0b0807307ea2fdc2cf83f902a22fea09bc15b17e2001403982db07f20f6c0408c0700a632242db83f517ee2fec563816115960f1c0bb81750236) (q (ReplayFast.packedGroup 6 0x1cb45ba83e71bc6110c5c3859b0f5a2d3a6f1c0071c920ec459980191462396456a803d0e5a2dd41f38a5f175e1c9c641879b169d1cb65998e4d16662a243968727190611ac5c5869f15122ccc5b28e4b07551cb6085872d0f76378c5b24e599b8e1d7c6ae8d711c9b0f845a743b1946200640208035007e391c56a89fb1512042c1d8872d16ca1eec5548069009235b457c4de39a3e2aa23ddc04700d11cb66b883eb169d0ec65188727195e074c6bd8d890afe2dd458d86a11715001e724832f0682095c003872d065e0d0412b8e49000e1eec1d84ce7810e040404f47bb848e0cbc1a0825709e2137c21a8e5713dd1cb61d884f109be00d421b8035048e1cb21d8c4f109be274c01a8033086e391c3964007800e392400c81870312289408783b119762884726857907c21eec1d643b1800e289408780650762392400c8183030a391c50a857b19ce1d743b9828d0732110c08c81c499cf391c0e98a14927b043c5124775800a35ec3af8d5d0886198c529474588860462003c3b11c921d142bd8ce70ebe35743ae87350216091c00c8069000e011404f841f0886294a3a2c247065e0d0412b84f1030e137c0c48e59197610dc396ce4d117d0ec61a083b104ba392400c832f04ae1cb43ba87451cbe09142bd81d30eba1fbc49e89ff006a2cda49ece5f0af609142e885e91bc600d47264745865e0d0412b825d0eea13c426f83a5086e1d1449e8de393a604344f7493d8066285408680048e8b15e400c824503a61d743f7893d0e8a28d249ec579074a174449e477580321dd46f189d3006a00cc5108e47142a15e414481d31cc732bc3b84de3848e0a243b887ed195e378c27a8e5f9cbe010401a89e09cbf27ac0198ac28eeb13c426f8a3513fe091c01a8437166e108403d885a8e5b0ec412e8e4900321cb472387750af6074c3ae87731cba0a22396c3b11c921cb472ec10f02162892396c189030e32ec12e80191cba398c3968e5e9ccb0bcc6a74e638312061c65d8e6300d939760c48187197639740388e638e4e1ca464187730512091c51085791c9a0eb272ec0071cba397a730cb3707c22d4a72fca2107c2289272ec24705121dc43778e4d013d1dd600c8e47142a042c14487710eea1bbc6ae8069000e027c20f80049cb30cbc1a082571cb1396e2928e369cb3391c27884df086a001472bc41f117d0ec61d88e47065e0d0412b88c49bab2c3c686c2cf12e30aac45b493d9c9a17a23a2c421117d0ec6197834104ae13c40c384df031232ec21b83b1166e375451a43b189be13c40c48187197610dc724832f0682095c01e80330312061c65d801903ba1d1412383b113d6042c49e8ae904ca168c02482891a1a07c249ec189030e32ec1058b2f0b361fc46be8cd91ae11fc61f68b268763091c0c184210af2378c4b8893d12ee1fc413287a5075a0ec409a8a7713b6082c1f38a848e8b17440198189030e32ec00c8a2113a61d1450c820b145a0f9c2cd8d7d144a1f8c64188248e8b09942d180490e8a07c272ac06d19b21e7a723ce551c8e28c272ac243048e2b52531ca6304ce098c57e4a6389e2139c26f84ed149209945314e5395d2098c5274e519a2e01b2727c37507353936726841f08362882726ca2508422c9a725c41d169d39260c38189002d391e1228a148e83144c1b387409c8b026c0c84e438b1a162c24247958a6e19e40b684ac85db0dc4176839b0efb1df43ca4147828e193c2454e4182ca05ac00b46dd8a461af40bf84fd0db9194e118827a8c87190c329856a9c7f13f40494e3d89fa024c64085429c7713f40498e399902151205cc0b90331138e27484e3095938de0d18e35992e150a049c35701260642719c40d086d38c61b6839e9c37146c70d4e2f8c3209e213ec6710a6a11da13cc27d066a09e2716c67102c138ae0fb83049c5307dc713c0db04ed387e2868e1e9c4b056c3c483009c470e0c29586e49c4310540464def825e37ba70fc703190935fe2b38d7e856708e41594ca38196328a70ec5930b1e09ba70dc36d19091d1e28187469c331bfc70bc649073d385620a80e10119384e1008d3e9c230ddc3714e0f86aa18d43664e0b815a382a706c22b01d618641ca827a9c17028c00b4e0983ae086a703c29505a538162c683c29c07196c0a983049c0307f417f4dff86d61bfc6fec50d073d37ee41186e48f6f1ce43db4df986b6141c6fbc5db0d9d37d60eb82d09be30f442b54def8c5e0b4a6f6c05b002d150640f87370a8137ae1c186e3187a068a6f3c33b04a5375e1c3827a9ba71984371481d85221caa389c0e704f5108e40e871308453746128822f0bf1373e0a9865b060537260fb82749b8f160467347c587f61f12660cd39055a3302331c0450cc5370e672875b00e11e162c387849b7f339c0858d149803016c6004db9824e05226dbc01f021634546bd4db38a6211da3ffc7e90b7911ae23587fe9b3f0a8c0ea4d99878e05da6c7c06102e1361e00e83e51add03463928cd50f321c9c171811d03da03446c34d89855607426b0c5951ac1360e2bf82b11b05300e2c08c028c4b18941504d8383aa1d7c6c0cd5d00d1125e2908453092d1fae1f887ea9af715d46734d779aba32c2624c5750b3631246734baf803601145d74d71821601c26b6c4a107e21e226b0c0410785127624e849b09e5356e20b83ac9ab3) (ReplayFast.packedGroup 6 0x5c0038341065e0cf4276858305c2174c68d820b04a217f42fd8d01076a1e2433587f98c76128a3f8c0471a890b8617087f10ff21a943f989f313de0f744f547f985c21fc45058b4307c22d723f9c7f316560f845a347f387ca0fac59347f18b9e24523bac2510bfd1d162958dea8757350449e42e18312061c034801706820cbc0c18cbb07e600fc12882e11cba0eac1078745117a090c0028d710e521c24447809b08991d16197833d059e28545088a1d0e6b0aac47143ab80d20cbc1a08189030e32ec12882e11cba005c01f80190756289450a8a1107d628a468f8a13008e360c34f8a388757139c27884450312061c00b803f19760cbc19e83ab000a2a04121820f1ba90eae0c48187002e00fc65d832f067a0fac1d58151041e0b3c3968acd15062c4c12189708e5b0cdc19e8ccf1a3e0c0a1d5c0eb0312061c65d885d04862b343528ae285c306240c38017007e32ec1d289d31cbe090c4ed832f067a083c68689e880d30d040c3833703121d1403489d313de279408683ab0e5a09dc4ff82650b461cd465d89e1004a090c14487710ede32bc3f982e103a51cd64f289ef13a613c419b84df067a10c44f583dd083a27cc6678d1f140e0c244ee82eb13291cb603489d313de04343a2877510da34021d5c74509e2061c26f818907561cb465d84310ee91cb600387450756174c03489d313de04342c184f106820cbc26f82510e5a378a1d5c06913ca274c3a28341030e0cbc19b818904ee27fc13283ab19760fcc12889e1048625ba1d5c9ef13a613c426f843113d610744ce40699cba1d1427884df00d2286402483ab0fe210c439a806d0e4a1e646a4877514691fc61d580691432012472e8187031232ec436844f146a01b468b8d48875701a450c8a251cba061c0c483e1144232ec436844f0f5a28d2034ce5d0e8a061c0c4801b07561fc465d806915da2aec1f58af107fa347c53b8a95008e360c34f8b0080d339741d587450fe221b400d804910c62d4c1f58b69199e347c0348b95155a1c942d282eb0ff121b619783410312061c65d8251066e110c08c827504360c943204863803639743d647f18036397427884df08621dd473087ad15da0f8457447ad8092268c6a44775800e160c1a08187065e06242e985fd0d4309440ec8016875739743a285ab000e160c278832f09be0cf427686a108620eac2e985f90ad618ec251868d073d0eae00d818703121dd400b803d0f5a012403687270e4a320c3cc8d4916a62cdc546841d08d60eac5c9869f16d11eb65768ae9083a3504038477580361dd45768ae91576371c63d8d348eeb006c024806d0e4e1c9465787991a922b646e38b368d4339743a28341030e0cbc0c48cbb07e6094439686a100921dd2350c189030e32ec35087759576090c4c346a1803601b439287990312061c65d8d4915b236fc2bf821b0d422e4a396c3f30886046410d83250e591d160b98187031228b44fb8b4b15ea1d145978cbb043d1d163a28b790092042c00d841d07c201b4393872519061e641d68553051b1d8c14647458092042c00d8187031209946a487670ed61dcc6ae828900da090c1f08ad119762cba39dce6515491cd600d802114411cb662f886c8c83218c62388708a9f0c5c1694497865e137c396444f803e006c50a428d8886296a0b9c007051a174c0b983db0682061c197833d09da062420c858d1976094422789d313c227bc12180251af60fa43ae89f30e6a16bc22187c713ae127c67384170ad60ef430086410945113e0c4818702e6106465d828d07da28946af8774851b05cc0c38189051a32ec20cc41907ce1fc220cc9ef07be27aa146c1730306061420c89d313c227bc1218d7b07d204343ae89f30ee60a341cc81c90a9e282a20cc3ef07ce0fb472e8b27168e28946af8b53000a090c6bd875d0ebe1dcc6ae828904ca2bb46b687bb153d05ce565873b000e05f472e8173139a28a45128a3d142a15d400f8e590e4e1ca46ae8c830e121fa42de859b0b3a28d4570849f0f8e0fc42218a21089e113408c83af09ee106424b887e82e705cc0c48187002e13c426f8cbb0862060c48f889703b2026c462417395961cec0b98e6914ad05ce39d8acd000a05cc56c859b0f5a2b0c1f8891482e7001439d8acd159639740b9872719061e6c56183f10e8a21d252bcdb7189201145b4844314ad05ce00d8baf00da011c0b98e669cd336dc6248045008e05cc5568e678886290272cc06d008e396251ec1870312163c65d80171442006401e8a11147a1eec72cc173142528f63938d5d19061fa42358d8b0f3e28e451a859d0b3e174c51e8a190c42346a565ce5913d6274c56589ee9cb3274c0038341030e0cbc0c48cbb04a227841218c4913fe174c2c68187031217f44c383b5002d1cee0c381890e7639644e989eb197627846658d7a9cb317043f48d5d1279393601f860295c328f45708db7189201145ca844314d51cee40581870312320c657873b0b821fa46ae893d13a6276c6e389e1007a005a49ec0711ae224f2725c5d31a35391e2ce85be82e7061c0c284a102e51cb634f872c9bc710c42fe4b87867a13b442dc5d30f1d1cb6352839e8763043420e885a800f001c724872d13f600cc197834104ae0ec45998a311c8e2d3c26f84f1086e107445f472d800e39241d88b331462006472c8ad5007a)))) (q (q (ReplayFast.packedGroup 6 0x1bbc3cc87ab1432006c043879b15d2001c2c7800b03060614161809f082e0f2c65a444f80da2ebc227466388ce23ca228c00b005e01a2003c007169d0ff6131828b9276200211cc01b175e021c49d872482fb098c1718ddd0cc503461a0832f0306062406080c50072094a003c17d000e28c40688341065e094c08b83fc82fb27ec0be87bd14be011408380d115aa007c0038a3112de00ec1ed83ed07d62dd45b285870fd60f0c54484791b062e2a0bec189000e28c44b7803b03060d04068832f04a6031c20b8ad50f7a297c0228107003e27440be833700da1c9c3928729195e1e643b9870908a225c457c82750f5636341318b750aa607b4145828907e60754148834b06e208e44a0872b09fa1d240c84971830e0624031801692df034456a8b330b0200b426f84f1085e1ef452f80071462060c0c4896f01fa25c44fd83e1008a01b44b68727046e320c06380371512370c6c3846b16362d943518b8a92e30d041978183031200bc12980c692df03440038a3106820cbc12983fc92db16040168d1503a51ef6068800714620d04197825302260ff6278818309be062406280bf007610ba068c0071462061c0c48039002e010c068896f15f2015c02e806113f6297c554810707fa2ccc0108263102201b45ba87250f3207c40f685a505c62e3c34a8b1a87fb018402e805713f6010c52f8107155203444b78af9000e28c401c83fd16ea167c68c8b1b04c61db43b3876b0ee63574144806d046e00746a382c515110ff65548a5f15f20d0419b833d07e6085413a8b1b05fe098c171899281a325bc57c87bd008625c44fd83ed07c20fac4b68b7516662d94554805d07fa297c5448107003a08543dd80d1163525c602b87bc92df018c3dec0071462040e01c8e48800f040c52f808f00ba001a081c10313f6023c02b80068207023c081806300d1040e047810309e2137c21a83ed07c22dd459985871a1e002c0034103810e040c0228af90f7a2aa400d8baf127b1c94131893a8f7b2be400d804512da2ebc393872519061ef43cc81f305b624f23dec5530b3e16945ba8b8f02b60fcc3de8b3292db0fb41f58b751a3e2d9249ec187030a363a49dcde50f3207b406a81550c5921fe29581a290db106472a8b2690c7141c1ad86ce90b731041cd485789e2139c22248559af6398c14447d993ca0d0419b89ff04ee1e2e13289988e6b09946ef8d488b4f0cf427685a710b5125e034849700ba275a161c2370586079a004c0090271125e39a849700d2018c4f2826300c2277419b80cb068209d44e980870756010c197878b13d2085434a831d04a2281c175896c8f17098c4ee82e30fb11cd624b806900c62794131806113ba0cdc065834104ea274c1d5833d0486278410a89e905fe0b8c08c8860892f01a403189e513a6021c1d58043159227da1d8c183030a071a1d5c3ab076239744e9444f830e060c00e844f1aaa28421d8c3ab021a042c4f743ab80d201441d58a0f021a294a1d5c1010212289217ac02d0b0221546e34173810e01fe026878a80d301a40b9887f00fe289427884df08620d040c3832f0312083410482510756005c0028b0f065e060c19e803100f62a0416788bf055624ec04a885680ff13c426f806902e621fc2188341030e0cbc0c181890e6a0434108820904a2005c03d807f092e0ec41ef82f510650ec65978ad104860ec242acc7b07591cd6034817310fe2884197833d042208341048a2d143a28541ef8e49006201fc50882cf0e691fc665787e30b750eae512824300090bd61d58a2082e705cc1708173022a01a20b9c32f06820bd4128817300d2001c19b82750fe22154531886310da21cc6bd875f0f4a21fc3cd8e5290e7296c1318af490db2aec1318a4490c7174c19784df0b0632b42d38d010bf6186c4318d0690ab05cc3f8810d066e0d0413a832f05ea0944034800709e2061c26f818910fe10c4436801710e621541218ac307be2b4242ac07b10a921ce27884e710e521fe0c38189006a005a436c1730fe204341a0832f05ea094403484f1030e060c26f8189086221b400b4873995a1112436c07f00f6125a3f8c341065e0bd4128817300d2001c278818709ce137c0c48a19141e111400b8035086228843f88cad102228b2431c64710b31bcc1cf47f189e2137c2188a21195a0f7c516449790e6213c04d88588757090c56142f580d2061c0c48033002d05ce0b9806900f639220b9ca2505c2294c080817285c30d0419b8189030a03ec0fac44304ed05ce5768a2500d20d040c3832f066e062413a8a5304c6005c0198251000a090c42a40a18b06174c24b85fa80d305cc0038341030e0cbc0c48069002e00641708a2d13ee2d2c72e83ab0b1a32ec01f825115a22a1412180a10fe2218c5b0893d0e4e1ca465787731b120a2458b825d02a20b6c17982f5154a2e0424a81f490c70fc445e47f1882e06240c38017007e2a1465d8ad1065e0cf41ed83eb088e1e241de8b6108f212fc5be82d7056225e2050ca2d0312061c65d8ad10486005c01f8a851cba2d2c00c87f107d62d846b68aa5008e1eec6c1872716fa1bbc65784790142074409a88c08fe328b40c4818719762b441218017007e2a1472e8b4b003206143f88aa5127a1c9c6578d891cca2c5a1d5c17305c227dc5978a2d169610741f08e5d07550b860c4818700d2) (q (ReplayFast.packedGroup 6 0x19400381cf047227dc24b84f109ce275c20c80a10889106668f89dd0096001c6dd89eb005a160411b80ad03a625c43ac89e50f3235242d389fe8473019424b80071b76106411c41cf8472019424b80071b76073c20c89f6839f125c24f89710dce073a24fc497001600dc01c8ccf140e27844ed8d1f13ba0cbc19e86ab13d21cb416782e70556237a11cc065092e001c197833d093e27dc68f89dd0dde01740898ccf05c2281c4b886ab041600dc4f4872d13c2276c16782388ddf13c427385a70889127e0328007092e36ec4f585b9093e25c43ad89e5022620444eb449f8ae6002c37787e31b1616f44ff859d0f8e127c503475b80ca125c00389710eb51bbe6578c830ae6060c00c803700720ebc4ed89e10dde07523adc6e7043d1cee6e680688dcf060c0c4824f017d0a36016828c851711ac1588c9280cf00b42c081d280cb019c032800709e20d04273833712e20a2c034805d058709d416184448517019c4b886e700ba0a2a373c00700ce25c40328341066e09d442b82c38b56160c2e9861b058615aa139c189030a09cc02d80fa8587139c19b833d09da19a423b869909450a361d68c7b03a5027e221827480cf002c0348065000e13c427385ab00ce07a404f8b87088a0a2e08982e0813f01242d58039006e00ec00c80070b061fcc04f828b14e62a04087806d12da1c9c392823719061e6469e8d49082e32b4546428b80761fcc02480390032001c6d887270e4a320c3cc8d49051a043c1458d87075a2b345b4841712da08dc656428b8072001c2a9858103e22b6412e828a851b00146a68b468517160c19784df0ba615ac30d828b0bf202ec2fd409f8fe601240038a7d15862c9c0878db10f5a360c3928b3716761e642e9856b0c422cfc2d287630886293a033c09f00ce01940058069007200dc01d8007051a1b9c08782c30d4e2d72373c00700ca002c03480370072019c04f828d00760064373820f0eb601c43938c83195e1cec5858d4d157d1cee0058069007600e400c873b158611ac56e869915c51cee39d8d3916761a645a1475b96562b3458985811b851cee2c08ce48e5320dc09a882e8dcf019c0058069007200dc539803b14fa160400c8065000e13c40c184e700e21c9c6418caf1a7a074c20b8237195a01cc06243cb8e5e01c2161cb27150200145878ca7168d0a362d5800b09e20cbc273833d199e347c1fb8b870d561114167872d02a203ac41e810f150200145ac8a9f161e08e615582e71341027e03380650b56002c0348039006e00ec00c800709e2060c2738ae914ee2aec2c08aed021e01c43938c83195e35bc1d781d515e204d41fb8b87109e01ce089844480cf01940058069007200dc01d807300ce027a0e7c6ab0435027e032800b00d200e401b803b00320f843f98a81000a347c3558581153e2c3c3dd875b19c9019e1f08a8100ce0f841ed870f09221fcc0028ccf1a3e16045ac8a9f023a1aac5878ce505ce1d6466a815e80e7002c034803b00e6043c5934073801601a401c803b158600dc53e806500321fcc68f8a9b008e360c34f8b3a80cb0194003809f00e60f6c6dd841900e6027c00383db1b762cbc1f08b4a80e701cc1e58af50092027c11c8b2f0042001c0c18189039e002c02e828d0586296c0368ad10e4e1c941278c830f32031c6c684170fa5073e039809f030e06240e78ad10072005a0e7c3cb00ca073c10f43cb80e6027c11c8b2f030a25c401b8039150a2b442c0828d1b860f2c58b80470e750f2e039809f04722cbc4b8803915a2160401b8a85004201b46e18727162e320c2358d6f16fa1a8c5b042c384722cbc2c0802103060624146806d12da1c9c11b8c831ab6031a146c10f169508e60038183031200ec21680c71a5208dc1278ad1047225c457a4239803e03f4024806d0e4e1c94657879903a635242a9828d16f101ce04f8065000e060c0c4844f04720064010801f079601ca11cc44f013e0b0c11c86e70f5108e604f844f058608e4373c97100762c9a11cc44f05861db40c38189047232ec0028b5315da15d4394423995d21b9c0248a4f020a01b453182388edb010c031876c8587113c161879b00861db602e876d15d91e6e161844f0f361ea6576804908861db652981051ca21db23cdc2c30ae60e9422786e714c61e6c0228239020a01b211cc7251aba1e643f487a904711e6e5248b530e5301243c146e780ca0b845a980fd0b362bb4024886c8587113c04f83fd0e5203f44b88039000e060c37387e3190632bc16180c5046e334400247298886041452946ef826a223a373cd8b16a5113e08783fd9aae1702039c0c7049e01ca161c41705860f2e2168b2685170eac1458ce08757139c19b833d09da128c3688476858715cc1d6428b8ba61b9c30d409f80d20194031809f043d08e657a8afd1b162ba204fc06500d2018c111805d00c2010c1d58119013e08e452d83ed14a508e611c83ed153e2894576801b010e0ff211cca2d154a2bd4439801b010e0a2a04fc05d00c2018c021809f145a2a9452d8af510e608e204fc00b0086018c030805d058613c4273809f08890b0e5298a9f144a2bb4227801b010e24f204fc0070ba6163c2d7856b00ba01840318043013e29245208a0f0b3e006c03687251aba1e643f48d650b7a29ac2b8862114cd027e03180430016113c39387251906) (ReplayFast.packedGroup 6 0x13b424b84408a5314a41c1852702b22b5215dc2bb068d2d4e38f84f0969f0d8c0f18141059d2d2e0298176968f00bc1284b37845609d463580cb0c0a2cdc43f4b43801e05da2dac225043a01542da4b3f9bb20b5259dc03105a92cde61e8e22966705a47004b2f8ce61b9a595c46518292c9e1d2846c963717bc2b54b1781fa072a589c0b704a12c3e33c816d0605289628a8a249617140c20f86ce960303f40e64af9852a2b0c62986c315f11ee629e83970f712bf61a786cc95f30a54629838d0d8a27a257ac5ad0d052bc60eb825495db19340ef82d487ab0f5400b4ae984662922533c1dd059d1ee63dc8a6714512b861a6845095bb173c35b4ad9942620b23d6c33306761eb256acc3d03412b463f98dcf03412afe1bb8abe959b388c651887e949f18645274acb86660b3a564c6c5045e0d1a561c36303ca19341684a398a5628e255fc81710422aee3e88a12955b19cc52f4a41817a2902554c1e50c9a0b520cec0f503392a9628386ce953f0a3c3954a9b86fe068a54ac0f71b352a360c3829718a12a0e283835b1506063a52bc0f314ad2a266088beb05c63062542c14101712846067837f14212a0e6348194950314742794a7d8276050400b4a7786ca34c2539c36306760aec1284a6b828a07323dcc7b9193e016c20c4a679802327c02f81ae94c714646ed4a5f8a7211da52dc33b065a0b4252bc0ed002d294e14c84a2949f0e546484a49882610aa522c297002d27fe28883b313fe1212520c51903311a063a589ee8cfb1a0433e4235881e104411a4a3d97e20d1a3fdc299068d1ebe3d787fa9473033c0d14a35868e08bc2b54a3180760f12516c01502ed28ae05e81cc856f0adc1a34a298a7a0e5c3784a25828a0662510c6150ad519f633e856a943b08bc69349eb899627aa50cc67302c128561b88c5a94271c841cd4a118a52068a507c0bd1bb5281e1b480bd04ad280e0ac8529034127fe274842e93f70d8c0a280bd033127de265814513d527ce0ef822493df141c04949eb8766122a4f4c56b13c2080c18049e58c6236924f0c66d0cee15aa4eec29517fd276e0eb822493af14cc22249d38456094a4b8c0291b0521a635e886885c300a4170417d809205f2408c3df1021153e327854e8f7710343dd427392e209ca4e8c5711c8d02862bf80a0939b0d8c6fa443987de10e24d1c02d18c926660268d8c90af0d5c42b47f38a561fca293c37d0a4d25e62978dc48eb714bc3ad466f86ce19ba278c35b09e113b629c84ec92df142c6ed4941805a34f227fc4ff1c1d11ae1f28d90805700ac23547eb807e1faa49ec0611ad91f0e29d87c2851b1644146493b86c2387a3edc51b1c61100620087da8f13018c3c448738082351a436c383187e208c29587f30342196c0a984ac90af1414722484f828606622a7c295028a153a41bc52b102e30fc41181a31003099c71147f387061b8a3eec35b0a0e1d2c621818f1bde06523ecc1f71a7d149e2938dd28fa714c41c884768fa314ac61f882303420b9c37144518a0a11423e1c39301f206ba3dec5230a851eee3e884308f5b0a5c04447a986c6060c0588c5309ba06623cdc52109fa150a3b6ca2b145213ca3b1c16d0fb91d6e28585508013021c01180088e77103428b85f708691cb62a1871599b61b8a377c38d1b911b9e29e839708ed19be3248306811309dc13d80891bd9169e1b1832303ae379c6fa44f18a0e0642276c6130cde11fa273c1910e72208436744298852111226fc03f0902381224fc5f70979125e306856a890f14fc0e544678e46068a228c095032110a602e8d2e884b19bc6d54419872e1f0a1fdc425085213ca1fbc58b1c950cde0898d6885c311a415881388587320c6578c02851b00fc5ec428b8f8a14cc1fd85871a0e1f6c28884551bd109ce2c383f31a1e018c1e1870f047314442068caa841f014c65e40a185620752032c647073d001e00384f10682139c19b827305160b0c0508065047227cc4f7828b092e001c6de89eb07ba25c4105803713c2276c653820f13d10a2e0508065047227cc4f789f707d209cc4eb8109092e001c0c18189051625c44f2826310221eac4f58767085a1dcc063823705110a2e4f989ef13ee0fa424b84df09da00ec01b89eb0806276c2438467137509ce02e828d05c20a34139823900ca27fc05089f3092e27bc4b88019007600dc01c89eb13b627841ee84670b020ebc1458c8314061f8c6c589f70d32282a146c0650472044c24b423988a2015c72441cf8b020a320bdc05701050286050805707f21cea050c065000e060c24b80a107b60fdc1f889ef13ee27ac2b9817b12e2006401b803913b627841458a030b16073c11c87e31b1616f44ff859d0ba6346c3108a068473320c6578cfd00ce105c11b80c4839f019405083db07e227ac1fb89f70ae605ec4b88019092e00dc4ed803913c20a2c50181cf13fe362c3f18caf19ee1a8c4f441cf80ca125c050817b12e202bc0c380631c16001c1ed83f113d60fdc4fb8573003200dc4ed803913c20a2c501858b0e2905ee1f889eb07ee27dc2b983db13ca167c408879f13ae1f843cc844300ba27942cf83db030e06144ff878304ca013c0f783c713ba0b6c0bd40a180ca125c0038337067a08e44fb8d1f13ba073c4f0820b049e08544f280a113d20bfc17187d8839f01940e784970226))) (q (q (ReplayFast.packedGroup 6 0x16dc2b54e918a4a1d243a58c3f0f9a068c08485449d1f275c1ec4a31885a28c2421c843107939e673c883c9d1b13a426d84889d170d9c13747378e6e20aa38ac7150a8937ee6fd87ca9d13148c7084e8782a21d8c3c44e8589f213dc48d4e838a3609ba740c37710d139fe0a88222944b0d945124e7d869a064273dcd61086539e625b88409ca7327c6964843896a210a5dcc36514fa29147294ba397462ee40858bc89747043c0868ba29cef077401f82d49ceb240c25889049ce7249c258892c9ce313ec27b8926929b13f427c84f7129939be07c81c68c870d9c321826e8e5b148c3964c4b852e312a736c69d05ad312e19f8299189539ae1b28a4514fa0b4a734c38306f623f2733c37f058138d62928723033d325e05780168f5f1ebc226494f89f613f427c894e801b003400580fa946b0d8c51a495589f613f427b89548de30ca437843bd8b1a0ef2518c58d14612d9621089849033325c0d042c18a4a38d40d042b785820ada02dc6c1052a206202cc05900b62d92732c53f0399398e27d8afc9cc30d940c18e5f948a0d1a39bc7370a893976292837508cd39661bf8e5a938713ec27c84f71385395605881ca9ca7066400b84d9025938de29283751c6d2c5e29f8b169ca30a1414388b4945b00445164acd904630fc115838d1599364e26c84a28c97350c6c98a028c7b18f43254e49881a02d46634e45888a13cc22b8616905313b429c88290bd6338a414c4bd10520ca423b42b382fe04d41598d4285f3061417c81ae954b162c2fe481d86b61d2c62184f1154a023c40e4e3183ee03ac13a4c6398c61b3a713c1931c652d660288b590105387e18e81f701b61bba709c5930cb1380643981e70b1e10ba17cc2f9068d05c6709817095db0c8c5764b1383b22c4a5c0c36d17010be617c8e009a5700bc6954e13802a004c07d4e0f8be619141834e01825218a631482a09beb162c32c4a4186d22902427c51506d202dc4274a39870228e26f7c5371ae935561c68d549b570e146d5449f86c2127a15ac291056937b61b080649bd700f41284de78a6621b23bec29b0ef91f7e3ef81ee9b630d3c3674d058b6634123ecc55f0b1e30f23bec31d0fb1127e1c28db086e30dac24f42ef85220dc469f877d05dd378e1b5863b073d35161b58346989f351462742b586a60ad46a14ddf8ce61bc240ec5db04a90de61bc881c8cfb14e42b5867d0c261bc26c6c38b0df63632315c62b08ba0a826eec30d1a7d35361c3835f1a99376614e8300966f07dc1c68b369bab07dc1c68c6a95b30ddc56c445f88be128a6e9c68f1ba50bb614882ec9ba71a6c2514dc9905a1b925d2cdc9021a043c5d24dcf97aa04145dd4dc99796042c5dd42ed861a0bb26e3c6590d5d370e61f882315991b8630286e09b7f191c09b4d6f989e06540978d6e9b7b1d2c6a14db79a8631a427f482d86b6209c4168a138e22284a6d8c7011b570c6c1d140658a2601926cdc7011b190ad609a82b49b23076405d82549b13157c30d4829884a145c6c4423d847a20a26c7c3871b1b0c941d14d898be2191417e44bd8a2e12f41cf85eb0be22fea6c3c5ab0ad5360e3798b2e9ae3173c1114319871a07dc18c8d710eae20ac3f98e230cb618147134d7186320e0c295887f0342032c0a98d359a6a1bba6b7c62f17fd2ab61c88aac9a6b0cec3ec4a5f872219cc37d8a5e8e230d6c69a42b38e921d343958711056535b637d897c85e30df433082f10a4d35a610082749abf0bdc13a4d5b85360d1a2aac63d0aa9355661f882315a20cec5664d4d8456319c41387551599351e2c286589a8b0ac40ca4d4386a6140409a818e9a831e4c69fc3710735319e1ad85070e96310c6334acd87062b32501c37b1405319e2788c670d9d34f63a5818e9a6b1d2c6218c4f1a630abc0ca4c75870e0e8a15acc750569192e325856a993300e401b82ce94430e4c64c460f8c1e28825a1cd191686030a07fcbd3179203fc5dc4d2985a600f41684d1f8062086a68dccf10f853466008800b01851f461be87d10e91345e2958383034134561b386550a2609ba687c3830fa121fe1c1887e891b144421b84e90919343629e80f91a0f103430c8444815308c405487c099fb05a47094ce58b1617ea56ccad90dc933861188e208e17135c3854ccf882632aa65ec1fb04f127a614a864d0c7e27a2333c6c50ccd185e30886170ad532ee0b48163002d32b62888bfe99470df429587f305d206823fdc6c30ff5327e01b803905a921661b3864910b1324e1cb853d0de212ac20c4b818a36386c5c085d30191324632486f30fb52a1628c8365150931ee22e84f294cf0d940a08a6698cb11142098df0961f0e3c5874a778c9e29da620c64f0a2a3102568c52b070630fc4118ad0989b01840bb4b33871e2cca624c5db1bb531060a28bfe864f1d5c1934c3d843a089402a8204846b08d41a34c0387460e240e3417180b205c2600c6fb165d2ffe2618c4497b314dc0d74baf8ce60c0a5cacd2f0016350a5c9cc4d03292e3e288842e971731641cd4b8782d2058c6914b818dce03242d68ce096fb0d8c0f18b12968f0d8c0f18b468b6316c430d4b79814e02325bac35b08a12da61ad8c4e94a7116c335863f14a52cde1c18b3696cb0a5417f4b53811e2d4a273c35b0a0e139a5b0c19d178927ee28a89fa96b3003407d4ad58a72) (ReplayFast.packedGroup 6 0xfe4250878687e71f843ce85c107e510fe36286c30b2a15aa216c57708ca106c1d443f3842e082410986c509de0d1427284dd05c22cc41f98b831a0a37cc2b6858f0b262d8c5bb8b7f08ca0ea41fdc41b16990fce10b820904262bdc58c86c50d860ce419f865b0b4a0b9418083eb0ad615b42c7859316ee2dfc30e83f316f60fec213c263088629721fdcaf705ca0d0c19c844304ea23321f9c2650ba21f7a1f5caf705ca0d0c19c85af04ee1e2c5bd42e195ee2c64362834309de1b0c1a284e50672137419f859507ea34142b58b83060216bc172827716f609944c9428b9afa20145c642738ae615c459e426b86c23aa20bec04d0a9904e62cf85be80ff0cec6af404186ce143470c401d881a32e2001c01b0d2a1a1c349868d0006010403f801d0422304200ec68d00061a4c00e407f8d1a1a4c34386950036000c03f8041184501fe1ed815b0d1a1a4c001813900fe085c00e41398d1a1a4c343801b00061a540208c3080ff1a3434986870036000c34a80411856119403f82ad07e62faa03fc68d0d261a1c00d80030d2a0014020c3db003a085c10887c502b61244020807f184a30dc6048bed005a0b8c0278d390eb21e646a481ed186a098c2218bd680ff0f746138bf917de2fa43bf82e3009e33546ce8cc0808330341ee8c1280070f6c00d86950d0e1a4c346806b0006010403f8c37182608441058bbd1812056c1708273021e011c01f897117c101fe02083eb07f601fc10b820b176501fe03f8211160e0a2a03fc3eb17662ec413982ad1cee239a020c3db18623044108820b17763a94002815b04e634e4170803b0ebe011c5d28d80800701ac34386930d1a0fec09c800316ba2dc457183eb042e282a001c68d0d261a1c03583fb02720f6c0ad82e1009e006c2e6828b00062ef46158c090082358423183f3021e0a8c15781e717c208dc23a8785087e1cd461a40038d1a1a4c343806b07f604e41ed815b05c2006c2e685a9084e0fac0028d61196a118c1f982af17be11d413583d900ba1e1421f8bd5185e04140be85a3000601fa213c06b05161a34349868707f604e41ed815b05c2013c00d85cd0b522eec5d880411ac232d423183f305460abc0f38bab046e11d4213826b8cd6129c135856a884f0a2c1ec805d0f0a10fc5d48bbf02121cd21f9c2e3061e1dfc1f987990ea10fee61b8c3117320fac1458bc08273006c346869300d60f6c0ad82e105c61734156857f02720f0c231830f07e71e043bf8d250f323aea170cbeb17da2ad41f5828b175909ae207848082730064660406b8b9a16a436186c50ad5007600e8bb7177a0f745dd401d803a0fac1f28c22803b30941f08c2a8037006c2ad86950d1a1a4c60d801d176a0fac60c401d96462c94145401b8ab61a543468b23164a006c1458bb480371a3434a855b16462c942e686870b520fcc39783c30fea006c60c810717a2017411c83d880371a3434a8b250ab61a1c1f9872f04e6302c60c868d0d2616a434386950b9a156c38c83f30e5e1fd400e841707862c8c592801b085a109c60e8481094e0f6402e843f17a2307c2d185d104d61ebc305401b8ab617341f9868d0d261a1c34a871917ce1cbc1e185a90fea007423a8511008e2c8c5928bc71bb6006c1fd806b094e1c941ec8de500ba10fc5e88d11183d007660d8be70e5e0f0c2888c2108d2011c5918bdb10963a345ff883d003a047427083d900d6341402e872717c61cf42e9813905c23924151887317e91cbe610803f00820b545ed8bf50562238a234c46308d20f0c01f8bda8e33156c1f9815a8c6f006c6b3455b8d2a1a342ad8bb50c6e043c60c46378d1a1a5460a869318361a1c610855b176a11ac3d3872f00423adc035804717ce173c0ad457d809201b22adc68d0d2a3adc3438c21182a15f43498c1b1656173475c8c1d042e2fd40168d790f3a1e8c3d3879910061c642e782111346302c11b855b183e3524027815b17c9156e3cc8c6d0d8e18dc221855b13322f4275cc68d0d2a3ae434686870d2a1a4c60d8b2b182a3adc4d182451d73085c5fa4eb78d2a1a3460a86931d6d2fbe60a8c2717f22fa475e8c0c97cb2fbc5f38eb917c93af617182ad061d3aee31c855b19b93ae60168d389c2312c43cd4b2b9656308239bc5230e6e384275bcc1b07ba306266dc5250a8a336c3f94eb5837a225a759c1b7115d26e627484db090921de4dc8875088e21da4dcc44b089226e2758c925126212dc48a47158a461c52757c51109093ab605a82549d571bfc3ed4ea98e060e7a622c509097e31123d6c2990c2e1eb2745c6491d1520a637988289bdb1c046f646eb872a1baa753c4fd105d349e2f58d268ca317c4328826e9c1f13140e34ce186a6063a574c3810e5927de32789f68a9f0dac70740a186ca153a014c0290141117e0788ce0853f0a7c22f46118c222ba21a0c341000e176c19782569d4b007c00243118b360c423c7c5c70f1d38960308e249d4723fc25b890297170d345c5483786e620da6fdc5231bf6150a750c4a11b293a7e29d80e91b893a761ac86cc9d370d5c0c84e998e9639f25c5cb8b032139660678e589a0714946814c6998d21d1a61dc7dd09e20cec61d4e9784ce21fa54dc0cf15352e86082810102122e8274ac4e509de11126d7cdaf059d2e7e087810d173d02fe008800b017d206640c85449d27)) (q (ReplayFast.packedGroup 6 0x1a5c5048d6513be12846da41ef810a013c0f981f503de27d43548a0c83df0fa44f841eb83de09940f5417383ea1704042804f03e607d42cf85bb0ae2281435189f107d227d206ec3df13e1021604287990fc21dac6ae8765190607d42cf81f30d861afc10a8273074a165406e82c70cb2120c34e82ff169205cc1f68cd285ff10e454940dd8b7603741f685c084e70bfc139859f0b750bfe36186bf058e164c32c84630d3a2d14170c57307ce365a10ac0850f321f843b58d5d03ea167c0f986a3042a16ec024856f0ae203745c683ed0c6e0fc46dd8a3a842b07cc35180850f321f840fa827302720fb41f38b28810b01240fa808507da03563d58d4916aa110c52a408583ea07cc06a80850d3a2d140108214810b07d406a82e1010a01240fa80d51a921eac59c844314a10b861398138842b15cc36186bf058e164c32c8463075e31bc09c40d5809207d46a480d5089e2d52109c5bd19b215f20fac1f3042a2bdc02789f90646084c17081f516610b8617089f884270c8c10a804f13f2012436286c3042607d4598802100da1c9c3928c830f3235245bd85af0ad615b42c783ad07f62dda0fac1f510e50b8e1f08b4c85c30f945c282718d522d8a109c10f169907d611b843f009216bc5bd8b4d021e1cd20f9c04f044616240f8c6c50d86361a0f5c4431401021602487e91aba02120b9cb2d16d603562d7843e810b0f9c6b5404f810a03540278df30b6610fc0f6404f83d602141ed803309ca13ac02b804f095a1f1c4038e94809f07ac06a80850426082402b83db00660d0c277833f09d6373404180fd022a023400b811b025a07c40278b4115d6288c528859d02e5013e1ef8aa115de2c445138a55009e204c01380870f7d07c62ca87ea83d702141ed821304120ce419f805302b60c040f584a108d21f1c74a41eb810a03540f581ed83da2cb41ef8b4883db0f8c1f48b2883d70824109808507b6056c06a843f0b3216bc0f58af3162a2dbc5b582e504ca07bc3b387990fee1f8418841eb841210fc2d7808507b6084c0ad80d507d20d0c19c8277067e0c045ad8aef16222d54172878a81bb15c45ab40d5842e082457b80850426037406a805707b600cc4038af716322a9c171833f06720bfc1a182751d2a1b1436184dd0b5e10fc2b58b4d1662163c40d8b770836265206ec057042e082457b808507b600cc06e87671aa607ac0f68a5d009a020c07e811704e228ba0f6c209042602141ed815b067e0ce41808343090107ae10b820915ee035613280d481bb085c1048af704262c6404283db02b62e0c17285a5133207bc52e826508862dea042c2130412085c19c833f07e61e640428b1915ee07ac55380dd1be60fe45c1830107d63a8206ec085042e0fcc3cc82131632082457b81eb154e1b0c36081f114ba098c026899903da34842cc82db01ba2e0a0f8c2170412084c04282e107e61e6458c8af70d8a0d0c277834509ca0ce426e844304ee2dec2d1826503de07c41728d05170507c65988b6309ba13ac2c98b7f090a11944cf41eb809e0b8c6a481ed01ab109c5bd408587e61e6410985c10fc6320c04280d50b3e1eac0f581f1009e33746a48a4d08862c720f8ca9914862a8c0f88ab30d8a13bc1a284e509ba16cc682843f0b1e164c54e8aab156210b455041eb8f56167c0f58a99148637cc55981f185ca07bc1328443155d07ae2cf8cdd1aca37cc59040d5810a082454b821315ce0cfc19c82ff07e617043f38c7d1b4600cc1a184e509d603542d985af160a09dc57f82e703d62bcc256880e83d7015c1fc899304ce201c52540d583d6015c36286c3087e15ac57585931606035458282e70c3a1994248849507b20fe457940d58d861b043418df301a907ae36286c30d8216642ce843f0ad62c1457585930d0637cc58180d589222bcc23284ba810b17043f18c83010a16642cf854c810b0fcc3cc86c30d8207ac04287ab03e207cc12e82db01aa16cc06ec4ab0d05035616d821301aa07d452640d587e61e6469081f514d90216104821303d60fcc2e087e3190637940198339067e129c180854d0b5e021453c80d515d60fd42d784ef09ca11d422240d582ba2bcc2348e94810b16bc57f8053041e326c72083cd0336021404180fd01ba292c13380d48a9b0cfc19c82090426129c18080330d8a1b0c26e84eb087e15ac575859303be2c0c0158a79041e048c25088f4894f1b14277834509ca13742d98df31a0a10fc579858f0b262bac5778afb085a2c0a0f5c20907e617043f18c830f321b1427786c3068a139426e86c1000207ac2d98df30956056c682843f0d0602042c982db094e2bcc5758d791605129e3d581ef04ba1de452c8a511af229a20f5c33f067208241098301068607ac240c44304ee07d608a877a83d707d4104821307e61e641a1833904ea07ac24087ab14da0b94526448194962bbc08488d1010220d20f5c1eb094d07d619f83390412084c18083f30f321b141a186c303ea09d424084a70f56099453285af087e15ac528858f18e6298420d8a54894f1b143618a4b04ce2bfc2d7843f0ad62bac2c78c7315f6106c577448183de264c525808115de042443041f5867e0ce4104821306020d0c24081f5094e264a240c25d067e0ce41048213060211a410b86c50d861204253c0810ef5120635985930ad611d61e8878688d3) (ReplayFast.packedGroup 6 0x12bc00d8b9d00022b9427284eb00de2e142ba81391c8e1f843cc82e7157212b46b2878916110b9e00d8b9d00de2e140008ae50aea04e472387e10f321f8c65781a9141a007c66882e5161207ac2c6872485cb00045728b9d170a15d472387e91aba12bc21c825b95261f2435641a980c201ac0008ae5006a083458480830f5635ec5388111147d04e6332806f8d8a1b0c2c3856a803701ac185806f00362e12037c06b0d2e2dcc2d9806b00de28341068b0900022b9402b857502721f8c657868b173600a454980310106045c6bd8a3e80df01ac34b8b7302b62ae40008ae5003e0fbc0238d7700dd01ae03581a903e30004112406b85ca01ac358858503e106a602b825b03520b96362833f09d61e3a12dc1a91be62e140d48b2506720cfc5ce86af0b4a096c18185b71d41096e6848b450b3a000457283430d860cc435f825b152600c423e82e5054619640a7858b02462e441298ab9048a0b9c45c42e580022b9401685750fe2075212dc00115ca15d43f88cf683532dcc12d8b0903521c3433282e503d51c3612d8b090352000c12d8b0903522dcc332cb850b670fa45af41a983d61e242db800106620ce41d186c50686139427581a9095a173435b8d730b160924129811718be26d20d4c1eb0ada056c0d482e58b0a1ac20d4cb25173a0004572833106720e8c5c28e470fc632bc6bd8cf7147e2a4c08b81a884b7096c36286c305ca16cc6f081e90b4b000410e42e583d2000427284eb095a1c3c10e425b964a096c3b4870d02b62e742d282e50d6a1b14361870f0b561244332861d173616142b5425b82b62e742d2825b13322e5c2218a708f7f00c467f4249968a2e440008ae5068613bc19884dd147e096421b824916c91ede1ba834d09fa3a440c84059871a08ac14a8c53151a06241a08c99002e01646b447b186760cb416747af848621523d3c0a5192d1e8e73a89068f43163c72546218c4237623cec30b1aa91e5e149872a8f1713f43de87970ef11e1e0738393191d1c4e1c987128f0b38dc1338dfa8eff14c423f4779869a0bfa3b5c70106e11cf61c2873c8ecf0e1c6354765816209423a8c52307e512a637b84a88e7b0c4c689473587420892399c3611b351cbe0008acf158a119456f4725848a2e4238cc71b0d9d1a560008245000916561a185948d27039c3b14637829e06622f4c6051d01179e1be88688ba315cc0168c708b7f318c7114069822601a22dec5f913a516a605a8ca48b4713f46fd45958002094a2c9c12f011e06322c4c3671c2d15fe00083430662094a1edc35d07b515f63798aac8a9b0da42a645718f2e0e6a2adc39704f9156656583a28aa7192438087da8a9b02c4630452d9a861edc23744ab81662892253c51901660662241c36d033110b61ae842c8903145c42c44758c9211a61b382d2889f0a541c88bae887f31640c7442d852a0c4c16944278646075c16a419f8196067a20ec3811bf50ff61bb872c87f71f341facc4309fd0fce224854487d71c041b083db86420e8a1e6c3871a1503663fe873301b10f2e28683ad8a5a154206bcde501ad0ea629a84f2874b14941bd8818862331a442b42ff86ee0e6a17ac35b0e96310c58584f085c718bc0978a8285c3023c27342c78ba6175c13d42c58abe15942fe428b933215642f4425b85ca096a083c045020e0fb40364273808e007c037426b8486009420f84f519f6339a10ac41d05e9084e12a898683eb174c6c485f883e700b41d741ef8a1a09aa0f0c35b18b6218a0b9c59f021e084a06ec5af0ad502162168c830fc635f2038cd7918de33d2027c33714a100ae02687348003013c000820b005616dc21f8071010a0b8c4fc408587ce0372038c9ed16620fb4594402b810a01c4015800103d6163c0ed81e102e603f427784dd021604142178a271a5a29520b9c00100e200ac10583fd169902160f7800080e30004038859303d501c60158001041602140b985b7087e07ac2b6810f03e61134038841b1aba1ffc59841f387961ec20f7c59503d505ce0b98085005607bc2c7828b021e355a0f7c00103d71b143618e9282e7000410586c50d862ddc2db81ea810b00ac000820b0d8a1b0c2cc843f010a05cc5bb81eb8b1e15aa0b9c44f00550216042844f166102162a9802108360eb43d08709021e1132015c0010416013c36284ef0d8613744fc85b7087e15ac4f6856d0b1e164c0ed81df13fa28142e087e3190600ac4f8842f08360ea40b980850b3a28343478a0882e71afc49086350bbe25da042c7ed13ca179a015ca050b821f8c64189ed13ea10b44f84001800207d402789e7010a2bac0f983e702e62bcc3518b030d2e2c144e887e30fd2320c6ae82e108c600aa0b9c3e70d8a13bc1a284e509ba05cc5828d050b262c0c406846a82e70f9c2b980210d861afc2ce8e4702ba1f8c53c8c83058a0b846bc84631c262c0a015c021005629e401e82c5029a053c0918a97008e064c036810b14350216027800113ce07d4577810f07da10fc2d78d5915fd0006042804f03ea05cc3f087990f5627642218085009e2804506804f03e602140b987e10f323524000826503ea167c19181ef03d627d43f287730fc6320c348869d141228142b8861d1af236944f685d110e627f411b824f13e20a2408689d483d7021402781f303ea05cc3f087990f5627642cf81eb05b6))))) (q (q (q (ReplayFast.packedGroup 6 0x114037827704ca266a022c05100022b5c00284ef09ba044421a8a17083e261200fc0290352006c0008045009e011c00f8ad3048a2dda023c00113c609144fe401f803606a40148045009e01b4023800107da043c0388ad70aea007c120817310ea044c1f68afb00022b5c00f85750616006c36283430d823a5453085b1020e0e8437787271aba26d44d88caf0fd2391c17781d480e301b408783ed00da1afc2e087e50e1211342f289bc80db1a545a8404f8002013c036800513e215d400f8cd1195e1f8c2dd859d039d01b6027802b048e01b44c3404f808e01140008ad3169a2ddc4fc857b021e007c0e987590eba1e643f787730512097403884171b962dec22185af14ba0a2c0274071807600ac1e0855f00e229740898d2c80e30974131804f95ee018c0274047808a00ac27784dd086a01240238b4d16ee395c5174047808a011c024800104260fb4036c3e9013d0126000804902722b5a024c245048628ca023c001000a27c4513810b1af61ebc3ac825d0f32011c57780630b6e013a023c04901a9011601586c50d7e010e2c685fa805700041a1833104a236ec2ca4029835200040148ad3169a2cc4015823700da27e41f0810f12da010c0228047009229745538af705e616dc10280eb10e901b61a1833100020924128402b835200a45988b4d003609c40d480291662021400d86a916c61b1426e86bf09d617ec6728e4316fe11944dd4029810a006c00086c50d7e00a40028b29005a00ac5aa859b00e60b0c2e884170c02162c5ab807100d901ce0008005165200b41a18331046e0944668875d195e1dcc3f18d8b07ce27c40178057041a020c57780fd04ca0a22015cb290002001436286bf005627c41f38073046e17fc672841716ae250464187e313a2073e3488b5a80e70f9c0008005005a1b1435f81cf19a2105c3af85f90f4a162c5ab846b00db1aa45a4402b843e00041a184ef0662137435f80728053021400d8001068613bc19884dd0d7e00a4015806d00e6087e02b834306720b94088820d04e904460178cec80db0f7c088806d005e045c106808315fe01444088a64822304442cd83df0ae6000434e86a90e5e32a41068783157904462cd83df0d8a1afc10a85d11912105c3f18caf00ce08dc300858b0222301474a4111805a13bc27284dd09d628ec03886a90ed900ae0428001068613bc19884dd0d7e00ac039c4310ee901b60008adb042a28da015c01b0352021401483df0ae6000436186bf005601cc4f1811114020fdc4de8a0500da202a088c00113c600b436286bf0b36362c2e887e3082e32bc03382370c02162c5028071013f1aa44fa407380360214014810f003606a401583df0bb60c2c362834306721afc3608875137a26fc03985b11c6226c41d0837d0e0e26d40df81e1129501ce27784e500e5013e18e82048057000410f402980022b142ba802b0486288c0148aeb009e27b41f6801f02e5013e5758001158a15d401782c302fa33cc528402980022b140158243144600a410689ec8053043c0f5858b167a0004562801f07da17043f187e50fd232bc3848d5d005211340838a7f082e013a015c001158a00ac4f683ed003e332c668402b86860cc400082c904a200bc04f8b39041a2bac02b808301fa04440158a50813f0b94106809e85cb1b1436085af0c35027e1a18339013d0b261618986848f0fb44c340858352006c0428b31048e0b0e35481ec848f00045628b35048a0d0c19881f384a6261a042c4dd09de10bc0d4801b000207cc2bc82c30b2e091c1648085000a1a5401687f119a10216164800107be096c56f808505b31aa456742c980020d0c198825315a62d34122841b1311091e36286c3048d0b0e34e801a84e30f74138425b8af200b41228c5c83e72d445bb83df0d3a2ddc00086c50d86165c5c681f3048f16642b541f380022b5c01680710d522d9a0d4c6a7003504e61238a1680df000456d8245171101b60168c83195e07cc31a81d480d709944b9401b80d601bc5b9801b0d562e1200dc06f16e6006c5ce806b00022b942ba859d00da2a4c3f881a880db01b40378b7309de13743f5847b0b1a337c21a813916be0fb4506824980ae373209cc00115ca15d4036806f16e6006c5ce806b09de137409c8ab9049206a454987eb08f6163466f84351b0a37340c98a0d029a007c6cf42498eb232bc3cc87e31aca27445848b9b043316440f541a980022b9401486a3173504e60378b7300da006c5ce806b00022b94750855f0d461fac5cd8a9313a232dc014406d80da2e140378b730d5601aa036c1a9141a2d7c087813900022b945a28581005a01bc5b9801b173a16740b9879f16121fa43c48d5d094201b40238ab8835304e45a2805716be000457282151b9a28fa09ccb4502722e141ef8b5e82732d1409c8a0d07c22d7a09cc21900d501be00d8b9d09ca0ce419f84eb095e01bc5a28139157212b424a878916120c2417589af07c60f945c287c5141904e600d8b9d00de04e45c2815d8b561b143618de0827300045728b450b0200b403586c30d7e16741f1807102ba33d45cd8a930fc60b240918c83058607cc01b84631bea0922037c06f0b562e142d9801b00de16dc2d5813900022b945c2857516122e7472382e50fc61f845068caf0f3206a209ccb9d170a2c242578ab9092a0bac16c825a80df) (q (ReplayFast.packedGroup 6 0xc5408142898e421de213bc34f142a1b32139cb930735090625f824084e313ec2a1426b825e3112131c4550986369a12dc5230dc9093e1d989b919dd09360d582b88497006c11c42498a36120a123c8230e5609843724245861a20746a04243863a173c35942418a120eb211ec5090992154210fc64717fd086618682b48217076410d410383ee3312044cba1173e2e9c0858bc2806f0e1c1ae822b006e022419e8341059e0864081421384f6392c13a4089870e0d741d18701043e0e1c1098c510456022461c81e500721eb2044c21f070e08ac1ae8213011202ac05d82191cbd022601b821f049e0b542c58387042608ac1ae8a8d074617e42e98089168e1a644ed421f8456315a01bc22b04260d741c3803714e60d041a3421980ba018c13a4037845600dc10ac1d7187100de1c3835d07461c1410a8583070e276c08b822b0bea0cdc13a81f9006e020c10985db000e314c5468193038e36643e14215870e084c2ed800718a200dc3d64213867e0d7400082d1070e0e8c34c864d00021b14361821d03f615aa008c01100160302106c6791c3d07ce42d81a083e3141404a8b8a83db17dc50341eb8466349a0f0c4b508961342033c06708ed0756290804883a711740b284ac83a300540098e6a839f19fc33d856a835313f43de417d8a4a2a6a0b9c5170ca21afc0c2853b003a115c206844502e60154239826e81730db428d8143017105ce206844500aa2e3a0afc51b0bee283a0aec52309ee1c6c27f410f8ce218ec039810e827308ac09c415b8456323c09cc27518c21e8412840f18456029c0788e20824314c437e838b08ed036606c860a82370d3421f8778822b1d2c6218d6e822312247268484821f14d423f41078a36386c3ed806d154903763a58c4316d2315436640d586ce0e7a04fc5310a1a11dc0338440810b140409a852c80e7184c24b4071849609341a3406f873e135c212847680db0dac6f1854f190a01ae2f6856a80cf16b46758c8480af19cc3e940558ba60372027c12105ba0a4c3a1815e809313dc2a1400996d2002427840438a56010a023c749102e011a022c507171601140f0404789e2218c022c08f0bb625ba021c383187e208c43f86e5019618144bc402d867e1afc1988001059e1962015c539082618342224029807628c41e2859104dd009e1ae8558804b14d4338847e80430c5c662401b8036011a00fc4fb0a461c6200dc0210036007c01285b900020d0c19884dd0d7e07ac3c480630d3608942618dcd0f7609442ff8597006a0efa010c021003e011c0f58591004a16e43598025003e008402381eb0b22000419f833105a2009c01589a502b61e2424881eb0b2216340318029007e010c2e087e30fce1fa46578c7d1aba00b455882ad153100b625d8273005a0ab45c68a0509ea020c08b8a3a805b1afc0168b1e8087000424886bf15be00b425d8717196100b631a8916804f00940008acf003e2c544e780210056011c2dc83310d721afc360833f03d61e242c6859116ce0b445b680451352269c36486b30cf2196c0ad815113422a8c3e189d306fa0b744ae8975047a1fca010c02b008e009400f8021165a07ac4058001159e00b42ba8caf00ce0754022858b048a2d9a010c02b008e00940218001158a018c0f585c10fc6320c02480190042009c4f18dc1142d01260008ac50ada0ebc397858b15ae209400240438056009400f8043161a01245888215143e013c2218a4d0212045c43a404f963a3a542cd8c04809316e40f84043804a16e400f8001044a009402381eb0ada00ac00f8043009200b466680250056007c02381eb0b72010c02487890b6e006c00084e50d7e1b0427582a3009e165c2ed86b302b619e40a887c31232229c48b886d102e1b2a027cca70b161b1427284eb0d0a18f4256804f006234ca027ca8b1522167412d404980020d0c1988b3d0b16013c12281f280870004198833f0c5e0ab416888e2805700940f6801f004a011c024862f00020cfc19882d100862b3c02281eb0b1a2d9c015824512f5010e1f481eb0b1a01243178001067e0cc4168802b00da0014021897a809f16442c58b34809301241f481eb16ae16440f6404996da08640f64047803e009400085b90439010e02283e90085011658a82ad16d9010e58882ad16ad00a6000802915822b7c1578a7480532a3c15682b114f500960ae801f00020cc419f81f1043a01540148025059e37340008ad306860cc45178251048622da012c02903e2000410e805500620004569834309de020c08a811714ba02345178087002e0094121811b024607445538759009618b2014c1f10002087402a8ad316320ab41558b7f150e00c40418115022e29745178b4d04d607ac2c58b76803f1b1435f80290056010c014801f008a011c01a802b0106045c02488bc808f015c00f4045803e015c00d81a90052007c022802b06860ce4106804716ee2bdc122804f08862dec13b806a809f2d345bb857b048a2bdc52e8263009a042414487710ede32bc6f28da103a5011e106804715de0fa43548af2808f01142ba820d006a00ac023804f14aa0fa43548a58809f167c6b187aa808f0d0c19c844304ee33b427784dd086a01244c4897304ca2e245aa841f146d01160158001000a2b4c02283e905b101160008ad315ae15bc1a18339041a2af40be8a470886) (ReplayFast.packedGroup 6 0x2b246f8471d8a362f14199833507a201b438e83e70be617b42c687238e1215aa38ec42b0c0a3a0438dc3c710ed1c6605b86d180620922215c3690d3618ec32286850da2138c0e9842b0ad60f5c38b80b703b2096238bc14f002e029c124470f8a361afc386c183087a116c1e8806d0e1a01ac1f3470d86d21a6c31d86450d0a1b440e9819d07a202dc0ec856b0def08bc12c427784ee1bda384c45b09451c161b48b128c6b0d246ee4597814e165a2bbc9c31272248c4758929089218d22abc8230fe6398c6d885590c3a15dc68785568def0a14465427793861c1437b892104ee23c2382c28511a91bde3a887cd050a310c27f88da8907120c480463587f6151213bc30d0c6a09da228c9030892148c22886f5878e3a8a375c19d02d618067208d230c011b8632d86e104f11ba6291892e824b060c1158513024a0b0a36accc319191b2e5e4810117a51b262f589e087ab0f542b5405f80be09d235cc54f08491aae1e0856a8d4f10943754597816e005a201c29b002d09fe37985b2825710640548cba81e304ac626402986d60e4c0c1822b0cfa1afc07880f90f860f8c17b884f016e09fc01482490c2e00f420186450be6165a035c5f300d51a761a787111c9d0a263e687d50e220a2225ecb75190212f233dc35303210fce0be8c3f0f96149427c83f28bb3158c2ec455d8cf6372a1e2c6c10a7a0fb41e2440b88161572313c6270ab91a5627d854518fe1d1a344c17d0ea613fa343c74b187519fe292872302f9049e0938cc28c7315dc31c88030dd919f63618cc88cf71fbc374447788ee0f0a332c96f0cca3292336c50b099a1502334c6c30c2d19960068e048ca30c7469a462d8df225f2305ca8506ca0a5418b8e0719fa074453e8a570151180620a8b788bf712bc17045d589960b822b7c56f0d9912e61ac838309f6151443487cb0f9a208c62187f31d3a1b3c30e85a10aee177c25c410d8f6e04040868e5c8ba7319c3e645d1852a1f722d2c3130b4905ce29c81728b871bcc2a7817288ef003c230417388ee19a456a41298caa0d9c39f819d02e5017e094805e8b831bdc5c0405f80be05da2ddc321006d16e617088428b6713b403645b18dfa25f22d6c3830d7a060461f882319461caa2d2c35d052a1f742cf41ed845607b2157c50507060abc3e88e7c8b3f1d5441387f31a2e196c0a9873c88df11bc3b1459b8e921f2c40b84f116161512260c4c105c11666257847e8b2b193c216410f821e364c039458d8cea19ac2b5458788aa379a137c5f304dd0f161db83b900e60f146e245858de62e022c1c369016206622c0c5371c8206ba155c2ab083111fe27189d6880716142c183e6802b14e428d86bf03061bcc41487db1c3613b403680290c76191423d8073021e13cc23f84610d0e00540078013024e09240618113022e100c747428d8a360a322bdc45d02ca04ec3eb4579894e072a1e2c01d08b20672172c71d0f9e150a033c53900cd0a3629c82e480530db428d8029049200fc14683c50b1a0f9a2bac6a30d520e7a234c31708d115ce37a897c8ae30f4c041426b98861d2c5b4826b0329011e0218046892b12543f945078dfe0dc21cac5070ae1027e1ca809e89530a5458742e1876612a431789ff1372176c1708cee8ae30ddc1a7811b04d609ca2b7c62f0d9e176c4ff45478a8e15aa2b6c4cd1b5915661a78e4e8a8314c437c85508a5b0d7468e4513832637ac0a7450994ae06ba280ccbb178913d614a831514ce2ccc00b42b5987e208c15a41eb881a0db41ee80b90306144c35f84f307da185c0f584590ad62a5405483d489cb060c11c840d0a7603e43e184f3015211641f18c4c88d30a5423444d7890612fe64082ac897b140c3a8443f87a214540c183c707a6006c6558413082a10fa25dc38d1c5112a62888a83032a04bc40f8b530b85125e2f5856a8913148c2928968890713e43a8406787160d8428b806688fb1be43bf447b8b1617542b544739b520e7a237c0e9039911ae3388a2888cb176c27344578166298a228c4fb0a8213fa02dc36300b5113e61f88231a2e380c3f9444d83b6274a21fc63d087d110601e848a81ef07e407b8278887f145464a8bfe88731c041b084bc885f145c137441f81e603b400b8cbb0ef90bee111803304390bde17d82f7068d106e02580870da90fde336829d06050fbe280813508dd0fb622b801c87d31ac400186b687cf0db4741400b801e002c0bb43e586ee148c6e443e399761f0a0adc38d045609d410086bf06d6056c70581871ab5056e1b586bf071a08ac1a08cc902b50f8629a86710de60e5423b4337862e0cda016c6c3005901c6000807080ff0ccc03f421f8a26087a0e9c53703a5074600781d087bf0c5c22743dd8a2e194202bc6f900ad0f062f78a1c85670d5c15943bf86b635ba1d7c353189d0eb65168b42866f0e344f443318a663192184c33d18950bb61a482ec85e70e4433e42ef8b061f62175c31715f10ade00082b685cf06240c383d30f4e005c1dc8d0085cb0d841c580678dee019c25442dd8de6019216cc53f1bda072a167c38b0df609f2125c3c704950b262b88542813f1bd404f42c38d7e3512122c34d04890ae61b48764856b200443f42b18d1211fa157c50517150ab61a984508557110c5144293811e3292135c62f04d50a2e34b868905a9021622980848207))) (q (q (ReplayFast.packedGroup 6 0x1adc1f4877b04160f1c43b8a8911dd059e192802282031ac435a84e319f2351a043c67d0515003600680318a660402006c3cf004600341c3843f138608ac08782cf115e14942a287cb1b8615da006c43f0019004e1e38570801b14cc08780310046227c00983a1073a021c4e1800d03fe082c10b848f02a605bc0b38e350b2e2e820ffc1d903b6000433c80870306008c167835f03fe12bc26887cb187e09f410481fd05ee0c0c14d85971742237443f889e84fb131c2478cff044507fe33c86b30cb20f4c31082f707ed036e22d862b159215aa043c4491339004e087853300460e841ce8183059e0d7c04381510025021e0a8847e8063043c0188449138e25944e08689135500c64e1810f00460b3c33f89c304fa259445987510f9a257c1fa896a801b0d7c1d080db059e07f40ff808709b602dc00680310c361c2c0cc408786be0e8406d81fd0cf20e740c187350d4a173c00d848905ee0c0c256829b010d0bde0b38d2305ed122605b800d0111036e33c80db091e09440b781670b2d004e0ed81d909121a342c68223159218a400984db878e020a244c4db04461224263857089131acc24486590e1a0f1c67f44db8d4a1a642e3848915921c8a244c62b095a0f4c64e447f843a086c352868d0b9e171c5ac8571016e353c30d847e84fb12242a287cb187e05f44b3410f8366008a012c27d06660094338854f021e16ca24dc649093611d2254c2d3093734a46784467955201ca228c06b0cdd09de32b8276887b01846ba43d78a2e190a086c4fd02190ce62618def098619d419c42b7935a27246a1895885571bcc2ad4237846e21f2137c84d1a86219a11bc85310d636dc4414109833a04220cdc18718f5062e16b84ad1c66116c145414f86d61914137402380463992084c14f0156005a077c7291081035e29f8eb0813b04245204023887e008a043c5970b89008e29f81cb004603bc33882aa809b21dc615402381de0f5c716843d078e14fc15b8a41046e39e443b84a103162f742878197034a066c5e48e8717a6008c0438c0f013a013406b43d7887e0f5a15bc369056e066221bc52508cd0f5e29f83d7056e03bc1eb8437078e10f452088771c5a0da40cc850f034a1b2c2418ea2887b19c429a853f094a072c3608183145210ec659443789420f5e07786710a7e0aac0e543cf8892247a077c0ef10890ef61bb87cb15761f5219fc31709510b5e26c8cbe856f11440e5428b8bea2c6a0a7c14f002d040652080bd0a32060c1e3801b0201035e06b8730849b13ec27b887a83cb126c21e4109817a14640c18101881a069a07fc10902022f2a077c53f039614dc07780bd01fe15ec542816d13f6290428c836914a609340d7833503ca1f0453e83cf07ae0f0c2b585ef081e10da126c0ff01de2a1429f81cb0af606720d5c649026d069e21884df086903be29f81cb01fe15ec07780a7814e02dc0a0c3d3002d03be0d3853f039603fc2bd853706d212441268141033206ac26382b705ae067407781e305161c1419184f502a20b5434f8877185a30cc5ef8beb183230442ce887885af10ac19f42b789b614dc0d7839313ae16bc0eb861a84b31a6c35482d283570da40a0819909b214fc0e580ff0daa069c2bd85370f2a12b426e81ab0d161f0c0ce83c702a2078c16b833b04b20ef443b82b7184630ac5ef8a890cc50ade1b48183056e0942345c1cb0e0a078c0ce44dd8a6e0da40cc84d9095a136c0d78333066a023426e82d786d2078c5a7868b05ad1806342869105a5050629f81cb01fe15ec0a0819d0a7e072c29b81a701fe05040d783351c42137215fc3690306193415f8ac90bf10aee00082ba89bb0f4c5dc41e5866a0794128424d8af614dc1b4851b049219240a0824d0aea06740d783331399093628d8e8b0bda17cc2c68a5300d609240a086490d7e15ec0c184e307ae16ac53e8d230d66093404641a78a7e03fc0e581a50c0215ec0d2845106d2066426d86eb034e137230dc61b03ea1bda26ec1e306d2066426e8a5303060f445be833b05ae193451a470584a20cec73687b08dd705ac7208d23011918060a0860088a3029c22846d5988203fa31bc4fb09f22482300c16b02ca18022e5c4ff125111760ce845d0879171626c845d0c6d14262e285cb0ad503fe07f8936867f0e4c28440ff8a7e072c29b818301fe146405e8a41081a0cfc22e84f3076f0f1c00d433f8daa08e4404801a8673115431e858d04ef0edc757416d82d60694720814f9a461f0207fc0ff109e14fc0e5814f02ca1baa0a7c0ff109e145422a853f039614dc0c1814f035e0ccc19c84f3082a0f4c00b8c950259053e07f884f0a2a115429f81cb030603bc07a819d192a04b419f843c81ff3a1429f81cb01fe1c140b681a5029e09da228c0b71c81053e115842b029d09de13b84508e1b116c6e984ac8e0b03fc228853f03961f0c241c28511b1114648088e108a2242a0a7c16506d239040a780a70332136c046442b84561c1207fc53f03961c3c24187cb10461c34215816502d61c5c05b871909420f1c751887701fd10ae28d8523178a0ccc19a836f0dca1b8c1e886050cb601b421583e70e1217cc198470d8a361afc29f870d03951c761e8806c8e1f1c3c3b1871d02ca05ac0d387170e4e0f441f385f30bda16342b5870906761c12393c369030618ec32286250e4b) (ReplayFast.packedGroup 6 0x1ae20d0c1850789067629c85c2832f12c40ea418b870a14b20bdc6c307d9051e37f814682e3000c495416d84561bba081c38d020504561ad811480df1bcc0374167869a09ca0a8c37503e5051e26483ca80b30d8c02c400d801a247a085c3c7020900361e3800d020b111c48a40f586e61e12069c4fb069e0b2204cc4fd069a0b22048c2f50f25013e29288270eaa1f343f98e231a2e21fc2a1865b0c0a054c0658598801b003446c4025832a18742788863013202442ee85e10c4d0036012800d009e13f427c84f7112210fc48d404f915e24dc2928545056a1f2a012c8d9004a03d4484849101a618dc027892081a7009448480f509f2124449a804f86ea14942a287cb187e06843ea87210f9a310c72e80d303021aec1a786cd0ab2097c3c6861f054e013a012c8d912120a0401288c481eb003445740258de60092006c105001a03d2082c00d000624241428c46801b2364006808b82de2422006c00d0216059c48480e90ec6022c1a786bb06e614fc383893711f2148c74087370a8a098413387cb0faa29bc390872b05be0e6a045c0e90ec6054449c400d921205b40748397020a00343b181b10216225c235860d0c2623e404584c30c7a0f1c0b88147048a239a0a3c4c314a6051c1dd807282e332d4220408b8a7e00c40f1808b09a20f1c758408b81161f320b6c10b1269043e34a87470bca134c211410b82da0aac484810b0006043a085c0e903621d8c08588dc82970a5c056814a8217148c44488d3119a13f41a685450f9a1f543a58721021639f469f8635011e0c2c4658649003103d607a883482db05b4001890901ea311a0b6c2ab121206c40b6889682df0a04462416d89fa03a43b1893702a33a04132826702a22f3a0b3c1b1129d043e7288834821722d442b8888820b0e5c05680a30226160207ac105000603d2082c0031ca10406529864d0ad500be017817a81ff190472880f591760a0c467403983ce00f401c8248805f00bc36840559a76015206dc21d18ee088a028c00700a20d02068cc431bf21a1a060c6c5199d000e001884480a3176c068403584020f32011c6c1075100365e281650b0210543754003801a008c1af81670a7e000c6014031924a24d44738db7112d0036001800d1c1e008c00686a9006a03d402886a50d361a3c2638031033a020c14f87350446076c22185b70d5500c61af80bb03b200c42db80c0814f0d544a1408b912e207449a4051801a131c0118701098614fc001851d030a006c0f28035804600341c48537094206ba018c1d90439009e25e8934801b0f1c0064011834a071a006c023000614fc0068e6f079a08ac3778325070e16ec00d870106be0ec40e3808b068e14dc17c8165054218942b185690d66084410580310b790036008800d004e01445ac80830a6e02ec01a8d910bde17d40d280a6804f0034008802306be009c34c868d0b8e085c06080bb02f5030612a825105160cec3844027801a008c001853f004e022a053c3d10b1a062a045c1c7073a2f62013c32500a6020c0ec821d1d0e071a006c0110046000c29f800d004e1a342e685c7011615ac22183c08117116c0e381a51915009e1928223038e069401381510cf20b5a009c1870ec100360088023064a000c29f800d0d1a004c29981c7073a06bc0e98e87021605b2018c089002702ec009400d8046000c29f800c802702ac0e3839d0b01003600681c68023008c380800306be004c2e68011042e00c46958dd104a900c600980110802085c2e385cd0d32008c29f870100060c9400d835f0762071c1ce85370ec606bc0b587bf0106122c16a802f0a3a036c12a8d5109e500660eb8a5b18ad004600985c70b9a1a3434c853f00460c943808003002200640e381a51bdd006629f802300061c0419280130d3217342e380110d1a21dc0e381d3033a00640ec821b000a054416d80d7182e3304614401180360d7c04483b1038e0e7400885370ec606bc102821b03ae076465a860301b60304245808b1501004e011853f0006071c1928389002611543ca80a7034a37bc02e81510b6a00c411140a78a6e06bc0b58e8704460874018c1d90105004e1af83250e021474009802700a2020c01781d907a2094461e833b161d009e0c2801b0e6a076422e4013871214dc19287010ec606bc0b5800d010600bc0ec8255187a0bbc5e6400d8ec60c9473f40038046000c380851b0e39000e011800300620f6c19a800d017a315a006c00300460c8401881b30b76003426388770026064c0eb8026801b0034018c02300060c84529818306be00c405e8a41073a03fa018c0030062008c19081931552065c0d98a530b7604041e3801b014d04061e98d2e814f14cc198843b0336029a018c00300460c841ce803081ff29cc56187248063075c62b82550f620afc52d400d800631041e380d70099000e018800d00460d7c6c78002816f095c2c7825080070034011835f1b560034087802306be000c25784c3098e270c43b816707460dbc00980b717760f4c6e640b7820a396c4574013974a03fc5ac8bd4800710fc0068167021e060c0b780b7032e040433580b70046043c16780131386000c35b8e130449000e32d80030b9e21dc4538cdb12310406299810102e20f1c1e988770106373a0b7c02306be0e8c19a82cf04ae09440fa858f0bf215a4209865913ae)) (q (ReplayFast.packedGroup 6 0x176c31782530c6a169c47342538df2140c1a787910f2630fc3a582f514060644495842104d613143388c230d5a0f1c66b4241918a0c440df889683e32114316848280b319c423e4031926e00c448f89091262016447c81bf108a0a1c462836903e206d445741f1926a242414388c5069e140c55f82850482099446c85db0456131412981d711ce18d427f87910b0e249202cc1bf108a0a1c46281b5115e0a1459b88d8806324dc018891f121224d4498889706ee0c444628059108a2b8414281f10e9223641858d5502da03e4457405980b208560dc88ae80b324d444b8311118a140c484821500b2239a10acb3711b2025415a8790812b0ddc4168e230d3a1d5474b405980b2236441b8afd0c5e0a5418b89cc8063247c49b80311212211449a889711f20ddc1428287012a07c446c88c509ce0c3411585db042a239a018c031037224c2018c91f115e00c416d42d785ae24e216dc8af055e24da16bc52911f50abe47c82418a5224aa018c03111f224d449b85031212225c1a78311055e2afc462808f04ca176c5784031926e090438388f9006224d2120c2d7111623ec47b88df1b6e090447942d785ae242c44c893311d214141868241023604d449342d7926200c6484889711ce00c41868394851b13ec6d8405b862e0a540c2828d00b608bc561863f05e501c668a86550bae0b440388ca085571af41c08ae90f1a197432f82aa83ab0754118801685970c5c2e842c587120672150c363030a0e3c18b82951c0e34a41688ac9158607544f082a0857f0eb412442bb9caa289215cc39700be1062146c18500b60c5c0eb8a5a83fb0a340e3406f86c61bcc324866f0a9e17b4037407581620c540eb8c570f6208b453e807503fa3822131c295071e0614161822d06c62b2413142ab8dae1bb2139c32304e50a865c389dc83331454058836903310a7e215841f02d90a3e32484688487132c121427d83ee1b8470f421b840201d410d427383ae00642c982d484c70c5c3248ac31a52278465d8d128333213c0cc813d03ea32546918e1483eb039403b811883d307fc487405985d60d1402c400d801a247a085c7010b11009645f883f1c762242006c10b001a111c22483c710790036012800d04c600940fa81b303d2042c4228287121107d649b81e9021621142918e3b112d07a60fa810b82160094006839301ce2f640b5816502a606c40db876309f207a471684f904e61514291893684e71f343a5820483d3383464781e90c0a24342f388ec83d308ac6478e0b04ea181462b81e91d0223ac17688fc84c7186407c8c9284c30774112420d81020462012c8af041a14fc0e582cf00490836012810b001a08341f084f90a4a15143e68c43018908360128e0d0019009629f8263039624dc1308263001a009410642118616355445c420d8f9630fc43f80cb118a24241a583bd041a23e2103c3bd11f108164628857112d009613087cb10461fcc32d8e230c0a30fc43f80cb04c60034647833306520094102822b1046388c30283d100d62924226856a840b116c3fc402584c21f2c61f887f019600344118e230c0a09e4566822b0fe6196c68b804b092214fc38380250162050c10282110ad210fc1058c57040e371a132c9351b622422131c93704c21f2c00683870f9a310c39983871b8608ac06242618a4a13e4085854482ab0f1c48a40258f9630fc68b87cd18861d2c2d084f904c2223448588ed02aa0092130c7d50e421f3462187cb0aae23ec44c834d077909562248694848b0c7c63a419f8aa6071a03fc1f71c560c040a9819f00fd085e1c68d1c84230da40588c610bf208161b4822b016202da0a1c22b0571038e0a1813d01be038c00b41ff863a07dc0408d70824b07fc1b686bf071a060c0588c53024a09220ffc38d030608ac0ad82c3109e037c071840283e70e340c18369045602c42a6867d016e084a0f3c7a903aa0ae202cc31700b1025e075815a80c70d6c27c859a806f0c4c01b404d809a253a006c00d123d01366f6894c801b018c38d8063001a01341678447078e2462026c00d009a018c22381b7012e043e1e38916812f00340de8063088e025c1e388a6812f111c27c804f05ea0f1c4474063809a079c0ff8063012e236c27c810e80c707fc0f38063009a00340f9886483ff079c03180031169079e006804d00c6079c14181f5800623120f3c1e7108e07ce18886950a4a20c40d9882e83cf000c4194063878e236400682cf00c63acc27c89370a4a15143e584af0b0e035a031c0631d660032031c063001a0b3c02681e7064206f41ae84d10f9a310c44b80c501a224d20f3c1bd126e13e41bf84371cce060457481e705d223e2031c00d036e22bc00683850cf20c6c27c8e6702a60c0c147848f0e7a0dfc21b84d1030201343e6874b059e06f40f3806304c60ada031c30305360cec19584d10f9a310c3a3898f00c6382c70a86a083cf13443e586bd1bf609a43958935014f0d6c05341e391621d1c44e410580f60462062c8c50e8e24d2026c3c7001a37b406b83c7020a003438083c709a21f343a581e7000601345ae81f3018a2f2c49f81e283e71afc28d8e1b0fb60b1431d847b0939079e00681bd0e0213443e6874b1bda225c49288571a86231447383d114a611420f1c85110ae21720edc449108901566bf805483ab0b2c15d41d38de6) (ReplayFast.packedGroup 6 0x60427d86bb0962065c06982c10f961f340ac815718860c3c731828d0f0218c411d8796847f149427d801f0a861f2c3e685ad0e9608fc27840cd89f6149412a838303021aec2588453003e1cb472d8bf70bc6177c32e865f019a102a004c04b0012063a131c5190d7e0db41324239871608d637d83da80ef01dc08c42058956072a08fc35d070a0a5439e811f1a9506ae243801980322362085c5170215006600c88e680a7088c02980da80c301845b040f18f9a065a00ec6c1030a08e40784019803a00641ae839706421bec1d14137840a247a094c8971c7a231200cc0191211007600e8019121206cc44b411f89de08d2013c52711d9007600e8019036e242200ec01d126e0e04291800d09fa247c422892b004e112471d8715118a198413188f8804f247c0138844803b00641558937003a047c09481ab118904a629184fd1256019457485430cc21f34484835d126a0b2c47c411f803a047c32a81371bda260a08fc4630702148c27e892b05ea37ec57485430c0e182432e86610f9a310c08f835b003e18e4366411f931a26cc32782a0803b148c00e811f0a2e09cc29f810b0f45047e495806f023e01962588924803b148c0328741003a38f43808870803b14ec0c286bf003a1164257812880cb148c49582f5023e019217ac92b095e12d449a82c385c22452155c185049624dc00188c50a460964139ce3d108909661e380d6834312c4494416f895e12d41708918823f0e0435e822906ae13f40bf879b1bf62ba400f87cb0f9a1f5430386610bc61cac3a582ab023e063a037c92b0a4239cc032ce3d108d0066473801911b1016e42b88c280330b0c032801900de05ba00cc16f00b606c43dc8935112e0c8c704811706460062078c3970d8214440d080f080cb0b0c032893702de06c444b84fd0356098c324800d11f224ac29388270e9609ca032c065126d04fe3278459027e09644254065858601940d8889680cb05bc49a8065001a148c1b1891f1256018c411852711f20a84165864f0f9a38444924065858605bc49a837300c90bce28883be80cb0d34291836301d214ec6e2860500ca096a177c4cb0add0bb6621856e85d3148449540d181a21f32037c39700dd05163278145084d0b8e3278cac85bf145c2c442c38906211215aca9f15a109e6724817b0515095e2068511198e34dc646407d89960ecc677840f08663394127407780fa01dc00b414b98ae0c8c213814b139908be0fd80eb0c2e09e20e9c6f306d61afc1cb853d0dce074c2f6822f05f2044c12b42b1816a1cea129c0eb0a66094a10dc31d043507be1c981850a761f0c20681ef01e106861cb80e9178a06840b481630f4d09fe07b856a84d70e1c1f54265834e129a129c40d180e13cc22d8616848303a429d80551b8908b607387630a761f0c206844502d2058c3d387c708be32341da83e284330ee421841cf881a073a0f7c4a509e503c629d8185081a03a45e280f109e506860d08c8c8207278408141cf8336301c02a83d303dd00ae28b8ddb0f761b22011c5350a2e1afc2068dc5033600ac1e987a7086a1eec03981cf08b60eac01142158a7203ac68341f18aca185435341ef8f4e376a0d3c5330166060c20683c7034d06762f883d680730db428d8e1d0071053e19d8299042501ae379806a820f0e446ef40158de613b400a860d020d051e1168e1480d7153c1b584ed033a09fc199806b19c62fec183406b89b217b403586d303a6128a08ec6050b7d03de1c681f7063a27846ec40dd86b6037200cc1d718ae006417187b0813f0a0445b406d918e0a0446d406595b2209c18580d0806300c4498405180be0b0a00ac36d00ca1f6c29c82b1002900c6018806d0db6027c02881c1126e225c46c80411bda239c4928d430e9230fc0dd81c3115e28e4422405183de24ec2c5870306c2143435f81c3070e08ac028847300d6185c0fd8766813f231404f88d90506070c422409f8db624dc48f893b03de162c2fe85d70ad20e1c0e082050e9230fc0dd88af10fe032c109406d806201b4484809f118a15cc04d409f918a242448f8937013e225c1028749013630fc07b8287108903de1bb86bd037222bc68b887f02a6032c07b865111f103de02088e714060c34148892b0566051c492409f918a0a1c0df884481370a0446c407f861a222a036c07f00620dac286890911b2010437f814f1bfe191c4738c8500da18bc49285ed0b8e027c04d8896813f350c10c874d11f21ed44f0831d0d6a12bc26283ef08a624aa04dc1bf050a211203fc07f0062143437f806d0b8e07ec1b58de3013614bc2b6861701ee036c2ba855080ff00c437f803106d6143464285ed073e162c31781b9037e027c4848937112e22bc295804100ca239c4928d4304321d2447c8c3f13c20e3418e807e81370dac2f9844c80af2234481813511c100c6498891f0062015c04d893480b324fc02c409b918a0c440e0889680b320bc04d883280af247c0e189350382211444b8b750e9230fc02b81bb115d015e4228057126e353451c88d880af211409086fd12fa23645088671125500c649a89310062247a004c11d001100c60188057006224240f8821503e2090447c81f1037e225c281834f04a6205c40f8821187e1c7c3908a03031e34fc31a892b025e0c2c473805914a6119a129c1f1037e225c281826515fa)))) (q (q (ReplayFast.packedGroup 6 0x1e42e785c70b9a133c1e186b10d060a642ec8e2705a501e6151800300f62a1401681d114ae02a473581f90066013429f86b7099e01e4111402d8546000c03d804d0a320d941c981850c9a18fc01685cf0b8e006c2b58a3d081e14ec184402d8c9a00cc151800300f606c4542851906ca0e4c0c2808101da03cc0d681a514ae29f4522812d177200b433384e9048a321c1fc8d050d69020631f82a30006013401980810d6a1a0c57a8cbc81030a8c001839300660b7c10c863f0c9a1464026853f099e020410e822503f60ffc2a340818a7e0a8c001804d099e0e4c01982df0c7e19341b2818500020af451e83f9059501ee1518003006608ec29f81cd00f6173c2e38081099e045c3588683020a053c1058d1b05a9053e14c80e7072609d419687c319e20b4a082c2a30006039c08241178b9a0a8c0a78002820b02bc08240818b9a0a8c0018a53025501ee15180030a7e00cc11d81cd01ce0b7c4aa8393030a01ec0b281170d6e1abc25784cf0cb6020410682cb0446023c052868303f2005c0b581af17fa147c09785430f9a1d2c0c6894907fa226a0b5c4af02a605ac29082e5093105ae48283fd125d045e03d82df0c9a18fc10c811703f62fc4341856b0d6a133c04081f90d8a083411280a5059a397a08bc223043a045c0408e7a82cb039c1c98bd902d605942c087a700e901ee03d826083270cec1968d28829f18fc095c6171d3d04060e6835d074501be037889881b7193431f868504c900ce15180031a1a0a8c0018033036e14fc0f7870680670a8c001853f0066036c60083df039a0694542812a81b7036c0d9860b0c921c1a06dc317052a06141c981cd06ba199c19b842d1a52346a029c8b90a4e2322013c027121900ce15180031a1a0a8c00183930a7e00cc2488053099e036c0d98519150a1c1c3248e8b0be204040a782c70646074423a8193108a09b45d142c7896212d4488426d96961f0a029c2a3000614fc06d81b3150a1c1c3248053020303b407983231cd5014e29f81b30e0e2a1415180030152014a06dc0330a420a8c001853f039a16ec1ae83210216019417b87cd01b603e4248839300be1f0a06dc0db105e1f7442340db912e1d2c71f87dd118d020e29082f704da1f32029c3230c9239ac0fc80791ae100ce151800301f20bd4019868d0d0a0a8c001892b009a14fc0e6832107262f640b58053167e1cd2029c2a300060e4c0ef82c70b1900ce151800301f214fc1518003125601340e6832114a605c41c98bd902d600cc02986b30b8e1734180405382160c8434c821901b607ec3088100806724ac151800307262f640b5853f009a0734190869b0d4a014c0fd8303010600cc59d430392560a8c00183930a7e01340e6832114a627cc180c56b058f0b1c30842f5878e24aa16bc2bd147907760ee83151a6907760fb86ef02d20c540b1823103ba005a0f7c6bf03dd09b613682d7112d09b63a58ea704da214216bc7cd0e961f2c41184fd012613c44c08527132101c61b380710951076e0ed83cf107d0ae619d8295057107760ee8d1f0f610b2e0fd85c90445017e19d805e84db13c474d885e84cb183c514424581e603b41c98185044a088c13681dd1cbd08ee1ae82448473039c1c9818504560d8c3c380b50ff604e210cc2c719c907be28b819f845a07ba03ac2310f8101361c9857b150a295c05485808007006446c800300ea08e40cf804d043206f411d416f924605bc44d423b86ba22bc49a89370476225a10cc521037a0be410c88af05ae0b2c44b84af096a099417082a100c630fc15dca0311f1099648c852911dd013608585531bda013424f821984ca12c416588ae833f08e4190853f033e22bc10c8385052a0c043a487cb032e24942ca80a1025e24d45b48896843322bc290849104320b5c61f84fb0f960b2c0cb82bb096a0994150830305ea225a181c9f712290c0661f8ad11422212217cc4fb09fa226217bc54305cf13ec49a426584ca22aa165c37f04990aee27c81db0a8907f629f81fc8433280c0be883881cb144420680e501c21e9c10c801685571b0429c8de8821b23b4294890c81330d942bc40758006148446c8019039e0aac484837300ea22bc44b8935021a026442284b5122a075c19180810b9e089203ac90906e614fc15d88af1ce2249414284b1108a0b040ac807511f10aae0e7800311b2006429f81c90a7e0aec28d88af124a13dc0cb84b108a639643e688450f66057c0588583123e051c0978a7d08da0e9c0fac1f512290a864788529124509ce27b84b104990996479852912510936160815911f1073e04588d88007000c49541a79886013a001c0d10006069c46c800d035609640e784fb001a0b3c0d581bd023e032c6038605083a24da0e7c00d021624d208fc37f1cb613f427b89528007069c46c80190a7e0ec4006824b04b214fc1d8800d04ca092c00184f7049a0f1c0e74003859e14fc0e38265001a14641d8800306fe149472c854305821f2c0a983c70036220408f8833109208a41ac85ad11f10996085800c839f149454d8c3f0f96134422589ba81a30064457400986b6149472d82c10a863204004409981320c2c06841ab85ce092a011c5330d7e145c01181ce834f00640d5891312560d9400684a70a320edc0d342558b0e1d2211dc2cb0b3d03461b180d104e1055e1ba834f0a4a) (q (ReplayFast.packedGroup 6 0x6040cb845309621f2c26a87851c6e37ec1fe82c1080e102402585a101b1040e061879082030ddc1a587cb0faa208c390825b1d12149c14082ff0c0a196c4b0895b061612ea079c1a709fd03b61fd819681bf0ddc16440a188920282056c8270eaa1f34056854281b70a441938a02819b39741338e80818f023c74c8826818730fc41180ad892a345a010c30d004102a6047867a814b0a4418682f0814312fc2a240998a4e1d3c31a408d8c6a265c140897e811303946e24083830e116415540818c2e2a5413d407986ea0d2c2928543059201e43ce87ca80f30d2c29282070a85017e28486b2806f345c20d887e804305640a8400b80420a8c001805f001614fc03c803703920e34115818303cd01e601082a30006017c706800b00f20084151800300be08ac05a8c5680f302340164071810223e202fc02100160a8c001853f0b76072a010c00b0546017c0108071005a24d448f88af12122314062831102ae205c44b8925187e028415d407180be00840058071123e22bc46289350a4a06f40ed869480e3017c010891f004b225c46283111269008603c800b0a7e0a8c0418089040a02944848925004223140ab892a804314fc005807901120814041805f014a249427b809902762a141b28183125a39cc03882a300060e3414a83170cce0cdc01282d10462005c100802103be2782052c2a30006002c03c8a85011214fc04c813b090e01bc0a04089810601e402f81bd011224ac05284fb108a23140548925014227dc47c891502b2112c1d240a986b2065c06687cb126e30fc52f82ba814b24ac1518003070e149405287cb05ee39cc25a89f7122d02961908c3f140623ec14a8a5f15a224e2044c079037a020c292805f0546000c12e82cf108a231449a89370972112c0aa4079801614fc0e4805f00160a8c0018079115e231444b8935126e0d642d288f90a5208fc49584af01120b8c097825516d1022649b88af0a5209644954079870e08d202fc2a30006002c02f800d00f2324404482da811b23e404088ae811319241f3818306ce0e3414a831705a2199c2c7810280f70034150891c80f30a8c001800b04d6244a02fc64906ce002c15180030a7e1204085805f085e17ac0818079040a020c04482af00f60dd44978273125102265298df08107002c45740818a5224da03dc10d120901e6085800b122501d60f188a880e309341ba837b11d9016e006891d00b62252037c23101be1044052808c80bf157c2b0819c804b0a5410b800105a1002e01282a30006002c1c9818506c608ac3fd805f01ce1e1c09c80ad01460c8c115839304ea193c4e681f91489017e2dd853f028a0732019c4fd09f22242012c0330546000c012800d01ce017c15c841912fa28840b08e2f065a1ddc300405f86460a8c00187c3001600940d88033001a06dc073864f0726061429f806f03ba017c038870707d22b7448a40718d7e01c2037c2a300061f0c0198025001606c40168521001a039c3278393030a12bc265801b03ba017c037807186ce01c41a3406f8c6e150c3e6874b026d00ce1518003004a00cc005404d9a7a1f32019c511030a14ec0bd819f025613ac00d84cb04ed0096019804d001a076c31b892b0a4215143e6874b026e01340ed803303662424191800b144a3464006892b0a4218dc32782a300060e4c53b8e53193e39ac15c86530bd20092026c00b0546000c288853f009a27dc542801b09c901360c2824b0f86193c1c981cd06ba0c841d1806f009a3132037c297027d01361ae8393030a0a5467e842d05a234a40ea403380160a8c001853f1bda1f0c29d8a6b039a07ac10f828f057d00b6006892a804b0134464400b8546000c01280e707260614005822b06c61e1c3fd81390162185c326814a80170a8c001802501ce00b4006839300661c4c13a81b10f860c8c0ee8a2d0016031c6788aed0c2e18fc16a8209023100ce1518003004a039c016800d0726061419d832d068606c43e1832303ba126c0058cf115da1ec416980330c7e08ba026c9230d2a24e2012c323005a003415180030726061407c87c3004a08ac1b182eb03ae315c516805f1b5d009629f82a3000600b4006832301f201343e1839300de288413d82750dde07e4516817702462bb430b892b0d861484012807a80df14fc1518003005a003419180f9009a1f0c0ed833b065a08c465d806f05a6083c03a406f805a003417482a3000608cc016862f0c9a192431f83370c6e2fc42a287cb0f9a208c621806f01b607c2037c02d001a24ac31b805300f23a740d9806e804b00b40ed800d0546000c0c2823b03661c040c5892b004a019402c808280f739840e640758546000c1918185072600b400681db00f6064c03a407b864601ec32686490c7e24ac2b586c50066089434c85cf0d3e0b1c615407b83f6171c1114079801a24ac29086370a8a1f346218e9d108e0a1c4854075845608c40618089108901361c981850f86002c1758295009a34a41b2835d0399013632482190c220cda019c63f059a0b5a016c2a3000600cc4be82a3000614fc1c98033005a01e402680e7052a0c5c67e833f0f86058c71287a700ea01da03cc295072606141b2860b0cce0cda026c317020100b619180330546000c29f823b005a08ac11c8a2b18ad00b601982df0546000c29f807b06ca013428c8a85005a) (ReplayFast.packedGroup 6 0x84059804b01620052036c36901e2160a00ac061004202cc03980610042019c06c8215002a01b206cc0610042146405981830546039c2c1406180c2049403340a3801a02c449540618212028c03380d9108a01840b884fb0a42048c2a287d50e4218d414288d9053e23e2084c1710162036605185851269020e28c80b30306115c0738c8d094e34dc378407381b2012e29c80730095019e033890880c3020c1cb884f00c20422078c22b00260432071c74b01e1034607180d0824b2114088c2871189039e64681270555038e44682ad1201036e45d8e3d11190346137886e818b160c07181f28147019c243409180ce3992043c91300cf35b4033407184560d7c63c8341010d019e04880670b8201c444b40678146019c04840a383fa0242038c09100e206dc16280a3108901c604880711029019e0338020814f13ec473884506aa03f447388af01da19fc0be8e59124a048c2258755095e0bb448a409181220d7c6c64091812206cc46c8091003224d400580a7118a225c06280c7836e2112062c17f04521aec71f874906f21bec59788f881231bec55682cf001623644738175115e031446283550d760dfc114892b012223e2062c37f118e24b447d822906a2056455b80908183148437440938126350c4c540af8e9619ea052c1850a2203041e8845509860ce431e81108147231414188d88123060406d4089833e0722025c25701060222019c06b005a012c010801d016100b60d881b71212012c01080ed1d3e16bc302849100661f0c6ca802d07ca1754494402d8f86054c0db8893005a1444116403381da1b1c2908021082e00cc1b9889707ca04d4494816f04e1012e025807b926a01c6414802080a302d42fb836b18c1012e0d881b7126a0a8c010851700a2243444d8071095e12d40d0804b123101c601085170d7e1e6c3e6874b1a8624a46df88c90502067c46e40518042145c151849100a212bc25a80711cea23fc025c647009501c601085170d7e14841bb8e9f033e090430288971bb61b9427e80c680a3242401083771d3e18142d188968097093c1d989eb015e36e4242403391ba22241f288da805b223444d80a511150086006892b123e009402580210066149437d8935155a23e45018c3f00c63ad2012c02d126e008402881bd0042012c019891f004a24d46a6889680a3002c47389370042236475a80330a52012c0108353123e1af41bf8525030224d447c8063070a0c6c61f8823056a068c1348e2280970034495805100420d8416e81bd0066012c00588e711f2225c325892480a300cc01680710097127c010c9090016239c0198525069200b401088f900a22864025405180d60144016406b8016239a028c0510066012c46c891f0a4a0d240108539126a23e4076812b020e19cc49284470c26183431e824312290146006892b0016012c019805111ce14941a4802111b20a042be88b880a301ac025c9371212012c00580330a4a003402881190146239448e807b069202443e58543096a07a2051c00b11ce014408c804b00660d2401680cd0146031404b8816819b14a447c40a3966e00ca048c0c31aaa0c2c06f4051923e012c00588e7001a24ac1a484f9006614a40288091012e13e401985250f96151447c844703fe245204bc5290186037c03c8210812300cc294812511f101460758051006614a404b88f88097002c019800d0122028c0258923125e237448688eb12720a04076812b119224a422381991231012e05180911212247c016800b009614544738935016303b449240a3926e024428d8909123e012e01680330a4a03f427c88d90502231405885830146012c0668925088e07d464a409f8016027c46c4091958e00ce45781b7115e06c40194077920603b448540338a7e0724005807711ce2424006892b0066024448f8897118a04dc188874b126a1e4c31a8d8311f1024601980e700a3148449b813701321d2447c882304f900ce52788970f0e1814019805102760244740893680a30e4c0738185001a01443e1407781a2073c03b89090066003444b892b0a42051409f891f0123050431a80911269051600581d2827f23642a28373028901de0168909126e0ddc1a48897006604fc1b5807706ee148c2a28145826a24d209fc521014603a404c813f123e050605180e9088e23e40a08914827f0ddc35e834902fe00342a287cb0f9a1f543a587210322063c17f808f054a1e340968227027e09441c781d90a0104ee49183e5124101de0bf85210a7603a435e809900ee20b409a83e51d12150c3028493088a101436e84d50f2604ec1cd4077814603a449088fb088e0e3c03b891682830e3c03bcbc502d2058c7058076827f235c46788dd01322332028c22b02b60142081c789089d025607a8103012901ce29c80b50a22392404187bb0bde03942128dc50c2601cc13c833d0aa904e61a6817f027204b409dc749102e34c42a44139854a0a9c541413586a61f3450987d4825b0e0435e8246825713ec35d83750a4a06041a48e5d0a8a097c3e687d50db2310c3908afd054e393a091c1db006103de2b180f68107144404140159052005208cc6370061000e15180028147028c0a341178a5612e2086c513029900a60af80288217112471c8b74820b0d4c27b8135009b1494026854281bf148c06f40d986da0b72025c6bd06ea))) (q (q (ReplayFast.packedGroup 6 0xc2c30280190a4e23e425d8002802700044a680090a46150c3e6874b00260066000817100b5004e000894d0012148c2a187cb1046149c009888b1072135c47840138012127c000894d0a46150c3e6874b01a10026004800180f6008c07e8001002601ac47c809902e20492009c02300f6242400088f90026112c48a81b3115e14a417a4013805224d400988c500f62424001825d022e0092009c02301fa05c4000807b121223e429480248003008c07e801300020492009c07b1212000c0d98319115d000600c8003071a0da40c1822b0cfa290405e8251016e000401e801301010066014807b004603f400181190246006474086051baa049200cc909063601840158029023201ec291802301fa048c2a287cd1886017c2ff81190a4603f409185450f96208c0068003071a1fcc2278ad10cb60804101829d0c220f6431e801880c3000c1158029023201ec291802301fa048c2a287cb071a24246e1802480bf06cc03a402b8052002c47380a3126900a602f8003004603f401481ed024900a601180fd001a24ac02f807b0016048c014802b09f2239404c88f080570ddc38a866111f100a601180fd00be0494014805f073200aa02fc36d0006242401cc7011b1d00a6014800280572c5c0114025836622ba011c003108a008c01280210a3202cc0c181b101d61eec4568c070cd2094a012c05f004a008c4228021005613ec04f402b80560094011807b108a002c01080390005017e03d802b004a008c42280210016000c738803988ae03ac2ed88e7125624d41a4811d180d00ae012802300f6211401081bd121624140d5800b00ce2382012c8450042008c131892a8047211401988af0046211403d80210a32002c0598003005600e406680c502f201f448a84b505ce009201cc023108a01ec00581bd0042238448584fb06aa029c04a402b8046211403d80210a32002c0de80031ce200ac066838d007205e402f89248073050c000806c8057002c03b88e080472114019807b0016008405981bd000601bc1b680510492008c45088a5113a040404c8197114622ac22b864701720f7409e85eb00560182011c845004202cc03d800300a2008c00580390a5201bc1248c95043623e2012c003004a1ef2030cbf307a9008e03d8845004202cc124812f0006014428c81bd0106002c00180950f66008c49284b100be01e41a488b680bf000c0cb8025812e1f2a011c491004214fc48187a308a62c9c64640198996017a001c8d900c6008c030807b0a46000c00c8185014202446f682f91256225c49a84d7123e02c43e68681004902c60f0879b0bf62452050c0fd112e249400e817105062312045c8991a86249a031c023018e000a011c0610a7e2c04011402586aa0e043e587cd1046310c37286e30d9a1b3c30486070cba18cc2ae402380c201ec1c080030032061400a8023004a018c0168e9f0c0a096c4138c4309fe022c1f2889681172414125890280c7000c00c807b00c2008c0128381030a20bc41d8db7026a06a442084af049616e2012c35509f60e042918015004a20fc417883b00c605fc09c812d02360aa40b3402380c201ec29180030032005429f808b00460d24422802d1d3e181456c830d125611bc47c40238032005441d890b005a03a4011890481170054012884480c3000c0d9806080cf240c37a815c80c30184142890880c3000c0d888448097005401286c7001a24ac29084fb138a08dc0858956803b038c6a1400980120054012800d1136248c42480c10141002600a84fd09f22542001c8af11b20074030807b0116000c01080b10356118c1ad84fb06fe008449580950096310c00482ef096a238a025c35b09f600842948095009623e46218909070a0c6c17780d700cd02c600188e7015b36dc492408b80f6018400e800311ce022c05688970042060c125892a815b0d5427d8021012a225c053cc431bee115a045c4fb06aa02c4045889301e62252045c02109f606f422b85db0d9e310c41b804f136d018600e808b015a018403d409f835624b2030c061013e24d401080a71255027e49a800300420ac4067809f1bda2382067c02109fa02543a5867b011e202406780d7896a2452067c4fd0a5212443cd80f50f9623e4484831b020501860018061019e13f4496892711d236f402740cf8042103428b86bf0a7e24ac1e985330046066c06580e10f4e005c08f8c8d076a3ac2030c8e700c22492056c08b112d029e1258023030e0392045c01d004206f449a815f0115025629280ac8123092c006408d802a13f427b8956803b00744574087802a22ca00ec00b11b2007427d8935003a0b64041c4f712490076422817d0eae20ac03d8e230c0a033c3a2865b003a396433f84af0896020c043892b0a66092c603843d031203ea043c511095e029c48a89350c8e10341d98cef090a138421440839cb205f461f87cb01ae0bd40cb892480f7005449b4073802a226a033c6bd06fe14940c08543083a396c3e582690569012e27d8094803b211446c83f3123d005600588e700e600546db804b00ce008400e8924802b005444b407380f6019e00a809080c312c4082404b810e005600a86c700c20084059804b00e60054363806100421464059806703060a8c10a853908ae039c64685db148234dc1468083020e20843388721011901ce00a86c700c2) (ReplayFast.packedGroup 6 0xa00dc003126e06ec00181c3108a1bf400d88c5050616c446c401b80261b7c0054013926e00041b8852f0eb6133400d809d001b00044578935008e225a005c9370026000c316800d0386073c00685310df2000411e866d016a002c2f785f5084a36cc194833504a235842d4400d8a621be4000866d0d8200343ad809d038a0e2c090835f0d2e0e8a006c00101fe0e2c0e08ce90df219b42858021001a05ca009c9370006004c52781b90376006642284831211004e0018397000206e4009866d0a1600840da8019001b00343dd402b863a05b401581f7083e364417d85c70515007e75584cd0d46007a017c0010dfe24ec6f6836103761b6c0e081c31b1e141c37f85170ada00bc00840318a160fc440d402f972a1992016c4b3122900ae2b480f6802b005400140298082000a010c0210005009e0928908804b152c0f24021898a0082011cc5703ae023c2328c38804315042858000803f00bc11040058a161034002401d8be2125a00cc6f902e5005e18682910565005628680d480271be40644011881a14bc02a8444801b02fc3e3400b816a10cc6b08eac801303ac0e24001800200c2002c52f09e5000e49880018016239c02580030002008400284af00120b840d58915096a24aa004c04b015a000e025800100060014010800d0012245c25a809e80130084006809f09fa003400a8939004200cc00488b0801b39cc49384b7021d0006001800500f600340258935108a004449584fd0a4600040568511098204543e68545089602940278962802312d425782c300c9003603d804b108a135c48f4009818600244044003801a0d8401c8002801b00ac01085170d7e0004001853f011100263a480a8800b000c0028017001a01ec35e8523001205fc27e83530a861f2c3e6874b0cf6350c04780110026007c1be82911bf61cac30282270e260072009c52309fa150c3e6874b1a86310c010801500260064388802d0f16240c17989048023002427e807b0a46150c3e6874b1a861f2c1a9817f0d7a003400b80050006004400f837d052237ec3958605044e1c4c6f688aa803f06dc4514011801213f403d85230a861f343a58ce1025e350c3ea87210f96208c00b88f90a4e18d4481821f1209002600680050012001400b800d00f60044291802306fa000444c801f1119008e2918001128e25141bb801f80fe034a008c0210a2e000c35f8001033e2212006c017000a03f400f8011001a03f400883830a4a0004001888b05f222642a18dfb1cb60d543e583bd0c0a032c2d6888d044e375a008c5250006097427e8353009a150c09981310f961f3400880ae801b001400f80170002222c01180010a522254001802100a2221c1a88525077a00340248892803f005c002852501fa000c12e8015004a13f41a9804d0a8604cc09887cd1cd21d2c72d82c1083619ea00ec021115622c42888c49003d006645282891161005e001825d000a03f403d8523009613f42a187cb0f9a1d2c33d8ce1026604c40088003002a22bc01686931255004661f803680130004004400d83560082004c1b7110900160048029000a0034291801109fa150c3e587cd10461d2c00b801d00b6009c49580190a220452013c0150a4e014c71f8838803b148c27e85430f96208c42388fb1c7a149c0b888c6802f148c27e85430f9a1f5439087cb1046000400a803500261c443c580db004e05c2009c90b11f60c343c54011801a148c0048029000200f427d83550a861f343a58c430d9a18bc008892b0032115428884c317fe3abc01f8149030e092a008c029000a003401e84fb0a46150c3e5882300020072006c00900520004015802509fa015c02d80171256003422a84c30a2203743e685430a4a0294043400580520024000802b009613f41a9805f0a46150c3e6874b188619ec670808f025e004402d801f075e065402c85db0c5e211471e88bf091a27ac43988bd08960012008c4fd0a46150c3e6874b0cf6023c18d8003071a000429f884709ae38f449088c7002608ac03885f50ace19dc101821300220c1202fc009005200ac02584fd00ae016c00b892b001a115426185110f2a0374681808680b7000c0b8835f0ba61e6a02bc0151271012e0008896807b000444c40138afe004a01ac83b0c6a20e2014c0091bda00aa00bc0150a42212471e88c88027005c0e34009800200244aa80030026148c2a187cd0faa1d2c390802906a619ec6708d43011e022c077801f0e2227bc2ed8779118231e402b40298002002400980291125005e0c2838d04560d7c63c8347017602ac14d8a57006a005a014c00112aa148c2a187cd0e96057404540138012009400980290e72208400a85cb1271008e0008003111a0d8401c401d8a4e222a004c0230a4600240258171000213f42a187cd0e9633846a180ef1c7a2302004c03d0046148c004804b003a21044818e3d0ed62302025c02b00121dac0008023105e148c0008128807b0e640154013802a004a011c009002a008c015843907a2272a015c0011cc900a60b88001011a00540498848804b000403940238002005444d8013803a24a2004c001001a2534004892b0a42150c3e6874b002600344958001011603b4449884109ae246a009c001002a0adc076804a801300044a680090a46150c3e587cd10461d2c009834906ee0ff406f8dfb0cb6)) (q (ReplayFast.packedGroup 4 0x40018007115e010c3c88559001a009c00c80bd04562cdc62b8008800f002c00d8005126a24241bb8003000206d444b8045037200ac003800991f20c344734007800a24d400d8003036a225c01380190456008a002c0050dfe000a002c0050006000449a80090bb6003c44b80070526139a007c01b0016000c36f8909037e06d442280130221002600d800300022424285881b12de001c0df80bd0249001e00d800b000600043ad800d0372009c00c839301f208ac3e1893d04e9001600080030eb6142c002881b12de0bf42c88479007600c41e1400580020dc446280030a5e006c48480050fb6001c0048dc4800f00143ed8897002a239c0018dfd065e00041b888c5003624240038009813603e40044007800217c42f586bf0036242400583770dbe1af4001840d0a5e142c0088e450b5e249400b827f11f1001600780010be2176c1b888c50d7e000c00e80070009007600d89090c46185c04d400f800217c435f80030eb61034297801b0a16371402e801f000a33e4012801d079216ac2db800e803f06140c180690389003e4958003000214bc6e283710eb61034285847108c211dc0078ca5005200847008113003e225a015c001004e00ac00c40218052239c3178647124a00b4042401b8042000c0e0801b001a00bc00140218376) (ReplayFast.packedGroup 0 0x1800b000a001c00681bf0016001449a801b1212))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26366 : (runProg 6 (evenMask 217) (s26366,get4 s26366 0) p26366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h12 h20 h24 h56 h64 h76 h80 h88 h99 h103 h104 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4105 u12 12) u56 56) u76 76) u120 120)
  have u81 := (R (R (R (R Z4106 u12 12) u56 56) u76 76) u120 120)
  have u33 := (R (R (R (R Z4107 u12 12) u56 56) u76 76) u120 120)
  have u97 := (R (R (R (R Z4108 u12 12) u56 56) u76 76) u120 120)
  have u84 := (R (R (R (R (R Z4948 u12 12) u20 20) u56 56) u76 76) u120 120)
  have good : Claims4 f s26366 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3843,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,Z6016,Z979,Z979⟩,⟨Z1860,(R Z7542 u104 104),Z1860,Z1860⟩,Z2785⟩,⟨⟨(R u84 Z186 84),(R (R Z4899 u56 56) u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u24 Z1203 24),(R Z6202 u104 104),(R u24 Z1203 24),(R u24 Z1203 24)⟩,Z2180,Z3043⟩,⟨⟨(R u24 Z356 24),(R (R Z5003 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1408,Z6438,Z1408,Z1408⟩,(R u45 Z2336 45),(R u124 Z3303 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5452,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1568 29),Z6666,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2532 49),Z3582⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1039 84),Z6062,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1943,(R Z7731 u64 64),Z1943,Z1943⟩,(R u113 Z2921 113)⟩,⟨⟨Z273,(R (R Z4924 u12 12) u76 76),Z273,Z273⟩,⟨(R Z1304 u81 81),(R Z6264 u104 104),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u99 Z2224 99),(R u124 Z3093 124)⟩,⟨⟨(R u1 Z420 1),(R (R Z5027 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u124 Z1452 124),Z6528,(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u45 Z2383 45),Z3339⟩,⟨⟨(R Z747 u16 16),Z5588,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u80 Z1651 80),(R Z6723 u104 104),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u49 Z2586 49),Z3635⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4744 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1106 24),Z6106,(R u24 Z1106 24),(R u24 Z1106 24)⟩,(R u103 (R u99 Z2021 99) 103),Z2978⟩,⟨⟨Z295,(R (R Z4959 u12 12) u76 76),Z295,Z295⟩,⟨Z1344,Z6360,Z1344,Z1344⟩,Z2270,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z502,Z5105,Z502,Z502⟩,⟨(R u93 Z1496 93),Z6564,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R Z2456 u64 64),Z3422⟩,⟨⟨(R u80 Z819 80),(R (R Z5798 u56 56) u120 120),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R Z1761 u97 97),(R Z6882 u64 64),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z3732⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4814,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u24 Z1152 24),Z6152,(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R Z2133 u97 97),Z3018⟩,⟨⟨(R u103 Z330 103),(R (R Z4980 u12 12) u76 76),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1366,Z6394,Z1366,Z1366⟩,(R u109 Z2318 109),(R Z3232 u64 64)⟩,⟨⟨(R Z537 u12 12),(R (R Z5254 u56 56) u120 120),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1530 93),Z6630,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2507 113),Z3496⟩,⟨⟨(R u84 Z925 84),Z5974,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1831,(R Z7277 u64 64),Z1831,Z1831⟩,Z2751,Z3793⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3854,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z1018 84),Z6024,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u45 Z1880 45),(R Z7551 u64 64),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2805⟩,⟨⟨(R u65 Z221 65),(R (R Z4907 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),Z6214,(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,Z2185,(R u124 Z3081 124)⟩,⟨⟨(R u24 Z363 24),(R (R (R (R Z5008 u12 12) u56 56) u76 76) u120 120),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1412,(R Z6448 u64 64),Z1412,Z1412⟩,(R u109 Z2356 109),Z3317⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5477 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1582 93),Z6676,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2552 113),Z3591⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),Z6074,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1967,(R Z7800 u104 104),Z1967,Z1967⟩,(R u113 Z2934 113)⟩,⟨⟨Z282,(R (R Z4928 u12 12) u76 76),Z282,Z282⟩,⟨Z1317,Z6274,Z1317,Z1317⟩,(R u99 Z2233 99),(R u124 Z3097 124)⟩,⟨⟨(R u65 Z446 65),(R (R Z5041 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1484 93),(R Z6540 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2395 45),Z3353⟩,⟨⟨(R u80 Z757 80),Z5616,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1733 u33 33),(R Z6747 u64 64),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u113 Z2603 113),Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4750 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,Z6118,Z1114,Z1114⟩,Z2045,(R u124 Z2985 124)⟩,⟨⟨Z299,(R (R Z4965 u12 12) u76 76),Z299,Z299⟩,⟨Z1349,(R Z6371 u104 104),Z1349,Z1349⟩,(R u124 Z2280 124),Z3176⟩,⟨⟨(R Z506 u76 76),(R (R Z5144 u56 56) u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1501 29),(R Z6604 u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2461 u16 16) u64 64),Z3451⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5852,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u103 (R u99 Z1797 99) 103),(R Z7009 u104 104),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,(R u84 Z2664 84),Z3756⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4829,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1164,Z6160,Z1164,Z1164⟩,Z2152,(R u124 Z3026 124)⟩,⟨⟨(R u103 Z335 103),(R (R Z4989 u12 12) u76 76),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1376,Z6410,Z1376,Z1376⟩,(R u109 Z2322 109),Z3258⟩,⟨⟨Z555,Z5297,Z555,Z555⟩,⟨(R u93 Z1534 93),Z6638,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2515 113),Z3503⟩,⟨⟨Z936,Z5986,Z936,Z936⟩,⟨Z1835,(R Z7361 u64 64),Z1835,Z1835⟩,(R Z2757 u56 56),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1025 84),Z6034,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 Z1906 109),(R (R Z7611 u64 64) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u103 Z2829 103)⟩,⟨⟨Z256,(R (R Z4912 u12 12) u76 76),Z256,Z256⟩,⟨(R u29 Z1255 29),Z6228,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2189,(R u124 Z3085 124)⟩,⟨⟨Z380,(R (R Z5014 u12 12) u76 76),Z380,Z380⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z6504 u104 104),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,(R u109 Z2360 109),Z3321⟩,⟨⟨(R Z695 u16 16),Z5508,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1592 93),(R Z6688 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2556 113),Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4734 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),Z6082,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1972 u104 104),(R (R Z7816 u64 64) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2952⟩,⟨⟨Z287,(R (R Z4935 u12 12) u76 76),Z287,Z287⟩,⟨Z1327,Z6284,Z1327,Z1327⟩,Z2243,(R u124 Z3101 124)⟩,⟨⟨Z465,(R (R (R (R Z5047 u12 12) u56 56) u76 76) u120 120),Z465,Z465⟩,⟨(R u93 Z1488 93),Z6548,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2411 109),Z3372⟩,⟨⟨(R u80 Z805 80),(R (R Z5668 u56 56) u120 120),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1737 u33 33),(R Z6805 u64 64),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2614 113),Z3696⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4764 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1142 u88 88),Z6132,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R Z2056 u56 56),Z2989⟩,⟨⟨Z314,(R (R Z4969 u12 12) u76 76),Z314,Z314⟩,⟨Z1355,Z6378,Z1355,Z1355⟩,(R u45 Z2297 45),Z3195⟩,⟨⟨(R Z511 u76 76),Z5164,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1505 29),(R Z6612 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2482 u104 104),Z3458⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z5935,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z7127 u64 64),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,(R u49 Z2682 49),Z3762⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4855 u56 56) u120 120),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1192,(R Z6168 u64 64),Z1192,Z1192⟩,Z2165,(R u124 Z3031 124)⟩,⟨⟨(R u103 Z342 103),(R (R Z4993 u12 12) u76 76),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1383,Z6422,Z1383,Z1383⟩,(R u109 Z2326 109),Z3263⟩,⟨⟨(R Z559 u76 76),Z5422,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1554 29),(R Z6650 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2524 49),Z3546⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R Z6000 u104 104),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u99 Z1846 99),(R Z7493 u104 104),(R u99 Z1846 99),(R u99 Z1846 99)⟩,Z2777,Z3816⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R u84 Z1035 84),Z6050,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1925,(R (R Z7711 u64 64) u104 104),Z1925,Z1925⟩,(R u103 Z2833 103)⟩,⟨⟨Z265,(R (R Z4919 u12 12) u76 76),Z265,Z265⟩,⟨(R u93 Z1287 93),Z6252,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2214 u35 35),(R u124 Z3089 124)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5020 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u84 Z1444 84),Z6512,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u109 Z2364 109),Z3328⟩,⟨⟨Z722,(R (R Z5528 u56 56) u120 120),Z722,Z722⟩,⟨Z1606,(R Z6706 u64 64),Z1606,Z1606⟩,Z2575,Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4739 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1096 24),Z6090,(R u24 Z1096 24),(R u24 Z1096 24)⟩,(R Z1976 u104 104),(R Z2970 u60 60)⟩,⟨⟨Z291,(R (R Z4954 u12 12) u76 76),Z291,Z291⟩,⟨Z1336,(R Z6292 u64 64),Z1336,Z1336⟩,(R (R Z2265 u12 12) u60 60),Z3105⟩,⟨⟨(R Z483 u12 12),(R (R Z5056 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1492 93),Z6556,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 (R u103 Z2422 103) 109),Z3385⟩,⟨⟨(R u80 Z812 80),(R (R Z5757 u56 56) u120 120),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1756,(R Z6856 u104 104),Z1756,Z1756⟩,Z2628,Z3719⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4803,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1146,Z6144,Z1146,Z1146⟩,(R u109 Z2116 109),Z2997⟩,⟨⟨(R Z323 u39 39),(R (R (R (R Z4975 u12 12) u56 56) u76 76) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1359,Z6386,Z1359,Z1359⟩,(R u109 Z2314 109),Z3207⟩,⟨⟨Z531,Z5192,Z531,Z531⟩,⟨(R u29 Z1509 29),(R Z6622 u104 104),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2495 49),Z3488⟩,⟨⟨(R u84 Z921 84),Z5960,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z7207 u104 104),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z2731,Z3769⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4885 u56 56) u120 120),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1197 u88 88),Z6184,(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2176,(R u124 Z3035 124)⟩,⟨⟨(R u103 Z346 103),(R (R (R (R Z4998 u12 12) u56 56) u76 76) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1402,Z6430,Z1402,Z1402⟩,(R u45 Z2331 45),(R u124 Z3296 124)⟩,⟨⟨(R Z563 u76 76),Z5438,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1564 29),Z6658,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2528 49),Z3559⟩,⟨⟨(R u84 Z968 84),Z6008,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u99 Z1853 99),(R Z7530 u64 64),(R u99 Z1853 99),(R u99 Z1853 99)⟩,(R Z2781 u120 120),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z980,Z6018,Z980,Z980⟩,⟨(R Z1870 u104 104),(R Z7543 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R Z2786 u120 120)⟩,⟨⟨(R Z189 u76 76),Z4903,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u24 Z1204 24),Z6206,(R u24 Z1204 24),(R u24 Z1204 24)⟩,Z2182,Z3051⟩,⟨⟨Z357,(R (R Z5005 u12 12) u76 76),Z357,Z357⟩,⟨Z1409,Z6440,Z1409,Z1409⟩,(R u45 Z2337 45),Z3306⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5460 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1569 29),Z6668,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2549 113),Z3585⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z6064,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1948,(R (R Z7747 u64 64) u104 104),Z1948,Z1948⟩,(R u113 Z2927 113)⟩,⟨⟨Z276,(R (R Z4925 u12 12) u76 76),Z276,Z276⟩,⟨Z1307,Z6268,Z1307,Z1307⟩,(R u99 Z2229 99),(R u124 Z3094 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z5028 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z6530 u64 64),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u45 Z2385 45),Z3341⟩,⟨⟨(R Z748 u16 16),Z5591,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1654 u88 88),Z6724,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u49 Z2588 49),Z3637⟩⟩,⟨⟨⟨Z88,(R (R Z4745 u12 12) u76 76),Z88,Z88⟩,⟨(R u24 Z1107 24),Z6108,(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R u103 (R u99 Z2022 99) 103),Z2979⟩,⟨⟨Z296,(R (R Z4960 u12 12) u76 76),Z296,Z296⟩,⟨Z1345,Z6362,Z1345,Z1345⟩,(R u124 Z2271 124),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z503,(R (R Z5123 u56 56) u120 120),Z503,Z503⟩,⟨(R u93 Z1497 93),(R Z6566 u64 64),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R Z2458 u16 16) u64 64),Z3424⟩,⟨⟨(R u80 Z823 80),Z5800,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1762 u97 97),(R Z6893 u104 104),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z3733⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4822 u56 56) u120 120),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u24 Z1154 24),Z6154,(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2136,(R Z3022 u60 60)⟩,⟨⟨Z332,(R (R Z4981 u12 12) u76 76),Z332,Z332⟩,⟨Z1368,(R Z6398 u64 64),Z1368,Z1368⟩,(R u109 Z2319 109),(R Z3234 u64 64)⟩,⟨⟨Z550,(R (R Z5273 u56 56) u120 120),Z550,Z550⟩,⟨(R u93 Z1531 93),Z6632,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2508 113),Z3498⟩,⟨⟨Z926,Z5976,Z926,Z926⟩,⟨Z1832,(R Z7312 u104 104),Z1832,Z1832⟩,Z2752,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3855,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1019 84),(R Z6026 u64 64),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R Z1894 u33 33) u39 39),(R Z7587 u64 64),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨(R u65 Z227 65),(R (R Z4909 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),Z6216,(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,Z2186,(R u124 Z3082 124)⟩,⟨⟨(R u24 Z365 24),(R (R Z5010 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1413,Z6494,Z1413,Z1413⟩,(R u109 Z2357 109),Z3318⟩,⟨⟨Z671,Z5493,Z671,Z671⟩,⟨(R u93 Z1583 93),Z6678,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2553 113),Z3595⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3885,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),Z6076,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1968,(R (R Z7802 u64 64) u104 104),Z1968,Z1968⟩,(R u113 Z2939 113)⟩,⟨⟨Z283,(R (R Z4930 u12 12) u76 76),Z283,Z283⟩,⟨Z1321,Z6276,Z1321,Z1321⟩,(R u99 Z2235 99),(R u124 Z3098 124)⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5043 u12 12) u56 56) u76 76) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1485 93),Z6542,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2398 45),Z3355⟩,⟨⟨(R u80 Z758 80),(R (R Z5621 u56 56) u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1734 u33 33),(R Z6763 u64 64),(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R u113 (R u99 Z2604 99) 113),Z3675⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4755,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1128,Z6120,Z1128,Z1128⟩,Z2048,(R u124 Z2986 124)⟩,⟨⟨Z300,(R (R Z4966 u12 12) u76 76),Z300,Z300⟩,⟨Z1350,(R Z6372 u104 104),Z1350,Z1350⟩,(R u124 Z2282 124),(R Z3180 u64 64)⟩,⟨⟨(R Z507 u76 76),(R (R Z5153 u56 56) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1502 29),(R Z6606 u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u80 Z2474 80),Z3452⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z5859 u56 56) u120 120),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u103 (R u99 Z1798 99) 103),(R (R Z7015 u64 64) u104 104),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,(R u124 Z2668 124),Z3758⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4837,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1167,Z6162,Z1167,Z1167⟩,Z2156,(R u124 Z3028 124)⟩,⟨⟨(R u103 Z336 103),(R (R Z4990 u12 12) u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1380,Z6412,Z1380,Z1380⟩,(R u109 Z2323 109),Z3259⟩,⟨⟨Z556,(R (R Z5308 u56 56) u120 120),Z556,Z556⟩,⟨(R u93 Z1535 93),Z6640,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3505⟩,⟨⟨Z953,Z5990,Z953,Z953⟩,⟨Z1836,(R (R Z7376 u64 64) u104 104),Z1836,Z1836⟩,Z2768,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1029 84),Z6038,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7617 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u103 Z2830 103)⟩,⟨⟨Z261,(R (R Z4914 u12 12) u76 76),Z261,Z261⟩,⟨(R Z1278 u17 17),(R Z6232 u64 64),(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2192,(R u124 Z3086 124)⟩,⟨⟨(R u80 Z381 80),(R (R Z5016 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1440,Z6506,Z1440,Z1440⟩,(R u109 Z2361 109),Z3323⟩,⟨⟨(R u80 Z708 80),Z5522,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1593 93),Z6690,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2557 113),Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4736 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),Z6084,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1973 u104 104),(R (R Z7817 u64 64) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2964⟩,⟨⟨Z288,(R (R Z4936 u12 12) u76 76),Z288,Z288⟩,⟨Z1328,Z6288,Z1328,Z1328⟩,Z2244,(R u124 Z3102 124)⟩,⟨⟨Z476,(R (R Z5049 u12 12) u76 76),Z476,Z476⟩,⟨(R u93 Z1489 93),Z6550,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3373⟩,⟨⟨(R u80 Z806 80),(R (R Z5703 u56 56) u120 120),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1749,(R Z6817 u64 64),Z1749,Z1749⟩,(R u113 (R u99 Z2615 99) 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4767,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1143 u88 88),(R Z6138 u104 104),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u45 Z2084 45),Z2990⟩,⟨⟨Z317,(R (R Z4970 u12 12) u76 76),Z317,Z317⟩,⟨Z1356,Z6380,Z1356,Z1356⟩,(R u45 Z2303 45),Z3201⟩,⟨⟨Z512,(R (R Z5174 u56 56) u120 120),Z512,Z512⟩,⟨(R u29 Z1506 29),(R Z6614 u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2490 49),Z3460⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5954,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z7145 u104 104),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,(R u113 Z2708 113),Z3763⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4859,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1193,Z6178,Z1193,Z1193⟩,Z2170,(R u124 Z3032 124)⟩,⟨⟨Z343,(R (R Z4995 u12 12) u76 76),Z343,Z343⟩,⟨Z1394,Z6424,Z1394,Z1394⟩,(R u109 Z2328 109),(R u124 Z3291 124)⟩,⟨⟨(R Z560 u76 76),(R (R Z5427 u56 56) u120 120),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1555 29),(R Z6652 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2525 49),Z3547⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6002,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u99 Z1847 99),(R Z7514 u104 104),(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2778,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1036 84) u88 88),Z6052,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1936,(R Z7717 u64 64),Z1936,Z1936⟩,(R Z2835 u120 120)⟩,⟨⟨Z267,(R (R Z4920 u12 12) u76 76),Z267,Z267⟩,⟨(R u93 Z1292 93),Z6254,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u99 Z2217 99),(R u124 Z3090 124)⟩,⟨⟨Z406,(R (R Z5022 u12 12) u76 76),Z406,Z406⟩,⟨(R u124 Z1446 124),Z6514,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u109 Z2365 109),Z3331⟩,⟨⟨Z724,(R (R Z5547 u56 56) u120 120),Z724,Z724⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6708 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2576 49),Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4740 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1099 24),Z6092,(R u24 Z1099 24),(R u24 Z1099 24)⟩,(R u103 (R u99 Z2015 99) 103),(R u124 Z2973 124)⟩,⟨⟨Z292,(R (R Z4955 u12 12) u76 76),Z292,Z292⟩,⟨Z1341,Z6350,Z1341,Z1341⟩,(R (R Z2266 u12 12) u60 60),(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z491,Z5089,Z491,Z491⟩,⟨(R u93 Z1493 93),Z6558,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 (R u103 Z2423 103) 109),Z3390⟩,⟨⟨(R u80 Z813 80),(R (R Z5770 u56 56) u120 120),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1758,(R (R Z6862 u64 64) u104 104),Z1758,Z1758⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z3726⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4804,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),Z6146,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u109 Z2121 109),Z2999⟩,⟨⟨(R Z326 u39 39),(R (R Z4977 u12 12) u76 76),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1360,Z6388,Z1360,Z1360⟩,(R u109 Z2315 109),Z3208⟩,⟨⟨Z532,(R (R Z5231 u56 56) u120 120),Z532,Z532⟩,⟨(R u29 Z1510 29),(R Z6624 u104 104),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2496 49),Z3489⟩,⟨⟨(R u84 Z922 84),Z5962,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1818,(R Z7247 u64 64),Z1818,Z1818⟩,Z2734,Z3771⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4887,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1198 u88 88),Z6192,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2177,Z3037⟩,⟨⟨Z347,(R (R Z5000 u12 12) u76 76),Z347,Z347⟩,⟨Z1403,Z6432,Z1403,Z1403⟩,(R u45 Z2332 45),(R u124 Z3297 124)⟩,⟨⟨Z564,(R (R Z5439 u56 56) u120 120),Z564,Z564⟩,⟨(R u29 Z1565 29),Z6660,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2529 49),Z3566⟩,⟨⟨(R u84 Z969 84),Z6010,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u99 Z1854 99),(R Z7539 u104 104),(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R Z2782 u120 120),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3850,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z988 u81 81),Z6020,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1871,(R Z7544 u104 104),Z1871,Z1871⟩,Z2787⟩,⟨⟨Z194,(R (R Z4904 u12 12) u76 76),Z194,Z194⟩,⟨(R u24 Z1209 24),Z6210,(R u24 Z1209 24),(R u24 Z1209 24)⟩,Z2183,(R u124 Z3079 124)⟩,⟨⟨(R u24 Z359 24),(R (R Z5006 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1410,Z6444,Z1410,Z1410⟩,(R u45 Z2338 45),(R u124 Z3309 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5464,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1580 93),(R Z6672 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2550 113),Z3586⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z6070 u104 104),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1956,(R Z7753 u64 64),Z1956,Z1956⟩,(R u113 Z2928 113)⟩,⟨⟨Z277,(R (R Z4926 u12 12) u76 76),Z277,Z277⟩,⟨Z1310,Z6270,Z1310,Z1310⟩,(R u99 Z2230 99),(R u124 Z3095 124)⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5038 u12 12) u56 56) u76 76) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z6532 u64 64),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,(R u45 Z2386 45),Z3351⟩,⟨⟨(R u80 Z755 80),(R (R Z5613 u56 56) u120 120),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1712,(R Z6730 u64 64),Z1712,Z1712⟩,(R u49 Z2590 49),Z3639⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z4747 u12 12) u56 56) u76 76) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1108 24),Z6114,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R (R u103 Z2027 103) u104 104),(R u124 Z2983 124)⟩,⟨⟨Z297,(R (R (R (R Z4962 u12 12) u56 56) u76 76) u120 120),Z297,Z297⟩,⟨Z1347,Z6364,Z1347,Z1347⟩,(R u124 Z2274 124),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z504,Z5127,Z504,Z504⟩,⟨(R u93 Z1498 93),(R Z6568 u64 64),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R (R Z2459 u16 16) u64 64),Z3427⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z5801,(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨(R Z1763 u97 97),(R Z6951 u104 104),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u124 Z2662 124),Z3735⟩⟩,⟨⟨⟨Z141,Z4824,Z141,Z141⟩,⟨(R u24 Z1155 24),Z6156,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2150,(R Z3023 u60 60)⟩,⟨⟨(R u103 Z333 103),(R (R Z4982 u12 12) u76 76),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1369,(R Z6400 u64 64),Z1369,Z1369⟩,(R u109 Z2320 109),(R Z3235 u64 64)⟩,⟨⟨Z551,(R (R Z5281 u56 56) u120 120),Z551,Z551⟩,⟨(R u93 Z1532 93),Z6634,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2511 113),Z3500⟩,⟨⟨Z927,Z5978,Z927,Z927⟩,⟨Z1833,(R Z7319 u64 64),Z1833,Z1833⟩,Z2754,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3856,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1023 84),(R Z6028 u64 64),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7596 u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u103 Z2827 103)⟩,⟨⟨Z244,(R (R Z4910 u12 12) u76 76),Z244,Z244⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),Z6218,(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,Z2187,(R u124 Z3083 124)⟩,⟨⟨(R u24 Z369 24),(R (R Z5011 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1414,Z6496,Z1414,Z1414⟩,(R u109 Z2358 109),Z3319⟩,⟨⟨(R Z693 u16 16),(R (R Z5504 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1590 93),Z6680,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2554 113),Z3596⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z6078,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,(R (R Z7807 u64 64) u104 104),Z1969,Z1969⟩,Z2942⟩,⟨⟨Z285,(R (R Z4931 u12 12) u76 76),Z285,Z285⟩,⟨Z1322,Z6278,Z1322,Z1322⟩,Z2238,(R u124 Z3099 124)⟩,⟨⟨Z455,(R (R Z5045 u12 12) u76 76),Z455,Z455⟩,⟨(R u93 Z1486 93),Z6544,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2409 109),Z3357⟩,⟨⟨(R u80 Z759 80),Z5652,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R Z1735 u33 33),(R Z6778 u64 64),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2612 113),Z3691⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4757,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1139,Z6128,Z1139,Z1139⟩,(R (R Z2053 u39 39) u56 56),(R u124 Z2987 124)⟩,⟨⟨Z302,(R (R Z4967 u12 12) u76 76),Z302,Z302⟩,⟨Z1351,Z6374,Z1351,Z1351⟩,(R u124 Z2285 124),(R Z3181 u64 64)⟩,⟨⟨(R Z508 u76 76),Z5158,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1503 29),(R Z6608 u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u80 Z2477 80),Z3454⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z5879,(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u99 Z1799 99),(R Z7087 u104 104),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R u124 (R u84 Z2669 84) 124),Z3759⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4849,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1186,Z6164,Z1186,Z1186⟩,Z2158,(R u124 Z3029 124)⟩,⟨⟨Z340,(R (R Z4991 u12 12) u76 76),Z340,Z340⟩,⟨Z1381,(R Z6418 u104 104),Z1381,Z1381⟩,(R u109 Z2324 109),Z3260⟩,⟨⟨Z557,Z5419,Z557,Z557⟩,⟨(R u93 Z1536 93),Z6644,(R u93 Z1536 93),(R u93 Z1536 93)⟩,Z2522,Z3506⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z5992,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1837,(R Z7382 u64 64),Z1837,Z1837⟩,Z2769,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1030 84),Z6046,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7696 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2831⟩,⟨⟨Z262,(R (R Z4915 u12 12) u76 76),Z262,Z262⟩,⟨(R u93 Z1281 93),Z6242,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2199,(R u124 Z3087 124)⟩,⟨⟨(R u80 Z384 80),(R (R (R (R Z5017 u12 12) u56 56) u76 76) u120 120),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u84 Z1441 84),Z6508,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2362 109),Z3324⟩,⟨⟨(R u80 Z710 80),Z5523,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1594 93),Z6694,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2558 113),Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4737 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1091 u81 81),Z6086,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1974 u104 104),(R Z7829 u64 64),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2965⟩,⟨⟨Z289,(R (R Z4952 u12 12) u76 76),Z289,Z289⟩,⟨Z1330,(R Z6290 u64 64),Z1330,Z1330⟩,Z2247,(R u124 Z3103 124)⟩,⟨⟨Z478,(R (R (R (R Z5052 u12 12) u56 56) u76 76) u120 120),Z478,Z478⟩,⟨(R u93 Z1490 93),Z6552,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2420 109),Z3375⟩,⟨⟨(R u80 Z807 80),(R (R Z5713 u56 56) u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1751,(R Z6838 u64 64),Z1751,Z1751⟩,(R u113 Z2616 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1144 u88 88),(R Z6140 u104 104),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u109 Z2110 109),Z2991⟩,⟨⟨Z321,(R (R Z4972 u12 12) u76 76),Z321,Z321⟩,⟨Z1357,Z6382,Z1357,Z1357⟩,(R u45 Z2312 45),Z3205⟩,⟨⟨Z524,Z5176,Z524,Z524⟩,⟨(R u29 Z1507 29),(R Z6616 u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2491 49),Z3462⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5956,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z7151 u64 64) u104 104),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,(R u113 Z2713 113),Z3764⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4864 u56 56) u120 120),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1195 u88 88),Z6180,(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2171,(R u124 Z3033 124)⟩,⟨⟨(R u103 Z344 103),(R (R Z4996 u12 12) u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1395,Z6426,Z1395,Z1395⟩,Z2329,Z3293⟩,⟨⟨(R Z561 u76 76),Z5433,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1556 29),Z6654,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2526 49),Z3550⟩,⟨⟨(R Z962 u17 17),Z6004,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u99 Z1848 99),(R Z7521 u64 64),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2779,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z6058,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1937,(R Z7726 u64 64),Z1937,Z1937⟩,(R u49 Z2895 49)⟩,⟨⟨Z268,(R (R Z4922 u12 12) u76 76),Z268,Z268⟩,⟨(R u93 Z1293 93),Z6256,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u99 Z2220 99),(R u124 Z3091 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z5023 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6520,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,Z2381,Z3333⟩,⟨⟨Z742,(R (R Z5555 u56 56) u120 120),Z742,Z742⟩,⟨(R u80 Z1642 80),(R Z6712 u64 64),(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u49 Z2577 49),Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4741 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1102,Z6094,Z1102,Z1102⟩,(R u103 (R u99 Z2016 99) 103),(R u124 Z2975 124)⟩,⟨⟨Z293,(R (R Z4956 u12 12) u76 76),Z293,Z293⟩,⟨Z1342,Z6352,Z1342,Z1342⟩,(R (R Z2268 u12 12) u60 60),(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z492,Z5093,Z492,Z492⟩,⟨(R u93 Z1494 93),Z6560,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2424 109),Z3413⟩,⟨⟨(R u80 Z817 80),(R (R Z5784 u56 56) u120 120),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R Z1759 u97 97),(R Z6868 u64 64),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R (R Z2651 u20 20) u56 56),Z3729⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4809 u56 56) u120 120),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1148,Z6148,Z1148,Z1148⟩,(R u109 Z2122 109),Z3011⟩,⟨⟨Z328,(R (R Z4978 u12 12) u76 76),Z328,Z328⟩,⟨Z1363,Z6390,Z1363,Z1363⟩,(R u109 Z2316 109),Z3209⟩,⟨⟨(R Z533 u12 12),Z5237,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1527 93),(R (R Z6626 u64 64) u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3491⟩,⟨⟨(R u84 Z923 84),Z5966,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1829,(R Z7265 u104 104),Z1829,Z1829⟩,Z2742,Z3773⟩⟩,⟨⟨⟨Z180,Z4888,Z180,Z180⟩,⟨(R Z1199 u88 88),Z6194,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2178,Z3038⟩,⟨⟨Z353,(R (R Z5001 u12 12) u76 76),Z353,Z353⟩,⟨Z1406,Z6434,Z1406,Z1406⟩,(R u45 Z2333 45),Z3300⟩,⟨⟨Z618,Z5441,Z618,Z618⟩,⟨(R u29 Z1566 29),Z6662,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2530 49),Z3575⟩,⟨⟨(R u84 Z970 84),Z6012,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1858,(R Z7540 u104 104),Z1858,Z1858⟩,(R Z2783 u120 120),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3852,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1017 84),Z6022,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u45 Z1879 45),(R (R Z7545 u64 64) u104 104),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2802⟩,⟨⟨(R u1 Z195 1),(R (R Z4906 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1215 24),Z6212,(R u24 Z1215 24),(R u24 Z1215 24)⟩,Z2184,(R u124 Z3080 124)⟩,⟨⟨Z360,(R (R Z5007 u12 12) u76 76),Z360,Z360⟩,⟨Z1411,(R Z6446 u64 64),Z1411,Z1411⟩,(R u45 Z2339 45),(R Z3314 u120 120)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5469 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1581 93),Z6674,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2551 113),Z3589⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,(R Z6072 u104 104),Z1042,Z1042⟩,⟨Z1957,(R Z7767 u64 64),Z1957,Z1957⟩,(R u113 Z2933 113)⟩,⟨⟨Z281,(R (R Z4927 u12 12) u76 76),Z281,Z281⟩,⟨Z1311,Z6272,Z1311,Z1311⟩,(R u99 Z2232 99),(R u124 Z3096 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z5040 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1483 29),(R Z6538 u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2394 45),Z3352⟩,⟨⟨(R u80 Z756 80),Z5615,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1723,(R Z6740 u104 104),Z1723,Z1723⟩,(R u113 Z2602 113),Z3641⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4749 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1111 24),Z6116,(R u24 Z1111 24),(R u24 Z1111 24)⟩,Z2041,(R u124 Z2984 124)⟩,⟨⟨Z298,(R (R Z4964 u12 12) u76 76),Z298,Z298⟩,⟨Z1348,(R Z6370 u104 104),Z1348,Z1348⟩,(R u124 Z2276 124),Z3158⟩,⟨⟨Z505,Z5136,Z505,Z505⟩,⟨(R u93 Z1499 93),(R Z6602 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R Z2460 u16 16) u64 64),Z3430⟩,⟨⟨(R u80 (R Z825 u76 76) 80),(R (R Z5812 u56 56) u120 120),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z6991 u64 64),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,(R u124 (R u84 Z2663 84) 124),Z3737⟩⟩,⟨⟨⟨Z148,Z4827,Z148,Z148⟩,⟨(R u24 Z1158 24),Z6158,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2151,(R Z3024 u60 60)⟩,⟨⟨Z334,(R (R (R (R Z4987 u12 12) u56 56) u76 76) u120 120),Z334,Z334⟩,⟨Z1370,Z6408,Z1370,Z1370⟩,(R u109 Z2321 109),Z3242⟩,⟨⟨Z554,(R (R Z5294 u56 56) u120 120),Z554,Z554⟩,⟨(R u93 Z1533 93),Z6636,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2512 113),Z3501⟩,⟨⟨(R Z934 u81 81),Z5980,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1834,(R Z7352 u64 64),Z1834,Z1834⟩,(R Z2755 u56 56),Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3857,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1024 84),Z6030,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 Z1905 109),(R Z7605 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2828⟩,⟨⟨Z247,(R (R Z4911 u12 12) u76 76),Z247,Z247⟩,⟨Z1254,Z6224,Z1254,Z1254⟩,Z2188,(R u124 Z3084 124)⟩,⟨⟨(R u24 Z372 24),(R (R Z5012 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z6502 u104 104),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,(R u109 Z2359 109),Z3320⟩,⟨⟨(R Z694 u16 16),(R (R Z5505 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1591 93),Z6682,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2555 113),Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4733 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),Z6080,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1971 u104 104),(R (R Z7814 u64 64) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2946⟩,⟨⟨Z286,(R (R (R (R Z4933 u12 12) u56 56) u76 76) u120 120),Z286,Z286⟩,⟨Z1323,Z6280,Z1323,Z1323⟩,Z2242,(R u124 Z3100 124)⟩,⟨⟨Z459,(R (R Z5046 u12 12) u76 76),Z459,Z459⟩,⟨(R u93 Z1487 93),Z6546,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 (R u103 Z2410 103) 109),Z3359⟩,⟨⟨Z776,Z5666,Z776,Z776⟩,⟨(R Z1736 u33 33),(R Z6798 u104 104),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u113 (R u99 Z2613 99) 113),Z3694⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4758,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1140,Z6130,Z1140,Z1140⟩,(R (R Z2055 u39 39) u56 56),(R u124 Z2988 124)⟩,⟨⟨Z308,(R (R Z4968 u12 12) u76 76),Z308,Z308⟩,⟨Z1354,Z6376,Z1354,Z1354⟩,(R Z2290 u76 76),(R Z3182 u64 64)⟩,⟨⟨(R Z509 u76 76),Z5163,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1504 29),(R Z6610 u104 104),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u80 Z2480 80),Z3456⟩,⟨⟨Z883,Z5926,Z883,Z883⟩,⟨(R u99 Z1800 99),(R Z7099 u104 104),(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R u124 (R u84 Z2674 84) 124),Z3760⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4852,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1187,(R Z6165 u64 64),Z1187,Z1187⟩,Z2159,(R u124 Z3030 124)⟩,⟨⟨(R u103 Z341 103),(R (R Z4992 u12 12) u76 76),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1382,(R Z6420 u104 104),Z1382,Z1382⟩,(R u109 Z2325 109),Z3261⟩,⟨⟨Z558,Z5421,Z558,Z558⟩,⟨Z1553,Z6648,Z1553,Z1553⟩,(R u49 Z2523 49),Z3545⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R Z5998 u104 104),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1838,(R Z7396 u64 64),Z1838,Z1838⟩,Z2770,Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3873,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u84 Z1031 84),Z6048,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1924,(R Z7705 u104 104),Z1924,Z1924⟩,(R u103 Z2832 103)⟩,⟨⟨Z263,(R (R (R (R Z4917 u12 12) u56 56) u76 76) u120 120),Z263,Z263⟩,⟨(R u93 Z1286 93),Z6244,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2210 u35 35),(R u124 Z3088 124)⟩,⟨⟨(R u80 Z390 80),(R (R Z5019 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u124 Z1443 124),Z6510,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2363 109),Z3325⟩,⟨⟨(R u80 Z712 80),Z5526,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1595 93),(R Z6700 u64 64),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2574,Z3618⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4738 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1095,Z6088,Z1095,Z1095⟩,⟨Z1975,(R Z7831 u64 64),Z1975,Z1975⟩,(R Z2967 u60 60)⟩,⟨⟨Z290,(R (R Z4953 u12 12) u76 76),Z290,Z290⟩,⟨Z1335,(R Z6291 u64 64),Z1335,Z1335⟩,Z2253,(R u124 Z3104 124)⟩,⟨⟨(R Z481 u12 12),(R (R (R (R Z5053 u12 12) u56 56) u76 76) u120 120),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1491 93),Z6554,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2421 109),Z3382⟩,⟨⟨(R u80 Z811 80),(R (R Z5739 u56 56) u120 120),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1755,(R Z6847 u64 64),Z1755,Z1755⟩,(R u113 (R u99 Z2617 99) 113),Z3715⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4800,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1145 u88 88),Z6142,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u109 Z2115 109),Z2992⟩,⟨⟨(R Z322 u39 39),(R (R Z4973 u12 12) u76 76),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1358,Z6384,Z1358,Z1358⟩,(R u109 Z2313 109),Z3206⟩,⟨⟨Z525,Z5177,Z525,Z525⟩,⟨(R u29 Z1508 29),(R Z6620 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2492 49),Z3465⟩,⟨⟨(R u84 Z920 84),Z5958,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u99 Z1811 99),(R Z7157 u64 64),(R u99 Z1811 99),(R u99 Z1811 99)⟩,(R u113 Z2714 113),Z3767⟩⟩,⟨⟨⟨Z174,(R (R Z4872 u56 56) u120 120),Z174,Z174⟩,⟨(R Z1196 u88 88),Z6182,(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2175,(R u124 Z3034 124)⟩,⟨⟨(R u103 Z345 103),(R (R Z4997 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1400,Z6428,Z1400,Z1400⟩,(R u45 Z2330 45),Z3294⟩,⟨⟨(R Z562 u76 76),Z5434,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1557 29),Z6656,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2527 49),Z3555⟩,⟨⟨(R u84 Z967 84),Z6006,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u99 Z1852 99),(R Z7523 u104 104),(R u99 Z1852 99),(R u99 Z1852 99)⟩,Z2780,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1038 84) u88 88),Z6060,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1940,(R Z7729 u64 64),Z1940,Z1940⟩,(R u49 Z2902 49)⟩,⟨⟨Z270,(R (R Z4923 u12 12) u76 76),Z270,Z270⟩,⟨(R u93 Z1299 93),(R Z6262 u104 104),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u99 Z2223 99),(R u124 Z3092 124)⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5025 u12 12) u56 56) u76 76) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1450 84),Z6524,(R u84 Z1450 84),(R u84 Z1450 84)⟩,Z2382,Z3337⟩,⟨⟨(R Z746 u16 16),(R (R Z5568 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u80 Z1648 80),Z6713,(R u80 Z1648 80),(R u80 Z1648 80)⟩,(R u49 Z2579 49),Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4742 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R Z6100 u64 64),Z1105,Z1105⟩,(R u103 (R u99 Z2020 99) 103),(R u124 Z2976 124)⟩,⟨⟨Z294,(R (R Z4957 u12 12) u76 76),Z294,Z294⟩,⟨Z1343,Z6358,Z1343,Z1343⟩,Z2269,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z495,(R (R Z5098 u56 56) u120 120),Z495,Z495⟩,⟨(R u93 Z1495 93),Z6562,(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2435,Z3417⟩,⟨⟨(R u80 Z818 80),(R (R Z5785 u56 56) u120 120),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R Z1760 u97 97),(R Z6880 u64 64),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R (R Z2652 u20 20) u60 60),Z3730⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4811,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1151 24),Z6150,(R u24 Z1151 24),(R u24 Z1151 24)⟩,(R u109 Z2128 109),Z3016⟩,⟨⟨Z329,(R (R Z4979 u12 12) u76 76),Z329,Z329⟩,⟨Z1364,Z6392,Z1364,Z1364⟩,(R u109 Z2317 109),Z3211⟩,⟨⟨(R Z536 u12 12),(R (R Z5243 u56 56) u120 120),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1528 93),(R (R Z6628 u64 64) u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2506 113),Z3495⟩,⟨⟨(R u84 Z924 84),Z5968,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1830,(R (R Z7271 u64 64) u104 104),Z1830,Z1830⟩,Z2743,Z3774⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4890 u56 56) u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1200,Z6196,Z1200,Z1200⟩,Z2179,Z3042⟩,⟨⟨Z354,(R (R Z5002 u12 12) u76 76),Z354,Z354⟩,⟨Z1407,Z6436,Z1407,Z1407⟩,(R u45 Z2335 45),(R u124 Z3302 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5448,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1567 29),Z6664,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2531 49),Z3581⟩,⟨⟨(R u84 Z971 84),Z6014,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1859,(R Z7541 u104 104),Z1859,Z1859⟩,(R Z2784 u120 120),Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26366 ok26366)
