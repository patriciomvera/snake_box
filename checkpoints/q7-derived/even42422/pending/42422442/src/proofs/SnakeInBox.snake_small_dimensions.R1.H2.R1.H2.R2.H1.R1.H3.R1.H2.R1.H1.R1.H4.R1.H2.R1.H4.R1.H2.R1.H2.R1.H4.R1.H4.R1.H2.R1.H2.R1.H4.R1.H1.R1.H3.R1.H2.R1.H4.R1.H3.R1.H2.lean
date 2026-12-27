import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s18355 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918829989951537198) (lf 57349) (lf 57349)) (node (lf 16308953267) (lf 7969930265536739541004) (lf 16308953267) (lf 16308953267)) (lf 876611) (lf 3244399)) (node (node (lf 909820592747806859) (lf 918844280784126024) (lf 909820592747806859) (lf 909820592747806859)) (lf 2056383) (lf 15638012073) (lf 107213927465004)) (node (node (lf 1564823) (lf 1130504671472320532) (lf 1564823) (lf 1564823)) (lf 44535120437257) (lf 16577781943) (lf 112163273293900)) (node (node (lf 128104447402149) (lf 138004547862598) (lf 128104447402149) (lf 128104447402149)) (lf 48933972254741) (lf 3162407) (lf 783720897457799212))) (node (node (node (lf 872488965) (lf 963869282075672628) (lf 872488965) (lf 872488965)) (node (lf 6936804533563976614036) (lf 936838887815823396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 7315693605) (lf 3441021)) (node (node (lf 1006739465) (lf 117656066457686) (lf 1006739465) (lf 1006739465)) (lf 4362592311) (lf 15906480301) (lf 107214463828020)) (node (node (lf 95119098552453) (lf 1130522263792844822) (lf 95119098552453) (lf 95119098552453)) (lf 1044953874766045380) (lf 16443580633) (lf 8456732739)) (node (node (lf 15772000427) (lf 1130534363923857512) (lf 15772000427) (lf 15772000427)) (lf 103367511432038939215151126) (lf 3506497) (lf 819749696624312364))) (node (node (node (lf 13221666949) (lf 100062001102902) (lf 13221666949) (lf 13221666949)) (node (lf 135801968320663) (lf 1044942872669372484) (lf 135801968320663) (lf 135801968320663)) (lf 7986815079) (lf 107213658521640)) (node (node (lf 12147925125) (lf 1130517864806744072) (lf 12147925125) (lf 12147925125)) (lf 1663171) (lf 1941737) (lf 107214598553654)) (node (node (lf 127005875314855) (lf 1130504672680280102) (lf 127005875314855) (lf 127005875314855)) (lf 59928820162573) (lf 14020088513050675347548) (lf 783718702461075496)) (node (node (lf 1062944631225090188) (lf 6789140484234552836104) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14564376776) (lf 3490125) (lf 94564443127852))) (node (node (node (lf 11208417415) (lf 109959619084352) (lf 11208417415) (lf 11208417415)) (lf 12416639157) (lf 1908841) (lf 810742501865848876)) (node (node (lf 3825377289) (lf 1130534357749841932) (lf 3825377289) (lf 3825377289)) (lf 12027736542807803314182) (lf 64328208916533) (lf 13087244352)) (node (node (lf 7046766631) (lf 1130534360702631992) (lf 7046766631) (lf 7046766631)) (lf 13960298638) (lf 3449251) (lf 92367298756648)) (node (node (lf 1071961176664260750) (lf 936823494653034504) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 8389402717) (lf 3162467) (lf 819750798014988334)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963865986091106350) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31339638464533) (lf 8560172033800502018062) (lf 31339638464533) (lf 31339638464533)) (lf 1990887) (lf 3195253)) (node (node (lf 13758472331) (lf 963880279742267464) (lf 13758472331) (lf 13758472331)) (lf 1126004373065187498) (lf 16040943787) (lf 95668450885678)) (node (node (lf 319523) (lf 1130522263658627092) (lf 319523) (lf 319523)) (lf 57730333810761) (lf 16577896681) (lf 8322187331)) (node (node (lf 128105521160357) (lf 1130522267685158992) (lf 128105521160357) (lf 128105521160357)) (lf 102762089264516544363790356) (lf 3359031) (lf 7895990184446622285868))) (node (node (node (lf 2483134469) (lf 7896107282434980642868) (lf 2483134469) (lf 2483134469)) (node (lf 9002857884217955877012) (lf 8781587017975575740452) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15906709733) (lf 3359103)) (node (node (lf 106505) (lf 138001863180315) (lf 106505) (lf 106505)) (lf 8523341879) (lf 69826438291503) (lf 98962489499700)) (node (node (lf 125906229502117) (lf 1130537656955863062) (lf 125906229502117) (lf 125906229502117)) (lf 1044953874766045320) (lf 1908921) (lf 6715389554328785485864)) (node (node (lf 8633859947400709554314) (lf 1130537662727225452) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 135254427492502) (lf 3195205) (lf 918828887084367916))) (node (node (node (lf 2617319431) (lf 900819989488533558) (lf 2617319431) (lf 2617319431)) (node (lf 9076626847213796245654) (lf 1044953867785797702) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7449927751) (lf 92369916166184)) (node (node (lf 5838921751) (lf 1130534357481406472) (lf 5838921751) (lf 5838921751)) (lf 97926681115943860034904130) (lf 130857723298000) (lf 112161125400640)) (node (node (lf 6715398561535624495238) (lf 1130522264866586662) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 100344827939109294114947084) (lf 69826975227999) (lf 7527082322370501181480)) (node (node (lf 1433647) (lf 6789149491433807593480) (lf 1433647) (lf 1433647)) (lf 778323) (lf 3424599) (lf 94566456492076))) (node (node (node (lf 598025) (lf 112158508154944) (lf 598025) (lf 598025)) (lf 499739) (lf 13282128667113555558440) (lf 94568939257900)) (node (node (lf 1261056275651919880) (lf 1130494775464869902) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 44535120453701) (lf 16443662517) (lf 918844286085726280)) (node (node (lf 3825541157) (lf 138001863196740) (lf 3825541157) (lf 3825541157)) (lf 1712209) (lf 3326223) (lf 7896107275837910876200)) (node (node (lf 385069) (lf 1071931485487415304) (lf 385069) (lf 385069)) (lf 6510338135) (lf 3309923) (lf 95663149285422)))) (node (node (node (node (lf 1597573) (lf 95665968349230) (lf 1597573) (lf 1597573)) (node (lf 93091568025198314593337364) (lf 7674584207470803320854) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 8929278100447367282850) (lf 3277175)) (node (node (lf 918828891447050372) (lf 109959619510344) (lf 918828891447050372) (lf 918828891447050372)) (lf 8389140541) (lf 68726792478765) (lf 107214061436974)) (node (node (lf 1368227) (lf 1130537656821645332) (lf 1368227) (lf 1368227)) (lf 99135164195684672269221896) (lf 2023641) (lf 117656066375747)) (node (node (lf 1044936279962468516) (lf 1130537660848177232) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 102762974726248130400518164) (lf 3359035) (lf 6715425585324827770924))) (node (node (node (lf 4630814725) (lf 918833288352202804) (lf 4630814725) (lf 4630814725)) (node (lf 31339772698647) (lf 8560118003799113007142) (lf 31339772698647) (lf 31339772698647)) (lf 15906676933) (lf 3539327)) (node (node (lf 1225023080049508360) (lf 1130484879457419272) (lf 1225023080049508360) (lf 1225023080049508360)) (lf 1564847) (lf 1958119) (lf 98964502765620)) (node (node (lf 8412526040113556504708) (lf 1130511269615927332) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15772262603) (lf 2056315) (lf 774711501327269928)) (node (node (lf 7315234829) (lf 5460875831733246869512) (lf 7315234829) (lf 7315234829)) (lf 5973401685) (lf 3162439) (lf 94566322012204))) (node (node (node (lf 2617434119) (lf 100062001266742) (lf 2617434119) (lf 2617434119)) (lf 3825655861) (lf 6912794663) (lf 963877533915988008)) (node (node (lf 14429642887) (lf 1130493675819008012) (lf 14429642887) (lf 14429642887)) (lf 125907571875973) (lf 9224480056519836713138) (lf 13086916672)) (node (node (lf 8486322024707295297670) (lf 1130537658029604902) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 130305886822541) (lf 14093884496544365527102) (lf 7527091329569755938856)) (node (node (lf 7449468967) (lf 828737102924939272) (lf 7449468967) (lf 7449468967)) (lf 1810635) (lf 3318163) (lf 7527082325669036064814))) (node (node (node (lf 900812293645844612) (lf 8322187328) (lf 900812293645844612) (lf 900812293645844612)) (lf 1007679) (lf 15638257865) (lf 94568939421740)) (node (node (lf 221203) (lf 1130522263255973902) (lf 221203) (lf 221203)) (lf 48933703852103) (lf 69826975260759) (lf 109964250021960)) (node (node (lf 57728185999397) (lf 1130533261996294212) (lf 57728185999397) (lf 57728185999397)) (lf 1712333) (lf 3375385) (lf 918826688598081576)) (node (node (lf 532525) (lf 8707908112678497615880) (lf 532525) (lf 532525)) (lf 12986944728738600517712) (lf 3309929) (lf 95665967857710)))) (node (node (node (node (lf 1597575) (lf 819754094670823476) (lf 1597575) (lf 1597575)) (node (lf 101716973625493) (lf 8560036937906308562980) (lf 101716973625493) (lf 101716973625493)) (lf 7047258181) (lf 3187075)) (node (node (lf 1171595) (lf 112158642765900) (lf 1171595) (lf 1171595)) (lf 12685058221) (lf 15906726093) (lf 95665967882286)) (node (node (lf 88255274378863047984037892) (lf 1130504671606538262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 128107668906181) (lf 16577667257) (lf 13087244384)) (node (node (lf 1044936279962452104) (lf 1130534362850115672) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 65427317907527) (lf 3350935) (lf 810742499248603180))) (node (node (node (lf 13221568645) (lf 98964368785460) (lf 13221568645) (lf 13221568645)) (node (lf 93694038668630720082395158) (lf 8560172056890246201400) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15369543845) (lf 878297596123529256)) (node (node (lf 945853788350218387) (lf 1130504670667014152) (lf 945853788350218387) (lf 945853788350218387)) (lf 581699) (lf 1958125) (lf 963870381587324982)) (node (node (lf 100617059377319) (lf 1130533259848810532) (lf 100617059377319) (lf 100617059377319)) (lf 15772246155) (lf 2056435) (lf 783718698434543656)) (node (node (lf 130303739076749) (lf 7674485120582419595272) (lf 130303739076749) (lf 130303739076749)) (lf 6510288981) (lf 3342663) (lf 900814491796176940))) (node (node (node (lf 10134560903) (lf 109956800512064) (lf 10134560903) (lf 10134560903)) (lf 4362543157) (lf 16577847527) (lf 92367432777763)) (node (node (lf 3825393685) (lf 137998105100300) (lf 3825393685) (lf 3825393685)) (lf 8412634141899923931268) (lf 64329148440629) (lf 13087014976)) (node (node (lf 22542605918217) (lf 1130517868027969592) (lf 22542605918217) (lf 22542605918217)) (lf 8707854107422429315212) (lf 3293443) (lf 918826688061112360)) (node (node (lf 131403384938639) (lf 7969876220142187741192) (lf 131403384938639) (lf 131403384938639)) (lf 2056395) (lf 3473761) (lf 810743598760230958))) (node (node (node (lf 9597722763) (lf 117656200593472) (lf 9597722763) (lf 9597722763)) (lf 1548459) (lf 15638241449) (lf 94568939749420)) (node (node (lf 1810581) (lf 1130538755930636302) (lf 1810581) (lf 1810581)) (lf 48933166964745) (lf 13798700558169410289718) (lf 112163272949836)) (node (node (lf 7046766601) (lf 138002668585030) (lf 7046766601) (lf 7046766601)) (lf 16309215443) (lf 3178789) (lf 92367433236520)) (node (node (lf 12282405043) (lf 6789041407241773760524) (lf 12282405043) (lf 12282405043)) (lf 1585320401323098192) (lf 3244397) (lf 918829987132964910))))) (node (node (node (node (node (lf 286725) (lf 95663954755630) (lf 286725) (lf 286725)) (node (lf 16308920467) (lf 7674584203072756809742) (lf 16308920467) (lf 16308920467)) (lf 942147) (lf 3285391)) (node (node (lf 1155085) (lf 918844283602698312) (lf 1155085) (lf 1155085)) (lf 1466539) (lf 7449976939) (lf 810743593928343587)) (node (node (lf 1564815) (lf 1130511268542185492) (lf 1564815) (lf 1564815)) (lf 57730333745221) (lf 16577650871) (lf 117653516222531)) (node (node (lf 101716168335497) (lf 138004682096710) (lf 101716168335497) (lf 101716168335497)) (lf 64327672045637) (lf 3309863) (lf 7379481350381815316524))) (node (node (node (lf 2483101701) (lf 98962489475124) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424759972) (lf 7969930278730879074340) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 7852564549) (lf 3473789)) (node (node (lf 122893) (lf 8456732768) (lf 122893) (lf 122893)) (lf 4362592303) (lf 1067481769849749676) (lf 918833285130780707)) (node (node (lf 99517145063557) (lf 1130531059885998102) (lf 99517145063557) (lf 99517145063557)) (lf 972891882211803272) (lf 16443580601) (lf 13087260796)) (node (node (lf 11745452171) (lf 1130537662458789992) (lf 11745452171) (lf 11745452171)) (lf 135804250415255) (lf 3522881) (lf 819749698503360556))) (node (node (node (lf 13221798021) (lf 100063880151094) (lf 13221798021) (lf 13221798021)) (node (lf 7010591510958326464662) (lf 7969930296323065118788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047274567) (lf 900812289282998307)) (node (node (lf 98966046916740) (lf 1130522262853320712) (lf 98966046916740) (lf 98966046916740)) (lf 1728707) (lf 15906709713) (lf 109955995164736)) (node (node (lf 100617059360903) (lf 1130511269750145062) (lf 100617059360903) (lf 100617059360903)) (lf 59928551661581) (lf 14020088513050675347516) (lf 783718702595293224)) (node (node (lf 1062952877763674252) (lf 7674584199774221926408) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 778333) (lf 3391829) (lf 94566322176044))) (node (node (node (lf 747680011046158471) (lf 112155823800384) (lf 747680011046158471) (lf 747680011046158471)) (lf 12416639145) (lf 1621353597059760200) (lf 878300894926897196)) (node (node (lf 5972860937) (lf 1130537656284774412) (lf 5972860937) (lf 5972860937)) (lf 98531217821732469624815622) (lf 13724936101522781798484) (lf 10939777088)) (node (node (lf 31338833174537) (lf 1130537659237564472) (lf 31338833174537) (lf 31338833174537)) (lf 130855844003982) (lf 3547567) (lf 92367432974376)) (node (node (lf 1071961176664227982) (lf 972852292208869384) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8389369941) (lf 3195235) (lf 819750798149206062)))) (node (node (node (node (lf 1106053) (lf 963865986225324078) (lf 1106053) (lf 1106053)) (node (lf 64325255864357) (lf 1044913185855422478) (lf 64325255864357) (lf 64325255864357)) (lf 1892547) (lf 3309941)) (node (node (lf 11610988677) (lf 963880279876485192) (lf 11610988677) (lf 11610988677)) (lf 1548349) (lf 9224444023324234301610) (lf 107214061174830)) (node (node (lf 352291) (lf 1130531059751780372) (lf 352291) (lf 352291)) (lf 48933703852041) (lf 16577896665) (lf 13087244372)) (node (node (lf 128104447385737) (lf 1130531063778312272) (lf 128104447385737) (lf 128104447385737)) (lf 102762974726248130400632852) (lf 3408183) (lf 783720899605282860))) (node (node (node (lf 4630618117) (lf 900818887963639860) (lf 4630618117) (lf 4630618117)) (node (lf 9002857885867424645268) (lf 9002947946860493013028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15638241477) (lf 3383707)) (node (node (lf 5435924489) (lf 138004279394331) (lf 5435924489) (lf 5435924489)) (lf 8523341871) (lf 1648378493627318318) (lf 107214464090164)) (node (node (lf 6641602578041397330052) (lf 1130538756467507222) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7181279307) (lf 1777849) (lf 774711499179786280)) (node (node (lf 1417261) (lf 5239505895649074839560) (lf 1417261) (lf 1417261)) (lf 135254360342678) (lf 3227973) (lf 94563637657644))) (node (node (node (lf 4764803079) (lf 918834385179476022) (lf 4764803079) (lf 4764803079)) (node (lf 9076653869361651826838) (lf 8560262142076933308496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449927719) (lf 92364614426664)) (node (node (lf 12282159251) (lf 1130537656016338952) (lf 12282159251) (lf 12282159251)) (lf 97926681079912863791333380) (lf 7986913395) (lf 112163272884288)) (node (node (lf 8486322024707362447522) (lf 1130531060959739942) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 114912724082829) (lf 69826975227967) (lf 810740300225347624)) (node (node (lf 3154468903) (lf 7969741112153366380552) (lf 3154468903) (lf 3154468903)) (lf 778315) (lf 3490135) (lf 94566456721452))) (node (node (node (lf 92368171745412) (lf 112158642372672) (lf 92368171745412) (lf 92368171745412)) (lf 1007677) (lf 1621353597059530792) (lf 107213926957100)) (node (node (lf 1261056277933637652) (lf 1130504671069667342) (lf 1261056277933637652) (lf 1261056277933637652)) (lf 48933166964805) (lf 16443547829) (lf 109956800512067)) (node (node (lf 2751766537) (lf 1130517868833275972) (lf 2751766537) (lf 2751766537)) (lf 6510223437) (lf 3457297) (lf 900812290893873192)) (node (node (lf 385065) (lf 7969930263337716285448) (lf 385065) (lf 385065)) (lf 8523620447) (lf 3178857) (lf 963865983540789294)))) (node (node (node (node (lf 1138823) (lf 819754092523339828) (lf 1138823) (lf 1138823)) (node (lf 101716973740197) (lf 6789149506826970382372) (lf 101716973740197) (lf 101716973740197)) (lf 1876069) (lf 3309943)) (node (node (lf 1171471) (lf 112156629172300) (lf 1171471) (lf 1171471)) (lf 8389107765) (lf 68726792429645) (lf 95668451377198)) (node (node (lf 1400995) (lf 1130538756333289492) (lf 1400995) (lf 1400995)) (lf 99135754527527676485861384) (lf 2023609) (lf 117660831416406)) (node (node (lf 1044928033423917192) (lf 1130538760359821392) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1761367) (lf 3506491) (lf 810742495222071340))) (node (node (node (lf 9463472261) (lf 918833288486420532) (lf 9463472261) (lf 9463472261)) (node (lf 65424767508519) (lf 936839987327451174) (lf 65424767508519) (lf 65424767508519)) (lf 15906676901) (lf 774711505823563816)) (node (node (lf 82814444134824463330082835) (lf 1130485978969063432) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4362575929) (lf 16040911023) (lf 100059853537315)) (node (node (lf 1368103) (lf 137999715713060) (lf 1368103) (lf 1368103)) (lf 13758980235) (lf 1024123) (lf 774711503340535848)) (node (node (lf 59926403915789) (lf 6789041405042750504968) (lf 59926403915789) (lf 59926403915789)) (lf 53332287348809) (lf 3211591) (lf 94566456229932))) (node (node (node (lf 4764917767) (lf 100063880413238) (lf 4764917767) (lf 4764917767)) (lf 35737953558569) (lf 16040927463) (lf 92365419511843)) (node (node (lf 14429905047) (lf 1130494775330652172) (lf 14429905047) (lf 14429905047)) (lf 125907840311429) (lf 2007157) (lf 117653516083264)) (node (node (lf 1384489) (lf 1130538757541249062) (lf 1384489) (lf 1384489)) (lf 8707854109071898132676) (lf 3187075) (lf 7896026211044618059816)) (node (node (lf 7449468943) (lf 8560117987306438590472) (lf 7449468943) (lf 7449468943)) (lf 2056413) (lf 3375457) (lf 810743596075876398))) (node (node (node (lf 109962438189190) (lf 8456405056) (lf 109962438189190) (lf 109962438189190)) (lf 94905178124558540946620442) (lf 15638257833) (lf 963864884029186092)) (node (node (lf 221195) (lf 1130531059349127182) (lf 221195) (lf 221195)) (lf 57729796874311) (lf 65428660084791) (lf 109964250038344)) (node (node (lf 57727112224777) (lf 1130534361507938372) (lf 57727112224777) (lf 57727112224777)) (lf 1712329) (lf 3408153) (lf 918826691282436136)) (node (node (lf 532521) (lf 8781695088973470040072) (lf 532521) (lf 532521)) (lf 1585320401457348696) (lf 3342697) (lf 7527172397661583638574)))) (node (node (node (node (lf 1204363) (lf 819754096549871668) (lf 1204363) (lf 1204363)) (node (lf 134702591025317) (lf 7674674287159932289060) (lf 134702591025317) (lf 134702591025317)) (lf 7047258149) (lf 3219847)) (node (node (lf 11745222791) (lf 117654187327572) (lf 11745222791) (lf 11745222791)) (lf 1548469) (lf 15906726061) (lf 107214061682734)) (node (node (lf 88255274414891845003001860) (lf 1130511268676403222) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 119310502109321) (lf 2007273) (lf 10939777120)) (node (node (lf 1400875) (lf 1130537661385048152) (lf 1400875) (lf 1400875)) (lf 65426780905495) (lf 3375425) (lf 810742499382820908))) (node (node (node (lf 11074117765) (lf 98964503003188) (lf 11074117765) (lf 11074117765)) (node (lf 93696104730989123407855638) (lf 1044936275599605816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 9003074085041038983332) (lf 878300894658461736)) (node (node (lf 1220629) (lf 1130511267736879112) (lf 1220629) (lf 1220629)) (lf 614467) (lf 16040960209) (lf 100063880175670)) (node (node (lf 96218610196615) (lf 1130534359360454692) (lf 96218610196615) (lf 96218610196615)) (lf 1679437) (lf 2056427) (lf 7379481348182792060968)) (node (node (lf 130304812884109) (lf 8559928836122088685576) (lf 130304812884109) (lf 130304812884109)) (lf 5973385289) (lf 3457353) (lf 900814491930394668))) (node (node (node (lf 11208302727) (lf 963880277192015936) (lf 11208302727) (lf 11208302727)) (lf 3825639465) (lf 16040911015) (lf 107213659029544)) (node (node (lf 5972877333) (lf 1130517865075179532) (lf 5972877333) (lf 5972877333)) (lf 1026930679425286276) (lf 68727329300565) (lf 8322023459)) (node (node (lf 57727112241189) (lf 1130522266074546232) (lf 57727112241189) (lf 57727112241189)) (lf 16040730767) (lf 3318163) (lf 92364614402088)) (node (node (lf 855780147877691534) (lf 8560172030501967134728) (lf 855780147877691534) (lf 855780147877691534)) (lf 137453719142602) (lf 3490145) (lf 810743598894448686))) (node (node (node (lf 11476770955) (lf 8322285632) (lf 11476770955) (lf 11476770955)) (lf 2056381) (lf 1908937) (lf 94566322036780)) (node (node (lf 1548429) (lf 1130485979774369812) (lf 1548429) (lf 1548429)) (lf 57729259986953) (lf 16577880279) (lf 963882476215304259)) (node (node (lf 57728185999369) (lf 118753161953307) (lf 57728185999369) (lf 57728185999369)) (lf 14430134419) (lf 3195173) (lf 92367433465896)) (node (node (lf 12148170899) (lf 7674485122781442850828) (lf 12148170899) (lf 12148170899)) (lf 843877) (lf 3309933) (lf 7896125293534955274286))))) (node (node (node (node (node (lf 548871) (lf 95665833803822) (lf 548871) (lf 548871)) (node (lf 8929043885775664726162) (lf 7674593210272011567118) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 106994141370981130044981282) (lf 3342703)) (node (node (lf 5167751181) (lf 109957605916744) (lf 5167751181) (lf 5167751181)) (lf 2056371) (lf 109412288176133265261412394) (lf 878300895061114926)) (node (node (lf 12751913102) (lf 137998641971220) (lf 12751913102) (lf 12751913102)) (lf 48933166948361) (lf 1112522164304265398) (lf 6443139139)) (node (node (lf 128104447402121) (lf 138005084799046) (lf 128104447402121) (lf 128104447402121)) (lf 64327135043605) (lf 3326247) (lf 7527055302971760164908))) (node (node (node (lf 4630585349) (lf 98964368523316) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759956) (lf 8560226089090658467876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 7852564517) (lf 3506557)) (node (node (lf 122889) (lf 137997836312584) (lf 122889) (lf 122889)) (lf 8523358271) (lf 1957999) (lf 98961684193332)) (node (node (lf 125906229469349) (lf 1130533258909286422) (lf 125906229469349) (lf 125906229469349)) (lf 1044949476249731208) (lf 16443449529) (lf 6420241649148895789096)) (node (node (lf 15772016811) (lf 1130538761970434152) (lf 15772016811) (lf 15772016811)) (lf 135254427492562) (lf 3547567) (lf 819749698637578284))) (node (node (node (lf 7231862348606289805445) (lf 100064014368822) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9076653869361651925158) (lf 8560262135479863541828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7047274535) (lf 900827139132686376)) (node (node (lf 1237015) (lf 1130531058946473992) (lf 1237015) (lf 1237015)) (lf 1613893) (lf 1941713) (lf 109964249595968)) (node (node (lf 127005875364007) (lf 137999849930790) (lf 127005875364007) (lf 127005875364007)) (lf 100344827939109294114947140) (lf 14020088513050675216444) (lf 810740296198815784)) (node (node (lf 8707709974640019669132) (lf 7969732104954111623176) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 761939) (lf 3424597) (lf 963864886579478572))) (node (node (node (lf 1122313) (lf 963882476215304256) (lf 1122313) (lf 1122313)) (lf 12416622761) (lf 1621353597059760168) (lf 819749701120606252)) (node (node (lf 5973155861) (lf 1130485979371716622) (lf 5973155861) (lf 5973155861)) (lf 12027736550504384708614) (lf 13724936101522781798452) (lf 8456265792)) (node (node (lf 57728185999399) (lf 1130538758749208632) (lf 57728185999399) (lf 57728185999399)) (lf 15973613710) (lf 3358987) (lf 7527172394363048755240)) (node (node (lf 8781505959233624260750) (lf 1044909887320539144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8389369933) (lf 3228003) (lf 900815587818078254)))) (node (node (node (node (lf 1204357) (lf 95665833902126) (lf 1204357) (lf 1204357)) (node (lf 64325255864341) (lf 7674584206371291693076) (lf 64325255864341) (lf 64325255864341)) (lf 1990891) (lf 3228023)) (node (node (lf 13758472325) (lf 109959485063240) (lf 13758472325) (lf 13758472325)) (lf 4362575925) (lf 1941613) (lf 918829992434565166)) (node (node (lf 417827) (lf 1130533258775068692) (lf 417827) (lf 417827)) (lf 57729796874249) (lf 16577896633) (lf 8456405059)) (node (node (lf 128105521160329) (lf 1130533262801600592) (lf 128105521160329) (lf 128105521160329)) (lf 102762974708232082422267924) (lf 3424567) (lf 783720901484331052))) (node (node (node (lf 2483200005) (lf 900818889976905780) (lf 2483200005) (lf 2483200005)) (node (lf 1499191) (lf 9076734923155465437220) (lf 1499191) (lf 1499191)) (lf 15638241445) (lf 3441023)) (node (node (lf 663565) (lf 1130480481410842632) (lf 663565) (lf 663565)) (lf 12819292335) (lf 1958123) (lf 98964368547892)) (node (node (lf 8412490009117514285188) (lf 1130494776941264932) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5167996939) (lf 15638143161) (lf 7379472340983537303592)) (node (node (lf 3020201997) (lf 7674476113383164837896) (lf 3020201997) (lf 3020201997)) (lf 1777753) (lf 3293509) (lf 963864884029161516))) (node (node (node (lf 2617368583) (lf 918834387863830582) (lf 2617368583) (lf 2617368583)) (lf 1515577) (lf 7986798663) (lf 107213658685480)) (node (node (lf 14429642899) (lf 1130538755527983112) (lf 14429642899) (lf 14429642899)) (lf 97926681115941660810297348) (lf 7986896979) (lf 10939433024)) (node (node (lf 8486285992611741450374) (lf 1130533259983028262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 130306155323589) (lf 14093884496544902529086) (lf 819747495453573160)) (node (node (lf 4228243495) (lf 8560036922513145774088) (lf 4228243495) (lf 4228243495)) (lf 104576584825608356753915930) (lf 3359067) (lf 6715425586424339398702))) (node (node (node (lf 109960357789828) (lf 117653516222528) (lf 109960357789828) (lf 109960357789828)) (lf 516147) (lf 1621353596925313064) (lf 900814494413422636)) (node (node (lf 1261056277933637640) (lf 1130511268139532302) (lf 1261056277933637640) (lf 1261056277933637640)) (lf 57729259987013) (lf 134706416615604) (lf 109964249694280)) (node (node (lf 7046766629) (lf 1130522266879852612) (lf 7046766629) (lf 7046766629)) (lf 6510223433) (lf 3358995) (lf 900812292772921384)) (node (node (lf 532527) (lf 8560262102494514708488) (lf 532527) (lf 532527)) (lf 8523604055) (lf 3211625) (lf 95663954591790)))) (node (node (node (node (lf 1204359) (lf 7379517383576880857140) (lf 1204359) (lf 1204359)) (node (lf 99517816152213) (lf 7674593222366639472676) (lf 99517816152213) (lf 99517816152213)) (lf 7315726437) (lf 3342711)) (node (node (lf 1215997189164187654) (lf 112158508220492) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 8389107757) (lf 68726792233005) (lf 107214061666350)) (node (node (lf 1466531) (lf 1130493676490096662) (lf 1466531) (lf 1466531)) (lf 119311039013061) (lf 16577798361) (lf 117656200593475)) (node (node (lf 8560118005452542083208) (lf 1130531064315183192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 65426915254343) (lf 3522875) (lf 7379508371979579588652))) (node (node (node (lf 10000343173) (lf 98962489638964) (lf 10000343173) (lf 10000343173)) (node (lf 65424767508503) (lf 8560262118987189125158) (lf 65424767508503) (lf 65424767508503)) (lf 16443547845) (lf 878296496611885096)) (node (node (lf 10134659219) (lf 1130493675550572552) (lf 10134659219) (lf 10134659219)) (lf 1441187619047702584) (lf 1958063) (lf 100066497396790)) (node (node (lf 88859811084653856798556166) (lf 1130522264732368932) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1925323) (lf 1040507) (lf 6641611585233067819048)) (node (node (lf 95119232770189) (lf 7231763262812585050120) (lf 95119232770189) (lf 95119232770189)) (lf 6510288983) (lf 3260743) (lf 7527172396562072010796))) (node (node (node (lf 4765048839) (lf 100064014630966) (lf 4765048839) (lf 4765048839)) (lf 4362543159) (lf 16577798375) (lf 92367298560035)) (node (node (lf 963870385950048390) (lf 1130504670935449612) (lf 963870385950048390) (lf 963870385950048390)) (lf 1026932878649893058) (lf 68727329415253) (lf 10939531328)) (node (node (lf 2751782949) (lf 1130511270958104632) (lf 2751782949) (lf 2751782949)) (lf 8117504253868195217548) (lf 3195139) (lf 819747497601056808)) (node (node (lf 61026049810471) (lf 882780298453483528) (lf 61026049810471) (lf 61026049810471)) (lf 1728715) (lf 3408225) (lf 7896017207143898185774))) (node (node (node (lf 109962438189188) (lf 117654187327552) (lf 109962438189188) (lf 109962438189188)) (lf 1564861) (lf 1908965) (lf 94568939520044)) (node (node (lf 1220749) (lf 1130534357884059662) (lf 1220749) (lf 1220749)) (lf 44535120453641) (lf 69826975162455) (lf 112155823800355)) (node (node (lf 3825541129) (lf 1130537660042870852) (lf 3825541129) (lf 3825541129)) (lf 14027432137) (lf 3424537) (lf 918826691416653864)) (node (node (lf 3691421747) (lf 9003056017858387312648) (lf 3691421747) (lf 3691421747)) (lf 1585320401457348688) (lf 3506539) (lf 900815588623450158)))) (node (node (node (node (lf 7158066364012550996100) (lf 900818886352961588) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915996881045) (lf 8560118002699601379364) (lf 103915996881045) (lf 103915996881045)) (lf 7852630117) (lf 3391869)) (node (node (lf 1171591) (lf 8456503380) (lf 1171591) (lf 1171591)) (lf 1548461) (lf 15906676941) (lf 878301994975412276)) (node (node (lf 88255274414894044026257412) (lf 137998776188950) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 119311039013001) (lf 2007257) (lf 8456503363)) (node (node (lf 11745468587) (lf 1130538760896692312) (lf 11745468587) (lf 11745468587)) (lf 103367511432038939215151174) (lf 3408193) (lf 819749694476828716))) (node (node (node (lf 13221601413) (lf 900819985864589366) (lf 13221601413) (lf 13221601413)) (node (lf 101717107859607) (lf 936856480001867844) (lf 101717107859607) (lf 101717107859607)) (lf 1892455) (lf 878301994170105896)) (node (node (lf 5704687637) (lf 74771488530440) (lf 5704687637) (lf 5704687637)) (lf 680003) (lf 1958121) (lf 107214598537270)) (node (node (lf 127005338443943) (lf 1130537657895387172) (lf 127005338443943) (lf 127005338443943)) (lf 59928820162629) (lf 68727329366109) (lf 7895990182247599030312)) (node (node (lf 846771849111306380) (lf 6789068426640514777096) (lf 846771849111306380) (lf 846771849111306380)) (lf 6510288969) (lf 3391821) (lf 918828890305691692))) (node (node (node (lf 10134610055) (lf 109957605818432) (lf 10134610055) (lf 10134610055)) (lf 4362543145) (lf 16577781927) (lf 783720896249823267)) (node (node (lf 3825393673) (lf 1130522263121756172) (lf 3825393673) (lf 3825393673)) (lf 1026932878448541828) (lf 68727329300533) (lf 10939760704)) (node (node (lf 3825541159) (lf 1130531062167699512) (lf 3825541159) (lf 3825541159)) (lf 16040681615) (lf 3350935) (lf 963862685005905960)) (node (node (lf 1071961176664260774) (lf 8707745983091911983112) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6510321749) (lf 3514795) (lf 819750793988456494))) (node (node (node (lf 13624254603) (lf 8456503360) (lf 13624254603) (lf 13624254603)) (lf 1564851) (lf 1908905) (lf 107213927448620)) (node (node (lf 120958896734348) (lf 1130493676355878932) (lf 120958896734348) (lf 120958896734348)) (lf 48933703852101) (lf 16577880247) (lf 112158508154947)) (node (node (lf 101716168335525) (lf 138003205521478) (lf 101716168335525) (lf 101716168335525)) (lf 64327135158341) (lf 3309861) (lf 6641611587432091074604)) (node (node (lf 16308936883) (lf 8559928838321111941132) (lf 16308936883) (lf 16308936883)) (lf 843843) (lf 3162479) (lf 918829987938271278))))) (node (node (node (node (node (lf 286731) (lf 95665968021550) (lf 286731) (lf 286731)) (node (lf 1482805) (lf 882783596988366862) (lf 1482805) (lf 1482805)) (lf 1892581) (lf 3482023)) (node (node (lf 11610988683) (lf 963880277863219272) (lf 11610988683) (lf 11610988683)) (lf 2056363) (lf 16040960235) (lf 819750793317302307)) (node (node (lf 303139) (lf 1130517865612050452) (lf 303139) (lf 303139)) (lf 57729259970569) (lf 2023669) (lf 13087014996)) (node (node (lf 101716168319113) (lf 138005219033158) (lf 101716168319113) (lf 101716168319113)) (lf 102762974726248130400632900) (lf 3424565) (lf 783720898799976492))) (node (node (node (lf 1409392645) (lf 98964502741044) (lf 1409392645) (lf 1409392645)) (node (lf 9002839869819446395028) (lf 8707800041680603316260) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6778560549) (lf 3539325)) (node (node (lf 663567) (lf 137999849668635) (lf 663567) (lf 663567)) (lf 4228309039) (lf 69826438324271) (lf 963869282075697204)) (node (node (lf 99517413499013) (lf 1130534358420930582) (lf 99517413499013) (lf 99517413499013)) (lf 1044953874296242312) (lf 1908953) (lf 6641602578033813061672)) (node (node (lf 15771984011) (lf 1130534364192292972) (lf 15771984011) (lf 15771984011)) (lf 118761685926038) (lf 3178821) (lf 900814488306450476))) (node (node (node (lf 1105927) (lf 900819987475267638) (lf 1105927) (lf 1105927)) (node (lf 9076653869361651925142) (lf 972891874627551302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7986864231) (lf 918841537642201128)) (node (node (lf 3691175955) (lf 1130533257969762312) (lf 3691175955) (lf 3691175955)) (lf 46734412161093) (lf 1908945) (lf 112155286831139)) (node (node (lf 127005338427527) (lf 1130517866820010022) (lf 127005338427527) (lf 127005338427527)) (lf 100344237589254090412032012) (lf 14020088513050138345532) (lf 7379508369780556333096)) (node (node (lf 1062952877763625100) (lf 8560027915313891016712) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 761883) (lf 3359063) (lf 94566322274348))) (node (node (node (lf 335881) (lf 112156629106752) (lf 335881) (lf 335881)) (lf 101717040857256) (lf 13282128667113555558440) (lf 878301994438541356)) (node (node (lf 5973155849) (lf 1130493675953225742) (lf 5973155849) (lf 5973155849)) (lf 1646665) (lf 13724904574675183108148) (lf 13087260736)) (node (node (lf 57727112241161) (lf 107756837699611) (lf 57727112241161) (lf 57727112241161)) (lf 15973564558) (lf 3490059) (lf 900812290088566824)) (node (node (lf 4362461229) (lf 1062924286098456584) (lf 4362461229) (lf 4362461229)) (lf 1810637) (lf 3260771) (lf 918829986595995694)))) (node (node (node (node (lf 1335429) (lf 95665968119854) (lf 1335429) (lf 1335429)) (node (lf 64324987297813) (lf 8560226080294565445652) (lf 64324987297813) (lf 64324987297813)) (lf 1925315) (lf 3252619)) (node (node (lf 13758734477) (lf 109959619280968) (lf 13758734477) (lf 13758734477)) (lf 4362575917) (lf 68726792478797) (lf 918841538044854318)) (node (node (lf 1351843) (lf 1130534358286712852) (lf 1351843) (lf 1351843)) (lf 57730333745161) (lf 2023657) (lf 13087260756)) (node (node (lf 828755251310133384) (lf 1130534362313244752) (lf 828755251310133384) (lf 828755251310133384)) (lf 102762974726246480931749908) (lf 3506487) (lf 783720901618548780))) (node (node (node (lf 4630683653) (lf 918833285667848244) (lf 4630683653) (lf 4630683653)) (node (lf 31339772796967) (lf 8560262117887677497380) (lf 31339772796967) (lf 31339772796967)) (lf 16443613413) (lf 3506559)) (node (node (lf 663561) (lf 1130481580922486792) (lf 663561) (lf 663561)) (lf 1564855) (lf 16040943791) (lf 107214464319540)) (node (node (lf 8412526037914533249156) (lf 1130504672546062372) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1679563) (lf 1108019664322756792) (lf 7895981175048344272936)) (node (node (lf 7315234853) (lf 7969624018563054534664) (lf 7315234853) (lf 7315234853)) (lf 53332287348821) (lf 3342661) (lf 94564442964012))) (node (node (node (lf 4764852231) (lf 918834387998048310) (lf 4764852231) (lf 4764852231)) (lf 35737953558581) (lf 7986798631) (lf 963862685005930536)) (node (node (lf 12282159239) (lf 1130484879725854732) (lf 12282159239) (lf 12282159239)) (lf 125907840344261) (lf 16577896691) (lf 5637693504)) (node (node (lf 8486322021408760414342) (lf 1130534359494672422) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 114912724033677) (lf 14093884496544902398014) (lf 7379517376979811090472)) (node (node (lf 3154436111) (lf 7231952413996934955016) (lf 3154436111) (lf 3154436111)) (lf 1810643) (lf 3391835) (lf 810743594733699118))) (node (node (node (lf 900812293645844612) (lf 6443139136) (lf 900812293645844612) (lf 900812293645844612)) (lf 516123) (lf 1908967) (lf 918828892922937388)) (node (node (lf 1261056277933621256) (lf 137998239318030) (lf 1261056277933621256) (lf 1261056277933621256)) (lf 40136939708425) (lf 2023543) (lf 109964249792584)) (node (node (lf 31338833158153) (lf 1130531062973005892) (lf 31338833158153) (lf 31338833158153)) (lf 14027432137) (lf 3391763) (lf 900812292907139112)) (node (node (lf 368681) (lf 8781623031379431981064) (lf 368681) (lf 368681)) (lf 12986944728738600517712) (lf 3260777) (lf 95665833639982)))) (node (node (node (node (lf 1335431) (lf 7527091336166825705524) (lf 1335431) (lf 1335431)) (node (lf 134702322573477) (lf 7969741127546529169444) (lf 134702322573477) (lf 134702322573477)) (lf 7852597349) (lf 3449251)) (node (node (lf 11745222795) (lf 963882478899740748) (lf 11745222795) (lf 11745222795)) (lf 11658900736126696718380) (lf 13429720636300764741676) (lf 95668451393582)) (node (node (lf 88255274414894044227608610) (lf 1130494776001740822) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 114912455598217) (lf 16577798329) (lf 8322285635)) (node (node (lf 1044936279962468488) (lf 1130533263338471512) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 48934106488855) (lf 3277117) (lf 810742496564248620))) (node (node (node (lf 11074084997) (lf 963869282746941492) (lf 11074084997) (lf 11074084997)) (node (lf 65424633159703) (lf 882806686732550200) (lf 65424633159703) (lf 65424633159703)) (lf 16443547813) (lf 783718705078321192)) (node (node (lf 12013707411) (lf 1130494775062216712) (lf 12013707411) (lf 12013707411)) (lf 565315) (lf 16040960233) (lf 100061195821110)) (node (node (lf 88859811120682653817520134) (lf 1130531060825522212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1663115) (lf 1007723) (lf 6715398561528040243240)) (node (node (lf 130303739125925) (lf 639585918575034376) (lf 130303739125925) (lf 130303739125925)) (lf 53332287332425) (lf 3293511) (lf 900814489111822380))) (node (node (node (lf 9597689991) (lf 918844280247222336) (lf 9597689991) (lf 9597689991)) (lf 3825655849) (lf 15638257831) (lf 107213659013160)) (node (node (lf 1543675913) (lf 1130511268005314572) (lf 1543675913) (lf 1543675913)) (lf 918844288368394372) (lf 68727329415221) (lf 6442999872)) (node (node (lf 31338833174565) (lf 138001057890360) (lf 31338833174565) (lf 31338833174565)) (lf 8707854109071898132620) (lf 3219847) (lf 900812289283194920)) (node (node (lf 131403384971407) (lf 7674728314962298044424) (lf 131403384971407) (lf 131403384971407)) (lf 2056403) (lf 3440993) (lf 810743596881182766))) (node (node (node (lf 80396297311661228071944203) (lf 117656066375744) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 1548467) (lf 15638241481) (lf 107213927219244)) (node (node (lf 1548437) (lf 1130537656418992142) (lf 1548437) (lf 1548437)) (lf 57730333745223) (lf 69826975031351) (lf 112155823800387)) (node (node (lf 7046897705) (lf 1130538759554515012) (lf 7046897705) (lf 7046897705)) (lf 5839167571) (lf 3490073) (lf 963862685006069800)) (node (node (lf 7717969971) (lf 9076842994153359736840) (lf 7717969971) (lf 7717969971)) (lf 1585320401457315920) (lf 3178861) (lf 900815589428756526)))) (node (node (node (node (lf 1089541) (lf 918833285130879028) (lf 1089541) (lf 1089541)) (node (lf 134702322458773) (lf 7674728330355460833316) (lf 134702322458773) (lf 134702322458773)) (lf 7315693637) (lf 3416479)) (node (node (lf 1433743) (lf 8456732756) (lf 1433743) (lf 1433743)) (lf 1564735) (lf 15906676909) (lf 98966985769012)) (node (node (lf 99517413531813) (lf 1130517865746268182) (lf 99517413531813) (lf 99517413531813)) (lf 128107668906121) (lf 2007225) (lf 13087260768)) (node (node (lf 11611234443) (lf 1130533264412213352) (lf 11611234443) (lf 11611234443)) (lf 103366625961301253300994070) (lf 3440961) (lf 7527091331768779194412))) (node (node (node (lf 11074183301) (lf 918834384642506806) (lf 11074183301) (lf 11074183301)) (node (lf 135802102669479) (lf 972885277557702724) (lf 135802102669479) (lf 135802102669479)) (lf 7449944167) (lf 92369916002344)) (node (node (lf 12147925139) (lf 137997836664840) (lf 12147925139) (lf 12147925139)) (lf 1614019) (lf 1958097) (lf 100064014393398)) (node (node (lf 100616656707719) (lf 1130538757407031332) (lf 100616656707719) (lf 100616656707719)) (lf 44535388872717) (lf 68727329366077) (lf 783718700582027304)) (node (node (lf 1062952877763674276) (lf 6125057697579801018376) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 14564384969) (lf 3457357) (lf 918828890439909420))) (node (node (node (lf 11208351879) (lf 109959484866624) (lf 11208351879) (lf 11208351879)) (lf 101717107974313) (lf 1108016365787996326) (lf 878297596391964716)) (node (node (lf 5973155863) (lf 1130531059214909452) (lf 5973155863) (lf 5973155863)) (lf 12027736550504451858498) (lf 68727329169461) (lf 8322048064)) (node (node (lf 2751782921) (lf 1130533261190987832) (lf 2751782921) (lf 2751782921)) (lf 15973613770) (lf 3416479) (lf 92365419708456)) (node (node (lf 1071952929991475342) (lf 8781532959386884407304) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 6510321741) (lf 3539297) (lf 819750796135940142))) (node (node (node (lf 11476787339) (lf 8456732736) (lf 11476787339) (lf 11476787339)) (lf 1564843) (lf 15638012073) (lf 94566456254508)) (node (node (lf 1237135) (lf 1130494775867523092) (lf 1237135) (lf 1237135)) (lf 57729796874309) (lf 16577781975) (lf 112158642372675)) (node (node (lf 92919941079177) (lf 138004279394374) (lf 92919941079177) (lf 92919941079177)) (lf 64327403610181) (lf 3326245) (lf 6715398563727063498796)) (node (node (lf 12282388627) (lf 7674584201973245181964) (lf 12282388627) (lf 12282388627)) (lf 942187) (lf 3211631) (lf 918829989817319470))))))
set_option maxRecDepth 524288 in
private def p18355 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29ba166c153005e007c20c8443057211a42f6861b0b520b341c2850b14552b6e1ea83aa846f044411b4ad58baa170e30f85c295230adc20c8ad48c1f0ae43074a25856e0b324e1c109026d18560848445161908fe11f8ac482a30184088824102a1184e2218ab485cb270c17280e315cd183e1cb82e28a5b042456d4517883210fc23342e59446270c00f817914420bec28b852514560b9428a45179386286c0708ae71385145620b8ac485cb012c00f82fb05c3110c56f423f8bd618642d882e0846f117411f418d94c22b12038c3eb1521007e5128a210572007c02386131386016402d8a11142a11440388a1b0a5a145c2918a23145a28ac1cb8237031901c630989c305ca01c451142e5803e184c4e1805b142a016450882311442114402382b9144a14542908a2d14560e6c0c6c4cb09f20b943084071803e016406f8a10803f288400f82e7144a01c4296818c80e32884307801f14460bac50f8a2505ce0be44e18a1b00e2285402a845102ba2c7451683950466113c2c285990c2a13e42658afc963b143c512407180720614038460f8a4e2892273c423070a139a0c6ca2305f20bac4e18a1f031a16d601c807085cb180c2da82e48c03183c3004b1b8362107c1a18b04960300d403845ad81462c3c4ff4591807201b223cc62b0b2209ca050c4790821007e00f8047144a28840508b0100b2016c5088a1508a214b428b8523144628b451583971596132c11b85ac9633187450f4b01803e270c580805d014a280a580ca111386035c573ca0d01522b9a050ca21008e286c050805900b6284458c8a1514220c7c28a8a2d1606054c0394ae781ea27fa050c9c314362b9c02e8a0301422c044ff4b1584622bba57ac03500d9007e30989c3144a14a450d801f09022c5200fca211436007c5118b1d142a2c6c50d801f1446054c57a8b0980aa2c2258eca23030a2c6e038803501ca283200fc2b90a2a14845168a2b0996007c0388153030a2854575c05515d6113a00fc01f007200d450f8a0d084608341c282cd0ab6139a58cc0df14452c5e28183a885b70afc16d4b15863e288c0728a0d162700d40354b11806601aa587c03300d92c36118813696170f541d24351857e00f41a845ad8b6e16b427c4b099596160c2274b07865e0d8a227c109089d2c16241849696070ae411b8acf15de160e2c185b686a30d4416c4b0181c203d45064aeb95d61612573cae714352bfe2248ab495af2b5c2c24af780962b2a309caf71449178e30d85e3080916b62e88612829f04440a7455b8ab616b257bc5271446039c57b4afd8a3628aa55dc1090092113e2278aba847f08fc0a74afb856e00941664af9872608b406a4af78a52286a57ac50f14592bce0d2828895e3009456c4aef8212114409b4aed81fe280a575c5990b722ada565c2b9089a0e5417141b382a606cc50a8a111442286c1188acb0b0a166430a8511145a0e6c26584f88be717cc2c24ae981920b8a573c0dd1421160e2e8858295cb10542344ae395ba11a2570c46915bf2ad456eca9f0bd52b6e0e8813495b30adc211837f05992b5e2cc85b91569133e267843508212b561c082cc95a710d430e45e1857e1782568c237159517ce2cc85f308c92b3e226839b05c5092e02c80708493092413e824a959b00cc3164a97820e2a5a565c109088a014409b422b863e01ca113c22b04ee089a3ccc291051a0a3c3cc4ac9821e00ec0954ac7865e0d82562c44308d104c621c813094670ab412141b3888611145194119820e00a40d98118958702d4061462d80f202422d2c11102a311740a845958c6209cc2d285948c2f08ec316858d8c2e1632560c2bf08720b7255fc61b0c112af6089819f00392aee11981369573005c2084ab788a22ad615c82e095670ae402a82e29563044422d8410955f119c556c1351557168c2f54aa9861a0bcc45f4aa792c608244884aa5870e2a8e31085c58c2e171230ec2bf063600e416d455f8c3a157c2ea83f285970adc1654aa185720b7a54fc6190b612a7608381188a8714cc2a14a9b80b201b22a0c5330a812a6615b841905fe0b2a54bc209083600b408d4a9588320c0c2344a93852a12542a345578bb617742d04075821e00dc21b821b030e04ba039c075001601ca2aac04105ad0d2e00485570aa901f603e834b01212a461fa8551151f18a42e94a8d8bae15d630b8574951710fc2354a7588360462002c005000229d2544c20105112a1e0fc8244950b01040614a838c3217aa540c0b501a929f615f8a7c94ff102c2038a7d85ba0dbc16d460b8bd617f630c85fc8ab7156c3054a7b91ea0f6a53cc57b0bd929de21c804305b115fe2e885ac8af7186c2bd40b7816e0a222aec55d0afd29d620c846914c20b32539c3db04f603f2538c121003929be22e814e94db04440a84a6b813e07822fcc60f0bf129a630d85a894cf17e430785aa94cb174c2e3c62b0b8d172e52685d48b9317742e545618ac217222bec5ad0ba215f2531c46914c316a430d85ec8b0f161c30b862094bf06740ee4a5d822604541444a5b833a070a52cca4f0569295e08f82990379295616082c307b5294e0fc8a51833a0a641444a4f949a16722f0c43505b5168e30c85808ac7158c2d145538aa617842024a4d8c3e1872314c62b0c510fe614c81be87ef10142f586190bc10f0e1fc83c307ed) (ReplayFast.packedGroup 6 0x8c62138230968b05a45a1c031084a15f456c41d980be076253bc38514ed2d0621c83150a5917d602f85f4967f111454a42cd884e0b320a7c061047a053a59ec03f086e087c0974b3b807a0b5a59cc43505b92cde20d8230891312240d44b35816a08640614b3388722cca598c43916612cce18a8b3180860b6a2f0c43f15c1173e02085e08a5b00f42e7444b889614b2597c219025d10961058424965b109c1654425884a046a595c2ef15692ca60fc82469623016c5884b2785e6119a531ca63059508c601481ad15390146028823113852c96176805315812c8e02d8af4955700c4176811b14f22b12529c407025916be0b08a5315562a522aec031084e2c8c10485af0aba046a591c38114492a465488466963b00dc5564b198836119a58ac057161d2c3601b806c9607041c2bd85ed08cd165613f81c28a9b16542a64aff863a01ca57ec43902592be601b806a95ef00c420d84670bda29a42bd82cb153a0cec0d58acc859b00c4166811a952711145494aef888a059c09a458b8b1608ea576c45100aa07442c24611894213220c6c419031a18420ecc1d915d3116c53645f583b217d250fca1f0c212b9e15782468c1f014c307456787e6159c2ea4ae388ba0532569c1a508212b3e0e984aa9583110c20c8ae080f701ec0d44ab78b022abe530846295330cf454c4aad80b201aa54bc41508c5185602886149527106423385eb0b46187a548c5eb15172a7c5064a83882e11a2308c02b0c2129de2118a2494eb03241714a6f855e0412529c1cf026906160c28072945b12d41b24a2b832201ca514c2310b05289e0fd80b888db016c037446b865e0d521fdc46d07f611aa511c3330101288649983da943f298430c462b8c32106401785ed14d2289230fc04d039e111409a46198832119a2c1ca0d0b062852308c33f153116162c28a0c8c0f0f541b0460388560b6a2dcc22d0a0916162dc8585026917d622d814c8bd3180425545e787a20d8228ac4450a29179620a8a8a8bbb111455645db888a2b9a2e8c0431581173e15f8618899f0afc26745cd85722b3a2e0c0551629041e0838a748a6714cc5494117820e045a08ec1070239046e083811a85930adc16442e385720b8a09ac1090269153629a854c8a9f14d42a745458a6615122a3c5330a8d154629a85508b030c0c2c045598bba15622dfc5dd0bb516662ee85c08aef17742bb45698b3215a2004c5d1001116de2e885b68b7b181c2df45bb8c0e16ea2b5c6070ad5159e30f85668acb187c2b245978c3e16f21e6c62b079902ce31580b280ef18ac03b45898c56162214bc603052d164e3018610890b17d424244058bd210122b7c5e7080915b62f28404879b17341e645678b9e0f3214bc597052d09ce2c98272816715b405945658ade02ca03bc56500ed15662b38076801315640044a1b809e2bfa50ac05515dd284617c8af68263043c098411988420462506c055156d280e0b88a968aab0afc2aa44d18a7213420d4c11303510536088814c829704440a5412f821e04ba096c10f02590526088814885af0afc16b42dd857e0b72245c53b0915081608a82048257043c09542d9857e0b6216ac2bf05a927fe0308a6e8c370afc53b4619869e0b622d6c28304fe091216fc44305722b8c16f401f8b5a288400f804f15d9071e1818afc826f11140848adf026d07060e08279038d18261e883628b6312d426445ad803e28440298a208b5311142324581805e2a4228ac161155d0b960c18072836700e41904027888628a45418ac4803f007c51081b314460bdc013816105ca28340728a1b0b0218642f585150a3e28aa2c0c027003e05842c08a11144204242218b1c85cb0b94013801f02c2160450880591442110c0d98a2305ee02d451486190bd611aa2c0c01f144206cc51182f7004e037c2c08b031436105c516850d145506ce29581b286a310c41a845818212110c15c8ac50bd618642c085b115d204da11fc2ad14a506ce013813314420b9400f8a1b047e0b9c1768a1f007206cc50680d9153628420d9c2e515a628ac00f8b21036601ca013c01f14420b9450a805b004e0b9c1768591143d009e1728a1500b6009c50680350b52060c03545a9941a286c11f8a2301be289c508423f9632286c00f823f14410b3610380c2804f0b9450a805b003e0b340c185ad0b66186c2d4852b14462c444ff80271522287c01c806a8b5b0b945728a2d0306016c00f8a2108860ae41718acf0726284411e8b0c859b0b9402d8a21143603640728a111446182453782cd143e03fc18d85ad140518265168a1b003e05dc0728a23003e288422182b905ca1474515820d0a2a132c2f685eb0c36186430485b109ce0b8c50f839306360f02572c05b030608da2c2c5990b092a2e0bb84668c2b059430a4a2982120ae42c085b1026e2be41714a279436288c51080b5164616dc2e885f1003e0bdc2218177152a2b1428a8ae51516287c2098a2b144e28a415f8487150a13a45584b2385ca016c00f82f708860ae41718acb072628b412080d4964300d454d423f88860ae40bb823e96330b9400f841308322c62556c16102122a2c0e88aac86af0cbc1ab4b1f80ae01b2557c10903a22aba56bc44315ad2c762c08135039e2bb2586c2e501aa00340354afd805e2a545308a9095cf05942278adf955611a2537c1110482)) (q (ReplayFast.packedGroup 6 0x30b45e2811f11263082616cc2d023e063c449c893027a1b5436c8c11173f047c14c8b9e985b04f45e2cbc50fd9305e5f18104973f305c52b8283173d30860cc8457184229b2615c8b902ee2312614c0fd184f0f441b34c25898e12f41b24c2180be3082611c3d906cd304602c8c109127047c14c8892842b08541444c2180c2041260fc299024e03041104c178116305a60ec033037915ce2e185729837003406a4c19828a077260bc29901ea021c5e98220982b0b9c2344ae980b62ba2121c0cf0485304e2c4857098130b141c44c05877603ba5dac49f176904f609e8ba5833a1f7e1588c088d23022c0de413d827a07b440645438a06034c123413d85320a4439f811f027a0a94132847d17d60664088805b0a86189c2b181ed056a1a4412a87df03f2050429b822109d2030405f8b5b157a06fa2a1c1110a862e9453680c1017e102c00e8abd180904f639f811f0532081c09e826508fa2fac0cc805b00da224e045803514ae0a0c110454384be07e429b84d30a8a150c1f283e3091a224c0478c009823015c0824357811e0f9c1ab4c0f8c0e0e9a603c1f917de08fc29c8c06981b0a8412a82b48eab097412a875498170a442a24c09896a29aa603c1f9047e0ab429d8bb8980b021c52b4c0380ca06620e2c299038a0882600c11f03812ffe23d832897fb12840e041a5834a2f525e3cbc7074d2fee091822097f3048c11347c98f9218c25fac4b517e92fde1e783d506b12fd604f858697e704545e94bf18a7606841444bef853204a4275822297db12942644ba58532047c5d24bcd811e2f325f1c09d17c52e961108227174a134c246854297d711f408f819094a307ec528447788ee13ac2974bdf81362f7a583c0c1160d0dd61ba861089cf132c2734be980c20532533ca67092d2f9e05f80c100392f961c2862a97c7026400e4be1850609e41114bdf812e00725eec2c106cd13460fe84d089cf139c53b4bdb8446089401f812c97b319d433b841097af09543d04bd5866a122a5e9c1fb00392f463d781e90fd92f3e0f7875e979b0f9c07e4bcb8ab608a25e4c13b0136077a5e3c3d506bd0cc6198833303512b4e52e8ad305111e2e0f681f10f151cc60f981f10e612f160f5875e978707f41444bc1857e0c825dfc1c504512eee160835e84270a641094bad8036035239fc1f303da1cfa52cc07f0351084e0df82130511203e1508a588f93158c15a413d827a20ea3bcc2af05111c6e08f8ba50441126e14c811f174a08a21fcc3d506a504f643e847b17760fe409e81f30ef21c7c38d81ed03e2203c3e4849b093e2eb209ec71f0e3613a40f981ed03e21de440787c9023e2d6c09e8190824b04940cc4bbd83462d1a1fcc87d03e607b40f88779101e1f2408f819d07f12eee43e826503e61de25dcc4110a02051412241c585060712280c4fd0a0210425d6c53704fa2eb25dbc4ad09621042573c1f915cd2ed614c8129033a06fa257c4af096610425d9c2e905c116be22285ae80e314d40384b9b85da2e6a2f0c2f30bc115f6222857c9557109c555418d85e60632593c443164d287e17f8a1e95270bfc5494ac185da2b025a8c41716fd2cae0258b2a967f059459f453785322d42059c0f10165121629b84848acb03c42b2455981e6156203bc0f300ed2d2e1548b4a965b00c459645c987c61722578c30515e129de0178a768c3f058430f45cd80a61732224c44903a6120c2554afd80862bf2098c043026128ce09c8a3296970fb45a54bb18562027c0824baf87d60fca5d6cbad082214e40fe8a50975b04f42598a5e975723741ed4a6f81a629ba5d4c3b507852e9e1f98a8f951e153a5a3c2ad168d2e961418277023e06fa5a6c299169a088a5d1c29904ca047c5a68b509743017c2d24b9f844202fc55e4b9d823e06625cdc44308322b1401285ed0bd629a454f8a2515df0ec45c14adf80922bba166c57b05992a0602c8a808bc301542f0413595be04d21b7c36f158d161602a8584973300c42138a9c9573006455c458588a216125cbc41905950d361a6861a8ab700ec5cb44e78ab6139a5cbc433037204b25cac05706c12e4e063834a8afb10540b38466862f11e42e942318062109c2be823085b310c401c831705b12e461768b8f888618622bec57d05952e362bd85ed08c92e2e1058726971312941af4b8780aa145259bc16d166d2e160b683fa9707012c1714b818bda0fea243c48715612dfe220846896fb10c418a82d9869a0b625bdc343060e0b2a2fdc5fb0afe0b2a581c16d16052de602a82ed0a29127624c849d08212dde23d84ff09662dd609e845e945b0dcc04f8a2c8b1b0a8411c82b50b1a167a5b9c1130222076a5b8c0cd01a200725b7c14103252db60d181e096d70fa41f5887896d30cbc1a984350b9e0b6c583c08d01f92b6e56d83668b0f0dc458341e386ee0ec41c541df83c609fc0ef453387be161c2994b67827216b40ee4b6580be05225afcb5f0c412d8e219812c96c30f942994b5f8b8a0e2a5aec14314652d6e24f849b08212d66152854e8b930a4c26f8544874317241d04b5783f20892527ca4f0a892d5621882da848704fc1214211852608442a2414b88b6052a5a9c6290aa12d4608f82228b0f18942df83ee8423161c1084b4f84522d3614181be969713dc2a745c98b9218ba5a4c6230b7a0d225a3c13903b5) (ReplayFast.packedGroup 6 0x2fcc28e8221138a19245f347af8532099428f8a45008a2fcc3d781bd02262d92022c0c1011601124e2c9c5140227ac5218a4b060e1cea522c10f0ab6049c5b249c78a52146c2608b4d024e28ba235c46b148a0bbc5244603822606fa24cc2ed13c511ae17d8307147d102e1f083dd0e1502e6308840b06e20cbc58383e70c062eec264809d160e02645f980ff0206027c1f3829b06e212645aa8a5908d631b407a83d701722f8c0878a190441103e0258ac08817184414d809f0132027408180ff138e11f4132818f032e0664091862d169e2d94205840f0cd629b452c81f90512237642b88dc96cb0a6c5f38bf318b52d3e07f83c10a2214741d582c3145d295623784750a3613045ed811505062f5251acb6515c62ca2500c36d18bd0b5630d82d50aaa10d411348dd91ba02a446140f981f229545f349af935e27ac0548a00935f02bc05689ae91030ee444049ef86d631841b681e90f69272e0af81791469056e4e589ef13c627640ad89ec8c071304301835294630f841ee8870945f027450b4a1d87720ed443646118c2211fc1b98265032e066402f8123064a0ca415f851d142d18461b98bc508f614ac28e83250c22287201ec0430079184614c84c90c2210c461b85d117c128761b9847b064a2f1428e852b15fa089c02084c90862287416e46f987be0f7437c4a1d865e0d7a319c63303e218fa324c3b90c9127361f58ba6838b03040458127008a071428f803c939330c44e6816102ee27224e6cc31139a05744e94a198a3e08a250bc09914270a6c5f982250446043c5f349c7813e31524e0c3e706a5197e0f681f10cbd063e087818e90af07c40f68c628fcb0dac42b473b8e7607cc0f587e48e771cec0f68756937f18dc0f38632831f04440c7420385322d3a0b9cb0b06bd05be0da820282cf10c416a4163849a0ad20adc41916f1056607f80b882af055c0b1815902b605cc4df416382ae05ec0b289be82b327040b38a1282af058c0ac815702de26fa0acca3102b2274a0b1ca1d1432058c4e349c5945e27140ad8173139527164e28167142d28be51789ed02b228d201ec299007a01045df4c7187c2302a633c1e90fd5315662a8c6698df0f841ef886898db0a6c5e9ca5d17a60a22635c5bf07e931a63c087ef0a661f9a03ec29b0332048c1b383d100fa03f2633cc6703d607a43954c678f0207bc39c4c6589420dc41ab440d8536103452c848898c70ef43c14c6186da0dac3f94c5f86d61d9262ec3e107be0f7444a4c5b81fa00741e780b898b30f541b34c578b7e0f0a62ac1f103da07cc3924c53877a01a41b68310873b0fa41ce4c4d83d21ec25d6c781052a1fba009c013175919ae34581e90cd5310621b84ec8d2304843484c2186b60c825e6c29d17992d765ae8b12983700fc0de4bd981a62ec2031c0d100c52f5e1488546979f13ec1bc83a4979713ec27f8b5a977b305c07a837b01720a141ed4b7586e60f020f1c0bd03c52d7600a80c2968f094411d4a5f82720ab452f47c9854a1f222c6c1f50b191206240818e8b1b093c2c642038a72080c144421189be0f8c05e8210949f067404f8b468c2f043c088819083af032430b407f83ae01fa519c1390965185e15484f70c2e2d2a3e3cbb113fe12ca3aac2a1056902463aa8c1b01211ebe07a8bca828f051c07e475f844a00fc11147558026002c04846758eaa210412b875e8967027c33a413d8966099409e87310f432f3c3d74675896a077a259c675096519de0678b5c8ceb07e4620813d0f8e07c439886770cea1e823e3c1f90f5e1b6436a81ef0ebe1e865198bfb048603fc0658bbd003912ce25982830fbe3102259c13d09661f1c0f8887a8967314c62084b3096a1e823e4c7c90aa11e8609e8c550536088c0878225017e03046208bdf16da077c610801c8967310414d8c5315e604f427584e90f4212cc5ec8b7515e610440f886d48f4313a427584d3027a141c28e851b0f42293c5bac1f10db1293e6208c5318a20a6c5798411028e2dd4527414798a203040a34a4f8536314c09e8221189e0034005803b01fa0f3c62681050f830e9406a47a18f5e2f5c3d087c105420a441f18a4f0569315636c81f10ced051e05f8bdf16da077c0a3801c98a70ac46204c51822604440ee4c4f844230fc0964c4d813e31025dcc1f909d613a45dc4af38a762bca5e1c0cf01960072244c539178501fe03f8488960f0f9c14d8b0698970dec1ed4bfb853603045fd4bd797ae1eba240c48100d9312608781150445311e26980bb03c5150e1578542988b0fb427b8b4b07620ddc06483a098870dc45634c41827a1e2a61fc221086e089261ec4ef07552f4619b836684870abc121477983f21de23c5c78b17a10cc619882888b3316641a44c3b865e0dc41af4bff89d613a45db4bc586e62ffa4dfc9c9137e05c44e6473f8e7e2f1261ccab914d930de16e85d1007a06f261ac0c51761307614c81270d211fb614c8127183904f63f682b1027930ce0438080986305d40bc815f146104f609e8c3104ca2f12618c13d0fda09fc13e8299178a047c52b8c2f81ea0882616c37909f613a42684c2b96b62f565ea84108fdb2e943f64c2180c22ec25cfc0671855224e1d583cf01f91fb609e87ed03d604f444982650ebd224e09e82990db21b546168bc5023e224c0fc813f044203045cf4893827a))) (q (q (ReplayFast.packedGroup 6 0x2684479845906b628a42c1898b124608b41178505074626543c7896f06420acc2088433086e267c39d89a2856714c436286f3056615323c7c53b0a72043c15f843908211cee20e837f067a0b22335c5e5150626a2324c51d12f919062218445128918e64c082d912f118be4cb82d91311186e4a4861f11e1182e4bf896f05de231209ac419082e25d2037c05b030601ba026c04d02c2073c09a460580b600dc0bf806e8c07114c22d81928bff111423445fd85d20cf420f8ab500020b2a09ac445026917ee2288ab28b630d0c01585fb16350476018811c8ad3016c58040f987d603e45ac407f87d601fa0ebc1f503ad13461f58291054a0fd42e985d50bbe18a4526856316b2151415a84ef09a60934297448b98ae1682224c47106410ede2e484df16bd0ece15589cc86c709945f5435d82c22a4a013c055004d0c461de83b910b10b5615487dc828f0fac0a383f2843f0a9415182a10fc507f62e78220834f0a542a2414b814a028c05389ac824b0f641b1407d815e02b44d54045877a1eea01ec1a70915001e092803d000e01f414c84b9042612fc25e80450a562b1c303836105aa0b0428e8511081a13445db4125807a001c25f84bd097201f4022852b158e0d7201ec04500fa001c5e282990972084c25884b5097e12f401e8b9d02962724563836105aa0b0420681fd176e30b42d8403d808a01f40038bc5053212e410984ad096212fc25e851f0a262b1c3038361007a1344160840d0821001e0228007017313141b24007808a161c03e80b9043e14742958b4d0c3604a429384c906d22e745d28299189214441d68bdd18ba0d9c1ea84d1093210f41d9873b076e001c09283eb07de17642dd856913ba277c18889b5082a112430584648ad31064176846513ce27a44db85eb090617f456743b7876e0bec18380a5140d0ede1db80a514110ede17780a514150ece39d83b3000e05dc04ac9cf05da2742003c9f713ea27cc4dd89db13e227940e984cb083a120c15b804f089217fc30285e30ad2001c04a43b382f205d416bca3905de28ea05cc0b900fa011416b8b9d174a087c2c38bdd05320b541b284c5042610341b383d50c0607f42d8873b076e0ecc0f9886c8c232b745954603985a0e9427f84988b6316c43b383af0ed116c61db83b30eed103627585b085af2f7414c84c708de11d4287851b09820d8c10983d509a2126205cc52904ca147c03e8ba5008a087c2c3840d098a00f405c81fc807b00f416b45b1825210ea24cc411034230aa206c04506c9087e1b9836483fb1cec0dac46b034b276424c89ec824b1d0c0f6876280fb011403e84c509720d9207ccc6b0c5d01fe54783f480fb03e403f847d0332048c0928197008a0a6c03e85110a3a07f41e08c2d14de087c25f8bdd034a06d40808ada843f13242d884b1095a30e20fec0f900fe11f40cc8123024a01141b98ac706e60b74192414796a6174a03ec0f908fa01fc0cc8147166201f41978371138101f603f80f908fa063c09281470536011462e807d094a12fc25a84ad06c20b0419b8bff176e06a42978c2d091213bc14f89ef00e207f40ef8a1c80fb01fc07c847d0332051c02284c9081a087c03e440d97ba066414d8123032e14bc0d2815106ce0f541d381b5053e13bc1b48c5d03fa215c50e41fd8786174c31481fd16d62e9c634832983d21eca0fec1df07d62d620efc1ed038b07c43c741a597920ac45b68a12828f0dcc19440f9838a01fc25f80450536051c28e8c550fbe077c5d882b116e62db4141828700c203e41124147853601140e284bf17ba131c03f8c550f8e1f7c0ef8bb1034a0ac45b98b6d0a5e051c141828700c22ee406a80f9001a313a0e2c07f008a0a6c0fe81c486af0cdc1b041fd88ea146c25e8bdb17ba07f452a41c58b6231520a5c14b029a0abc0678104836b04140308bdd06ce0f6419a833703522f4a0a3cb0b06cd01fe13286390a56144c1308265053601145ee858706ce0f541e88337074a01fc62a8bb1056202440a3814e80ff077c62a4045808a06d425e807f097212fc1ab8c5d06ba011425e807f173a17d44e484b9097e0d5c50081c50532084c252840d17fe28ba206c64108be196a1aec329064a14742e88b4c8427043c30141b580fe011425a84bf097214ac5e281b50a56099405c88c3015e26220dac51f0206027404c82990426297407c8203036a14ac13280b9135d01fe308804506ba12fc25c829b00fe2c1c4e083e7057e28bc28e8bc516d101fe0818045096a103414d861100fe12fc25e8649031e065c0cc8123024a07642e8862d176e07e42a18779064a19ac1e088dc8c93011431cc4b518a9184602284b504ca315222fc2a500e105be1ec835e82af01a407640b9877a1cea022c0b918ca02e43088045098a131c0ab415b8a3a08920abc15b013a027c07f8103173a28d404c8299038a05bc5f98157185e07020b7c0ff0206027404f8a351392059a0abc0ff0206027404c8299142e2fcc2838bf108be055a0adc0ff0206027404c809f0532099413085130a3e14ac0a4845f0e76071416b815b17e62fc40ab81c101ea080a0adc167077a272c0ad41678c8207b431c41578252043c04e809905322d945f1816f0821011607f809d013202e43088bbb138e13240b387af173a059c07f8103013a026404f8299146a29140ab8045145e) (ReplayFast.packedGroup 6 0x17344848b351241092e01b831d04950b1601f8b2e854f00dc18e846c847714f429f831707dd061e238841081e3061c11d82e7166203c214bc00907b20f4c1aa855b06a5061e0c3823b089d09ce42b88bf05da22ea0c3c23b05ce061c3d788be830f0b9c18382fb030d090655488c105f625e211dc2e703030024039412b80120a1c13d812b025e10cc0e1417d967a1eea06ec4f9090617a4306407792da147409a4053919222dc143828103ba05840e8873680a303d4482400980a6014400480a911b205f44ab80f511d501764ae895512c62f94480405180a6014445f405380120604028815300ba231422180dd00a6230c1fd85eb153e01dc45d878f08ba23340fbc395154101de028805d00120604462844302a6014c46181c7116200fc03b88c101ba0fec2f58a9f0c1e22cc030810f098a231c46188c50886054c1fd85eb153e183c45981c7116202d446082c5064e106425f88c9143616c445788ad00f2007437886f30d8a1bbc0e5c3e109a1014e06e80090302014402e88c50886054c02985b70be22a0c0dcc51d1195014e028800900ba060446280dd00a622cc309804f01fe22ba0c4c3a30049014e06e80090302014402e88c500a6184a001c48f0006178a03bc0090302014402e88c5083203742218153164e287c2f685eb115a29a454f85fd00ee10cc4634077888614ec30985fd0002231c5cb81b900ed0376004818100a2017446282e70f5d031e28889a480bb0174004818102fa257405280dd11e603fc49140778676128a02ec15305f626b41fd40258a7211741208504801301440a988a70312002445b8025128625145cd894900ba14644a9405d973625242928951060e2d442f685eb14d22a7c53b85cd11fe245c013c03f166900960048051116e00944a480a911a603d44784025887202bc4a383150a5a02a446940098312229c028800904ca22fc01388bb004a2aa417b88c100ee230a012c00900a2062401285eb117e01543e34027801201444538189004a17ac2d1861f115e054c45f8055089623240638459119a2b44459805d153e17b4534841905da2b2c01388c3016a149445880491195031e02881530f1e2b0445d40ad815a22b2059c52b118501261768a76804b06240a983fb0012014401288bb114e0624222815305ce119420a8417118e232c1a6852511820c244614025831211140a9841908c900260c48009004a0bec0248ad6804b00242d185eb0312111445381530a7202cc21c89af004a1192059c0c7139204d405940c7818e272409a85a8826310641838afa818f031c4dd8024818f11140638c150699031e59882e70afa2602059c5ff061a0c1c4b540098312229c004830d061e0c1c17d897d04ca25e44b480778262010c143827b1389009620b89848013229c4e4815303120b8430f89cb004a002447b898501fe23a4494402585c217ac5458968801301240a988a703120b844e585f1015217b453485ef026a2b7c0e5861f088a270c1538109049a14c415b8025172e2bec53b837d15b200240f681e900ee178c0fb84cb09aa1364059832d0696031c2b2858a8167156414b827280ef054c453818905c2272c01280af0bda29a456c8049026a2bec1be838314ee2e5c15b80a9157e2b7c0e5844b0c3e11144e18109049a0ffc19584850ab21234247858f09ca07d411d8ad101d615c403b80b3069508ee0c48adf02a6229c12684450092270c15381f503d207b414383d904f60a041e9810f0476031406487b10dc221dc0908bbd038515662bb8559172603aa242c32b0b3212124e5c13502a617fa4e4c539138f086c62049bb887214e44d7c21b09d90b860c4815307f6062402489af05c202bc4bc49af8f1e010c53f435b86b626820c4c8a7031226bc4dd8922938b2d045be81c29377062402888c50152237c06b89b781ea242a4d7c8a7031201444d788c4936b14ac4ca49af814a03fc47948a780a211f40cb47bb81c6242a227c2e70f7503ce073899481e3149c227400981e203cc4538109001126b617d804b05c126ae073899a91e3038c47f45f38be62aea475c0e1120923a622280490bd6168c54f8a7514290086010841516f523761a182ca90af0bec18389688f8f2a7c30947bb9662182a3d7c2ed166222ea2c2c41508c915364ca82fb1185113e22788c312fa0bbc4b6444f889e22ec17c8968889f0bac18288be845f08bc4b682ff13110ace4ad82f712ad08be181830912d507360e682f305fe25a20e6c97905da25aa0c5c18b05da0bdc4b6418b92fa0c0c4b44187966225a2028c051030e0b9c01b8a9a830f0a0401b805105ce2c7c0824051831601444bf8051031607340bf8a8b129501460e68a9f0b46061c0a9822f05660144506891c80a311140288a0d12ad0ace0bf822f039a2a7c48b8641128a014c55a422f82fe19040e685a3045e0acc30f844f153e054c2d1844b138608b430f83d90a720f4c1eb854d0a0a116407f8a7a8a9b0e4c17180ff11dd113e0c3844f01fe23aa227c153039a168c22780ff11f10ace117817f039a2a7c55a8944845f05fc0e685a301fe08bc4a2804f11d108be30f805511dd073e4a3805512f107362f5818702fe062c0a983fb12ba252c4bf8aeb031605fc0a985eb07f6252c2d3897f0b0a062c4d2897f02fe252c455818712ba054c29d8539021e07440e781cd0396)) (q (ReplayFast.packedGroup 6 0xc078800904f60a1408783ad00ee10dc2168c3f12220c840864077875a14ec29c83d700ee0e9448983950ca21da4063c449082101de063839700ee23ec22889ff11fd031e1d6853b0a720f5c06383a713fe23fc06d85fb121616dc2f88b3e81b714ec29c845508221934284837f1221031e32887690822115419040778a720e4c1cb88fb13fe23fc02a8ab50b0616dc11685f10a0a2cfc22a890a804311ec5e0400381e20024010800300ee110c0638b3d01b62a540e385eb153e183c47d80e1122627fc50688fe81c3110c0fb40db818e00840048b3d1206038406d891a81c3031c0108009167a240c58e80e31175031e03b84430006008426380f1026a031c23485eb153e183c48d80e102622bbc45d40e1875a03c400480e10ecd031e03b800300422e6c22180f1018e0dfc4658131152a24a42f58a9f0c1d031e03b800301e2110c0028ac080ef000c01083ad098e03c400483d712de01dc4d1837f0ece0c9c09883a712460e5c3bb4077898e25bc0018021075a03c40048539086e2cf448584ed0702086c3b38327006e042a001c021098e002403b8003118a05f4263800312de01dc462802113462bc42d38a9f14222694073851312b9000e03b800302f222ea001c4c700ee14e45cf89c7098e01dc2218b9f083203c4004800308660b140bc823480070084263807708862e7c15c80f1000605e4465400386fe05e42898003119901de01084c7001200dc0638b3d00ea042c03b813702ee240203bc009098e008401b80c700ea01dc0854137801203c42638021006e031c03a810b088616042d38a9f026e141c0fb8964826f0394010410b92ba2ab406f8922818f008426380c7021604dc0988922826f037c4ae410b8216242c09880db1245042e004810a826300dc0048aac818f04c409b8021006e0024063815d955a246a063c0c7008e015c02c88e50b5e245a09bc021026a110c078860f0b6e17c4231413180b6031e01b800900d501de0bb8954804303c40048021026201dc063815d12da256c0bb895b133a105c2218a830bda17ac53485a3153e01241708909118604dc4a489ff164a248209bc0550c2a04dc2fd8921045a0e4c540415d82ba0c740638131004214444bb8165081e23320aec0c7026200841b480f100120574288816592ca05ec0b288cd047a254a0aec76d0ede1dac1f083eb07de174c3148b590ead031e01084c7018e265203bc021098e01dc4ca89a30a16269203bc15d083201da0aec131004200240ae85eb0b462a7c11d851d12c625d40dc82e11196092c49485c1054e2542170c44316550b2654f853b0a721914208845d141a250a0aec02102ba08ee4ce850713350576221813101e208ec234813100420574285896482bb00240bd816502ba08f428588cc847b0024153423b81e2258c23481b982f60594465823b12a104c6295813082bb2bfc45b41318042144c4ce410d8eda1d9c26f8746821700dc013c21916b900862638021004e042c4ca82e1064d042e2958020804f008422684c701e200240858525004e25bc09a84630bd62a7c2e6891b049606e445d40278a4a11340788009021a092c0ae84190262009c11e88cb05da17ac54f82c885db03c40bc8466859311340dc423d883211341c284630bd62a7c45881b997060e4c1e0413182ba106408680090496149422682b901e204c416281b9046b232c4588aaf14ed04c620c80f10012101c219814f0006232c4d4895115f629842be40038832132c23185ed14d22afc0988a250592138c00188c682bb131c08680090496149407889a3118a05740dcc0670ecd05761c280271215043627783d707560f02085c02109de131c078800907ae26541d282e11186042c490839b02f21da2085c96d098e265401082e1118603c4004817909de0f5c1d2844d0c321dbc3b485eb09ee168c50a874f047a2522010c44d09de131c15c80f100120f5c0868021132a0e944ad841905da118c4a485eb153e1734490810b02ba05ec30288c282bb265423185ed0c861dbc3b484f10bc6131425f899709062662085c00901c32c741934021897e00842638009021a057411a824b118a03c44d084c5133e107c0dc85490906257445583690a620dcc32180e1089a0ae427884050b6e2caa070c76d0ed60f841f785d50b86190c241841f089a0ae45c185b314d2178c0858afb099a03841c5423592ba13bc140828507ae248c1d58247073608d43a9415d898e25740048b9f02ba0a9c4a54021821a131c0108419089a03c419582ed08c617ac54f85cd062e2e7a195c41901e212fc5cf8961170e0c7430289408043113407880090c3217ac54f85cd004224641258b2b117100860788009004206e61b9876e8043113407886190bda29a42f58a9f0b9a106417680210a920c5c1b482b9098a0cac0dc43178012092c18b41b981e218642f68419001214c445288c7021606e2195c44d0c221862010c009098a12fc4d389270496232401080e111c203d4487410d821a255211dc31d0c090436263896f12da22a42268369057203c40048531098a12fc4b88973082a17940bb85ed0bd62a7c2e6891b049622ec5c18399021614744ba410b8906132c2f1810b021a196432986550a9608ea18bc2a7122d0c564a1895505db01542ed42e1806e25b420c844d01e201d44cd84630bda17ac5348a9f0092) (ReplayFast.packedGroup 6 0x3c41ec80af005e01ac4628415117e0d7c22d88b702c22a42035c3690006002402180da805f000c1b48027805e1e3a001c003015e009a001c003001222fc01b806b004e0da402ec3d91729014639d8a690bda2a5a013c051004e000c263897e80a301440138003097e260a028c02700ba105400180f112d216c446c80750a2e17b453480f100ee261453b805080ef002459e89050b02192203ac00300ba03c420a89690b622364004816102f2251458888be80bb000c262898080932b645308a94804f25e4001c0f10012000c013807700ba029c4c58443083201d44c880d9018e038446d8ac9021208644838aaf009104260bb895881c3000c013807700ba029c4c58075132203644c6844301e21064557802a81b303c4004855b086605e40bb8161118225644a3803715ca0b14095899301b2241a063c1ab00ee000c02e80a713161064078898d018e263c24180e111b60d0c533802a81c3017400180a71316009c004803b02f20584460894700b601aa063c05d0006009c03b80a71316106422180f1001205e40bb8161118225644a38ae508b6264c0a7891f08c62b742e6407582f205dc460807512b1029e001816f00ba000c2168027001214ec29c810f08a61044008853b0a72114c55c83d906c217d44a3815f00d6230202ec0c7097a031c013800901c2029c47985f51296057c02e88c481c3031c00183d906c2009c00485f501c205e402e88b681c3058401340d9840e139a03bc077018f000c0b74077818e002403b896f085a14e429d84530bea250c55c802702be2be445d40c780060f641b04077804e03c4221807711da031c2db85f101e205dc0bc8955117601d409a846280ef110c01380f1001205dc0bc816112aa22ec4a1803700ae01d411b813512ee118c2f58a9f0b9a057202ec05715f1009e013805d120601dc07a88d6818f013c3094077810601dc004802700ba240c59e803f000603c40958219018e06ac0d88b6312e1031e143827b12de04d4063816f0e5a12e40e140c792de0c84192851112ee0c5402d8b1280bb000c013805d12e212e40b7405d8006009c14b80f1001214ec29c810f091a01dc4b78443082a119c2f5805d0c8a1db43b284950e5a132406382c9156225dc0708942818f03c40048437025204344ba405d804e01dc4b78415088603c400184670bd6168c05d853906420c940638407086e04244bb805d128628541df85b880bb02ec572818900ba036448d4109804e01dc4b78415088603c400184670bd60a5c00483d901c205bc4a185f506c1031e03b8003064a00dc190802712de105422180f108ce17ac54f8297001209ec142812f018e25dc2e6891b02de03844a1845b029e056a070ca9f0b460ae40848a150bf613cc27b85530ef6123c3ba40c7800601dc288832080ef000c0788009021e10b423d853b0a721914208802f88a605ba013c003052e03c4004853b0a72043c03b802f085a009c19e817d0ec9009e017842d004e000c0788009021e031c2908523131203944ac40c78a7614e44c8817b070a19340c3402f80ee009c0178003052e03c400480c7086e0384221810b17ca2642085ca9914c22e3a070c98b13460cf41c28770818f01dc20f8027005e000c07880e10886119c31585ed07020e145348a99018d038603b841f004e00bc001829701e2002429c810f13160cf43b2864705960c942d580370bf204b40d58b05176e268203bc027000603c403b898d0982262c221862b07020e14063c9890a3a264203bc027000603c4004853b0a72043c0708077086e042c09b83810ece193406341378a7614e44ca846f08f61914208410b80120f641e983d70886071c0c689970ab62eaa03bc02701c2000c078800900ee1184190876707020e144cd4077804e038400180f10012042c03b83850ece1934191832103020592070c02701e2002428e80e1021601dc1c287670c9a06044cf8165026d0606004853b0a72043c2ad8433030e237a085c0bb04f60f4c04180fc81c3110c50f80270a3a110c0788be500ef00244d4855b11c5009e03b800301c2009c460810b0152236a0bec647030d042e0048b3d00062644211829701e2156c4c6810b02f6149c191417b8ece0dfc293898882170ae44c5832508861d9c321876d0eca119c26a848f07ed009e0708077007e0024013800300122cf44c880f1021626241bf876708f60c82085c10b00122cf4078817b0456262a0bdc959131a264421184430cd617b4534802b01ea236a015c02b11b9042e0048b3d1322108c260898b021612e44c7410b81e200245c3894700b62be2070c00900ee2cf400180e1067a0cfc085813702ca12dc0b74165885a03c4004853b0a72043c4d481650822115c229894d15da269a0b2c6450c9a0c7c1bf8996826f0024098855b015e231a098c0af1159042e19f810b030203d446f88ad00962ecc5c8410b80060c9419f8009007e01ac02380f51582237a070c07700060a5c004864701e21d9401f853b0a72043c06d8325085a061a06dc3d9172a01aa03bc003052e03c4004890701b61d9403b87710a562424191837f00ea244206dc009067a0cfc486855b119d01de0018297120e036c03b89090a3a000c483800904f60a14112812f006e00ec45880ab119d036e004827b050a10cc21b8c3f121a244419e87710ee6137c3a440779202)))) (q (q (q (ReplayFast.packedGroup 6 0x24dc213803101b6252c0aa8a9d0af225fc1748a8a804f14a4002896f131601dc2948005004e14ac001893702d623140a98155129615a4485805b12de26541c087b7035a2c3c46f40278a5200144b7898b000624dc01388df005e010e05788c4800b010c001853b000a007c4b5803102da12e44c7843f00a201e40c3833b094610bc4c8804900990146001801f02da25ac01881ab020e15ec2f681cd0a2d01362958988800b010c026805109720012017c05d161d001617f8003000a24ec0b6810b006601bc036894f00ae0d7447a400580060494002815302c224b42b48ae511fa24fc0178108800b10fc17f84190006147c29581f70ece00140c185151259049621f82ff0a7605b4013818716320cec2f6857b173206ac251842f025a2bdc092412d80620f641e983d711c601242958baa8217000c49d802711c10146021804d05fe02bc02884b91191014600188b502da00c429d843f0a2e061c2f6833b0af62e640d584a3085e232c02480b2809b000c4988051035a235c085804d015e22ea026c943000624c420d8033039a013458f88ec8217000c4988051035a235c05780db11750146001893102da014445d830d0046041c2bd8b8080a30a1c13d800300a206f4498841b02da12e44b980db128617844b440db806601ba028c003126205b402888bb00f20a1c140872d0972060c4b9894303ba07443c14051800624c41868023020e12e42bd89730bda10fc58c40438a52000c02180510a3e10ea028c96f00a201e6295822e80a300444b78003126205b44b881af084225ac1e983d906a60a1c13d81bf0a7614e43da866d0e5a0d0426484110c06235c5588acd12860134476404387a60f641a985290006010c20f851f087601e406d8051003e06e4018816d171a041a028c0db00060bfc025893d00a20426295893481b7000c143827b037e24dc4c581af067a1ed4174897e80f300441e983d906a6000c143827b037e14ec29c843d082201e449b898b035e0cf43374079822211042228079128e0cf4374407985fe08bc28c899280ef0bf44da404b883e00c40d78b028087000c4c68939133e05b417f851f0022267c001853b0a7210ec4d48043087a111420881111299010e0018939006201242958996804300440e181bf00f229c200cc28304f20882008c0770022042c20580110096010c00c83ad004211ec1b484d080330424008c019002204b4370821b0baa293406d86d10b921a840af83bf00da001a0afc1b1078104b60af8723030207b40f981f10d36196c3408a5f025a1b04380813506d6122a0afc15f03e219f432f82a507c20a445d789cd03e6177c27786350ac604d415a8667049a096409c82ad150e198a0afc2a503da07cc14e815f0baa177c52685630456059c34a83e10522302c2a382b509a6123412c8ba30d0908ae2ef85630baa2934152822b0cae0f841488547026a0ad4246863d04b205f411f863a8457060452f83eb0ba618a45ac84ef0bbe158c2ea8a4d054a08ac35e83e10522302c2a382b509a6123412c8ba30d3908ae152801900220b0c12a8b4b026a0ad4389828d08fa1abc1d28265173a0efc036415f975e0f0c0af86f88437060416083c306d20d7a0a7c28d029d057e1b4815e82570fac09541b183020b041b9835e80870eb402181b084330f840d341f7800624d4498837f1279073e2af85468373000c0d7801e82fb0a1c0be4181830201da0c4c3e306ee02f41db4181831206041ef81cf0d9500861d68043004206c61dc86ec830306e40d883eb03020fd20e7c1b90362062425286f908bd06e60c4836b096a1a3c0f686ca83631b9c25a81ed0d35060625285d30c5206020d2c369094a117a0c6c2a900e1062616082bf06e212e44e04187883200c40b68a628303154415282ab096a1a2a0bec003037d05ee139860a82cb000c143827b037d057e16082bf07ce023c1aa415d8aae0ad209bc51d064101de09b807682b703bc2ba859f0569025604a82d713a504de36c815b0e320a4412c81370569056e152871e829f096415a412d85820afc250812c826f167452685c90e0d025604a82fb060e28da09ac291181904be15289cc825b0f9c047835882570dac1fa410b87721c2a084c3b90da1036e02186c5057e11ec1b9832080870044173801900da010c15f80db098e0382078cad50711038623582f9061e0c1452040db8086131c07082bf01b6031e17582f713b5010e02180c681c30afc0d240db93aa036618189e4818f0afc06389d913c60ba44f540c7857e031c17a8301147d031e15f8a4305de291a021c043057e031c4ea82f113ad031e17e82eb13c1010e1828042815b07d45a340a787960fd203bc13d0d55012e1dc870e80870afc18582f9147900be220830308322ada015c18f0c7d009e19f82308013107c01540038a7214ec00480f100060afc57e84390f1e00bc0258043131201dc4ac8b310ba2009c4c580a715620dd2053c94702ee25e40e78b090bba264c22c898e80ef0024001843915fa0b145e685d0804f010c01380028087000c021843914f901ae30789188097000c599806b005e012c4c5406b80060c64598404b805e14744c8841708c214ac01780030f1e10f421c80f112f218744608b9f00962b82017c06b005d01d60b08177128100be0578009005e231c2ad80ac805f0da4001878f087a) (ReplayFast.packedGroup 6 0x26a42218ac5041617b42f5857b153e14bc08d860f000224941718393004900ae0028023083601440148031008e00cc015805508862b1402085ed0bd615ec54f81190c1e012407a88d48093082c07389290092232a019c003050a09ec0028223008e06bc0be8794805300c40238023000a000c1ec83d307ae24d44ad841b02e225f456285ed0af6280c48485cf133600cc212811700522eac1a880568063011c0118005006225b4001893512b605c420d853912fa2aac5628207006617b42bd8b9909da10bc02bc1af132d00c602380510046001402b841b006225544b4817108862b142f685eb0af62a7c501860f01ce240c48d88bb006a0126030806c806300c44ab816d0886106c5cd8ac5038e22e42f685eb1202016454f806a8063106c0b88b43009201745cd898500de00c420d85390af62e6408d820709da10bc0d7898080bb106c29c83d7117e232c5558ac5040e17b4534857b165a2e64276842f0a0e231c1d288cd092a0e54444404982e22d0c20d8049130a0174037c5ed16fe141c4c3405d8aba241402c80df1239012602d81710aba2d0c29c8aab040e2bd4488850709da10bc0244059816a00d4166405780060f641e983d7126228842218003125e05dc5cd81c7116a2c8c47e404b8e8e17243b34049921a244c220804a808f008c0c5800500460144159805709a6000c20b8049126a05c4019897d08862e344be82f308c215340018935008e045a024c2b300ae134c0018417061e0bdc1848933009222fc4bc817105b2260425f8983087e16142f6857b035e045a02bc2b300b2017402b82f7061201dc0378639031501de17b80110a7614e40c58985130610d4558406f80ae0bdc001843f0316261449985cf02e224142c28a791405015e4cd818b0022000c49a81710836044429d8539086a173c2088909087a2e3450140518046014402b805900bb230c17b88be80b30c3c17d897c80af008c2308005000601440ca807504f60a1402b8223021a258c4d588ca80af0014011807508c2000c02881950eda0a0414284d30a0e09143a7876b0eae0f841488c0b0c4e158c6064051800a000c01184611455012601982f7005500ce4ad820b133500ae4c2820b12ad008e01180330a4e14e400280510a36000c29d828704f60164015842b085206fc001805d0092015c0378935127a24c4182810c80af258c02b810c80df01bc0d7899712e226a41828b4480df1cb4393820b12ea0c144cd404980ba000c45c88b500922e2c465405d8006017445c8169116900ae29c853b00b2000c143827b050212f4037811118a213040df802b00ee017445a402b937e00aa037c0110a7214ec237841080bb000c0b58175125d0166008818f00b9015e4ad8955060a22e202ac00300aa24bc49e820d11f90156553820b041e2402019c023030a0014019852705020a1402a850f04890156287805907ae2a6c00687c0806700cc037805700da00d402a407782d205544a0406f8502041202ec47301410146001827b050a146c1114033850200cc608806c804f000c49f82091225008e00280030046009c0c8805b00a22c3c02ac3d907a60f5c53940518046000c0138b230321009e0398023800624dc4ae816904f60a140cc80230446268c105874702f6000c49b80270e4e06bc0d68050804723144ae851d01e500162948005004625fc02e88c500de015c001893700e62c3c03681530306237c01c894b035a25bc02a8b990af2168c225835a80df23cc02e88c50502028c46f80331536041202ec9b50152237c07189b680a3237c1a8899e8047008c028805d000614a40118065032601e4002876d0ede14ac037404d806a03f2011c05d000a008c026851f0a5600bc03b818b0c8201e40018039015624cc4a284650bda17ac2bd85a3166e187c46c88ef069e18b2055c18b0072190403c82f708ca17ac2d18b1f0c35011e0018935035e011a026c0270a56062a023c62f0315008e02e85290c8201e428f85130a5600bc01185eb0b462a7c0238953133a261c30f860f11f203fc495404787ae0e9403c8047009901e6001816d02c224b2023c003004617b42f5857b0b46011c4998945166e187c46c8b1511dd011e54f804715162522023c003072a2b2c2fd8047125a2c3c59b88d2809b000c0c9804d117e230c1ca876880bb000c28982e5009a017445a88cd117e106c22080770a562b1446185eb072a2a7c5504077917e0bdc059405d80a201740998077000a0da41268003050e09ec262826304ca06fc03c88911092218441682910192163203cc079054a1e6415a859b0b4218a42df8b4b1752211a03cc81d03ae20f203bc529000a144c1b483d70a560e94445888910b6072c443405d8a5614a400282e5009a0174028876f0eda01be1b4876b03961d5a02ec04d00060a1c13d88bf0a56131446181bf00920bdc3964051861e0bec295897c809b000c0b68179116900be001841b082e24f2011c5ff08d211044a94005800a008c2c8805d0047001429480030086008c00f80af1169008e017824102da2e142f685eb0af62a7c08380010046184c45f40438006010c1a8804d003e22d405588d0809b06b409888da8087010c0578049800622d40d788c6808706e44c6402f8086262a013c003050e09ec0de835102f900162948005131625bc0138043050e09ec00181bd0356)) (q (ReplayFast.packedGroup 6 0x35e06b816d02de1b3c06280c902be0f84384415f87d21adc15781750d4a0fa415e82b907e6174c2e3839d09de2ca412f815e82eb0a3412c8171857a0aec00b826f04e2159a09fc247049207fc09f801c82df05b41f482b9057a0e7c2b085d707e60f8406b870882db1c1406bc16d01ae1c5c09e86d702161aa206bc16d056e0ae40b7896702da05bc1c982b901ae0f044bd40d782da05bc1ee83ed057205c41f982b7057a0ae42e985d50b8e170c1cf80d7071105c64bd831b117905be1ee83ed0a6a0af415d856682db1c8438e83e907c60af415c816902da028c35884ef0ba6171c1cf80c501921afc1578261165105b615e82b9073a2994051416b827a1aa20b4c2b7057a172426f8aa482b701a40ad416783f2150a0b1c3a7178e303c1bc837b097a308402a82d100a10586367815f83e6192a077c06704b603ba0aec38d078a0e420aac0f51836030a0a6c1f904be2fec121801c8297067413b81ff037e296c01d801c82930f940954131855a2d9a015c3b90b9200ac31283c90b7e046a010c3df0255003e007802080d7003c035405f801e017a02ec00f00b90166007805880af003c02b4055801e0152029c00f00a501460078050809f003c0274049801e0122021c00f008500ce00780328063003c018402f801e00ba016c00f005900960078024803b003c00e4125891a2fb2087c10f003a068c0148a530299047627e8201048d045e1e785e701fe0e9a02bc26100ad01be29c806e80eb0ebc03a40c785f2031a08ac25103ad044e21f85848037003400d4111884e0472048c003126d004e009809080af0ab402b406b80aa01aa073c28d0b190126130804880c70274031401782ba0fca007c0e7001e0a74109400f8262039c0a48113053e043c2468111001e005c25081ed0d261a3414883e50a8e07cc31386370ac60ad4126811682271234250811303da1a32089c113022a049414e8288824b000409281ed0d260a441f281f30a8e18dc313847f0ac6058c30b41498262039c0a481bb0dba023c364814b14ba055425284c502dd055625c84c5131e0dac36a414b82060a7c34483e502221b8c36a836b00e207440e984c5140905260738113021e0a740de413182261f7a096c0070279039e073863303e607bc3344125854a0a8c34b40e384be038a08cc24f0522203c2a24109821209b410840f387d61542073c0f301ce1b74132869f04c61ad40fa824d04221b32073c0f304ca098c0738119054207c433881090cf1046e1dc8076823307c433241178902185a056c4f70159043612c81f50421042e152810981ca1722083c069180903ce23e861681cf07c433040e58c4e158c0a740e382722a1a03ec14b00fa26e405489fa81bf031c4ea40db83c2314402740b38aae053a057c36d078502ae1da83f281470fa403b401b8036005400840a1854a053a03cc4a509de2b6a03bc3dd07e501d61bb83e9073d01be142827b0006088427640118022284a035c0110931017e0088be680bb00445e1405980222f2a02bc011177101560088bb680a7004460b405180222f8a027c01117bd012e0088ad28093004460340478022121a021c01116b500ce00884ae80630044280402f80222dc2016c011093900a60088abc804b0044208401d80220072011c261150d0016220841708c90006000851100520014011802508c2000c0c8802d00e60902016c005000600940118461005206440168073116e0bec4a2402d800200140018025004611840148191050a0a041228073005e00b445c82fb12ad00be0028003004a008c230819100e600a446682fb130d00b6222800308c2064403a82330a3a00bc25f85f300a500a6012802308c200140018191000a008c01280750ed60014011802500ea1dbc3b68001075a000c13d828507c20fac1f985d5149a1474111804a804f0f841f581ce804b009407f802308c200140018027033200a40128be908b6308a012c02308c200140018027033200a41ec8281050a009402f8367097e0d82013c05b07b20f4c1eb802680570f8c1db4029802200a429d853900562ac40398001000a008c2308b9f0a3a1184001828704f612e425f81bf08760904021872c80570a1c1408a6a80530014011846100060f641e983d702760664013caf5161e29ca000c001006201440118461000a054c5cf805b0b69009657182470291000600880290062011c02881110046118400280030a760f6429c83d307ae00045108443004a009c015845d0822133c2098055158a01042f58a9f0c1e0b8c48a804f02a202d45ef88e68057000c497852f0b9e039447e402780a200a400083d707b2000c1e98a21004a00140118031008e118413d8285004e13bc1d2882903fa14ba013c01100a200a400083d707b2000c1e98a21004a008c02381110a7614e449f845d0822104c16f402580060e4c1ca8397127e009448a40018022001401180510062011c08880030a7614e413d828507ae106c00084350b9e1044110843d08ba11a41d285ed0af6009c3a3882d1052046c0a0802d102a13dc48940278022008c20d800500a2011c29c853b022200c400084350822173c22e8029004e00ac1ca82de8057255c1048904804f009c4b240018022008c002805100620444230853b0a720004218841108ba14ba000c0050046106c0288029008e1184015895f1302) (ReplayFast.packedGroup 6 0x58e15582d482ab06f41418a190031045e068802f0052020203cc0c100f1034e0438184801b3194006407981a203340b1400d80f2039c00683ad077e045c1e185df0ac6034c5d8804d0a0629bc0aa80510116140c14e852b0a860a0c0de803f1125034e0698ba5009b087c0a781ed0fb5003614e804d031e022c00680f181fa0f3c1d3400d853a022c0068555007e06f40d083a90a1e141c02c843b01e1003600683a707520f3c287807d01f9063e02683a706f60144607817d897e316208bc36d06d6220a03eca85006a0c9a026c0ff031e022c14e804d022e03f41e8807d097e0d9a03ec08b0c1212e40c0807300f9045e07f8b21007e065403e404d86e6045c0268bc482ab0dec1d540e7904e21cc43f802b817a00aa03ccc6500f1023606880ff005e00a4511407987d614d403c83c707ba0f7c637882f054a0a3412c814f0f92166c252808d018a034c08080ff109607d407384790266066c0ea81e50ff102365d881ed0ff101e60d5839300f2034c07f8ba5016605f408c85d30bae18a42ba83eb0556154425280c5011a0c440aa80bb0349063e06880cd0052063a0d2c29d06ce309c19b80fd030b022c017415581d201a440e885f0056216203cc079030a05540be85d30c522ec408c82ab07d6153c2778551094a022c14e83ab079e0f5407e835f007e065626281c082f71d2c12e817a82ab0e4c0d58bb10166061428182a5011600341f5829d162e0eac1d683cf07aa0de41f9814701fa177c2528035007e05542b1835f03820a0c26180430a862dbc126817a830b2ec41f5805106f606140be81190ba60aac3148c3d0a9d064e1b687e4830b0dec0c2418f819a0a7401780c3010e03f41e8808080f3041414f83eb031e05f42e9862900f1063e0c28c59034a181a0c5c3a70a220eaa03cc55100f2153a0c3c52b033102ce05980b4830b0e9c1d583ad09de04ba0c0c08b024207020bdc2a503e60ad414682910e9505d614e86908277021c0bd406b985a01ac27f84b115b501ae021806b08ea103206ec44718e22f5c26580dc823331743f787cf0fd205d43f340d790d2218c2e4881e816b317405a81ed0fa502d615283eb0772046c09781470baa177c2238a4d0ac607b43ec87d1052215142a3813509b613542478687016902ce14682a507d631740c080b30dea212c3fc8895049e046406b87c909ba135c09d4181851a0a941f5812b84b20ee400b40b3854a02cc095417d87d600841f983b910c502361df808c82eb17242e5812a811b0dcc0464163805e00a40ba401586e6058a005c0150016030a0aeca8d01dd041e0ae8573020d05ee045801c82d702f40754159834619dc00840bf84be047c0fc87790032090c60f819f017e00720a4c41d00ed04ee25484a700ef01dc582413987c20fd42e58b60825b14e454440b589f2164c05a40778bf201dc2b6410980ee101205ac0770add029e03b85528107067c02e407189d213ac02a40138026228443a813d106e0964084889a802705cc03881f10106027c5d88bf5174a12d40f984b30fbe1cbc09d813904f2035400980b51851020e04181ed0f11020e1f08c6503da07cc3fd880b0e7a0a940a485d50bbe29342b18c7117ae053c269848d17461f52038c17307c201c45fa8ba510ca1eb41b58b61092a021431186250b7a16fc053834880e31fac0b9816b10f21eb4632886502921754526807110421724436407190f20aac3d68c6510ca05241f0836b00e217642b585d5149a07ac0e9875d023e04b405880831802295c246854109a609945f0412d80ca04b206dc19d053a0ac45da8489183a00cc0f080db017e29440fd83d702b1055e1de815682f3023c5fe4175866e30ca0b9c87703e207b43e28ba5101105b60e980b082d707c463341698086052a0b0c3e1004e04940a340f189fe13ec012407780ee1c5c382816b07c602f4078415f84b20422072c02f0209035e0728bd680ef01dc06b815e811b15442a784a509de05ca044c089011a00720afc3b90e11035e03b80d707721c32078c2b7057a137c2e48aa3071d035e06b8077076a0ee438140d780ee0eb41de83b901ae1b3c0e5847d02c1035e1b486eb06d611ec37b832f06be2f3c19082cf00a901de06b816d02d203c429a83e100ee0fac15b82bd05720aec2b383f30bb216ec0af8c530d860efc4bd415f87c20af41f583f30bbe158c15d85350ace09bc4e6814708060ff409a84f90c1a18041fe840103da12aa03bc3e107d601dc35381750da501de29a83eb02f21bec1f082bd0576159c1f982690baa009c526848d092a151433984d30e060f8414d80770176126c32786d302be09341298b570d7103c606b80f10e2105e6381807701762f3433981f10da503c60b6816907d61b7c07886fd07be05d40af86ad049a09540b386ba81e30fac384807701762f340f8867a80ef0adc15e83dd01e201da0b4c1690e2d05be0a0802482d304f435481690e0905b615b82bb0e421c741f0816d0dfe0dac37283c303e2175433f8597053a0d141a381ed091a020c52d869882db035c38a87210e1a05b426f86b10dca2c1c0b7817786f6033405f8a2682df1c740b785a10b7e0f0c1b4817180a22b1a0b7c1ed026a1a6435f804f14dd05b6386871d07c20adc15e83870b8a188438e8c710dc905a61f1816882bf0af415d83f302e2174c13582690799))) (q (q (ReplayFast.packedGroup 6 0x174c314836b0fba061402381eb09521d34053847d0bd600340898373107a01a4189834302d9003e14e82af001e007e0ce809b025a127c02180331831003e08c800707be004c157829d076a0aac1d9814709de129400f81eb0e8a098c04580ff013a0924123811d02820a0c007408b855e0a7408280cf019604ec05c804a803f001c00983b507be0aac0a384a7094a0ecc27a84f10042175c2ba82af0baa170c1b5829d0356030436d887106ee022c05e81e307121d8427082c708fa029c0a285790bd60dcc05884630992024400f8a0f024206dc05b80c281830ed41d984ef0556175452680f1052607ac3ad854504c611f4269800d16ea14ba04dc19d055e0a7452d8165010e030414481db0136052a037c2af04c207e45f7829917e200c459480cb019e0314543815300ce03a405d8b57044201bc093810f0ef101fe064807e81632e640778110812f13dc1d0404b83860704141819f024201741234045800e004a006c5d30baa18a45268551024a151a003c045001a012c07d8129012e001c62e8a2d01ee017c1f5804e812f0a94150884e80bf005c12a805e8127097412c8748810b068c001405f83e21e7a027c1f10f7d012e003804b145a064a025c045000e2f6441f886b07d631bc434800d0f520fd40c685d50bae12945268575034e134c43180d7077205dc02580970136013c02f81ef0eb209945fc404b85620414062807f00961d6203fc06704ae03b2031c25102d501161b58044809709940724045809607c40318007001a012c5ec87cb0f4a04d42d085bf002a01141e14063809607c402580210bbe158c2eb85750baa29341ef80f908be001c0068bd903920e4c5d88015018a018c12a813502ae1ee2031c0dd0f45012e1b580070252012c0a183df07d60fd409c85d90bae210c042856b0aea06340f784a50ec211f403f882504a2018a03fc17704ca0394049804f0162048c601406390e20ee441280bd00c5012e00687b10f3a1ecc00683df07d60fd42eb8575031a0aa4252807f0f5600ac3c9829b0096093412b81510e55012e61683b909de0ac40ae806500ce01a439587a708fa09941df8b7708ee06644ad852f042e012a0aec3b902ab30d40764151813e039615881e116da0a0c5fd80e4828721fc04280a882532f6400340d383de1d82054c3df015103363938b610e9502961de83b90fe9001e00380cd002a034c05240fb851e0a443de40f7877a220200ec029003902fe14e80be819b0cec0664003843a000a051c3af014503c61d88188815b0aa405640e7801a004a071c2ad01c502b606480ac81a70db40f687f2819b0dac00340b585460a9440040b385220582052c007002a064a046c84316c21e72003c393014a0034059808d016a001c11681c507d6117c07c83f50b96037205ac1f10f1902ce0f680a598de02943f387ef001a1e0402680a982722d8424a83cb16910296637800d006e0fac1fa85d5149a31340528139034e218c26f800700a6207a052c00d189a1eac003802b00a61e4a047c1f10ef902063c687e1051e3032026c781010a1f9a01ec339007900de19487f0800f00540268037013a001c040807300da2e840c1817f006a089c28e80ff075100de0268037031605f43034037800e01cc068808100da2c8401b818302a22ba411383670a3a2c2a040c00700e611f413280e6809b013400ac3bf08f600545e2404d801a050c1b484c7010203fc04e80d301e2023c1d683c30bbe158c1c9804d014a07c405940a5823207a43d887ab00561e4a040c143098e12fc1b48001001a0d9c62c8337066a04a40c581a9018a040406680d101e2020453683ad08120814144828b01ee03ec1e185df0ac6175c2ba85d5149a174c3148c5d0726013402380a500ca03b407480a902aa313408c40a598ba02940548119028a07a40e980690f6205544d840a984b202d2023c3eb008e1542052c0a5015105560138545041a207c24a8792828b216442f802b103903c600680f0828700340a180ff013a062c1ea835f03b212f462a80e701a7144c0694143801a0d841b28c250c0e12c40c580d114da03c4094c5130a562c2a08bc799002d03c662a80e783222c340cb404d809a039a060c19d0181006601b80188133047c5ce80190322016c00880870131006601a80190fd902a64fc80a9136503060a18289040205140b440a5814a03b2007c04303fe003a01cc0391671026608f8be114ad023e2d283a8810305441d2401d803a04ec040408d87c20f7c3ff408b817a0ee40ae83f080f30f3c1fc401586e606cc00a4071891a0a6438d401586e60054017809906ad01ae0e181c1007e00a2031cc3501d5014e1308166808f117c0b1400d80a62f34006808f00d605dc583808d020a09fc511805f053a01e41408c2d07ce0cbc1b7858707b60b6c5fb804700c6295c039406b801a014c583817700a1014e0068177053a01c406080f501160144029827d022e0ea407885d100d503c6114850d0441034e29583a8818301c40068177053a030406980f1022f041413e851d0a560892069c0c100e2034a078c155024e0142069c29d01e10306006817701820144069400380060852069c071001a030414e810500f20b74035407984fe04a40de407181a603fc0068177053a01e407e83d1022e049c0d2836100e212ec1014079801a03fc03c4185854a) (ReplayFast.packedGroup 6 0x46c402400783da0074001833b05220f8400386830fb60a94008800d076a175401389cd028e29340f884f509e2120c0a48c708023039c047400780060cec1f0826103f2014c009800d076a17542e18a4d000e31c40f9848d09a610740078039054a1d0c121829b160e0f9c00d8011100e2d5c044833306ee02ec01ecc0906b100e61f081df03e227340a3865d09ea13c42418076803b087c01e8003003a09740f687e30e6e11f401c83b506e202ca01cc0e703e21dfa00ec003043e007414883e100720ad201ec01d07c2000c09a80398b4216fc006801300672c1c014c17700430dc40b8401f877a02ba00ec01d03da1f3200ec25505221d542d085bf07c20034073801d0fb60fac08d87d2803b079c3cd83eb02361e5a00cc0ad01920ec400e4009836a038406f400787c22f5a002c3b507d60aa427b8005078a2732001cc5d000500165a580c9012d000e0028007003e002444b8899001a0a442ea85df149a158c6388c0d09a6213c1578019053609840fc800f16ae1d7c11187bf0006079c0ac88008033001444c8291181a213c419814f016a00640274009803e001400380210536004c1da800d025e175427b85c3149a00a4426889503e61dcc51980090f7a079c3ff4029825e13bc15283eb000a0a446388bd7002e134c246824d04ba00a43a88ba300bd00a614d82af03f22b9c0078b570ebe088c02e8003034607b40f8878480430a940028045076a003409781470baa177c27884f509ee29342b180a110621a8c40b829118e22f5c15a841d0906024c0538a330bee1f440f38496803f0014435801f053600140038013076a00342e985d50bae18a42e18a4d0aea2d2c3638869107e07e413082af10c600843d48295034e009c269841d09aa12445ab82230176000c3af802902b21f9a014c3b506ee00342ea85c30712175c2ba85d30b8e0ecc27784f51652042406285b700ea2cac074402180de00243ac401f800a001c009800d0baa293406b401d9826018a00cc2af053a007a007c299055e09840fc8b570ebe088c5f88bef000600c400e400d87d202aa002c007001a00141b580131752177c2b1800f003207c43d281350f9500660068005001e00640f981f114661cca00cc00f001a00140ef400f801a001c002800f174a004c1ef801904aa07b43f14019843e0ed41f4801703da0a44408400f801a001c009836b175207cc2ea8a4d000a003c1ef8a4f013612345eb877a801f0a74006800700260dac5d481f30baa170c1ef8005001e07b43a18009100d003e006800503da1f6c408815f100d00260fc825f023e08846238536800b00341ef8007001e0dac00980f903e213dc0f98019000a1ca40f6877f0f46099401085d5149a0f7c1b5845f094a001c63884d31792006c06a8bb0800b001c006800f003200840f985d5149a170c2e985c700260dac0f881ed03f20a6c1ef80f909de0ed413082af15ce2a1c06580cf006609841ef80f909de2b9c06580c5055e07e414d845f094a13d4278865d0e4a1e343c3847d029a0a44638854706ee01d40e584d309b6123424783c116ae088c08480a7007a0b9c05d80030afe16dc2f58a5900f60e240048a1b000a27f200cc02103e60f7c1b5801301f213dc00c81ed0baa293406d87370fc2099423e8c7109a6026200cc01307be0dac1da81f303da07e407c84ef04c201245f781f9183e0a6c1578ae717e22a1c06580cf005204ec0968019004a05043a0403381c62bcc02b822316ae1d7c0878002803b020c5734019975e1754526812f09de0a941f58299052231c42a3801709a612341268b570036070c035827f0b5a0184594400f801a00842ef85630142175452683df06d6117c2528007002603e427b84ef076a07c415283eb001e045c3c881ed049a09743be81310199003e00680210bbe158c05083df06d6117c2528007002603e427b800f0522206c0f687d914be05ea007c00d0042177c2b180a107be0dac22f84a5000e004c07c84f709de0ed415283eb002e07b4126825d001e2e943e6400f853a003c52f87d9004e0abc246804b0302021c02e813e801f1d2c39a8027091a026a006c3df000e004c1da8b6b001a0dac1f885d70aea1754526887f0a661ecc007801d0032211200ec0c900fe1d8c132847d173a026403284d301d2150405d807080330a740fc8261055e01bc5f88bef0ec602fc1b1853902dd003e43f882701e221ca006c00f0536001c00980210ba618a45a585d5149a00345b5808d055e07e4130801915e619dc02b875f044a088c042801080330dac1ef83b50042174c3148b4b0baa2934046801d05560ecc0a384ef15ce032c00c85331899006625281f903d61cac5fd814d00a22f42007c007002600345b580210ba618a45a585d5149a0dac1da808d001e006451980330a66034a019c3b50042174c3148b4b0baa29340468a330bae15d4395806704b6055200cc019003b0dac02687ef01521e0200cc1e90f6203c43d5400f8f2614cc412400d800e2dac00380130042174c3148b4b001a003c06d87dd03d61d34132847d06c62e7404c80190072016c0368373026d003e006829d04c207e460f8bef055e2fc40188ae7019e032c014877907b203fc00e400d800e004c01085d30c522d2c1da800f1086204c5d280210baa29341ef82930a8a135c0138493091e1acc2ec85bb0ad6)) (q (ReplayFast.packedGroup 5 0xcbc00a80011876312c1ed84ad09620de4016802500de0082003c023000e149c28781010751001e002800b00362bd401182af056209fc080810301ea310c2aa800700ee003c0ba801f00d601641d5401b804600141df810103160ea41bd850f0035008e00a8023000a009a011c02300e2010401a8bcf001211bc23e8475004a015419a8367013e019a011c3bf075a01c405d800500ea29bc08280c5007e008c022805700c203ac0fa82a10ae2162411c81330966001a01fca6f007e010401a80050a4e061c03bc2670006025203ac09f00e200fc01a852b0a4e0664033405780460964022403183da0192013c023008a015c013810b006101c60028ac300d6062a00ec071003900ce02381ed006501c60f6803c80df0b4c03c406d81e20142035c37b0185000e001867480cf000c39f406580062032031c00310310186001884680bf000c420405d8006214a02dc00310a9015e001888480a7000c4284051800621ba027c00310050136001889c8097000c43a4049800621ea023c00310cd0116001885c8087000c41a403d8006208a01cc003107100de001883a8067000c3fe403180062232015c00310f900a600188a2804f000c4474023800620aa00fc2750b29005e0018730801f000c3c5400d80061e82003c00310ba07b43fb4005827a000e0028bf5000500160068005000e008c1468259001e005c1da80a5002a004a007c00d004e0012006c02907d600ac08d801f00060aac002800f001a004c61d84a501e618c42b180a1002a2162007c00318ca07a4007402b8006319401480050bbe158c0508c4d005607a43d540298052001401581ed10e500a6002887f113e00a4151828d04b20ee405e83e902b6004c00a8890805321fc44f82a307ba0a340954027902200ac4034023800a1fbc01587e880230f8c008401d800a1f5a00dc07d0185005e1f582a5002d004626f85c915460e42007c3e107ba1f0a004c1b50012038406380d8800f0f8400840058052001c3e787f100061fbc1f0803300260ed4002800d0fba17542eb82af03f209842e18a4d0aea006c14c800f17de2fc403784e9004a00c439c81410045006e13081f9055e1fbc1f08781175a086401384d3091a0a6c1f38b57003a006c3f440298052001c0018c6503d21e4a014c007000600dc583802900260ed415580031462051c2528c3a806f000c6328036803b0f64198401b817603d41bb803c80230f744024007800e004400d81ed0fb1006e0018053002607b400e85d310220a941b8832f00350076051880480370fa43148b890aa1004600381ed0fb2000c00885df0ac602040f98741023e05e2008c81107d6) (q (ReplayFast.packedGroup 3 0x4004800f0002002408680070099003e02d810b00a5003603680488017019c5d2800a801300ac02f800900a1002e00b800c800301740028039000204540144001800205ca004c0190002012a003c1150007004c000c015000e00140008bd9174a000c23e80088007009c034807304ce000c4de8017007a02f40284009800a000400a8bf5004e2ec406884b5013e0ac400381e116da09e40178c2701fa2cec587803b030e0022000c005003a00040058031000200cc0008005002a009c0058259001e00460f6804e801f02f416383bb09be041a005c005002a009c01e804900a2011c05e82c707760042000c37107ce) (ReplayFast.packedGroup 1 0x5000200dc021800700c631140014007800a00040058a3300390006001800d0016001c00081ed14660192003c00102be002c51980108003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18355 : (runProg 6 (evenMask 217) (s18355,get4 s18355 0) p18355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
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
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h8 h12 h24 h56 h64 h72 h76 h80 h99 h103 h106 h120 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u79 := (R (R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96) u112 112)
  have u78 := (R (R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96) u112 112)
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have good : Claims4 f s18355 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5558 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1293 93),Z7009,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2500 49),Z3821⟩,⟨⟨(R Z244 u77 77),(R Z5754 u106 106),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u93 Z1492 93),(R u124 Z2674 124),(R Z4368 u127 127)⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z6192,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,Z1831,(R u124 Z3034 124),(R Z4620 u127 127)⟩,⟨⟨Z1019,(R Z6584 u99 99),Z1019,Z1019⟩,Z2151,Z3498,(R Z5420 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5602 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1354,(R Z7531 u99 99),Z1354,Z1354⟩,(R u49 Z2529 49),Z3876⟩,⟨⟨(R u8 Z354 8),(R (R Z5855 u112 112) u126 126),(R u8 Z354 8),(R u8 Z354 8)⟩,(R u29 Z1554 29),(R u120 Z2776 120),(R Z4428 u96 96)⟩,⟨⟨Z921,Z6268,Z921,Z921⟩,(R Z1865 u99 99),(R u124 Z3092 124),(R (R Z4731 u126 126) u127 127)⟩,⟨⟨(R u93 Z1077 93),Z6660,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2212,Z3618,(R Z5449 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5658 u96 96) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1406,(R Z7735 u99 99),Z1406,Z1406⟩,(R u49 Z2577 49),(R Z4272 u96 96)⟩,⟨⟨(R u78 Z502 78),Z6000,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u113 (R u65 Z1704 65) 113),(R u128 (R u120 Z2877 120) 128),(R Z4512 u127 127)⟩,⟨⟨Z971,Z6408,Z971,Z971⟩,Z1940,(R Z3179 u64 64),(R Z5338 u126 126)⟩,⟨⟨(R Z1144 u88 88),Z6795,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R (R (R Z2290 u76 76) u106 106) u112 112),Z3677,(R (R Z5489 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5716 u96 96) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u124 Z1443 124),Z2628,Z4318⟩,⟨⟨(R u12 Z579 12),Z6088,(R u12 Z579 12),(R u12 Z579 12)⟩,(R Z1788 u39 39),Z2966,(R (R Z4548 u96 96) u126 126)⟩,⟨⟨(R u24 Z996 24),Z6520,(R u24 Z996 24),(R u24 Z996 24)⟩,(R (R u103 (R Z2025 u99 99) 103) u111 111),Z3333,(R (R Z5371 u96 96) u126 126)⟩,⟨⟨(R Z1198 u88 88),(R Z6848 u99 99),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2332 45),Z3765,(R Z5530 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5575 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1321,Z7131,Z1321,Z1321⟩,(R u113 Z2512 113),Z3843⟩,⟨⟨(R u78 Z282 78),(R Z5777 u126 126),(R u78 Z282 78),(R u78 Z282 78)⟩,(R u93 (R Z1499 u77 77) 93),(R u113 Z2720 113),(R Z4378 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6208,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1835,(R u124 Z3080 124),(R (R Z4667 u106 106) u126 126)⟩,⟨⟨Z1030,Z6604,Z1030,Z1030⟩,Z2158,Z3572,Z5425⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5611,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1358,Z7542,Z1358,Z1358⟩,(R u113 Z2549 113),Z3880⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z5914,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,(R u29 Z1566 29),Z2805,(R Z4451 u112 112)⟩,⟨⟨Z927,Z6284,Z927,Z927⟩,(R Z1869 u99 99),(R u128 (R u124 Z3096 124) 128),Z5315⟩,⟨⟨Z1091,Z6680,Z1091,Z1091⟩,(R (R Z2240 u99 99) u111 111),Z3633,(R Z5455 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5671 u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1410,(R Z7776 u99 99),Z1410,Z1410⟩,(R u49 Z2587 49),(R Z4286 u106 106)⟩,⟨⟨(R u12 Z522 12),Z6016,(R u12 Z522 12),(R u12 Z522 12)⟩,Z1733,(R u120 (R Z2889 u88 88) 120),(R Z4518 u96 96)⟩,⟨⟨Z983,Z6424,Z983,Z983⟩,Z1948,Z3228,Z5343⟩,⟨⟨Z1148,Z6807,Z1148,Z1148⟩,(R u45 Z2302 45),Z3719,(R (R Z5502 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R (R Z5723 u96 96) u126 126),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,(R u29 Z1471 29),(R Z2652 u60 60),(R Z4326 u96 96)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z6120,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,Z1819,(R u124 Z2976 124),Z4554⟩,⟨⟨(R u24 Z1000 24),(R Z6536 u99 99),(R u24 Z1000 24),(R u24 Z1000 24)⟩,Z2030,Z3390,Z5376⟩,⟨⟨(R u24 (R u8 Z1204 8) 24),(R Z6852 u99 99),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,(R u45 Z2383 45),Z3773,(R (R Z5535 u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5586 u126 126) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1330,Z7312,Z1330,Z1330⟩,(R u113 Z2521 113),Z3855⟩,⟨⟨(R Z296 u72 72),(R (R Z5788 u126 126) u127 127),(R Z296 u72 72),(R Z296 u72 72)⟩,(R u29 Z1504 29),Z2743,(R Z4404 u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6224,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1840,(R u128 (R u124 Z3084 124) 128),(R Z4687 u126 126)⟩,⟨⟨(R Z1037 u88 88),Z6620,(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2162,Z3589,Z5431⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5623 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1368,Z7582,Z1368,Z1368⟩,(R u113 Z2554 113),Z3886⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5964,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,(R u93 (R u79 Z1593 79) 93),(R u120 (R u103 Z2819 103) 120),(R Z4467 u127 127)⟩,⟨⟨Z934,Z6364,Z934,Z934⟩,(R u109 Z1905 109),Z3105,(R Z5322 u112 112)⟩,⟨⟨(R u24 Z1111 24),Z6731,(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R u12 Z2246 12),Z3642,(R (R Z5462 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5688 u106 106) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u12 Z1416 12),(R u49 Z2591 49),Z4292⟩,⟨⟨(R u79 Z556 79),Z6048,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1754,Z2942,(R (R Z4528 u96 96) u106 106)⟩,⟨⟨Z988,Z6440,Z988,Z988⟩,Z1969,(R Z3235 u64 64),Z5354⟩,⟨⟨(R u24 Z1155 24),(R Z6830 u99 99),(R u24 Z1155 24),(R u24 Z1155 24)⟩,(R u109 Z2315 109),Z3756,Z5512⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R (R Z5736 u96 96) u106 106) u126 126),(R Z191 u76 76),(R Z191 u76 76)⟩,(R u29 Z1476 29),(R u124 Z2662 124),(R Z4342 u106 106)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6144,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,Z1823,Z3011,(R Z4584 u126 126)⟩,⟨⟨Z1004,Z6552,Z1004,Z1004⟩,(R u120 (R u103 Z2059 103) 120),Z3432,(R Z5383 u106 106)⟩,⟨⟨(R u24 (R u8 Z1215 8) 24),Z6869,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,(R Z2457 u16 16),Z3799,(R (R Z5541 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5593 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1347,Z7495,Z1347,Z1347⟩,(R u49 Z2525 49),Z3866⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R (R Z5816 u126 126) u127 127),(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,(R u93 Z1531 93),(R u120 Z2763 120),(R Z4419 u127 127)⟩,⟨⟨Z906,Z6252,Z906,Z906⟩,Z1858,(R u124 Z3088 124),(R (R Z4704 u112 112) u126 126)⟩,⟨⟨(R Z1041 u88 88),Z6640,(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2206,Z3613,(R Z5441 u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5645 u112 112) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1381,Z7691,Z1381,Z1381⟩,(R u113 Z2558 113),Z4260⟩,⟨⟨(R Z455 u77 77),Z5988,(R Z455 u77 77),(R Z455 u77 77)⟩,(R u49 (R u1 Z1675 1) 49),(R u128 (R u120 Z2868 120) 128),Z4491⟩,⟨⟨Z967,Z6384,Z967,Z967⟩,(R u109 Z1917 109),(R u109 (R u93 Z3150 93) 109),(R Z5329 u96 96)⟩,⟨⟨Z1140,Z6740,Z1140,Z1140⟩,(R u12 Z2255 12),Z3651,(R Z5471 u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5710 u96 96) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u12 Z1425 12),(R u113 Z2612 113),(R Z4309 u127 127)⟩,⟨⟨(R u12 Z568 12),(R Z6068 u99 99),(R u12 Z568 12),(R u12 Z568 12)⟩,Z1761,Z2956,(R (R Z4536 u96 96) u112 112)⟩,⟨⟨Z992,Z6504,Z992,Z992⟩,Z1975,Z3325,(R Z5364 u96 96)⟩,⟨⟨Z1193,Z6841,Z1193,Z1193⟩,(R u109 Z2325 109),Z3761,(R Z5519 u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5742 u96 96) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u93 Z1486 93),(R u124 Z2669 124),(R Z4362 u126 126)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z6164,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,Z1827,(R Z3023 u60 60),(R Z4596 u106 106)⟩,⟨⟨(R u24 Z1008 24),(R Z6572 u99 99),(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u109 Z2121 109),Z3488,(R (R Z5411 u112 112) u127 127)⟩,⟨⟨(R u93 Z1281 93),Z6890,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R Z2461 u16 16) u64 64),Z3813,(R Z5552 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5567 u106 106) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1299 93),Z7087,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u49 Z2502 49),Z3823⟩,⟨⟨Z247,(R Z5760 u127 127),Z247,Z247⟩,(R u93 Z1493 93),(R u49 Z2682 49),Z4369⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z6196,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,Z1832,(R u124 Z3035 124),(R Z4651 u106 106)⟩,⟨⟨Z1023,(R Z6588 u99 99),Z1023,Z1023⟩,Z2153,Z3505,Z5421⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5603 u96 96) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1355,Z7539,Z1355,Z1355⟩,(R u49 Z2530 49),Z3877⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R (R Z5868 u112 112) u126 126) u127 127),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,(R u29 Z1555 29),(R Z2785 u126 126),Z4433⟩,⟨⟨Z923,Z6272,Z923,Z923⟩,(R Z1866 u99 99),(R u124 Z3093 124),(R (R Z4732 u126 126) u127 127)⟩,⟨⟨(R u93 Z1082 93),Z6664,(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2225,Z3619,(R Z5452 u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5661 u96 96) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1407,Z7741,Z1407,Z1407⟩,(R u49 Z2578 49),Z4273⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z6004,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u113 (R u65 Z1705 65) 113),(R u120 Z2878 120),(R Z4515 u96 96)⟩,⟨⟨Z979,Z6412,Z979,Z979⟩,Z1943,(R Z3180 u64 64),(R Z5339 u127 127)⟩,⟨⟨(R Z1145 u88 88),Z6798,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u45 Z2297 45),Z3708,(R (R Z5492 u106 106) u126 126)⟩⟩,⟨⟨⟨(R Z139 u99 99),(R (R Z5718 u96 96) u106 106),(R Z139 u99 99),(R Z139 u99 99)⟩,(R u124 Z1448 124),(R (R Z2649 u56 56) u60 60),Z4320⟩,⟨⟨(R u12 Z580 12),Z6092,(R u12 Z580 12),(R u12 Z580 12)⟩,Z1789,(R Z2967 u60 60),(R (R Z4550 u96 96) u127 127)⟩,⟨⟨Z997,Z6524,Z997,Z997⟩,(R (R u103 Z2027 103) u111 111),Z3339,(R (R Z5372 u96 96) u127 127)⟩,⟨⟨(R Z1199 u88 88),(R Z6849 u99 99),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u45 Z2335 45),Z3767,(R Z5531 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5576 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1322,(R Z7139 u99 99),Z1322,Z1322⟩,(R u113 Z2513 113),Z3848⟩,⟨⟨(R u78 Z290 78),(R Z5778 u127 127),(R u78 Z290 78),(R u78 Z290 78)⟩,Z1500,Z2731,(R Z4380 u96 96)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6212,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1836,(R u124 Z3081 124),(R (R Z4668 u106 106) u126 126)⟩,⟨⟨Z1031,Z6608,Z1031,Z1031⟩,Z2159,Z3574,(R Z5426 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5612 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1359,Z7543,Z1359,Z1359⟩,(R u113 Z2551 113),Z3881⟩,⟨⟨(R u8 Z366 8),Z5930,(R u8 Z366 8),(R u8 Z366 8)⟩,(R u29 Z1568 29),(R (R Z2810 u39 39) u56 56),(R Z4452 u112 112)⟩,⟨⟨Z930,Z6288,Z930,Z930⟩,(R u45 Z1879 45),(R u128 (R u124 Z3097 124) 128),(R Z5316 u96 96)⟩,⟨⟨Z1095,Z6713,Z1095,Z1095⟩,(R (R Z2241 u99 99) u111 111),Z3635,(R (R Z5457 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5673 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1411,Z7797,Z1411,Z1411⟩,(R u49 Z2588 49),(R Z4287 u106 106)⟩,⟨⟨(R u79 Z550 79),Z6020,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1735,(R u49 Z2895 49),(R Z4520 u96 96)⟩,⟨⟨Z984,Z6428,Z984,Z984⟩,Z1954,Z3229,(R Z5350 u126 126)⟩,⟨⟨(R u24 Z1149 24),Z6811,(R u24 Z1149 24),(R u24 Z1149 24)⟩,(R u45 Z2303 45),Z3722,(R (R Z5508 u126 126) u127 127)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z5724 u96 96) u127 127),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,(R u29 Z1472 29),(R (R Z2653 u56 56) u60 60),(R Z4328 u96 96)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z6128,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,Z1820,(R u124 Z2987 124),(R Z4563 u106 106)⟩,⟨⟨(R u24 Z1001 24),Z6540,(R u24 Z1001 24),(R u24 Z1001 24)⟩,(R u8 Z2045 8),Z3395,(R Z5377 u112 112)⟩,⟨⟨(R u24 (R u8 Z1207 8) 24),Z6856,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,(R u45 Z2385 45),Z3793,(R Z5536 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5587 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1335,Z7490,Z1335,Z1335⟩,Z2522,Z3856⟩,⟨⟨Z300,(R (R Z5797 u106 106) u112 112),Z300,Z300⟩,(R u29 Z1507 29),Z2751,(R Z4414 u126 126)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6228,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1844,(R u128 (R u124 Z3085 124) 128),(R Z4688 u126 126)⟩,⟨⟨(R Z1038 u88 88),Z6624,(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2189,Z3595,(R Z5432 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5624 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1369,(R Z7597 u99 99),Z1369,Z1369⟩,(R u113 Z2555 113),Z4254⟩,⟨⟨Z429,Z5968,Z429,Z429⟩,(R u24 Z1617 24),(R u120 Z2820 120),(R Z4469 u96 96)⟩,⟨⟨Z936,(R Z6368 u99 99),Z936,Z936⟩,(R u109 Z1906 109),(R u45 (R u29 Z3115 29) 45),(R Z5326 u127 127)⟩,⟨⟨Z1114,Z6737,Z1114,Z1114⟩,Z2247,Z3644,(R (R Z5463 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5700 u112 112) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1418,(R u113 Z2602 113),(R Z4293 u112 112)⟩,⟨⟨(R u79 Z557 79),Z6052,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1757,Z2946,(R Z4531 u96 96)⟩,⟨⟨Z989,Z6444,Z989,Z989⟩,Z1971,Z3318,Z5357⟩,⟨⟨(R u24 Z1158 24),Z6833,(R u24 Z1158 24),(R u24 Z1158 24)⟩,(R u109 Z2316 109),Z3758,(R Z5514 u106 106)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R (R Z5737 u96 96) u106 106) u127 127),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,(R u29 Z1483 29),(R u124 Z2663 124),Z4347⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6148,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,Z1824,Z3015,(R Z4588 u127 127)⟩,⟨⟨Z1005,Z6556,Z1005,Z1005⟩,(R u120 (R u103 Z2062 103) 120),Z3433,(R Z5388 u126 126)⟩,⟨⟨(R u24 (R u8 Z1218 8) 24),Z6870,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,(R (R Z2458 u16 16) u64 64),Z3800,Z5542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5596 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1348,Z7514,Z1348,Z1348⟩,(R u49 Z2526 49),Z3868⟩,⟨⟨(R u79 Z343 79),(R (R Z5838 u106 106) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u93 (R u78 Z1532 78) 93),(R u120 Z2764 120),(R Z4420 u127 127)⟩,⟨⟨Z907,Z6256,Z907,Z907⟩,Z1859,(R u128 (R u124 Z3089 124) 128),(R (R Z4706 u112 112) u127 127)⟩,⟨⟨Z1042,Z6644,Z1042,Z1042⟩,Z2209,Z3614,(R Z5442 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5646 u112 112) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1383,(R Z7699 u99 99),Z1383,Z1383⟩,Z2574,Z4264⟩,⟨⟨Z459,Z5992,Z459,Z459⟩,(R u49 (R u1 Z1678 1) 49),(R u120 Z2869 120),(R Z4507 u126 126)⟩,⟨⟨Z968,Z6388,Z968,Z968⟩,Z1924,(R u109 (R u93 Z3151 93) 109),Z5330⟩,⟨⟨Z1141,Z6742,Z1141,Z1141⟩,(R u12 Z2257 12),Z3656,(R Z5472 u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5711 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u12 Z1427 12),(R u113 Z2614 113),(R Z4312 u127 127)⟩,⟨⟨(R u12 Z569 12),Z6072,(R u12 Z569 12),(R u12 Z569 12)⟩,(R Z1762 u106 106),Z2963,(R (R Z4545 u96 96) u126 126)⟩,⟨⟨Z993,Z6508,Z993,Z993⟩,(R u103 Z2013 103),Z3326,(R (R Z5366 u96 96) u106 106)⟩,⟨⟨(R Z1195 u88 88),Z6842,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R (R u109 (R Z2328 u77 77) 109) u111 111),Z3762,(R Z5520 u127 127)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z5745 u96 96) u112 112) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u93 Z1488 93),(R u124 (R u120 Z2671 120) 124),(R Z4363 u126 126)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z6172,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,Z1828,(R u124 Z3028 124),Z4599⟩,⟨⟨Z1009,(R Z6573 u99 99),Z1009,Z1009⟩,(R u109 Z2122 109),Z3489,(R (R Z5417 u126 126) u127 127)⟩,⟨⟨(R u93 Z1286 93),Z6893,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2490 49),Z3816,Z5553⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5570 u106 106) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1304,Z7099,Z1304,Z1304⟩,(R u49 Z2505 49),Z3825⟩,⟨⟨(R u8 Z263 8),(R (R Z5769 u106 106) u112 112),(R u8 Z263 8),(R u8 Z263 8)⟩,(R u93 Z1495 93),Z2705,Z4372⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z6200 u99 99),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,Z1833,(R Z3051 u127 127),(R (R Z4655 u106 106) u112 112)⟩,⟨⟨Z1025,(R Z6592 u99 99),Z1025,Z1025⟩,Z2156,Z3506,Z5422⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5606 u96 96) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1356,Z7540,Z1356,Z1356⟩,(R u49 Z2531 49),Z3878⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z5874,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,(R u29 Z1557 29),Z2787,(R Z4443 u106 106)⟩,⟨⟨Z924,Z6276,Z924,Z924⟩,(R Z1867 u99 99),(R u124 Z3094 124),Z5313⟩,⟨⟨(R u93 Z1083 93),Z6668,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R (R Z2236 u99 99) u111 111),Z3620,(R Z5453 u127 127)⟩⟩,⟨⟨⟨Z87,(R (R Z5662 u96 96) u127 127),Z87,Z87⟩,⟨Z1408,Z7748,Z1408,Z1408⟩,(R u49 Z2579 49),Z4276⟩,⟨⟨Z512,Z6008,Z512,Z512⟩,Z1712,(R u128 (R u120 Z2880 120) 128),(R Z4516 u96 96)⟩,⟨⟨Z980,(R Z6416 u99 99),Z980,Z980⟩,Z1945,(R Z3181 u64 64),(R Z5341 u96 96)⟩,⟨⟨Z1146,Z6799,Z1146,Z1146⟩,(R u45 Z2298 45),Z3710,(R Z5497 u126 126)⟩⟩,⟨⟨⟨Z141,(R Z5719 u96 96),Z141,Z141⟩,(R u124 Z1454 124),(R (R Z2650 u56 56) u60 60),Z4322⟩,⟨⟨(R u12 Z581 12),Z6108,(R u12 Z581 12),(R u12 Z581 12)⟩,(R Z1791 u39 39),(R Z2968 u60 60),(R (R Z4551 u96 96) u127 127)⟩,⟨⟨Z998,Z6528,Z998,Z998⟩,(R (R u103 (R Z2028 u99 99) 103) u111 111),Z3361,Z5373⟩,⟨⟨Z1200,(R Z6850 u99 99),Z1200,Z1200⟩,(R u45 Z2337 45),Z3769,(R Z5532 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5579 u112 112) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1323,Z7207,Z1323,Z1323⟩,(R u113 Z2515 113),Z3853⟩,⟨⟨(R u78 Z291 78),(R (R Z5781 u112 112) u126 126),(R u78 Z291 78),(R u78 Z291 78)⟩,(R u29 Z1501 29),Z2734,Z4386⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6216,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1837,(R u124 Z3082 124),(R (R Z4671 u106 106) u127 127)⟩,⟨⟨Z1035,Z6612,Z1035,Z1035⟩,Z2160,Z3575,(R Z5429 u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5616 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1360,Z7544,Z1360,Z1360⟩,(R u113 Z2552 113),Z3883⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z5956,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,(R u93 Z1590 93),(R u120 (R u103 Z2816 103) 120),(R Z4463 u126 126)⟩,⟨⟨Z932,Z6352,Z932,Z932⟩,(R u45 Z1880 45),(R u124 Z3098 124),Z5317⟩,⟨⟨(R u24 Z1107 24),Z6723,(R u24 Z1107 24),(R u24 Z1107 24)⟩,Z2242,Z3639,(R Z5458 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5678 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1413,(R u49 Z2589 49),(R Z4288 u106 106)⟩,⟨⟨(R u79 Z551 79),Z6024,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1736,(R u49 Z2907 49),(R (R Z4526 u96 96) u106 106)⟩,⟨⟨Z985,Z6432,Z985,Z985⟩,Z1962,(R Z3233 u64 64),(R Z5352 u96 96)⟩,⟨⟨(R u24 Z1153 24),Z6812,(R u24 Z1153 24),(R u24 Z1153 24)⟩,(R u45 Z2312 45),Z3733,Z5509⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z5732 u96 96) u106 106),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R u29 Z1473 29),(R (R Z2654 u56 56) u60 60),Z4330⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z6132,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,Z1821,(R (R Z2997 u106 106) u126 126),(R Z4564 u106 106)⟩,⟨⟨(R u24 Z1002 24),Z6544,(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u8 Z2048 8),Z3401,(R Z5380 u126 126)⟩,⟨⟨(R u24 (R u8 Z1209 8) 24),Z6863,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,(R u45 Z2394 45),Z3794,(R (R Z5537 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5588,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1341,Z7493,Z1341,Z1341⟩,(R u49 Z2523 49),Z3857⟩,⟨⟨(R (R Z326 u15 15) u39 39),(R (R Z5800 u106 106) u126 126),(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,(R u29 Z1509 29),Z2754,(R Z4416 u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6240,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1855,(R u124 Z3086 124),(R Z4691 u127 127)⟩,⟨⟨Z1039,Z6632,Z1039,Z1039⟩,Z2197,Z3596,Z5433⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5633 u106 106) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1370,Z7612,Z1370,Z1370⟩,(R u113 Z2556 113),Z4256⟩,⟨⟨(R u65 Z434 65),Z5976,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1629 u16 16) u64 64),(R u120 (R u103 Z2823 103) 120),(R Z4470 u96 96)⟩,⟨⟨Z959,Z6376,Z959,Z959⟩,(R u109 (R u103 Z1911 103) 109),(R u45 (R u29 Z3121 29) 45),Z5327⟩,⟨⟨Z1127,Z6738,Z1127,Z1127⟩,(R u12 Z2249 12),Z3647,Z5464⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5701 u112 112) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u12 Z1419 12),(R u113 Z2603 113),(R Z4305 u126 126)⟩,⟨⟨(R Z562 u76 76),Z6060,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z1759 u106 106),Z2952,(R (R Z4534 u96 96) u112 112)⟩,⟨⟨(R u24 Z990 24),Z6496,(R u24 Z990 24),(R u24 Z990 24)⟩,Z1972,Z3319,(R Z5358 u112 112)⟩,⟨⟨Z1161,(R Z6839 u99 99),Z1161,Z1161⟩,(R u109 Z2322 109),Z3759,Z5515⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R Z5738 u96 96) u112 112),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,(R u93 Z1484 93),(R u124 (R u120 Z2665 120) 124),(R Z4350 u112 112)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z6156,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,Z1825,Z3016,(R Z4593 u106 106)⟩,⟨⟨(R u24 Z1006 24),Z6560,(R u24 Z1006 24),(R u24 Z1006 24)⟩,(R u120 Z2068 120),Z3434,(R Z5389 u127 127)⟩,⟨⟨(R u29 Z1255 29),Z6871,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R Z2459 u16 16) u64 64),Z3808,(R Z5544 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5598 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1350,Z7516,Z1350,Z1350⟩,(R u49 Z2527 49),Z3874⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R (R Z5846 u106 106) u112 112) u127 127),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,(R u93 (R u78 Z1534 78) 93),(R u120 Z2772 120),Z4424⟩,⟨⟨Z908,(R Z6260 u99 99),Z908,Z908⟩,Z1862,(R u128 (R u124 Z3090 124) 128),(R (R Z4707 u112 112) u127 127)⟩,⟨⟨(R u93 Z1070 93),Z6648,(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2210,Z3615,(R Z5443 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5653 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1394,(R Z7733 u99 99),Z1394,Z1394⟩,Z2575,Z4268⟩,⟨⟨(R u12 Z475 12),(R Z5993 u99 99),(R u12 Z475 12),(R u12 Z475 12)⟩,(R u49 (R u1 Z1679 1) 49),(R u128 (R u120 Z2871 120) 128),(R Z4508 u126 126)⟩,⟨⟨Z969,Z6392,Z969,Z969⟩,Z1936,Z3175,Z5334⟩,⟨⟨(R Z1142 u88 88),Z6753,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u12 Z2260 12),Z3672,(R Z5479 u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5712 u96 96) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u12 Z1430 12),(R u113 Z2616 113),Z4313⟩,⟨⟨(R u12 Z573 12),Z6076,(R u12 Z573 12),(R u12 Z573 12)⟩,(R Z1763 u106 106),Z2964,(R (R Z4546 u96 96) u126 126)⟩,⟨⟨(R u24 Z994 24),Z6512,(R u24 Z994 24),(R u24 Z994 24)⟩,(R u103 Z2019 103),Z3328,(R Z5367 u96 96)⟩,⟨⟨(R Z1196 u88 88),Z6843,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2330 45),Z3763,(R Z5521 u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z5746 u96 96) u112 112) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u93 Z1489 93),(R u124 (R u120 Z2672 120) 124),(R Z4364 u126 126)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z6180,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,Z1829,(R u124 Z3029 124),(R Z4615 u126 126)⟩,⟨⟨Z1017,(R Z6576 u99 99),Z1017,Z1017⟩,Z2144,Z3495,Z5418⟩,⟨⟨(R u93 Z1287 93),Z6895,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u49 Z2497 49),Z3818,(R Z5554 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5571 u106 106) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1307,(R Z7128 u99 99),Z1307,Z1307⟩,(R u113 Z2506 113),Z3830⟩,⟨⟨(R u78 Z281 78),(R Z5774 u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,(R u93 Z1497 93),(R u113 Z2708 113),Z4373⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6204,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1834,(R u128 (R u124 Z3079 124) 128),(R (R Z4656 u106 106) u112 112)⟩,⟨⟨Z1029,(R Z6596 u99 99),Z1029,Z1029⟩,Z2157,Z3566,(R Z5424 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5607 u96 96) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1357,Z7541,Z1357,Z1357⟩,(R u49 Z2532 49),Z3879⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z5902,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,(R u29 Z1564 29),Z2802,Z4447⟩,⟨⟨Z926,Z6280,Z926,Z926⟩,(R Z1868 u99 99),(R u128 (R u124 Z3095 124) 128),Z5314⟩,⟨⟨(R u93 Z1088 93),Z6676,(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R (R Z2237 u99 99) u111 111),Z3632,(R Z5454 u96 96)⟩⟩,⟨⟨⟨Z88,(R Z5667 u112 112),Z88,Z88⟩,⟨Z1409,(R Z7769 u99 99),Z1409,Z1409⟩,(R u49 Z2586 49),Z4280⟩,⟨⟨(R u12 Z515 12),Z6012,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1723,(R u128 (R u120 Z2883 120) 128),(R Z4517 u96 96)⟩,⟨⟨Z981,Z6420,Z981,Z981⟩,Z1946,(R Z3182 u64 64),Z5342⟩,⟨⟨(R Z1147 u88 88),Z6800,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u45 Z2301 45),Z3716,(R (R Z5501 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R (R Z5720 u96 96) u112 112),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,(R (R Z1460 u76 76) u96 96),(R Z2651 u56 56),Z4324⟩,⟨⟨(R u12 Z585 12),Z6116,(R u12 Z585 12),(R u12 Z585 12)⟩,Z1818,(R Z2970 u60 60),(R (R Z4552 u96 96) u127 127)⟩,⟨⟨Z999,(R Z6533 u99 99),Z999,Z999⟩,(R (R u103 (R Z2029 u99 99) 103) u111 111),Z3368,(R Z5375 u106 106)⟩,⟨⟨(R u24 Z1203 24),(R Z6851 u99 99),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u109 (R u78 Z2364 78) 109),Z3771,(R Z5533 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5580 u112 112) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1327,Z7266,Z1327,Z1327⟩,(R u113 Z2516 113),Z3854⟩,⟨⟨(R u78 Z293 78),(R (R Z5782 u112 112) u127 127),(R u78 Z293 78),(R u78 Z293 78)⟩,(R u29 Z1502 29),Z2742,Z4388⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6220,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1838,(R u128 (R u124 Z3083 124) 128),(R (R Z4672 u106 106) u127 127)⟩,⟨⟨(R Z1036 u88 88),Z6616,(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2161,Z3578,(R Z5430 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5618 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1362,Z7546,Z1362,Z1362⟩,(R u113 Z2553 113),Z3885⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z5960,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,(R u93 (R u79 Z1591 79) 93),(R u120 Z2817 120),(R Z4464 u126 126)⟩,⟨⟨Z933,Z6360,Z933,Z933⟩,(R u109 (R u103 Z1899 103) 109),(R u124 Z3102 124),Z5321⟩,⟨⟨(R u24 Z1108 24),Z6724,(R u24 Z1108 24),(R u24 Z1108 24)⟩,Z2243,Z3641,(R (R Z5459 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5679 u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1414,(R u49 Z2590 49),Z4291⟩,⟨⟨(R u79 Z555 79),Z6036,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1750,(R u113 Z2921 113),(R (R Z4527 u96 96) u106 106)⟩,⟨⟨Z986,Z6436,Z986,Z986⟩,Z1963,(R Z3234 u64 64),Z5353⟩,⟨⟨(R u24 Z1154 24),Z6829,(R u24 Z1154 24),(R u24 Z1154 24)⟩,(R u109 Z2314 109),Z3735,(R Z5510 u96 96)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z5733 u96 96) u106 106) u112 112),(R Z190 u72 72),(R Z190 u72 72)⟩,(R u29 Z1475 29),(R u124 (R u120 Z2659 120) 124),Z4334⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z6136 u99 99),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,Z1822,Z2999,(R Z4572 u112 112)⟩,⟨⟨Z1003,Z6548,Z1003,Z1003⟩,(R u103 Z2057 103),Z3403,(R Z5381 u127 127)⟩,⟨⟨(R u24 (R u8 Z1213 8) 24),Z6865,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,(R Z2456 u64 64),Z3797,(R (R Z5540 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1342,Z7494,Z1342,Z1342⟩,(R u49 Z2524 49),Z3861⟩,⟨⟨(R u79 Z340 79),(R Z5806 u127 127),(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1526 u14 14),(R Z2757 u56 56),(R Z4418 u127 127)⟩,⟨⟨Z905,Z6244,Z905,Z905⟩,Z1857,(R u124 Z3087 124),(R (R Z4703 u112 112) u126 126)⟩,⟨⟨(R Z1040 u88 88),Z6636,(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2198,Z3602,(R Z5436 u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5638 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1380,(R Z7688 u99 99),Z1380,Z1380⟩,(R u113 Z2557 113),Z4258⟩,⟨⟨(R u65 Z440 65),Z5980,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u120 Z2867 120),(R Z4487 u106 106)⟩,⟨⟨Z960,Z6380,Z960,Z960⟩,(R u109 (R u103 Z1912 103) 109),(R u45 (R u29 Z3125 29) 45),Z5328⟩,⟨⟨Z1128,(R Z6739 u99 99),Z1128,Z1128⟩,Z2253,Z3649,(R Z5466 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5708 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u12 Z1421 12),(R u113 Z2605 113),(R Z4308 u126 126)⟩,⟨⟨(R u12 Z567 12),Z6064,(R u12 Z567 12),(R u12 Z567 12)⟩,(R Z1760 u106 106),Z2953,(R (R Z4535 u96 96) u112 112)⟩,⟨⟨Z991,(R Z6500 u99 99),Z991,Z991⟩,Z1974,Z3320,(R Z5363 u96 96)⟩,⟨⟨Z1190,Z6840,Z1190,Z1190⟩,(R u109 Z2323 109),Z3760,(R Z5516 u112 112)⟩⟩,⟨⟨⟨Z218,(R (R Z5741 u96 96) u126 126),Z218,Z218⟩,(R u93 Z1485 93),(R u124 Z2668 124),(R Z4352 u112 112)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z6160,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,Z1826,Z3018,(R Z4595 u106 106)⟩,⟨⟨(R u24 Z1007 24),Z6564,(R u24 Z1007 24),(R u24 Z1007 24)⟩,(R u45 Z2084 45),Z3437,(R Z5397 u106 106)⟩,⟨⟨(R u29 Z1267 29),Z6872,(R u29 Z1267 29),(R u29 Z1267 29)⟩,(R (R Z2460 u16 16) u64 64),Z3810,(R Z5546 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5599 u96 96),Z35,Z35⟩,⟨Z1353,Z7523,Z1353,Z1353⟩,(R u49 Z2528 49),Z3875⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R (R Z5852 u106 106) u126 126) u127 127),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,Z1553,(R u120 Z2773 120),(R Z4426 u96 96)⟩,⟨⟨Z920,Z6264,Z920,Z920⟩,Z1864,(R u128 (R u124 Z3091 124) 128),(R (R Z4708 u112 112) u127 127)⟩,⟨⟨(R u93 Z1076 93),Z6656,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2211,Z3616,Z5445⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5654 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1395,(R Z7734 u99 99),Z1395,Z1395⟩,(R u49 Z2576 49),(R Z4270 u96 96)⟩,⟨⟨(R u78 Z491 78),(R Z5996 u99 99),(R u78 Z491 78),(R u78 Z491 78)⟩,(R u113 (R u65 Z1695 65) 113),(R u128 (R u120 Z2874 120) 128),(R Z4511 u127 127)⟩,⟨⟨Z970,Z6396,Z970,Z970⟩,Z1937,Z3176,(R Z5335 u112 112)⟩,⟨⟨(R Z1143 u88 88),Z6793,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u124 Z2276 124),Z3675,(R Z5480 u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5715 u96 96) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1441,(R Z2626 u99 99),Z4316⟩,⟨⟨(R u12 Z575 12),Z6080,(R u12 Z575 12),(R u12 Z575 12)⟩,(R Z1786 u39 39),Z2965,(R (R Z4547 u96 96) u126 126)⟩,⟨⟨(R u24 Z995 24),Z6516,(R u24 Z995 24),(R u24 Z995 24)⟩,(R (R u103 (R Z2024 u99 99) 103) u111 111),Z3331,(R (R Z5368 u96 96) u112 112)⟩,⟨⟨(R Z1197 u88 88),Z6844,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u45 Z2331 45),Z3764,(R Z5527 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5752 u96 96) u126 126) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1490 93),(R u120 Z2673 120),(R Z4367 u127 127)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z6184,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,Z1830,(R u124 Z3033 124),(R Z4619 u127 127)⟩,⟨⟨Z1018,(R Z6580 u99 99),Z1018,Z1018⟩,Z2150,Z3496,Z5419⟩,⟨⟨(R u93 Z1292 93),Z6951,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2499 49),Z3820,(R Z5557 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18355 ok18355)
