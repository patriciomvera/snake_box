import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s25518 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 130303739125925) (lf 1144024264971190288) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 138001997955142) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 6494001588452941152268) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217707533) (lf 774708756574732316) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879694508) (lf 7379481342685233922078) (lf 11879694508) (lf 11879694508)) (node (lf 6510223437) (lf 1130534358420930582) (lf 6510223437) (lf 6510223437)) (node (lf 16443662515) (lf 891794095985967124) (lf 16443662515) (lf 16443662515))) (node (node (lf 954862087519248530) (lf 1135006073083625524) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651826838) (lf 7896026214343152943150) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 138004547862616) (lf 53332287348809) (lf 53332287348809)) (node (lf 1139548160517701820) (lf 8560118002699601379364) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1835166) (lf 1135030262339436640) (lf 1835166) (lf 1835166)) (node (lf 4228243487) (lf 9298122883533751631926) (lf 4228243487) (lf 4228243487)) (node (lf 2089183) (lf 891813890416492600) (lf 2089183) (lf 2089183)) (node (lf 3309863) (lf 9076861030542101807152) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3195253) (lf 1089541) (lf 1089541)) (node (lf 26941189349415) (lf 7895918118056491204636) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 1130493675819008012) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 9076861010750892507148) (lf 8389500973) (lf 8389500973))) (node (node (lf 918828892453707908) (lf 1134992876326379548) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64324987297813) (lf 1008893184392560670) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 1071947981182058534) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 8707601875600417259542) (lf 16980549861) (lf 16980549861))) (node (node (lf 118208171532423) (lf 112161125400640) (lf 118208171532423) (lf 118208171532423)) (node (lf 499763) (lf 9371864819434403758126) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 792711608869978126) (lf 1827037) (lf 1827037)) (node (lf 1024097) (lf 8707800041680603316260) (lf 1024097) (lf 1024097))) (node (node (lf 1026919682631049378) (lf 963856087935844368) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630403) (lf 1008922871206674496) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 936857583271673926) (lf 1876163) (lf 1876163)) (node (lf 3359031) (lf 9076861034940148318264) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7231862348606289805445) (lf 3506559) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403519221903) (lf 7822230220953321111580) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323589) (lf 747682759824424974) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 9076861011850404134926) (lf 8523735087) (lf 8523735087))) (node (node (lf 783713206178758790) (lf 1134996726899245086) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 7895990184446622285868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330671253) (lf 1130511270958104632) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114783975) (lf 9076626829067826954262) (lf 17114783975) (lf 17114783975))) (node (node (lf 153937533927444) (lf 918844280247222339) (lf 153937533927444) (lf 153937533927444)) (node (lf 1466539) (lf 1135006070465888308) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 891795198718820374) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 8707655927592038826022) (lf 3162383) (lf 3162383))) (node (node (lf 3825524773) (lf 963864884028997648) (lf 3825524773) (lf 3825524773)) (node (lf 8412634141899923931268) (lf 9371909869724328706120) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 134149546344536) (lf 7852564549) (lf 7852564549)) (node (lf 3260741) (lf 8560226107782356140102) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355901063) (lf 112155286593552) (lf 13355901063) (lf 13355901063)) (node (lf 3288719377) (lf 8265042150715703230492) (lf 3288719377) (lf 3288719377)) (node (lf 16040730823) (lf 1130517865612050452) (lf 16040730823) (lf 16040730823)) (node (lf 909361) (lf 9002749779680795328532) (lf 909361) (lf 909361))) (node (node (lf 7748434236364146507923) (lf 900815593925050414) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 8265042159511796252716) (lf 101717107957911) (lf 101717107957911)) (node (lf 103366625961301253300994070) (lf 1130534361507938372) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135256306679992) (lf 747687704002871332) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 103914386137229) (lf 963886874261880899) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107741) (lf 9371954894725486215220) (lf 8389107741) (lf 8389107741)) (node (lf 16980353229) (lf 91268592631846) (lf 16980353229) (lf 16980353229)) (node (lf 3375389) (lf 882802289893998640) (lf 3375389) (lf 3375389))) (node (node (lf 15772000427) (lf 100059853537296) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964805) (lf 9372081013107238862932) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 7674512144379207122956) (lf 7986864231) (lf 7986864231)) (lf 3178833)))) (node (node (node (node (lf 1138821) (lf 3539291) (lf 1138821) (lf 1138821)) (node (lf 130304812916909) (lf 1144026463994478608) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035209) (lf 9127813208) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 7674638245168773726220) (lf 15638241481) (lf 15638241481))) (node (node (lf 81000834017453136196747268) (lf 810737553593761820) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1466419) (lf 810734798640676894) (lf 1466419) (lf 1466419)) (node (lf 5436416017) (lf 936838892849070116) (lf 5436416017) (lf 5436416017)) (node (lf 9224480056519836713138) (lf 1044916484390453268) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 100060054945846) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 954858784151830574) (lf 3825655861) (lf 3825655861)) (node (lf 6510288981) (lf 1130534363923857512) (lf 6510288981) (lf 6510288981)) (node (lf 115457101795695841518534718) (lf 7674728330355460833316) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351843) (lf 1144037459110920259) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 918844280247222336) (lf 12819292319) (lf 12819292319)) (node (lf 6510288977) (lf 1062950676256882744) (lf 6510288977) (lf 6510288977)) (node (lf 3391789) (lf 8707746009480191049784) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 25841409253391) (lf 774704902110019612) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162573) (lf 1130500272888872972) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 675618015336906766) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961376916589078724614) (lf 810737553727979550) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702591025331) (lf 9371846796239801221150) (lf 134702591025331) (lf 134702591025331)) (node (lf 1744981) (lf 882802294390292528) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 6494001593950499291158) (lf 16443547829) (lf 16443547829))) (node (node (lf 963857191810515078) (lf 117658683621440) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1007679) (lf 9371909855430677545006) (lf 1007679) (lf 1007679)) (node (lf 1810587) (lf 792714907404861460) (lf 1810587) (lf 1810587)) (node (lf 3162371) (lf 1044925280483475492) (lf 3162371) (lf 3162371))) (node (node (lf 30239724199943) (lf 86865713807376) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412161093) (lf 1135024762163740736) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 1071965572093034566) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 8560181070686570725444) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764852231) (lf 94562496643088) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 7379517370382741323804) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 1130517865209397262) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114718439) (lf 7674521155976508391444) (lf 17114718439) (lf 17114718439))) (node (node (lf 44533509398541) (lf 783720904101576748) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002857884217955877012) (lf 8264952087519248678956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364884) (lf 1130531062167699512) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781943) (lf 9002902903167637831702) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302683) (lf 1135017065582231619) (lf 1302683) (lf 1302683)) (node (lf 2056363) (lf 8265042163909842763828) (lf 2056363) (lf 2056363)) (node (lf 8389369941) (lf 1107967980832997398) (lf 8389369941) (lf 8389369941)) (node (lf 3408145) (lf 936839987864404006) (lf 3408145) (lf 3408145))) (node (node (lf 7046897703) (lf 95661806960656) (lf 7046897703) (lf 7046897703)) (node (lf 12027736550504451858498) (lf 8265096220299510841420) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443580645) (lf 1108013060809736296) (lf 16443580645) (lf 16443580645)) (node (lf 3227975) (lf 9076861042636729712710) (lf 3227975) (lf 3227975)))) (node (node (node (lf 109960357789828) (lf 116559171977232) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719377) (lf 7896125283639350624284) (lf 3288719377) (lf 3288719377)) (node (lf 13624729743) (lf 1130534358286712852) (lf 13624729743) (lf 13624729743)) (node (lf 7315726385) (lf 7305703368091958116372) (lf 7315726385) (lf 7315726385))) (node (node (lf 5704491029) (lf 963865983540813870) (lf 5704491029) (lf 5704491029)) (node (lf 101717107859607) (lf 7896125292435443646508) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 1062958374113345606) (lf 135804116164759) (lf 135804116164759)) (node (lf 1040507) (lf 7305703376888051138596) (lf 1040507) (lf 1040507))) (node (node (lf 10551960982613777399830) (lf 1135023662652096579) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 954863182198341686) (lf 12684992669) (lf 12684992669)) (node (lf 6510338135) (lf 1107976776926019622) (lf 6510338135) (lf 6510338135)) (node (lf 3490077) (lf 891809489148756016) (lf 3490077) (lf 3490077))) (node (node (lf 1417261) (lf 963870381587218448) (lf 1417261) (lf 1417261)) (node (lf 57730333745223) (lf 9372081019704308629600) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 6125057699778824273932) (lf 7986798631) (lf 7986798631)) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 130304812884109) (lf 1008923970718318608) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044949476249747592) (lf 129752775065708) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 9002803818478277361676) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049477) (lf 85766403784732) (lf 95118293049477) (lf 95118293049477)) (node (lf 16308936883) (lf 7527091324072197799966) (lf 16308936883) (lf 16308936883)) (node (lf 15101206733) (lf 1130504672680280102) (lf 15101206733) (lf 15101206733)) (node (lf 68727329169461) (lf 6125057705276382412822) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838725143) (lf 954863182198366262) (lf 5838725143) (lf 5838725143)) (node (lf 466999) (lf 1144009971319963694) (lf 466999) (lf 466999)) (node (lf 778333) (lf 1130537662861443182) (lf 778333) (lf 778333)) (node (lf 1148555359906676926) (lf 8781532974780047196196) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3557138469) (lf 1144052856904466556) (lf 3557138469) (lf 3557138469)) (node (lf 17114325151) (lf 1135017065582231616) (lf 17114325151) (lf 17114325151)) (node (lf 123709958095056) (lf 891820487486259268) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359023) (lf 9002902921859335503928) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122169870) (lf 8264916049926136627228) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344237589254090412032012) (lf 1130517865075179532) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 7231862345302922264590) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961448981879698046982) (lf 89620801388574) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103916265447589) (lf 8265096195010743402526) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 1130517867491098672) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298262528114529304756) (lf 7305703369191469744150) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3825393685) (lf 123158389325888) (lf 3825393685) (lf 3825393685)) (node (lf 1548467) (lf 7379517383576880857140) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 1062930885047582740) (lf 1826971) (lf 1826971)) (node (lf 3318163) (lf 8781695104366632828964) (lf 3318163) (lf 3318163))) (node (node (lf 127005875364007) (lf 1134993975837704208) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 1144052852273938496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 1044949471886901328) (lf 1925283) (lf 1925283)) (node (lf 3408193) (lf 1044942872669519940) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9597689991) (lf 98966985670672) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715651726) (lf 918820090991345692) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707800064226900869260) (lf 1071941932995690510) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696983726) (lf 6493992585651732906004) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1225023082331250700) (lf 94562496806956) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 65424767508519) (lf 918828887084367916) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 1130537659237564472) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 8781695096670051434518) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478020865789331144716) (lf 954875282128011340) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 7896125296833490157620) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 936838891574001700) (lf 8389369885) (lf 8389369885)) (node (lf 3522833) (lf 7305739412282139934768) (lf 3522833) (lf 3522833))) (node (node (lf 7046897713) (lf 1135002771930857488) (lf 7046897713) (lf 7046897713)) (node (lf 12027736550504384708614) (lf 9371909871923351961676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676933) (lf 6051171644292049518604) (lf 15906676933) (lf 15906676933)) (node (lf 3375433) (lf 1062963868517204048) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1138699) (lf 123151745310736) (lf 1138699) (lf 1138699)) (node (lf 35737416605713) (lf 9371900838335818137628) (lf 35737416605713) (lf 35737416605713)) (node (lf 999913480043151502) (lf 1130504671606538262) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 860241) (lf 8781442893991406600212) (lf 860241) (lf 860241))) (node (node (lf 99516339626131) (lf 98966985769012) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418983) (lf 8265096202707324796972) (lf 135801968418983) (lf 135801968418983)) (node (lf 999917328870719638) (lf 1130531063778312272) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056427) (lf 8707655926492527198244) (lf 2056427) (lf 2056427))) (node (node (lf 14966579351) (lf 1144030866671910996) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 7527172402059630149686) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 936845488643768368) (lf 8523603999) (lf 8523603999)) (node (lf 3440927) (lf 9002947953457562779696) (lf 3440927) (lf 3440927))) (node (node (lf 59926672416781) (lf 116553870213136) (lf 59926672416781) (lf 59926672416781)) (node (lf 57730333810761) (lf 137999716253732) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257863) (lf 7305649320498383061004) (lf 15638257863) (lf 15638257863)) (lf 3359063)))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486540) (lf 1144037459110920208) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 135250333204598) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 8707691942095406694412) (lf 16040943787) (lf 16040943787))) (node (node (lf 918820095354028164) (lf 954848888547205148) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1482805) (lf 900806791725056030) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1130517866820010022) (lf 1728595) (lf 1728595)) (node (lf 13724936101521842143284) (lf 7305649325995941199894) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 100615985488019) (lf 1144014371850010678) (lf 100615985488019) (lf 100615985488019)) (node (lf 532537) (lf 9371846805035894243374) (lf 532537) (lf 532537)) (node (lf 778315) (lf 882782501905924108) (lf 778315) (lf 778315)) (node (lf 8523849793) (lf 8560181053094384680996) (lf 8523849793) (lf 8523849793))) (node (node (lf 125906229502117) (lf 85766202163216) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 1008918473160097856) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 1062957273326649412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 1062950674377670712) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 105015240155303) (lf 7895990175650529263644) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724082885) (lf 1130533258238197772) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930401964) (lf 8560027918612425900046) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 96217938911367) (lf 918823944785068062) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025301) (lf 9371909846634584522782) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319301) (lf 1130533260654116912) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798700558169410289718) (lf 8781442895090918227990) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 153935386165268) (lf 139648916504640) (lf 153935386165268) (lf 153935386165268)) (node (lf 1564851) (lf 918833285130879028) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 738672811387944982) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 7305703377987562766374) (lf 3514795) (lf 3514795))) (node (node (lf 1035923583015338118) (lf 94562295316496) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125908377247941) (lf 8265096218100487585864) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 1107999866670202960) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 1107993268392230980) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 4496818192) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622125) (lf 1134992876326354972) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027415751) (lf 1130494775867523092) (lf 14027415751) (lf 14027415751)) (node (lf 7449976881) (lf 7674584206371291693076) (lf 7449976881) (lf 7449976881))) (node (node (lf 12013707411) (lf 1135001675037114412) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1135001672419377196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003847) (lf 1130517868833275972) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577798329) (lf 6789149506826970382372) (lf 16577798329) (lf 16577798329))) (node (node (lf 85837127663780156267462668) (lf 1008918479804039244) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 9298113875234985246772) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 1098968478159634468) (lf 15101304989) (lf 15101304989)) (node (lf 3424537) (lf 8707691961886615994416) (lf 3424537) (lf 3424537))) (node (node (lf 3154468875) (lf 954862082686615568) (lf 3154468875) (lf 3154468875)) (node (lf 14430036103) (lf 9298122900026426048596) (lf 14430036103) (lf 14430036103)) (node (lf 15369543845) (lf 6493920523659648335884) (lf 15369543845) (lf 15369543845)) (node (lf 3391821) (lf 1108019656671527000) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7453250302387237781643) (lf 139648916504592) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 532529) (lf 9372080982320913285148) (lf 532529) (lf 532529)) (node (lf 1071978770662473870) (lf 82471627194390) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577299093589848621104) (lf 7674728321559367811092) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 117110136348821) (lf 918833290969448500) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 9372080991117006307372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1130537660848177232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527069) (lf 7231952429390097743908) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1294492) (lf 1135024762163740739) (lf 1294492) (lf 1294492)) (node (lf 8523358271) (lf 9371846809433940754486) (lf 8523358271) (lf 8523358271)) (node (lf 15101321375) (lf 1071953477465129008) (lf 15101321375) (lf 15101321375)) (node (lf 3309861) (lf 1098975073886994480) (lf 3309861) (lf 3309861))) (node (node (lf 90673421238059478307651596) (lf 139646432968720) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595147973) (lf 138001058431032) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 8707601870102859120652) (lf 16040911015) (lf 16040911015)) (lf 3539287))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 90119) (lf 90119)) (node (lf 97318390243469) (lf 954875276826345488) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107132035269) (lf 138002669043792) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 6789149493632830849036) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 774704902311346204) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879694508) (lf 7822203200455068467230) (lf 11879694508) (lf 11879694508)) (node (lf 53331750395921) (lf 1130537656955863062) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880275) (lf 8560181044298291658772) (lf 16577880275) (lf 16577880275))) (node (node (lf 954862087049461892) (lf 1144013272338382900) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 9297978763947629002798) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 138004682096728) (lf 6510288983) (lf 6510288983)) (node (lf 9335178535360133824700) (lf 8707691955289546227748) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1835164) (lf 1135030259721961539) (lf 1835164) (lf 1835164)) (node (lf 8523341871) (lf 9298167919530025418806) (lf 8523341871) (lf 8523341871)) (node (lf 1826975) (lf 936849886690279480) (lf 1826975) (lf 1826975)) (node (lf 3326247) (lf 9003083061446384140336) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3277173) (lf 1409392645) (lf 1409392645)) (node (lf 26941189316623) (lf 6420241642551826022428) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710733) (lf 747682759690207244) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315497005) (lf 6051198666989325418510) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171471) (lf 1144003926019784732) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 1134993975837982750) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 1130534359494672422) (lf 16309215443) (lf 16309215443)) (node (lf 16980549845) (lf 8781388851895389683734) (lf 16980549845) (lf 16980549845))) (node (node (lf 118209782210711) (lf 112155286855744) (lf 118209782210711) (lf 118209782210711)) (node (lf 499755) (lf 8265096203806836424750) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 78074453098510) (lf 1810643) (lf 1810643)) (node (lf 1024065) (lf 8781587017975575740452) (lf 1024065) (lf 1024065))) (node (node (lf 1026915284114751620) (lf 1134992876326060048) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663171) (lf 1135023662652096576) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 108860778676294) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 9003083065844430651448) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 85766403489808) (lf 1105927) (lf 1105927)) (node (lf 131403384971431) (lf 7896017197248293535772) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724033677) (lf 792718756098211854) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718443) (lf 6051207677487115059220) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175854093) (lf 1134993975838007326) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424759972) (lf 8264925065921484406828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 1130512370469748792) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783959) (lf 7305793441184017317910) (lf 17114783959) (lf 17114783959))) (node (node (lf 237595) (lf 918844288233209928) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 1144013269854847028) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 936831194992607254) (lf 6510321741) (lf 6510321741)) (node (lf 3211535) (lf 9002803832771928522790) (lf 3211535) (lf 3211535))) (node (node (lf 7046750245) (lf 1135001672419213328) (lf 7046750245) (lf 7046750245)) (node (lf 8412670170696942895236) (lf 9371954905720602493000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 135249057988696) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 1044943972181147718) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 112161125400592) (lf 13356032135) (lf 13356032135)) (node (lf 401455) (lf 9298059818845317169180) (lf 401455) (lf 401455)) (node (lf 14027382927) (lf 1130531059751780372) (lf 14027382927) (lf 14027382927)) (node (lf 7449747505) (lf 9076536755975767752724) (lf 7449747505) (lf 7449747505))) (node (node (lf 1220629) (lf 900815587818102830) (lf 1220629) (lf 1220629)) (node (lf 135802102669491) (lf 9298059827641410191404) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151126) (lf 1130537660042870852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16510681272) (lf 8560036937906308562980) (lf 16510681272) (lf 16510681272))) (node (node (lf 8117414155484147122316) (lf 963886881576763476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 9372080995515052818484) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 1044926382142717990) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 8560172052492199690288) (lf 3391773) (lf 3391773))) (node (node (lf 11745452171) (lf 900819985864507408) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 9298167937122211463254) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 666609716570521612) (lf 7449927751) (lf 7449927751)) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 130304007577741) (lf 963886874261880848) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249747652) (lf 16845439064) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108541542600) (lf 792710506137124876) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 95118293049483) (lf 810733699330375708) (lf 95118293049483) (lf 95118293049483)) (node (lf 3691421747) (lf 7822230222052832739358) (lf 3691421747) (lf 3691421747)) (node (lf 6510223377) (lf 1130517866685792292) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 1062930883168370708) (lf 2007157) (lf 2007157))) (node (node (lf 2080563219) (lf 900819991971561526) (lf 2080563219) (lf 2080563219)) (node (lf 3825655861) (lf 963865983540789294) (lf 3825655861) (lf 3825655861)) (node (lf 5973385289) (lf 1130534364192292972) (lf 5973385289) (lf 5973385289)) (node (lf 1148555360443678942) (lf 882795692824231972) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1368227) (lf 1144037463741677664) (lf 1368227) (lf 1368227)) (node (lf 17114325175) (lf 954873077803057216) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 1071957875511640120) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440941) (lf 9002893914660080746552) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630814725) (lf 3277175) (lf 4630814725) (lf 4630814725)) (node (lf 61026049777679) (lf 7379472334386467536924) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 882790748511567884) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 6125057700878335901710) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9961448974183116652550) (lf 810734798842003486) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 99517816152213) (lf 7822338308443889827870) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610181) (lf 1130511270421233712) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443416757) (lf 747680007421476886) (lf 16443416757) (lf 16443416757))) (node (node (lf 963870386419851410) (lf 117653516083264) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 417835) (lf 9298167915131978907694) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 828743704423890964) (lf 1827027) (lf 1827027)) (node (lf 3195139) (lf 1062939679261392932) (lf 3195139) (lf 3195139))) (node (node (lf 56628540203047) (lf 918821190502694928) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115943860034904130) (lf 1144031961552699456) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 1098987169857306694) (lf 1892515) (lf 1892515)) (node (lf 3506491) (lf 9076689904751377694788) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2617434119) (lf 107213926793232) (lf 2617434119) (lf 2617434119)) (node (lf 7010555477762724118670) (lf 7822239228152575868956) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 137998239465486) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773452463) (lf 675621313871790100) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1225005488064806924) (lf 878297596391964716) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 9002857885867424645268) (lf 7379517379178834346028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1098995421161226388) (lf 1062950677531951160) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577650871) (lf 936831191771381782) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269907) (lf 1135017070347386952) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 9298059832039456702516) (lf 2056347) (lf 2056347)) (node (lf 6241820701) (lf 747687707224096804) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 1107976775717814310) (lf 3440913) (lf 3440913))) (node (node (lf 3825606693) (lf 900815587817930768) (lf 3825606693) (lf 3825606693)) (node (lf 12027664485213765386246) (lf 9298113888429124780108) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241477) (lf 1071986462813962348) (lf 15638241477) (lf 15638241477)) (node (lf 3260743) (lf 9076870049835984470086) (lf 3260743) (lf 3260743)))) (node (node (node (lf 109960357789828) (lf 117653516083216) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362477613) (lf 9298077833243826683932) (lf 4362477613) (lf 4362477613)) (node (lf 14966907023) (lf 1130537656821645332) (lf 14966907023) (lf 14966907023)) (node (lf 893009) (lf 792714904183635988) (lf 893009) (lf 893009))) (node (node (lf 5704687637) (lf 1135002774548742190) (lf 5704687637) (lf 5704687637)) (node (lf 135802102669479) (lf 8265060173910305767468) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 1130533262130511942) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072827) (lf 7674638258362913259556) (lf 2072827) (lf 2072827))) (node (node (lf 10551960982613777399822) (lf 1135023667417153620) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16980091053) (lf 963870381587300406) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 828759097586679856) (lf 6510338079) (lf 6510338079)) (node (lf 3522845) (lf 8707755012281399296048) (lf 3522845) (lf 3522845))) (node (node (lf 24741897609229) (lf 1135007169977434128) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852101) (lf 137998105640972) (lf 48933703852101) (lf 48933703852101)) (node (lf 6912794663) (lf 6493992581253686394892) (lf 6912794663) (lf 6912794663)) (lf 3424597)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 6936768500368374268044) (lf 1135024762163740688) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044949476249731208) (lf 138004548092012) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726091) (lf 7231952416195958210572) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093893) (lf 900827138327379996) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282388627) (lf 7822239229252087496734) (lf 12282388627) (lf 12282388627)) (node (lf 15101206729) (lf 1130511269750145062) (lf 15101206729) (lf 15101206729)) (node (lf 13724936101522781798484) (lf 6493992586751244533782) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5838921751) (lf 963870381587324982) (lf 5838921751) (lf 5838921751)) (node (lf 4362543157) (lf 7527172397661583638574) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 666609719791747084) (lf 761931) (lf 761931)) (node (lf 9408965512754617893054) (lf 9076680879959936892964) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3020201989) (lf 774704900767711248) (lf 3020201989) (lf 3020201989)) (node (lf 4362543153) (lf 1144024264971190336) (lf 4362543153) (lf 4362543153)) (node (lf 843877) (lf 936856483760046148) (lf 843877) (lf 843877)) (node (lf 3457327) (lf 9076689898154307928120) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122137102) (lf 9297933718055750565916) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827885064449117683724) (lf 1044920335097200652) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930598604) (lf 7305649321597894688782) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 96217938911371) (lf 86865915412510) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447573) (lf 9298113863140357341214) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632900) (lf 1044931880975925296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023543) (lf 792716003695263766) (lf 2023543) (lf 2023543))) (node (node (lf 5972877333) (lf 138549404860480) (lf 5972877333) (lf 5972877333)) (node (lf 1548459) (lf 9297978767246163886132) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 1071938084302340116) (lf 1728715) (lf 1728715)) (node (lf 3326211) (lf 9076861023945032040484) (lf 3326211) (lf 3326211))) (node (node (lf 127005338427527) (lf 783720896249823248) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681115943859833552900) (lf 7822338331533634011208) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 1062963870396416080) (lf 1990819) (lf 1990819)) (node (lf 3440961) (lf 1062957271447437380) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134560903) (lf 98960543219728) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959783715618958) (lf 954848888547180572) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132620) (lf 1130534357884059662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976937) (lf 6789140490831622602772) (lf 7449976937) (lf 7449976937))) (node (node (lf 1204243) (lf 918828892922937388) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 954857684640202796) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 1130538758749208632) (lf 65426915254343) (lf 65426915254343)) (node (lf 9372058511608756486326) (lf 9076861016248450646038) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10478164980977407000588) (lf 954875276826345539) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 8265060178308352278580) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 90169081004068) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 7674674293757002055728) (lf 3277079) (lf 3277079))) (node (node (lf 1333122668064800806) (lf 819754091852234768) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 14430052551) (lf 9298167931624653324364) (lf 14430052551) (lf 14430052551)) (node (lf 15906676901) (lf 6789041407241773760524) (lf 15906676901) (lf 15906676901)) (node (lf 3424585) (lf 9076861048134287851600) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1006739467) (lf 123158389325840) (lf 1006739467) (lf 1006739467)) (node (lf 4362477613) (lf 9298122869240100470812) (lf 4362477613) (lf 4362477613)) (node (lf 1071971074081079438) (lf 1130511268676403222) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 860209) (lf 828743701202665492) (lf 860209) (lf 860209))) (node (node (lf 117108525670547) (lf 98960543318068) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418967) (lf 9371900847131911159852) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553951382) (lf 1062963871671484496) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072701) (lf 8781442902787499622436) (lf 2072701) (lf 2072701))) (node (node (lf 12819095695) (lf 1008923970718318659) (lf 12819095695) (lf 12819095695)) (node (lf 4362592311) (lf 7896107283534492270646) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 96766150770736) (lf 15101321431) (lf 15101321431)) (node (lf 3473695) (lf 1044931877553242160) (lf 3473695) (lf 3473695))) (node (node (lf 59926403915789) (lf 117653516058640) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101460473106039095364) (lf 137999850471462) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15638257831) (lf 7674584201973245181964) (lf 15638257831) (lf 15638257831)) (lf 3408215)))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 8707709974640019669132) (lf 1144052852273938448) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1925323) (lf 138005219180662) (lf 1925323) (lf 1925323)) (node (lf 9224444023324234301610) (lf 882782498684698636) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 963856087936163868) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412517) (lf 918821190502973470) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 1130531060959739942) (lf 5839167571) (lf 5839167571)) (node (lf 16980549875) (lf 7674584207470803320854) (lf 16980549875) (lf 16980549875))) (node (node (lf 118208171532435) (lf 1144014369366499382) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 7822338317239982850094) (lf 12416639157) (lf 12416639157)) (node (lf 1007711) (lf 891789701160681484) (lf 1007711) (lf 1007711)) (node (lf 1040481) (lf 9076689887159191650340) (lf 1040481) (lf 1040481))) (node (node (lf 125905692565637) (lf 900805692213133328) (lf 125905692565637) (lf 125905692565637)) (node (lf 614467) (lf 1135019264605519936) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1071964472581406788) (lf 1892581) (lf 1892581)) (node (lf 3424565) (lf 1098979471933505592) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 97318524477583) (lf 9371729701549977747484) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306155323595) (lf 1071941932861472780) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298226494919463764140) (lf 8781388847497343172622) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671480967) (lf 918821190502998046) (lf 10671480967) (lf 10671480967)) (node (lf 103915996881045) (lf 9372080983420424912926) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 1071953478740197424) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783987) (lf 9002803823975835500566) (lf 17114783987) (lf 17114783987))) (node (node (lf 153937533648916) (lf 139646432993344) (lf 153937533648916) (lf 153937533648916)) (node (lf 1564843) (lf 954862082686713908) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 747680010642702358) (lf 1663131) (lf 1663131)) (node (lf 3178765) (lf 7674638259462424887334) (lf 3178765) (lf 3178765))) (node (node (lf 1035927981061849222) (lf 900814488306286608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747289221) (lf 9298113886230101524552) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 127552476479576) (lf 7047258181) (lf 7047258181)) (node (lf 3178821) (lf 9076843027138708570180) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 109962102112272) (lf 11208351879) (lf 11208351879)) (node (lf 26941189365777) (lf 1144000075715313692) (lf 26941189365777) (lf 26941189365777)) (node (lf 16040730827) (lf 792718756500865044) (lf 16040730827) (lf 16040730827)) (node (lf 909417) (lf 738671708655091732) (lf 909417) (lf 909417))) (node (node (lf 14161191059) (lf 1144008874291871788) (lf 14161191059) (lf 14161191059)) (node (lf 93696104703966975552176150) (lf 1144008871808335916) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65427317907527) (lf 1130531062973005892) (lf 65427317907527) (lf 65427317907527)) (node (lf 16443580601) (lf 7231871364596804927524) (lf 16443580601) (lf 16443580601))) (node (node (lf 10537312397) (lf 1135019267223158860) (lf 10537312397) (lf 10537312397)) (node (lf 4094074909) (lf 9371900851529957670964) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 792724803009511462) (lf 14832804045) (lf 14832804045)) (node (lf 3473689) (lf 8781478938181588418608) (lf 3473689) (lf 3473689))) (node (node (lf 7181033515) (lf 963869282075574288) (lf 7181033515) (lf 7181033515)) (node (lf 8486466154191170060422) (lf 9371909876321398472788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 6789068428839538032652) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3440973) (lf 9076861061328427384936) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1155085) (lf 139646432993296) (lf 1155085) (lf 1155085)) (node (lf 401425) (lf 7379472335485979164702) (lf 401425) (lf 401425)) (node (lf 1712209) (lf 1130531059885998102) (lf 1712209) (lf 1712209)) (node (lf 7986913395) (lf 882786896731209748) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283269) (lf 918833285130903604) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 7379508373079091216430) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 1130538760359821392) (lf 53332287348821) (lf 53332287348821)) (node (lf 1139548161054703836) (lf 7305739405685070168100) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15033680028) (lf 1135024766928781398) (lf 15033680028) (lf 15033680028)) (node (lf 4228309039) (lf 7896125297933001785398) (lf 4228309039) (lf 4228309039)) (node (lf 1827031) (lf 1098975075229401136) (lf 1827031) (lf 1827031)) (node (lf 3162407) (lf 1107982273275953200) (lf 3162407) (lf 3162407))) (node (node (lf 90673421238059478307602444) (lf 918844280247222288) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 110514274869385) (lf 107762542510148) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 8781388846397831544844) (lf 16577781959) (lf 16577781959)) (lf 3178841))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440987) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 963882476215304208) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455598217) (lf 9127526427) (lf 114912455598217) (lf 114912455598217)) (node (lf 860233) (lf 6789194529629104635916) (lf 860233) (lf 860233))) (node (node (lf 81000833945388945089052676) (lf 878296495806578716) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450158) (lf 7895990176750040891422) (lf 1450158) (lf 1450158)) (node (lf 5436448785) (lf 792723704772952100) (lf 5436448785) (lf 5436448785)) (node (lf 16577880243) (lf 936830092259754004) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230220957683957892) (lf 1144013269854871604) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515577) (lf 900815587818078254) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 1062977065811017832) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 9002839860469435924516) (lf 2089087) (lf 2089087))) (node (node (lf 303139) (lf 1135030264486920288) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 9371954895824997842998) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 101164197281848) (lf 17114587295) (lf 17114587295)) (node (lf 3408169) (lf 7674728341350577111096) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483134469) (lf 3309941) (lf 2483134469) (lf 2483134469)) (node (lf 61026184060967) (lf 6641602571436743295004) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 792718755963994124) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 6051207674188580175886) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 25840603766799) (lf 1144000075715338268) (lf 25840603766799) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 1144001175226941470) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1130537658029604902) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 9002749780780306956310) (lf 16980549813) (lf 16980549813))) (node (node (lf 118209782145159) (lf 116559171977280) (lf 118209782145159) (lf 118209782145159)) (node (lf 516147) (lf 9298113871936450363438) (lf 516147) (lf 516147)) (node (lf 1810635) (lf 1107963582786486286) (lf 1810635) (lf 1810635)) (node (lf 8389402689) (lf 9002947946860493013028) (lf 8389402689) (lf 8389402689))) (node (node (lf 1026919682161262724) (lf 1144000075715018768) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728707) (lf 1144030862041055296) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1044943974328762438) (lf 1925351) (lf 1925351)) (node (lf 3506487) (lf 7674737355146901635140) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1543626759) (lf 89620801110032) (lf 1543626759) (lf 1543626759)) (node (lf 131403384971407) (lf 9297969746852769595420) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323533) (lf 1130500273023090702) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485231) (lf 6493929535256949604372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361898509) (lf 1144003926154002462) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759956) (lf 810742495222071340) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653364932) (lf 1130517868027969592) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17114783927) (lf 882787996242837526) (lf 17114783927) (lf 17114783927))) (node (node (lf 253979) (lf 954873085252239432) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 7527172400960118521908) (lf 2056371) (lf 2056371)) (node (lf 6510321693) (lf 82472499609622) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 8560118003799113007142) (lf 3244303) (lf 3244303))) (node (node (lf 3825606695) (lf 1144008871808172048) (lf 3825606695) (lf 3825606695)) (node (lf 8412670172895966150788) (lf 9372081006510169096264) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 1062977064535949416) (lf 6778560549) (lf 6778560549)) (node (lf 3162439) (lf 1098987168514900038) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9195012228) (lf 112155286855696) (lf 9195012228) (lf 9195012228)) (node (lf 35737416622097) (lf 9371846795140289593372) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040730767) (lf 1062934734143586324) (lf 16040730767) (lf 16040730767)) (node (lf 893033) (lf 6494001592850987663380) (lf 893033) (lf 893033))) (node (node (lf 29139004465171) (lf 900827139535339566) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091751) (lf 9371846803936382615596) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116164807) (lf 1130517868967493702) (lf 135804116164807) (lf 135804116164807)) (node (lf 16376463544) (lf 6789194542823244169252) (lf 16376463544) (lf 16376463544))) (node (node (lf 1302559) (lf 1008922877850550356) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 900819985864589366) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 1062940780652232742) (lf 16980353181) (lf 16980353181)) (node (lf 3440925) (lf 8707746005082144538672) (lf 3440925) (lf 3440925))) (node (node (lf 15772016811) (lf 918834384642424848) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852103) (lf 9371954913417183887446) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927719) (lf 6051207673089068548108) (lf 7449927719) (lf 7449927719)) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 130304812884133) (lf 1135023662652096528) (lf 130304812884133) (lf 130304812884133)) (node (lf 936859236700815496) (lf 127553751810152) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1925227) (lf 8560081960708442816524) (lf 1925227) (lf 1925227))) (node (node (lf 112710479093899) (lf 819740898585133084) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282405043) (lf 819741997895434270) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632368042000) (lf 1062939682415673380) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68727329415221) (lf 8781695095570539806740) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5838659603) (lf 900819985864613942) (lf 5838659603) (lf 5838659603)) (node (lf 4362543159) (lf 1008901980485582894) (lf 4362543159) (lf 4362543159)) (node (lf 6510288969) (lf 1099008061853302892) (lf 6510288969) (lf 6510288969)) (node (lf 1148555360443678910) (lf 8560172045895129923620) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1400995) (lf 1144052854756982908) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 963880277192015936) (lf 12819226783) (lf 12819226783)) (node (lf 15101321425) (lf 1098979473275912248) (lf 15101321425) (lf 15101321425)) (node (lf 3457325) (lf 891813887195267128) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9463472261) (lf 3309943) (lf 9463472261) (lf 9463472261)) (node (lf 91276186993368266130636814) (lf 7527046286976412385308) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59929625468941) (lf 1130512367516958732) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104127590573) (lf 6493992582353198022670) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961448981879765196810) (lf 819744752982736926) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 134702322573477) (lf 7896125284738862252062) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972254741) (lf 1130512369932877872) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664330421) (lf 6789194535126662774806) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963870385950048390) (lf 123156241842240) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124558540946620442) (lf 9371954891426951331886) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 936830095480979476) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 1071946878650351652) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120685952352403462) (lf 954849988058529808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 1135030259721961536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990891) (lf 1107994369112064070) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 936856480538820676) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 95668450738192) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715651750) (lf 7896026204447548293148) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132676) (lf 1062934733740933134) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 8559964871516177481748) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389090457605750796) (lf 810742501865848876) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1499191) (lf 9297978762848117375020) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1130533261190987832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310421687) (lf 1062931982679998486) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1269899) (lf 1144024264971190339) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 9371846808334429126708) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369933) (lf 792723703497883684) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 9076861025044543668262) (lf 3457297) (lf 3457297))) (node (node (lf 7046832165) (lf 918829986595848208) (lf 7046832165) (lf 7046832165)) (node (lf 12027736542807803314182) (lf 9371900864724097204300) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241445) (lf 1108015259832991852) (lf 15638241445) (lf 15638241445)) (node (lf 3293511) (lf 9076897071433748742214) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13422895238) (lf 117660831105040) (lf 13422895238) (lf 13422895238)) (node (lf 3288702993) (lf 9371864809538799108124) (lf 3288702993) (lf 3288702993)) (node (lf 16040648847) (lf 1130494776001740822) (lf 16040648847) (lf 16040648847)) (node (lf 892977) (lf 8560081965106489327636) (lf 892977) (lf 892977))) (node (node (lf 29139004465157) (lf 1135002771931029550) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669463) (lf 9298077842039919706156) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 1130534361642156102) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089211) (lf 792723700276658212) (lf 2089211) (lf 2089211))) (node (node (lf 10671546511) (lf 1144030864524427348) (lf 10671546511) (lf 10671546511)) (node (lf 16980091037) (lf 1008906378532094006) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 882802293115224112) (lf 8523604055) (lf 8523604055)) (node (lf 3359007) (lf 9002902917461288992816) (lf 3359007) (lf 3359007))) (node (node (lf 26941055082509) (lf 109955995140112) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874309) (lf 137998642511892) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 6789140486433576091660) (lf 16040927463) (lf 16040927463)) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486564) (lf 1144031961552699408) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 138004682309742) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 7674674273965792755724) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552966797) (lf 918820090991370268) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308953267) (lf 9297978755151535980574) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 1130512369261789222) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724936101522781667380) (lf 6789140491931134230550) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 47832447049751) (lf 1135007172595253302) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 7822320302841473335342) (lf 4362543157) (lf 4362543157)) (node (lf 1007709) (lf 675616919046504460) (lf 1007709) (lf 1007709)) (node (lf 1040509) (lf 7674737337554715590692) (lf 1040509) (lf 1040509))) (node (node (lf 88255274414894044026257412) (lf 810733698323546128) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568176) (lf 954875276826345536) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942181) (lf 107761267048516) (lf 942181) (lf 942181)) (node (lf 3506479) (lf 8707800052675719594040) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 97318524510375) (lf 9371720694350722990108) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947084) (lf 1130531059214909452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598572) (lf 7674584203072756809742) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671480971) (lf 900806791725080606) (lf 10671480971) (lf 10671480971)) (node (lf 101716973625493) (lf 9371900839435329765406) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 1130531061630828592) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826975031351) (lf 8560081966206000955414) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5973155863) (lf 138546787147840) (lf 5973155863) (lf 5973155863)) (node (lf 1548443) (lf 9371765743541136310324) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 1098959682066612244) (lf 2056403) (lf 2056403)) (node (lf 3449251) (lf 6789194543922755797030) (lf 3449251) (lf 3449251))) (node (node (lf 819750800901554310) (lf 810742494416699408) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747322053) (lf 9298077857433082495048) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 1071971069651173456) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473729) (lf 1071964470836396100) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208302727) (lf 100060054863888) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 963856087936139292) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854107422429315212) (lf 675621316220600340) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909421) (lf 7231862348601457147924) (lf 909421) (lf 909421))) (node (node (lf 1543675923) (lf 918828887084392492) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 963864884029161516) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 1130512371275055172) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577896681) (lf 9076897045045469675542) (lf 16577896681) (lf 16577896681))) (node (node (lf 10478164998020038606868) (lf 963882476215304259) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 9371864822732938641460) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 1044925282631090212) (lf 15101305037) (lf 15101305037)) (node (lf 3375385) (lf 828759094365454384) (lf 3375385) (lf 3375385))) (node (node (lf 1333122668064800804) (lf 98960341893136) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 127008023060679) (lf 9371954907919625748556) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 5534689831825006821388) (lf 16443547845) (lf 16443547845)) (node (lf 3457353) (lf 1108013059601662040) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9597722763) (lf 138549404860432) (lf 9597722763) (lf 9597722763)) (node (lf 3288702993) (lf 9371909845535072895004) (lf 3288702993) (lf 3288702993)) (node (lf 1071978771065159822) (lf 1130517865746268182) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 7047094321) (lf 8781478922788425629716) (lf 7047094321) (lf 7047094321))) (node (node (lf 99516339626117) (lf 900818892459933748) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505322663) (lf 9298167914032467279916) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108003719927611542) (lf 1130533262801600592) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566573) (lf 9002803831672416895012) (lf 8389566573) (lf 8389566573))) (node (node (lf 8191210140077751713934) (lf 1008923977362178134) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 8265042165009354391606) (lf 4362592303) (lf 4362592303)) (node (lf 1843423) (lf 1044931879700856880) (lf 1843423) (lf 1843423)) (node (lf 3490079) (lf 1062946276331159600) (lf 3490079) (lf 3490079))) (node (node (lf 90673421238059478307651620) (lf 123151745286160) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12101532535098593321030) (lf 96767426232368) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16577847527) (lf 738667310608580620) (lf 16577847527) (lf 16577847527)) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488437388) (lf 6346391615862070296604) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663115) (lf 698136016963354636) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 936825694213242892) (lf 1941613) (lf 1941613))) (node (node (lf 918828892453707914) (lf 1008892084880957468) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325255864357) (lf 954849988058808350) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 1062940781927301158) (lf 14430150867) (lf 14430150867)) (node (lf 16443662549) (lf 738672808166719510) (lf 16443662549) (lf 16443662549))) (node (node (lf 118209782145171) (lf 109955995164736) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416630964) (lf 7896125293534955274286) (lf 12416630964) (lf 12416630964)) (node (lf 680011) (lf 76974941470732) (lf 680011) (lf 680011)) (node (lf 1040449) (lf 936838888352776228) (lf 1040449) (lf 1040449))) (node (node (lf 125906229436549) (lf 918820090991050768) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 1144026463994478656) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 1098986070345678916) (lf 1925349) (lf 1925349)) (node (lf 3473717) (lf 1107986671322464312) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 131403519221927) (lf 810733699129049116) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871749) (lf 738675560569667598) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413527748780) (lf 9002749776382260445198) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 11745222791) (lf 963857187447791646) (lf 11745222791) (lf 11745222791)) (node (lf 134702859460757) (lf 783720897457799212) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470319253) (lf 1130534360165761072) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880279) (lf 7305739397988488773654) (lf 16577880279) (lf 16577880279))) (node (node (lf 1261056277933637652) (lf 139651063988288) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564827) (lf 963869282075672628) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 792716006916489238) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195149) (lf 792724799788285990) (lf 3195149) (lf 3195149))) (node (node (lf 8486322024707295297670) (lf 918828887084204048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172896167502018) (lf 9371900862525073948744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 129751499767896) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 9076861041537218084932) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 109955995164688) (lf 13355835527) (lf 13355835527)) (node (lf 3288719405) (lf 7822320292945868685340) (lf 3288719405) (lf 3288719405)) (node (lf 14027415695) (lf 1130500273425743892) (lf 14027415695) (lf 14027415695)) (node (lf 7449944145) (lf 8560027921910960783380) (lf 7449944145) (lf 7449944145))) (node (node (lf 12013723795) (lf 95668450885678) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 7527172396562072010796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426780905495) (lf 1062957274601717828) (lf 65426780905495) (lf 65426780905495)) (node (lf 16510779624) (lf 7305658340891777351716) (lf 16510779624) (lf 16510779624))) (node (node (lf 12684861589) (lf 1135019264605519939) (lf 12684861589) (lf 12684861589)) (node (lf 8389107765) (lf 9371909858729212428340) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 828753600028540966) (lf 16980353237) (lf 16980353237)) (node (lf 3490073) (lf 9002839867066505691184) (lf 3490073) (lf 3490073))) (node (node (lf 11745468587) (lf 1135006070465789968) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 9298167936022699835476) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 7231790286609372577804) (lf 7047274567) (lf 7047274567)) (node (lf 3457357) (lf 9076870070726705397868) (lf 3457357) (lf 3457357)))) (node (node (node (lf 24740957921293) (lf 734173611149213724) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362477585) (lf 7822194193255813709854) (lf 4362477585) (lf 4362477585)) (node (lf 5436448841) (lf 1062934734277804054) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 8560172037099036901396) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733704834072708) (lf 954862087988478004) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 7896017207143898185774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603593) (lf 138004279394392) (lf 48934106603593) (lf 48934106603593)) (node (lf 1139548161054703804) (lf 7674674287159932289060) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15033680028) (lf 1144031964036055126) (lf 15033680028) (lf 15033680028)) (node (lf 4228309023) (lf 9298077847537477845046) (lf 4228309023) (lf 4228309023)) (node (lf 17114587351) (lf 1107982274484158512) (lf 17114587351) (lf 17114587351)) (node (lf 3211559) (lf 8707908134668730171440) (lf 3211559) (lf 3211559))) (node (node (lf 97318390292621) (lf 1008916274136809488) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035271) (lf 138001863737412) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 9002749775282748817420) (lf 16577781927) (lf 16577781927)) (lf 3211609))))) (node (node (node (node (node (lf 1106053) (lf 3473755) (lf 1106053) (lf 1106053)) (node (lf 103915728511117) (lf 1135019264605519888) (lf 103915728511117) (lf 103915728511117)) (node (lf 128106595131529) (lf 10402988120) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 7231916387398939181068) (lf 15638257865) (lf 15638257865))) (node (node (lf 81000834017446539126980612) (lf 783712101566103580) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450156) (lf 6715425577628246376478) (lf 1450156) (lf 1450156)) (node (lf 53331750363153) (lf 1130500274499485732) (lf 53331750363153) (lf 53331750363153)) (node (lf 16309182643) (lf 8707800032884510294036) (lf 16309182643) (lf 16309182643))) (node (node (lf 954862087519248516) (lf 100066497396790) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35737953558581) (lf 918829986595995694) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332425) (lf 1130533264412213352) (lf 53332287332425) (lf 53332287332425)) (node (lf 8523800687) (lf 7305793448880598712356) (lf 8523800687) (lf 8523800687))) (node (node (lf 319523) (lf 1144037461594194016) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 9372080996614564446262) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 1044936277747367992) (lf 1843297) (lf 1843297)) (node (lf 3424553) (lf 882806687940509752) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630618117) (lf 3211639) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060943) (lf 6715389547731715719196) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 792710508485935116) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 6493929531958414721038) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 81604190059559036492267526) (lf 783713201077731358) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716973740181) (lf 9298059819944828796958) (lf 101716973740181) (lf 101716973740181)) (node (lf 8929188018558074372242) (lf 1130504673351368752) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547861) (lf 9076536757075279380502) (lf 16443547861) (lf 16443547861))) (node (node (lf 819742003734659206) (lf 116553870237760) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 516139) (lf 9298122879135705120814) (lf 516139) (lf 516139)) (node (lf 2056413) (lf 675621317093015572) (lf 2056413) (lf 2056413)) (node (lf 794689) (lf 9076734923155465437220) (lf 794689) (lf 794689))) (node (node (lf 3691372583) (lf 819741997224149008) (lf 3691372583) (lf 3691372583)) (node (lf 1613893) (lf 1008923970718318656) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 1062958372838277190) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 891820484265033796) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 94568939094032) (lf 2617368583) (lf 2617368583)) (node (lf 131404458746023) (lf 9371756723147742019612) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629957) (lf 1130512367651176462) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943791) (lf 6789077440436839301140) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398543) (lf 1144001175226966046) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002839869819446395028) (lf 7379508371979579588652) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990909030104334484) (lf 138001058037816) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577781975) (lf 9076680872263355498518) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286299) (lf 963880277192015939) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 7822320306140008218676) (lf 1400987) (lf 1400987)) (node (lf 6241820749) (lf 1062931984559210518) (lf 6241820749) (lf 6241820749)) (node (lf 3375377) (lf 891803991590617126) (lf 3375377) (lf 3375377))) (node (node (lf 7046832167) (lf 810743593928343568) (lf 7046832167) (lf 7046832167)) (node (lf 1630279) (lf 7896161338824648720460) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1071984263790706792) (lf 15906709733) (lf 15906709733)) (node (lf 3211591) (lf 9076843028238220197958) (lf 3211591) (lf 3211591)))) (node (node (node (lf 109960357789828) (lf 112163272884240) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362477615) (lf 7822338307344378200092) (lf 4362477615) (lf 4362477615)) (node (lf 16040681671) (lf 1130533258775068692) (lf 16040681671) (lf 16040681671)) (node (lf 7315726417) (lf 6789194534027151147028) (lf 7315726417) (lf 7315726417))) (node (node (lf 3557007381) (lf 918829986596020270) (lf 3557007381) (lf 3557007381)) (node (lf 135802505339063) (lf 7822338316140471222316) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 1130531063107223622) (lf 118211661586583) (lf 118211661586583)) (node (lf 1024123) (lf 7231916400593078714404) (lf 1024123) (lf 1024123))) (node (node (lf 10551816850382935736334) (lf 1135023665269669972) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980091061) (lf 918834384642506806) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 1098969577671262246) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 8781532981377116962864) (lf 3473693) (lf 3473693))) (node (node (lf 8633859947400709554314) (lf 954863182198259728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874311) (lf 9372081014206750490710) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 6493929530858903093260) (lf 7986798663) (lf 7986798663)) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 1144030862041055248) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044945627757707400) (lf 138004279656552) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 8707655913298387664908) (lf 7449976939) (lf 7449976939))) (node (node (lf 112711552835723) (lf 89620667170844) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170899) (lf 7379517371482252951582) (lf 12148170899) (lf 12148170899)) (node (lf 14027432137) (lf 792724804284579878) (lf 14027432137) (lf 14027432137)) (node (lf 68727329300533) (lf 9076861015148939018260) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 3691241495) (lf 918834384642531382) (lf 3691241495) (lf 3691241495)) (node (lf 4362543159) (lf 1135002771931004974) (lf 4362543159) (lf 4362543159)) (node (lf 12691792317210438565960) (lf 1130537662727225452) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1148555360443547838) (lf 8707745998485074772004) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1466531) (lf 1144052852273938499) (lf 1466531) (lf 1466531)) (node (lf 17114325167) (lf 1008916274136809536) (lf 17114325167) (lf 17114325167)) (node (lf 15101305041) (lf 1107986672530669624) (lf 15101305041) (lf 15101305041)) (node (lf 3506477) (lf 8707755016679445807160) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (node (lf 91277957880799342247591950) (lf 7895981168451274506268) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827939109294114947140) (lf 936833944040112140) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 6789140487533087719438) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961448981879765196806) (lf 819741998096760862) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702322573461) (lf 9298077834343338311710) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610133) (lf 936845489918836784) (lf 64327403610133) (lf 64327403610133)) (node (lf 134705544077493) (lf 7231916392896497319958) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 963870386419851398) (lf 123151745310784) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564861) (lf 819754092523339828) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 81372987981844) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 1107975676206186532) (lf 3293443) (lf 3293443))) (node (node (lf 100617059360903) (lf 963857187447488528) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 1144037459110920256) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 114358336815184) (lf 1925315) (lf 1925315)) (node (lf 3375425) (lf 8560226106682844512324) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 95662008287248) (lf 4765048839) (lf 4765048839)) (node (lf 8781442908838841073806) (lf 900805692213428252) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8117504253868195217548) (lf 1130533258372415502) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718383) (lf 6125057704176870785044) (lf 17114718383) (lf 17114718383))) (node (node (lf 1225023082331250702) (lf 94568939257900) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 31339772796967) (lf 900814488306450476) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653250196) (lf 1130534360702631992) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310323383) (lf 1098960780235833366) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1286173) (lf 1144024269602144328) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 7822338320538517733428) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 828752500516913188) (lf 6241755165) (lf 6241755165)) (node (lf 3490065) (lf 7231952435987167510576) (lf 3490065) (lf 3490065))) (node (node (lf 7046897701) (lf 963865983540641808) (lf 7046897701) (lf 7046897701)) (node (lf 98531217821732469624815622) (lf 9298122895628379537484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 1099009160089862254) (lf 16443613413) (lf 16443613413)) (node (lf 3342663) (lf 1044949469739286608) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13422895236) (lf 123156241842192) (lf 13422895236) (lf 13422895236)) (node (lf 401453) (lf 9298113862040845713436) (lf 401453) (lf 401453)) (node (lf 1071978771065159878) (lf 1130500273559961622) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7315529777) (lf 8707655917696434176020) (lf 7315529777) (lf 7315529777))) (node (node (lf 46732801187861) (lf 819754099167117364) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 9371864818334892130348) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951430) (lf 138002668650576) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056435) (lf 8560081973902582349860) (lf 2056435) (lf 2056435))) (node (node (lf 12819095703) (lf 1144030862041055299) (lf 12819095703) (lf 12819095703)) (node (lf 1135011022027194524) (lf 1135007169977516086) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 6376054815) (lf 891809492369981488) (lf 6376054815) (lf 6376054815)) (node (lf 3408159) (lf 936845485422542896) (lf 3408159) (lf 3408159))) (node (node (lf 59926672416805) (lf 112155286831120) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745221) (lf 137998776729622) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 7231862344203410636812) (lf 16577798375) (lf 16577798375)) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 1597575) (lf 1597575)) (node (lf 8707655931444491223180) (lf 1135030259721961488) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679563) (lf 138005084962932) (lf 1679563) (lf 1679563)) (node (lf 16040943819) (lf 828739303156154380) (lf 16040943819) (lf 16040943819))) (node (node (lf 774704907278172292) (lf 918841536836894748) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8929043885775664726162) (lf 9371765731446508404766) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123159329734856) (lf 936839992360697894) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724904574675183108148) (lf 7231862349700968775702) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84023517546408279781031942) (lf 1135007169977540662) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 466997) (lf 9298059828740921819182) (lf 466997) (lf 466997)) (node (lf 778323) (lf 828739306377379852) (lf 778323) (lf 778323)) (node (lf 8523849825) (lf 891802892078989348) (lf 8523849825) (lf 8523849825))) (node (node (lf 99517413499013) (lf 819740897712504848) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 963882476215304256) (lf 565315) (lf 565315)) (node (lf 843811) (lf 1044942874817134660) (lf 843811) (lf 843811)) (node (lf 3375413) (lf 9002947957855609290808) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221931) (lf 783712101364776988) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114897932) (lf 1062934733606715404) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1067481769849749676) (lf 738668410120208398) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745222795) (lf 900827138461597726) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025317) (lf 9298122870339612098590) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 1062946279485440048) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13798732086116386390102) (lf 8707655918795945803798) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 5973155861) (lf 138551552344128) (lf 5973155861) (lf 5973155861)) (node (lf 2056381) (lf 900818886352961588) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 1107966881321369620) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 7231916401692590342182) (lf 3482023) (lf 3482023))) (node (node (lf 1035927981531652258) (lf 819749693805658128) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125908377215173) (lf 9371864833728054919240) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 1098992667415445584) (lf 1876069) (lf 1876069)) (node (lf 3506497) (lf 1098986069003272260) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355786375) (lf 10939269136) (lf 13355786375) (lf 13355786375)) (node (lf 1450033) (lf 1008892084880932892) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 1130485979774369812) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976913) (lf 7305649324896429572116) (lf 7449976913) (lf 7449976913))) (node (node (lf 10134659219) (lf 918841537910636588) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 1008900880973955116) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254295) (lf 936856485035114564) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577896633) (lf 6494001601647080685604) (lf 16577896633) (lf 16577896633))) (node (node (lf 10478164998020038606860) (lf 963882483530252364) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 8265096207105371308084) (lf 8389140541) (lf 8389140541)) (node (lf 16980386013) (lf 1062939681140604964) (lf 16980386013) (lf 16980386013)) (node (lf 3408153) (lf 8560118009296671146032) (lf 3408153) (lf 3408153))) (node (node (lf 3154485291) (lf 918833285130780688) (lf 3154485291) (lf 3154485291)) (node (lf 15503909063) (lf 9372081008709192351820) (lf 15503909063) (lf 15503909063)) (node (lf 16443547813) (lf 6051198665889813790732) (lf 16443547813) (lf 16443547813)) (node (lf 3375437) (lf 1108015258624950360) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11476787339) (lf 138546787147792) (lf 11476787339) (lf 11476787339)) (node (lf 4362477585) (lf 9371954881531346681884) (lf 4362477585) (lf 4362477585)) (node (lf 1071978771065127054) (lf 85222218203158) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 663601) (lf 7305793440084505690132) (lf 663601) (lf 663601))) (node (node (lf 117108525670533) (lf 900818886352986164) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 9371954890327439704108) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553853078) (lf 1130534362313244752) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852565098911132447113276) (lf 9076590807967389319204) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15100797085) (lf 1135024764781297750) (lf 15100797085) (lf 15100797085)) (node (lf 4362592287) (lf 9298059833138968330294) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 1062946278210371632) (lf 17114603743) (lf 17114603743)) (node (lf 3522847) (lf 1071953475720118320) (lf 3522847) (lf 3522847))) (node (node (lf 90673421184014633310388236) (lf 138546787123216) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455614661) (lf 138000521560112) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 8560027917512914272268) (lf 16040911047) (lf 16040911047)) (lf 3490135)))) (node (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 7822131141761518780444) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 738675560435449868) (lf 15772246155) (lf 15772246155)) (node (lf 8389501005) (lf 1062926485121859596) (lf 8389501005) (lf 8389501005))) (node (node (lf 7527046286980775231620) (lf 1134996726765027356) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 963857187447767070) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 1130533259983028262) (lf 16309199059) (lf 16309199059)) (node (lf 16443662517) (lf 8560027923010472411158) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615985488007) (lf 109964249595968) (lf 100615985488007) (lf 100615985488007)) (node (lf 516157) (lf 9298077843139431333934) (lf 516157) (lf 516157)) (node (lf 104576584825608356753915930) (lf 1107962483274858508) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523620417) (lf 8560226089090658467876) (lf 8523620417) (lf 8523620417))) (node (node (lf 810742502000967812) (lf 954848888546885648) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1614019) (lf 963886874261880896) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1107993269600436292) (lf 1990885) (lf 1990885)) (node (lf 3506485) (lf 9003074058645175894072) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 131404458762415) (lf 7379508363183486566428) (lf 131404458762415) (lf 131404458762415)) (node (lf 112713566560397) (lf 1130493675953225742) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 9076536752677232869390) (lf 1957999) (lf 1957999))) (node (node (lf 11745353871) (lf 1008893184392585246) (lf 11745353871) (lf 11745353871)) (node (lf 134702322458773) (lf 7379481350381815316524) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206597) (lf 1130537658700693552) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880247) (lf 828744800714293270) (lf 16577880247) (lf 16577880247))) (node (node (lf 153937533927446) (lf 918844286085726280) (lf 153937533927446) (lf 153937533927446)) (node (lf 2056383) (lf 1008905279020466228) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 828744803935518742) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 8560081975002093977638) (lf 3244301) (lf 3244301))) (node (node (lf 3288653861) (lf 954857684640038928) (lf 3288653861) (lf 3288653861)) (node (lf 7822338331541218279556) (lf 9298122893429356281928) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 130851011412056) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 936857580050448454) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208417415) (lf 109964249595920) (lf 11208417415) (lf 11208417415)) (node (lf 4362477615) (lf 7896107269240841109532) (lf 4362477615) (lf 4362477615)) (node (lf 14966988999) (lf 1130504671472320532) (lf 14966988999) (lf 14966988999)) (node (lf 7449944113) (lf 8707601874500905631764) (lf 7449944113) (lf 7449944113))) (node (node (lf 14161207443) (lf 95662008434734) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 7896107278036934131756) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038939215151174) (lf 1130533261996294212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16510779576) (lf 7674593222366639472676) (lf 16510779576) (lf 16510779576))) (node (node (lf 14832345229) (lf 1144026463994478659) (lf 14832345229) (lf 14832345229)) (node (lf 4094009373) (lf 9298167918430513791028) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 891803994811842598) (lf 14832803997) (lf 14832803997)) (node (lf 3522841) (lf 7674728336952530599984) (lf 3522841) (lf 3522841))) (node (node (lf 11611234443) (lf 1144013269854748688) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 9371954912317672259668) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 7305577262904345001996) (lf 7047274535) (lf 7047274535)) (node (lf 3539277) (lf 9076897092324469669996) (lf 3539277) (lf 3539277)))) (node (node (node (lf 42333143965709) (lf 711654507528044572) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879694508) (lf 7895981169550786134046) (lf 11879694508) (lf 11879694508)) (node (lf 44535388905489) (lf 1130533258909286422) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662547) (lf 7674737328758622568468) (lf 16443662547) (lf 16443662547))) (node (node (lf 954848892909928580) (lf 963869287243235380) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076626847213796245654) (lf 7379517380278345973806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401685) (lf 129752774836312) (lf 5973401685) (lf 5973401685)) (node (lf 1139548161054572732) (lf 828752497295687716) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15033680028) (lf 1144031961552699459) (lf 15033680028) (lf 15033680028)) (node (lf 8523341879) (lf 9298113876334496874550) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 882806691161735224) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 9003056039848619868208) (lf 3227943) (lf 3227943))) (node (node (lf 130304007577771) (lf 1135017065582231568) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614601) (lf 108862054137926) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 9076536751577721241612) (lf 15503777959) (lf 15503777959)) (lf 3277145))))))
set_option maxRecDepth 524288 in
private def p25518 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe842f8840107b6134441086d90db63c747938f250cf64314828806b1dbe00cc01790fd0bd23c2472c87c30f7a12b42e0880b1066209441687fd0d2643fc35b50c59e3a3a6c035802f02663962410c40121ed1fee0c590148f8b1b2c17f44cf9aa23c7c78a84cf0db21b6c78e8f271e4a179c269867b218a3a6c8288edf009e43043e387cd0f8a20cc40588310f7a208441687fb0d6e43f403584071e121704255869321ff1c5c28750fd804200cc8588f08a18b179c1cc804d214e1f34405882d0d720b3416a90c51dbd133e77e90fd1e39132e2658523099d43f609b90fb9cb243e60178064a1df01cc87750f79dfa43ce8798f1ca1eb00bc03350f380d600bc09b8e58a14b04d478e47338d9613d2053c7c910521d14053472b8bd6013c0c3839900e6088c85287330e5e1cac3d6880b10661f3c3c08743079e06b408a80a687870e7c1e150efa1de4302878c3cd21df02ac876d09f0f9143ae299852d09dd43463de8833009e4342874c02d00c9439e0168066a1cb14cc2774449873e00e422450d38f9a434c35c50e385660a9c1a648158c1e2052870c15b0131437e0ad8178a1bb16a42d5801e8893112c1e0443f889210fc29e50db89ca14f286cc57b0a79435e2f183cca1ab1aec2da42f58d020d32178c2f105ea0d3240bc833102e1662869c80b10590fe61fc85cb0c151cc639887c2a1a31f1c83d50cf82b603fa04fc019013d4336308863685d70bac0dd50cb8e9e1dba864c1e5069904160b08104a0a317cc82850c7906e203c2c550c58be6430e0c581baa1830e642f384d3079d42fe11e904ea17b3bac11e81b8840f19ec35c41fd840e07f41a650bba02e1f1a85cc52d0899424684887baa16f202c3c081ad216b087c14250b38416112c04d50b1872e170425583b0a0eb057431e43cb87320f2a27bc3a107f641d227ac4f50a5613da857c49d09e542b633e85d50b6942ae25683b0a15301540334fef873e3fba843c03502b6421a853c5e709ba0f3a0b8c17121290c062fd805707b50bfe17f83390601429602280730009428e01890a180ae01aa84fc8290e8942760058007024d1d4e00381288597206c3a942c785960cc4163509b8af60f4c277501580c64052413c5990d6e205c4198826a03b0e3c80e412f805a0194008809a825704bc009812a897f1b1425f5099882e11c231ec0d701f918e631e859d0c711e3640f878c85cf12ec29e42e385ce0b8c1a65097870e0be284ac0d70251424e2cd859d0ca11d463a884330f721f7a848c8310f8a0f32847c0d70205423607c82c480eb01d4060508b80ea026a844c18b037b17f40de47a3905e1e8a843c075013142160a681470131420e24f8688a1031f1c4198820a0d741ac328507f831a077c00f507d802a16d283dc5eb079b0e641e648239036208a83cc18b0bf216d283bc5f900aa06e23f0d0710fc11fae41787eaa0eb00cc1e150738b6a1bbc341853c875f0e5c1d743c987320f22838c8310f8941be02980668e231bbc388506d872e16ec1f683aea0d707741a647118cfe14f2368c0d701fd02862c283910e21027604e80090141144e376857d0da21c3a21bc14506fa043c0b444338866144c21b506989c6419e39a8770975b419c5d787151759419e38e872317d11c062b08700a0cb106c37885810c861c4419d861aa0c71bac37f87010cfa173c2da41018202002c0835061831200c42eb82b7034901be037800700d9417e029806ca0bb00f41df505b894a118c278472d800a1cb439550598dda1aec387852b0d111d664178758a0af0e3c38950558b960ef2829c5cd0c1541460c582e9037512fe1c5870c897312e425f853ca09f062c2f981b8a09b05b409480df08d211ac29e904b830215640bc5049852a0d32823c6ab0dc1411601e8102a087035c09647138dda1c4a81ec39f207941061cf8189007e007a81fc49d0a7940f61e2848f0785111e2e884470779314e2ad853c8e631cc4412445f88b2117c273853c98a3314c628853ca077176401f83c0a073202c3e1503782da049c00c80c0a06b03641a64079829a01e211ac239046a0d323ffc81b0ffd40ce2fb85ff049940be2aa84170922113a811c463205d1db6811876ca0631bb4388502f88c20942816c6ed037a17e42fe8712a05717f40dd502981ba049a813c0d7024d40963908b0ea04720fc406502181ee03cc00f501f817e0774128501d8dda16043278710a037062c2ff81bc8e7f20a439f50198dd61c0280bc8330f7940562ff81ba8fef20343f8c83f0fe11fd63a7880e8f1320dc3c447358e6a1fd23d2c7f710261e92809c7bd10661ff2808c79b105e1d9240ac599102a1eea386c6ed0e19403e1348b04a01b09f413389ca90730774126481d8ed220e239bc7371039402e181900986820952803c18d031e0d32802c1dd0431400e375836b0c621c0a7f8c3731fe1400639b874d01991d8e3d8874f906e1d8a39cc7390e9d3ffe15287b10f3320dc3cc4ffd87460e9429e4ffb851a3fda7fcc35706aa298a7fbc1dd06c60d327fac1430aa205527f9c37506e62bfa7f8c28b05b13fbe2ea83c28ef720c43bd4793903e1e4a3c8c83f0f213fb624e84c8906b20dc41a4feb8f5e3fa641f876c8eeb204c3ba483d907e20f27f3c3630429205641888148ed31ce43b44fe5828601f40ab8fe3819a3f863b188370e91) (q (ReplayFast.packedGroup 6 0x3fba841c057106141ee2c28174a01715dc2c84419883201e22c9c38720150f36024905f20ee0bdc2f981b9043e02bc3a1909f202e1f241e685930bce3c4c6ff8427075d41de0248de91db6415403980a90f7b1d0c84f90170f921ef41d750758b8e182a836c0c7018a37aa71dc6750cba38b478a8e3aa0bf012477e87c9213e02a40578073044637aa82ecf191dba071c77450559bd2109c76d4f319df2109c6f646638cea198c7985051884e41b233ec6e50cfa1b8a826c023095a109c1d6503b80461cb281bc6d30cfa1b92816c1371cb9406e09b8e509fe314ac29984709fcb3f9477781c51dc53f960e481d11dad3c5611e883f8bf206e2417c521105d20de166812a906717fc1ed48318be20f6a417c52508e120ae7fe91048e57030c395482986be3f9240fc059206d206e0c5902c81630e7c058481980a20192409c5ed0c15202e1cf90ac90130e648534155828605520b3c14502cd05ae0a2816a8def1b9c37b4195830a06520abc14302ad05660a1815882a3050c0a841538286054a1d5c39707550eb61cb83ac87670e5c1d94807860e3fc20b4c14502d106b60c381ac879f0e641e747098dd21c221e8c39907a11ee61f78f148eef1ee43bb476b8f721daa3afc7b90ebd1fb640987ec8ebb204c3ae472f90161cba3e6c80b0f991f7640f87dc8fab207c3ea474d903e1d323e9c82f0fa51e6e417879a8f0f20bc3c347a9906e1ea2394c8370e511f6641b87d88f5720fc3d547a1907e1e82402c81b10551f9641487e48e7b20cc39e4005906200122ccc8190b31147e404851e9007201428f4801900e147a3d5c8010a3d1ea6401851e865b1eac19647298f520cb2002c72900091cbe3978004a007012486b4f1d80a643a2180c3a106013c2637790829dfb013c83d47018dd61c02775c39f20b9111e1cf84469dbf0e7c82a4e9b8be6414a070c14b01c11a26377868883cf06340f3470b8dda1c2a387c6ed0e1d06e60c581b8836f062c0db4163828e058a0d2c189034906860c481a0834706240d141b5831606d21dfc39f077d0f161cf83c48c371bc430d46ff8dd61bfa37ec6eb0df91bee37586fa87b70e841ed4297831e0a5a253c3a5094d067e0c4819e82eb05240ba47038dd61c0a1e0c39f07810ef61cf83bc85ef017c17b4e598b0201b2412c5fb104938d602f90508a270e2c28940a18dda02826a8c06320351d161cf903a8887158480141718092013c71540b188860f02021c1711aa202c402980430c061d1482f4c8980a605b46448064991712742774c89801604a235bc2bd20e905c66a880b100a60e8435b8f271dfa322478e81371cb2035c0c5802f003e17fc1e9841d212a05c40b690bd08e932266a880b11e4e3bf402990f28f871d043dd46b79dbe010c0e38eeb1aa241dc1fd8f091e3a0f7405880531912322c1e98e9b0d6e39643e18047209a38d23e1c0430bbe061c78a90b70f8542f60c58d510162014c02181d1217940ae157834c8d6f354435b80b09d370f4c1668d5101620876029902a842f085c199821c81633c746a880b100aa43ec74d40b19d363b7c78e81331cb2012c0588d51005e446e02b8064a1570fbc85550fb826643ea790c07301553c5601490aa9be7184431940b19aa2010c30180b11d36014c037874580ca00cc20546b7805e4452058cd511e3a04cc72c802f223601940288e3500863c542ee839907d213541e787c910521d143e6880b0f021adc0c38665050a0a1c790821f041606b46f9810f00e602c288dc6b70086071c775511987ba01ba224c5d10891445e1428ff7050d445602980649ff70e1c7fd507780de354235bcedf0d6e44520ddc055031641dc2fc8243048e06ea88acd511cb23c8e01786b980aa019235bcd511dbe01540c580430d723c7435b8f228f5b015417547838f5a1e0a0ddc1bb22270b7c1a6511180a2019a35bc2e90d6d3c8e0dd85f90cb63c8a815c12d0016019217bc18b05ee40aa887c10b0151443620b846e820f0acc0ae810685d7062c17547e9906e1fa2855c3970b7642aa885c16502fd44263b18394a02b0e6480a5107883618ca882c7110a7a037c25344c184160a1a173c4c105cd0ec61cb83b0a1fb08f40dec05f03160bdc0de50db8bba0f32793c18b1e4d431e05b801ea0af154c2c8501589aa0f3a793c2e920293c9686387e885d717f417544cf8c2614f2036c64f20ad010e26783dd00863c9474d806100da3542792cf1d0086133c1ee81331cb2354402b90f49e3f13ac86d446b88d614f2412c3a100c213b41ed46b99e3a04dc77e40439e3e3c541cc88250086354402980551d363b7c2f590fd1dfa1b6436d8f1d1e4e3c9426a82d50d7143f66a891051e391ae633d86b921fa20aa882c82500a604d474d48259e2a133c78e83dd104911de20b853c88e711cc2968476a20717042588696a2030594094482587c235444128f08a1fb206c3e583d0a1ef02ac3a0c8310e8101c603880aaa1a705b409448258066019a3d3c83f0f4e0cb2267c4cf104a015c6a84825899e010c78f8f15104a354402980551d363b7c2f586d90db63c747938f2509aa430433d82d521a508de18e82a705660a1411f8237069943161b182c8a14b412c0c0882d8aea1642412cefd1aa2014c8528e9a904303fc1da80988ffb171c86647bd8b260f3235bc1331d35133e6a88f1f099e) (ReplayFast.packedGroup 6 0x5c60b288370359043678b83fb1e15035603783dd008603542008407021a38ac71b8e331c6205c42f5872d1c4a13541e787cb100a04d471782070db638f2396cf1d222a3744010802f084e388c25690d1075904be77e87e10919043603780d5080e10041ee8043021a3b747708edb009204bc74884d507961f1c3e4873d213e1f940428de9005a43a400881331c9e056c0c181790fc60262097c0531e3a44546f4800b00420314094816520ed043603780d507ba010c023810d1dfa1f1c3e490170e7a427c3f28821025e02146fa802d21d20044009913b0e5a056c07f80970952082c1d585bd1e551cb672d8029075e0a1c2de9138810b0314042412f808601bc1ee88211dfa1f2c3ff87c90fca427c3e3873d202e011c2038efb1c860314097802f00ca0044009872d1bca429c09a8ded0b12143c25484ab02060ae46fe412f8086011c03783dd1dfa1f1c80b873d0f92427c3f287cb0ffe20842038efb1c86031472a812f09aa04cc72985890a1e12ac36d8e609c87010c037840107ba0214721802f00ca004472e815b0132108489a4e5d8086429c6104e4380de10041ee80431caa3974097ce43005212b41d68421084a04bc1058ea09cab454c72a4efb8f921f9484f87c70e7a405c0238f1d222a008401790b11e32031477d4f19a162021477dcdd71bfa12b41d686db026e3cc272acde5209a390a410c06f07ba010c77e87cb0ffe1f2484f8047080e3c2c41080c51bde00b48748f1d00263a5c26a8efb0a1e395425490ce9df71624785482180de101c78580430802208474b8e5d89aa3082410c0531e3a44546f7800b00e644ac094410d80de03542008f17021a00b478e8e9921d2004400981331cae056c07f8099030605e42ad85790b211f8e2bc873b8aaa1642396c15b012e03fc04c820b0ab60a9e20b844c846f3a6409a8efa821b01bc06a8401080e3c1c1cb8f17008e061c1ee80431be203140398027084e08dc74c80431842162424687e3021a1cb211bc027008e061c0299115005e395c256914c81ab08dc71b823701aa01bc02182a7081502a6057810f035902160398027084e02a4042848d02ca053c0bdc58702f50a9e1ee80331dc23ca478b80471dfa1f24032909f0022199c79590b31bea031403990b5015508de06a806f07ba102c01982a71c5638e4719912502e2445471284d5079e1f3c3c181c91c5e30fc61e81331c4611cc142821f035a0b3411b42a7854e44f477142a780de035420580330086449439d82a71e320194008801300a63a7c26a8c21018a37dc09988211cb930864178589105a2842153c03300de0194008801300a60a9a3bfc5570df50a9e1ee80430efe03148a591010266454477e84d50f961ffc28784a90cce443c07f9045028e056c1538c210cba0a1488b823f1bf545466f888211cad44063339100a2971624021510f9cbe42cc6eb477f808e0f74021877f1dfa1f243e7909f0f06199c142821f015602bc0d68073021e44066f290b31d411dfe0218e990b1204cc72b877f1be220860ad88208eff01cc3bf90ad14211dfe023811302221dfa856c82f10593a5625483c48e770354037840b00661cec780806500a6452239dc06f01aa102c019806500a600441ee804303923bec74a8efd09aa1f243e587e50ffe1cec0628ded2166199c781473b87ba010c2c4848d0a1e199c21084a91e0617441e240d580de0f74021805707f603547158ee31dc243a46f480c50b123b6c6f490552159035602180d50ce238e206ac18700de0fec02b8043008e03547948f0b072e43a46fa80c500e60b5401391010f763a743a0910f00090356037805707ba010c8a5873b21f2015c8748047030e454474f8e5d01aa37da8a8c04722a203146f291538266375a8a8d151228f1ee48a351518f761d041428287043e02bc0b2817920960da40b1473b80ae43e439d477b8572131239dc05721d2011c0c3873b0bbe454406280651bae002c3dc812d0f760b343bd914ea2a343a488080651bae002c3dc81290f7605943a090b5015d1cee39d8df6a2030e5c03982d5004e44043dd514b80de0fec02b80431e1a452c02b90e91bde031402b90e91bde01cc2ef804700ca002c094812d02ca0b343bfc0a9213e1dfc8a7d0b503591cee213802700e603141cb914d220212a4256873b1cba0214017814f0da145361cb80c500e6109c880914c81ab00a40398427072e03542568005229b1eec1d6514ba1f2395474b51018e82001405480d32201452609a8e9ea28f0b546eb5145826e388a8a1d04b0b2206028a0c553098d44fe2a9853ca27b19c4021513b8842109404d913984163caa895c16501511f0e05587c30759394e8958e5302663bfa828ce991d2e37940248073084e1ef63de80aa9cab39540998f0a85ab009c82842078db238fc16a8206a26f17041d851358b121232899ceed02663942331c663226319c4777512f9dda135c77b512d8b060e240ba512b826204d472d51298066449e2e583c0a24b177c2f58f18a24700cc85051219d2a3a440e28e92a23f13747974ea79d3a134c753511d9d223a7c0e38e92a20b0a3c07050fb831617e4861801f1fcb0a4c0704ed99fca3c0476c81c71dc943ce85d83cea1af12b45d950bd8bba424285bc0551e293c6e26a84d71e3542b60139051091a1f943df50a79bca13546fa4fef8986))) (q (q (ReplayFast.packedGroup 6 0x1ae47a6812f1c82011408483c709aa17ac27a845100ca01bc00983dd010a1f2c3e787ff0f06453c1668457063a06040c182b3056a08dc0ad833b071a086c13f44578b0e01bc1ee802f059a0c7415c850f1fbe12a408784ab01fe3ef40ad8177080a38844d780c51fa5114609a8fa0879b1004034412f80a20f340978fbc879b014403283cd1e9a01bc1ee8021006200bc7998e8f0b8a070c7ed84011fae3f2425690d107610f3611d8284875701440b842cb8066101c0344249805a2062123d0e91c4106ee0e18f3302e300c4032411788a2149422b4107849220fa06acea709aa447a069c38905f90216026901480071a6c2da40018002035403783dd000638cc0428e25009a38dc26a81710f5a38fc40487cb05961ffc2398c3f187a01542fc81bb21860b340998e23005e0acc083815d095203f428780d30b0e442c08b4171800202147128e37026a38ba042c00101aa015471b80851c6a38bc87c9144810b000406a800300de0154205803308e638dc17b8c3f187a17e40dc90c3048e090c17782e9069a38bc09b86e10d6e388a001c00101aa01bc02184011c72015471d400181aa015403783dd00860214200840721d20004062906d21f201946f88def1bea17046eb8021200612b43e39017090a0eb2000c0d5010a015487485f30372087c037840708020f7402187410092000c0b880011bea01cc21380270f79000602a85f30372087c874817100920eac8538de507961f1c3e49017213e02ac00090b11bfa04d436d8dec8757012403980270156414484f84d50f920f2a0b8c04902e20eac87683ca80071d04024804301aa021402a90e90be606e410f806f080e0f7471a82f70b2e42fc0018df51e5e01cc2f390f0800701243a187c3212a059400183cd213e009c3e490c11bfd1f0e3e18ded026e375a3e1c04900e6009c055810d213e12b43e490c11cc51d0e0248def21de3c4a3a0c0d5010a01bc2008055008611cc85f86771dd101c602483cb10da1f247f8909f00e243ea2cbc06f010a100423941719e16135474b412f80660192086c073084e1f0a042c085078e01bc20580d5015b00cc35c40858086021406a80ad00aa43a4836806f07ba0194019840b0bfe3c9c0dc821f025e04340b88df51d3a01cc16a804521ee1eea097c67720da04bc77740ad810a01bc05681711dfe074477643ab9d2e37bc0228f20825f3b9c6f582d5084e1efc3f29134815b035402a808521f202b43f140af83ca16d2056c0d500aa43e4021867520363b92001c0af000602b2042c0d500aa01bc04280650066102c79387fb05ca08dc852408581aa01540218085018a04bc8748df4825f010c04280c5025e035402180c500aa43a46f281351bd904be06a80431e3a170432e8df6810b035402a8f1500de010c0978085000601141d58e9f0cba3a8a1d5c0d500aa01bc0218f1d222a002c019802f0252102c0b285ff0372087c0568743202e2012097c257025d021641080d500aa3c54239808522923c02042c0d50d7200bc02a90e900de0fec78a825707ba010c2cb83ab0f761efc3a0873f0fca021432e8dfa9043035412b805500de010c88a8033081617fc0dc8821025f04bc0b8482180aa4454005812902ca087c0578743202e00bc0198f1d100b0eac3f1d02d1e010eae8a383aa8e7b130c1e2472d8b4a18ca2e0c0551e2a43a46fd459781aa01bc1fd80431dce0eae02a8f150cba3c4211bc58302e9081e78d8e9882e33c5c2008f28825f01547768f150cba3cb206ac12f0086035433b8e2c825f04bc770804301aa04bc76b820700920f1c03783dd02e23a4426a83cb0f8e1f2439e909f046e101c1d590e9002620bc7f881331c9e00bc0ad80fd01fe162635584c487573b6c0638de920aa01cc013808704ba02aa11bc043025e035411b8ed682e3031c1ee80531e3a05c4203823682e337a40248edb20aa009c83b8165212a393c256914d075a165c848412f840e0124021806f07ba17ac77e87c90f9e427c3c183ab018e088c05781ad02e204bc0878e9c825f081c024806f07ba010c77e87cf0f0617ac1d58223035a031c3e4909f015e043c103804900de0f740218efd0f9e1e0c2f583ab0446031c3e4909f015600040b8812f080e1f1c80b80d522423a5c85886db1d490eae037812f080e0f7410380431dfa1f1c80b80d50e5a3bb47738e930b1241b40998135005a43a47288ee50022004c0ad90e101fa03fc21082b909523bd42e083aa8b13081c06a804300de0f743968e931dda13541e38c20825f01bc1ee820700863bf43e787830f92427c2f5804901aa04bc0638223015e06b40b8810f223904be03783dd040e010c06a872d223a04bc836802d21d2004477783c70086102c3338ef108964384899412f81aa3bb406a806f07ba081c0218eef078e1cb488e840b006613541ee8efd0f961ffc3338ef10ba21624097850f08423a52396cefd0f8e061c024839900a63c74836905f1bd60594039909502523944069903a82e305c4057420781aa01bc02182071dae3b7420082378cea3b8a103c04300de0354396905d080e3c1c78b8ee9040e37c40168f1d21d23a640088013046e04cc72b815b21c203f407f855b05723fc426242078446031c02382068e5b100402b83fb21d241b489881c70446011c7868df7040f01cc013842701561d0c39e826f010d) (ReplayFast.packedGroup 6 0x323c2d585a30386091c6594881990a07cc0a5814d185e10a42158caf19520e7c00f85a3078210145fa4867984a32dc19a8347043214ec0a581470a5205340c49041003e1154654842b11ae225c03e886683df308c60e8c1f044607bc46540a7866a0d1c10c888118560cf4783824b1e0e029c0f88263119530ce0a5814d19ad30ae4408335068e0864783853b0a5211942298c2b014f308c0df81c7183e029c6194c2b829605340f88c2f185610a48208c97037e010a66bc1a30312168400f4c2f8296053446988d7003d30ae6178429084a30aa617cc2f0856335a440c335068e08640a5814d1df6007c61b8189191a07b40a388811e1a234c03f88469e1b30dc0c48c8d03da14ec294845308ca211c0618c4c9df70cd41a382191e0e327477d81bf19193c1e29d814b0a5205340c5801f073e168422a866d186e3c1c0d18c8c9e0f051c0f688d71e032214425c07f1095232e0a5814d1196232400f4efd83de307a77dc5a103453b8e07c831c9dc3020c0ab4edd8ba2173c2624edb8afe1b2c09184f29da71e8c3d946178de2185c29e4ea78a8a37a2752c11b0242007a751c26d01a13a862ea846b0786024e049816283f714cc29684f283ef07ec19181f69d3f0d7c03e81569d3b157c3518e9986da1bfa74bc49b09fe12da71bc5651c6d3a3e1a982591d1d3a562d686b084a71b0c2be870e849f094c19d824e9d231b0c72c4e8f83ae07e2234c54708d1398e2bb838f206139862fe81b69cbb1a441524e5b894a038272bc52309e5395602d81b49ca709740eb8623010607e2727c41d00f1390e2e981a29c831a0c2534e3f8d0a20123cac795046106862e981a09c7b1b1438747958eea1e5271dc1a10bae174c3814e3983ae09740fc4e3786da4062719c6a50dfd38c62e790cc8a2f145c25b472f835e425a2ccc72f0b3138be30885cf0c6537ee2ab836b0aee0e2c80c870f2062189c6fd4e2b851a0b12712c6a31c470dac710c5570dfd37fe3d187709bfb17e40db4dfb8bea418a6fbc76b0fdd37d61098df18ba606926f7c49d09e137b603090269bd3039c0aa4de5868208526ebc49d0989374628c84349b9b115c2174c3f987e10c20acc3590a8e020c07781589abf308409c4c3f8fba1d9a61ec5d7034130863a7875690db00ec0cf48618e9a1dca41fc38722260952025c04b009e013469d404b9abe012c6a048378062068a410c4012105201606c8296900315dc38747e5896244da083c05b020d00160028dcc8e8317643a047a58f4a138a165c03b05951a0634082968fc716043874105806a04123e7c03b0bae0afc0d247c980720efa3e1c5d9007e0f1230cc61903cd1ef62c0878387161c3a3a1c2b703491d0601f83c28e570fdc05846b78b96100c058446b807a3fba058c039016111a621a84578fba200216ac46908d50b2e2e68249856a0692123c4030c1506ee2f8860a82e317fc0dc41178b0e060a085c5d7034902b602a81708153148427940a78b9a068a011c49d21b100160118004808b12b41d8402380463e040228f3300e300c488a4045839a06fc0e58fdb1e9a38d47d04005808a3f2402b8005048d011605380051c4200b47eb83c709ea01bc0118f8100e23f6c02281c71e9901161ee8ed309aa390402280711fb617741e787c7202e01540548fd3080a3ef43dc90f91d1d02a60388fdb004619d47c0407187ba3b4c26a83c71c8201140118f8108123f4c06383cb0f921f3c239909f0f0617b40548f4d00aa0f1c23981b921f2087c03840a9808a008c7c082230bd602a2053c00504923882002ced31fae001472080a700a202b2055c031042d029e0118f81014e3f2420083ff1fb619d47e940a79fae3b4c0028e4100a2029c1e384d509ea042c0558fda821701ec20384091f7a3f4c08b8427140902ae02880231f02071c7a681070cbe3f72053c3dd00463e040648fd307fe1d0420490f91f923ef47ed8e8f009a135401385dd21e642aa002ced31fae008c7c08073018601bc1ee800502ca02ac87c804500463e0402b80551f923d3426a85eb0446029c1e740ab81563b4a002c06f07ba008c7c080c300e63b4c0228fd7000a3f2427a84d5026a26bc7d0813302163a3c0dd872b1e463d320ddc02f004a009c7998fbd056a04be2ec81a4800b01ec1fd840107fe3ef47ed8fd3022e0e5c013842705aa21844d587bb02160012056c067005e02ae0998e8e804744641658f4d216e3f7402a812f1c82115c7e4804920061f1c3e49017213e1adc710807300463f4c06280ab043e413c7ed82d5015a3ef2011cfd705963d3402a87411f7a06ec74786b71c42008c0978e41216e3f7422b8fc920061f1c80b84ad21560ec47ed85b70be6102430547418066101403446b7825e39041658f4d216e3f7422b8fc920061f1c80b805503763a3c01680690d6e10242028fdb1fae1ee47de46b785963d3409790b708ae11ca2cbc5d90345115e22b83ff00dd115e1658f4d216e3f747e9806f080219747ed42cb9fae44640dd8e8f08ae3f6c2cb805305963ef401484ad00de10242008fd31f923bf43e3901707620eb42db85c5084e3ccc71080310b83080c0d145979da606ec74781331fad115e7eb81bb1d1e070c7998031222a04cc76941bb9fae00bc0dd91151da511462bd84ee837700bc35c8f4d08a23f2402b8067080206ec7ed4451805e)) (q (ReplayFast.packedGroup 6 0x20222c1c58319390abe15788d68e7b175439e4597807e165a66ec5651d31335e20391289067018c4194ccb8a9e3b8265dc54f22123b82224c7450892084a65bc0f702c532ce2a480e906c205523c1c5770f0532be20b849108e932a61a98271072932861de85631d410c962a78324993b0e3405f8174992f17ec27283da991f1aac2644c8d824644b263ed06902d131960b58861019d316e2b7811102d120a613a882898a316141c8870e989b1a9437e4c4386c6379416141578aa2055a620c6490d821c2a61bc4170922114a612ca4f00fe2e22608cc3718222e3c2bb838f160a0e4454c89ed014a0e2c5b28371021e059c3b9874d184930ee24280cc984b2c1454c89ed014a164423d8c24986f30445c7838f160a0e4454c89ed014a0e2c5b283710a7e15642aa8557149e2e245c8807f06c2055c3b08fe9021e059a619c0cd0e8e1d247f487d91ba205aa617c57718571b0c3854c2585b6033a611c5550922164260fc4910aaa402a60ec6310e0130461c88a2a945b190c2da4a2b8b0e0602192c07f02ad0b7636090d485b70b6c133826913d90b6e8068b04859f0e4483d416186560dcc1ca82cf0459041616e832505b5027e01a8161013e041246bc0d90d0122161ff90e68e7b00f439e44f7904215ec20085cb09ee44a42ad849d08ed00ae01585c507612206029904290cf123c84c478187fa05323a1c05108e114ee00b907c8447100c111453781d603a44ca45318b760eba1fcc3f704450f361fb84410e890cd618d812a841f00dc10742bf87fa11d2053c03f014d0a863989102844f17cc83a420f8ba6083c0d141ef8062029a0a6c5c70375029e1028e4280bb052402e8cf3014e0f741508cdd029a323401585c5182210241ff8cff1a0a33a42ee81c3039e327466581ef18fa02143e39017008a3194017822683df07bc88a414d829a00c4608414d814e0174679814d1a0a1024608414d854214a429b82bf098a1e0402e8cf3014e304467f82bf054233741ff8ce90bba16ec0c483dd02960cd41a1814d0292319401480450f7641c40428c7d00a6007c2d081a5058a0c6c09342bf982233fc8308ccb057e04dc63242bf8296051c15f80fc868f175c3a142a180ba33cc0538405182107b62f883f8814f01bc608405d8a7614c423d805d08e207b40538c37007230441fd90a083db11ec294853b089a029c1508c3680bb029c61b847b0a7614a40f6805d089a0a86842802d182107b61a38cb708f6219c29d8531029a0524060824108dd01760538c3700720d1c65b82a1191a05340a4805d018207b411d8c9d07f222021a3c2a1014e30dc23d8347066a095c10a853b028e14a40a6809d012e00e422642a1814e30dc23d853b029614a40a6803705420f3423d853b0a6211c4433c05118210f3602b8c10854341042269084814f30441508c4d08f614ec294807b08a614c402888d7014e090411d8c9d08de0e844428cdd084e219c64681c31a0a33fc1f583cd19fe221466e85290a6e00bc6328a2b098e435a515c4011103070c68248678296053443342a19822028c23d853b0a5201ec229834702960cd4298814d08e211d41d08057110a3374213888114560a8400f80310435220623d853b182214c40518471080219c468242a188f614ec294807b08a6304429880a308e2221466e842700ae0e8423a80c502960cd40a383430a6e0534515801f005e00c46328c8d1102341440985c91a1a0b2426682a109622d3a440c3ed110128ae2d1893f10260fb4682488580ae00cc44283fb0b460f024fdc743034a0ad426449bb8ae205aa46bc14d02920144060417180c605c2465c5c71025225e36184ee910b052c0a6839f0066007a440c9fb1336020c4dd4867831200c400f417d828e05240be484b8d361bfa3e6c7cd04ce097612e89b88f9b26cc13989c88c7b00f431e47818296051c01d80fe8ef7184483c43d1828e05240bc42278296051c294853701fe1dec07e42238ba211041e041f18d461bfa0f6c14b029a4372064c7810f9a0f42053c0a7019207b4654803317e907b60648c25196e029c0f681f303e232120f6c0c9014e07b40f8c03117e907b6294853b074e11540648c25196e10ac2de80a7066a0d1c10c8bf5190a051c5168021005e316c0738147032a1de481c81f1076503260538335068e086429d85290cda30dc111845519ba304401881ed191a089c42580c919e610240e68d048193032421389bc909733a40a3884b137628ac03f8adc90970f8467f42278cda029c6088031191a0734682840100dd088e0198c1083e303a4516408780e6030c04341ef85d24272053c335068e086461980a7066a0d1c10c814b067a053443381ef03da30bc0f8824d0316007c11182270cb230ea113c1471e01088e0f68147110a212c61b41f183da232c440853b029614c40a682230316007c1d0847883db07b477e8c3683df219c0538335068e086429d814b067a14a40a68455073e007c0c5824d1102088c46581ed03de30da0f6c1ed03e23232111c897044e088c65048978a7614c42948537188208946284881829a05240604867814e0cd41a382190a76052c19e8529029a052465b8c251976321444081f308aa0e7c00f818b049a323c465822b0182310a053c335068e086429d814b0a5205340538cb7184a219c642888108a611541cf801f0316) (ReplayFast.packedGroup 6 0x43ee02c8126a1ef15fc0ba50f3862204e2878c48901a13cfe3b287590275073e0e78f3e832f1dac0cb4a7794ee01f457b50ef9aba352c0e78d62a1db14d429384c6a1c31d9c3c681f6804300840c18cdd0d4a008286ecfe101a130866108140a1ab152c86a50aba15635d286cc6a519ba060a86bc54b06aa43560748154a1a7393c326801f03660952867c05100aa092a85ac6eb18a202842c285f5205942ce8598b6ca163152c0a08c2102a541a688a906900c942ae6a681c31ab540e60748e969feb04242c14fd7a1f200bc00980fe9e6717e432846cd8b0240c438786430d993c666fe8f191af13c4e03f8152857f0afc23c4e5586c20c92010c021175a0e440c04c7d86c23fd241dc0e302711de625186bd0d3e3cca35ac6b5022635223aac49b18f900867a180208b8b3fa40b3405b851a0be2010c05b215606043aa8b0d00b60a140f4829906362db40ca81b51fae00820e9c05303a506e61d48fac832b42d40da402184c2069c0da8ed721f201bc0328e6507ba00840198f370b8a06543bc903900523cf20dac261034e356a0cbc83b0ded03d66bd86f51aed016e14287551e26065c0da818100b60a344968931037217f407a82fc836b2c3413081b51caa017c69080a5046e2a82789c75521622db40c0828d05f224b44988f12a1631d545868285034e098485850cd9e9a08da863cbf717f207446074ea98a42149423c405b80b63aa285fc41708f1065e02a8196a16b014c83450b3834e42c61888f34832f0d8c87c90e900ca065c1608341042542ae18d81b500be395411b81809e4f15ec7934e438abe390a853c74d0eb5427e16086ab01fd01a608382ce80130144034800901814246253853c945b160446b8a2d2061261e38a8986a10b1bd46c64d5f86c2357c7fa42ab85560d327fbc7a10ec13c4e08f80f5823203d40c14ea980be08da07ac14906c603d483f801f069a022c29c816d00f103d61b1819701ea0b025f4cbad18a21b1440d4bdd80a604b23aac72304fa060c1b187551e860a145d6831b20aa2e0c0c08c5110361b0c6ad8f3d17c6044c27f8ea917ba3c7478947558e460c6413e89851302060c0a390910e3a2eb45f4838f209e3fdc05c8b8305120dcc0c08c5101421acc361904117c63fac089908505b21e843aa5041871e4102842c0e301ea04e40599084a1230c641428d6b030242445d690978d8a3142848d0551e323cd2846c81902e9421608482cea107142c0a0507da13a445283dc38d1fed41e6365812305f941de08782d89e27157c789506980a208da82fc571086d3fc67f884f0a0bb39846a881b500be13d2827c28d0f223fec377904ea0ab400c5c147958c821e52828d10902a1413e1468ffb070e1bc4686504d86460e52821c5f50da54106325864505a53ca63528cdc97a701ec04081630ac62f4a0f2c1e51e513c9e79384f0986712142a38c32a0770f4c206502d9ffa418a40dc3910b0a37f440d87129fc701fc7f1501b8676086a5f4c6ed0dd62fa280ac3550649400e0d38b2a9f0b063c7834f2f88563e12327c64f1e5d400637881e106991e461b181990d520b0a116c1451fd21e4411687a69e3715c478d4fef8d8a1f8a367c0950d9d3fae0cc86a9058d3f7e2c090309fbb40043b94f4d81763d320b5c38102d53f6e05e90c68173052c1478ff6816702e4059409381ea024a7ebc19700c93bf605283811df93f4e7478fc98f1a1d9a03ac075000e422a150c67b05413ef67ac86f51eb93e8607880f5003d3e061b2908c9e9b02d400f481b837a206c02d82ce9e8740745d64f3b86820ccc16140b38166007a799c2910d110a8615087e48f6f1d743db4f3185221a7c82c4f2f871e1c4c796c1dd017e160c17b82549e53106c30d4f07851e007a169c3631fee401c14885b4845b08b416981668d9f158c0b146cd8d9e1b320dbcbad036e3c1a793c53308dd02be80380af06992b0e132827115853c86148834c9e3702940b54d059a0a0b22788cfeb07293c0601c83c49bcb006409641b78e4606da341c6830b691e162c0870a83a7014416741b786362db413d81d315ae0a1c31087850c72407446b848f161a06dc0d38f3b030219c462886d91e7d1e1618d8b6d1aee060462887ad1e82069c80e8b0c83a70c6c496893103a640743c286290c5e0b74780478596da2c340d3828504f62e6424288d7036e356c79d8181080a3cf41c88c5101423cdc36b86c308ca3d0c11b84ab1102132c5d041d384f60c6c5b68305203a0a1458681a71e36199430f81d317321e14788874f1bca295a78dcd771e823c6602a81b49bcb0d842a88cb302aa37945d04e998ab63a62389c58507221c4a789c0f902c53c461b18563012a058c15a82169e1b192c2da4de581c61aac6f246cd8d9a16d2783cb5f0e462cfa780cc5103013bf62b7816a9df70e241a64ee184ee3a8618c83948b8300dc2e04e9f822a15bc0b44e998306390e1b180f9012a058a6f4c5511d3d37961da84ca9a1b16d435f81b105f534161a0821a99ff085c10d81dd05091afe35f86c90b69034e14680d299e715ec23a4ce987a613d2657c277072932862ea8ca0993b0d6c6f442478b96091a022c05921a500a60148044989b0d7c6654c418aea32ba611c575184530de1b38c4c82af0d840ab48d78b023102442c555186d202602b88848fcb00a43f2404d809a)))) (q (q (q (ReplayFast.packedGroup 6 0x94c09647ed974e1c8c5f142f385e61fb2550c373100d1a0e7fe86830a7929de2368465081501a687e806894af063c00e801502520c0a498c62d0d421bf20dac1490dda401c0da47ed81ba1a1414b479f85161e761be8dfe8ebb157426246cf8b9e1ac206cc0d9030106861b486ce81b3036413d81a103060da45d686eb183a33745ea868b090a1d740f88bde8ebb151c0108b61175e0c4c1a8814901d624c459681dd071a0d3414482a50f3a1e7c3a687ed0eba033c74b813901463c845f2493180422d840758547175e0d448a983950f621ed43cc87e90e9a461474b80cf05162f940518c8d170924b624291028343036413d802116c22bdc0c8892d175e0a1c1898bad06da33740d08ee5063a07c436d8bdf1dde3bb46a6867109fe01bc0218be507fe048c399492d804203645b08af714ee07560c8827b062e075206cc02101b245523c5c55f06d2024465b423380be40a206cc71d0f162eb460e836b03e22e645d0848514ae337471b862715420dac0f88ba1125a24c418b80eb0302077466e856506d609ec01080d9046601ec068874b0eb23fd409c423382c61f3c10940d983ba1bac1b58147071a0d3466e86a11c6e189c2b2884b0b6a07c41058163055e036435f8103000e00bc8c18d8f0e0e19341194aa1973212145868641161a454c142827b00420c5c0758f191cea3c6c5504e75871239d278ccb0d063a3c648594e758aca0dac8a486db1cea34a40b1809120d139d63e78e751af23ccc85551499ad63d6c7338f53005e44544c34a578f1630745cc848504f6295c1ad9103864a01fc86e4f1b8ae23a8e0528c6487070e0c78d4c3d8d16457a3c7c30901d61ce23c5c71d0f15068661e81a10df91e2e0109155030609ec010828715ae2eb40c8836d19ba07c461e8ba101d635347288787a1f200bc00981028e730dfc2b8810f03ef440c0b441d5a29207dc3c5878f0f0e1ce40ea86711d454526332866b03aa452475147c583621f128c2c3510549460e1708582a30300ec109517f8246160a8bec0392115128e35e84a309dd45ee6b98d7507d235ba8bcc55f004545de86490e6a0e717ec839517581d63a5a83bc7710f4641da892c1d706b21ca283bc28b061641da37bc35d0ded33ce2bd912519e545ce18582a4a2e31b1c1eb84f4853702440b141f58f121ca414d81f490970dac425516f860e3c428b6c36b0699201e1838806848b09145c1516b842618448b4c5d30c65457e1ad915f226d030600d801501811e5e1c886ed0292401c3cb9018a16b0c2c16c47978c4e42d23b4c35b02861e5c3cf87a70ed2145464e5011a02232728b3c03501f939761ad913720223972343c687094a0a5a81bd0370dc5459600c800b0131458e00c8098987709a461d479584d21e528b0c3d3082130761b58c1c930f119411b4981930e26020f8c55d03e1457e0779132a2bb0b74380c5610e01456e0d885928e0318ac35086fa8007158438086ff0c4a18ac001479587021e528acc5f10b69455e35186faa2ab2cfc38e8b60a2a70dd41c18bae999738e47e48ccaa2a31ebc6544fef87163fba09ec13d0ec9453e120828296db0dcc65442458e462db203bc24500ed45360ee9005042a00dc8a5c5cd03493c2634e8f08a2931e1c3a551478dbe17243714e75805e41a2119ce7521f2362a117c233064e08ba403ced3100d39760778e5ca28b1a9c34e8f0ca27717243584ed39da60e5289cc6a70dc944de1ad854b01de055274fc37d1d3d04be01f812e9bff04542b782d91bfe05a289ac28b0aa2039c64e9133a0220a92898c00b00260192895c6a70b69065e2a88361032e055a34cc01b001a026234ac3a5073e13122cac6990b2a1a52894c35303e93c363228f0ca24b11e41e98496a2430d4c0fc4021a1b2008288bc61308f143de162803b058543260088007013542fe2b8838502d126ee1c289ba8ec71d8c65450558632445a81fcc170dea304a0f1c475217e123c412408d83c6023420c4ff186e60e527a1c3d30af63fc2010cf430041218643081668e5f047c3974f21821243da686c41b004518d62e986348d3f0a34354869f1a19380637890c897d3191c32685b48233047c08c801e95eb2bd402f824a97a71bbc7904af584a2092c2fc90c295870d9c71946198ab640fa03bc0770c3109fe8038565028e38dc85a86110141008686c8020836b15843808625216900865f4831b004106560e980668127158c1b28092804306045d6881b072200840c18ac306ca09fc0da8af5165641545c181951ab643e48748bd31c0106d60108be903022eb4890827f10361c8c14c81b516d944863918b0c836f43e48748162836b06d40db806ea23f129429e510f8ee204f63ac813ca0f30e2483c4f818d563e02801c6ab0abe443a5f4c18306ca051c88f86ed17d2159471b818107220284803861121692fa688f8181212e2fa4890911f00422b0c141818110362e0c18790031e6944863918be89c7b0e2c71e47518ea203425f4d11f00422b0c0c08283161a2fa484b90b2a23f060c7948baca23b0e2417d511786222db2880c06102593bee1468efa95872b0c8808b0c8eab15bc27f87548f2b02943ca510f81f23fb2885c54d0c3e1bda3cac7951e350cb63ba832ca2071dc43ac8138a203099412d8ad69867029461945999f9207e20d5c30f072906a60d581a90b31) (ReplayFast.packedGroup 6 0x2e1a2cac461236d0ece8d98d84850309e403485cb0b8e17340f48281158a0a1c0c9c0690b96171c30485b70db21b540c98f751eca3d641f081c11aee3dac7a091a71041064e0c981910c4607cc2ca8ac90cd63dc41d98f5e8b2b35b46bd83b387661cc42ca4ac995ae0ecc56487c11ef2208c2ca4ad79e9e381c0e0802d21523cda564c3e107661f0441185951eda20247084ac584f22b141438ef11dce195433583e11de6010c2308ee8958b0a1c77642818daa1b642e5827906320a023f6cd6d095635ea140c2810fda07a414347ed9eba12ac7a7428183d20a1c7aa409f80d2172c2e385cd0db21b5471b8c37199624c438086fb0aae027c13c82810fda1c9c562831317752b165a983a90c460a1c7b247ed8fda1c9c5ab47ed8626064478186230e4e2f22140c2810e4e2bc2140c2810e4e2baa140c27905020c4c3938ac885030ea47c38f4f0a0e1c74140901d15ed027e04f8ac515a62b5c568850707523edc7c3829d1e15027e137809f16762e545298191196d027e137809f0c462ce45cc81910a0e3bb438d8281203a2e7204fc09f07522ce45cc81910a0e3caa04fcfb31e1e141c3f640698b8e173430486d500d22b845c88e37186e332c49886fd0e02293c59b8b8b159e2e2407781910106188c72f809f1bf12b8636a86d90c1217342e385cb00d22d241898b4b0e4e2ee477c81911dfe24c437d855715c12ee636a86090b8e01a43938b4b0e3a2efc66586fb0aae2ee277fc71d177f2ddc3628bc496971b5436c86090b9a171c2e5806916921c9c1898b4b199624c437d855717722b845ddc1911df12d2e13c8b4b0e3a2f125a5c37306a21acc3618bbf0226201a5a4c71d0e4e46943628fbd169209e45dd4b4996961dfc5a44bbb861a1b0c3628c37058e2efc87991bb17753be67828ef909563bfa8ddc11309fe3afc4408d84a1e7038c186837301f23fe408983950f661d6487951a5978a30dc5a64fbd96ee30dc59840698b96171c2e686090db21b548d28723166e1acc38a8b930d8a1b0c5b28b8d06120a2c7cc91bb014227b413d8fbd00d2132c27f8b8aa3771e7454c51a5858e038c39191bb16ca1c545c986c3171a46f48df8a4f01f22e2c18891a4a37b46f413d89eca37f2a641be81150ade432a8ded1490e2a2e4c3908b8f0aee40c45b282c700d20c447de40698e2a2e4c034871517260a1412082cf110236346ab51bb8d8a1c545c951b9851a1e428d2c4ff1f313e2e7c586f51f113e668d28f98a36f362432a8d8a9a8304d46a051b59ada0f846b751b39afe0f846c051b19aa636f46b981c10caa35846df823d0ca146be8d78d59038242126acc6f51ab146be37a8d9d1ace0f844198daaa35b14cc29284c4a357154c2628dcf8a5616426b2c60900dd355e6ab8d89038235926c6c6f50caa36346ac8dcf038208f46b351a39aae36240e08d6505ee468a8d4c833234f1b2c3fd51a58dea3e6a8d1c1351a8d46866de86f51b81467e2a98dd6a173155485c85909e4b15042b48f251d2d46762ac81629dbb154c7f644cf9dba18cc37884cea19731f48658168a33732748658c5aa2bb332c628862522b946661c7870c9e5b0d6c0aa4f138a9e3c4a753c38d1e5924c61b5893083cb0d6c753410d8c8e0792062c0c5021932ee1af8cba9f0b0d947d08f850591465e28685091715465636584eea32736541f68dba92c714042838962a32314bc238518f8baa0f128c6c37718b505ae052816aa31714bc29c8474a31315ec2784e758a5639d28a9c06107b53c062ff85b49a4735cc8a98d228897112c780518785ee13ba063c0c71a45460e35491829a0b34141df51838332176a877cd9521de36ea8abcdbb038e35828aac59b07b5454e0618d1ca2930ce419782c2a1cb439423c512b8032002c04d51038aca1c0a783c52f0a7211ba464c8c91ae53bee0a48efa85230a4478350fd9b2a43be1f18da2a1c3174c31d50b38b960f0a848ca5b173a01fc4fc4d638a12140c5cf4d05807e3412148c291038e07446ae42919ac607146c3428f851e0d141489090858b0d947c282c5058606247d048c99ac206fc6a941bd837a13ba423c8c9109a096442348c984e2099446450699d3e24a241bc5d3106d3cbe7978f94a0ab17441de4f018ba23c02814c28f05913fd601782c88edb1db40b44f21806244426aacd551e42353c0e190ee9e4335540e490ee9aab35546c381c121dd3c6e6dd8d5303863582682c363007200f46824f1986820ccc1644f079ab635d40e48d6a9d2b01fc51449b39d3e278212ec9b304b92af61b28147200e3c1c1a640c7818e36ba12ec25d157a09b44e449b384ee26ca2d6c5ad03cd39d629984789367097c13589b289bf15a426f4de58022379212ec26104b938c629186889bff432c74f422987020514114469d8d3a44aa0dac3910369332e2ae9156996f020c31190e118992f9646b858117ca18948324be5800645745f1c32f0e1d2f7e041862319952f5666e8e311c6d2e162e7863696c33fa421b42299fd21e843d3816704520b5a59fc5cf1d2a18ca3f6c191167d036606c8180848b0df483b40d981b2060c13f8b610722008413d909704a6415418e82450fda044c756821d1ad509fe1c881470dda0db413f4b6181b20e442c280a118a2060c0a386ed050a0a1c0ee824106d20d340ba802105e52cb61c89097161b)) (q (ReplayFast.packedGroup 6 0x174c102863a88a7041c23843af8bda3c1a042c027075d01c68748c388053114c0148c0f00522ff403880290dde1bac5fc8085091f175c3e780ad856e43b4358408588a6123c01483c7081e069437785270a6a1314042861d0ba6305c34984ab038e25145f9877b0cbe3052042c0290cca304a038c453091e0f1c014840f034a14e42938305039207448638bfd17e61a4c31a80710bae1f3c2e090ed17da11545f584ad08562eca038c305026a2fbc17b86e08053123c229803100521f3c8308071015a021462f81c903a2316462e8635216e319c3298c68815b114c2478031005241840388cc10b2e07240e88c93195642dc3298ce0810b0694229848f006200a483080710bba1ee43dd9071010a02b42db896b1922071c3328b39194d16de5788cd2815b04dc24740719992445409a8c7a8053123c22985270a6a131401480ad0b6e01c463d45b7826a3322056c82318c601c40998c7a8053123c29a8527098a00c40d285dd0b6e02b46718029010a44546414029834a1f1c80b802918d6208c66881c903a2329465f8635216e343c3298d10815b177424785350a4e13141e381a50a5e02b45648aeb0212135404284f10f961ffc58c8b4b0ce61bac3768cab09562f6c87f8bd89697123c29a8527098a18d441186650266319a58cc48f0a6a0f1c297810909e21bbc19f86ed068a0be436985f5163207240e38ccf194e194c59cc63519992c6609a8c9095d702b429a8527098a00c4575911518da07246384aeb8062123c0d28aeb00e231b4027882318ae42f43dc4aeba22a31ca564c4530db9165e6608cdf03a2165a4b5c2f70f5a31c40e8896b18de194c85b8c8092d731bc31a8c7e8fef1fdc2c5482380620ad48988102891f114c67e848f1a0619cc232896b0f8e405c5648665104632e2564c1a50de21bac10785d30c6a18cc210867318522bac655496b834a436c0248c4a847b1bc4376823d1e65208e31a8d008d27304c31a8bf6891f196c247424980760922247ccfd08a71a4c2e68453079a18d42478bf70b9a06941a4833f0dd61bb44098e9b182a2fcc126822516321c5458b44538d26114c60946938b9a0f1c29c852f0812204c790847888a72ff42de8453182e2ff42e686f10dde149c375853503121a4c60d85ef0b6a1314605903f095625aa349cc1717fa069433d869317da0b2c35986de8d27305c3f284b10f82208c81f869288a71f3c5f68c0b0db604dc5fc43cd8de21bac31941a587ba44640d283cd0e822022226c5390a4e113c107844c879b44640d2880908a60f3416587cf0e6217bc36f4453a2320694229812f1011114e2938535191d0f361e69119181d0f360d2911918020fa460541a587ba428c1e6419f86920cdc0cf81a50ba60862034c5390a4e029c03484528b2f18d465543cd96722ff41ee8b33181e165c1e68c028b2f0fc460543cd8e6217dc60a85970bb22ccc6078349066e0f340588ac904312d265f981c717ed2ce659c83ef07ba2d2402b8c0a96932d240188c0a969301ac6054b399666303c1ee90a2966706242e68ae095ef1bc437783a11e012bc626983c895d7009c2984ae18de21bbc1d0915895af00dc101908a959b0e8483943af88560eba31ac6f10dd618d2564c6f10dd6194c6098635840a18d2404cc0b17fa0f8460047ed9932013c67247318de21bbc0c4839f0bb216d22dbc5bb0b72338a2cac7df0ed63132275c6230c42281a114c37706a20a2c1ca82290f5d0ece074813d21a90c263769040853b0d9c2ab8e328503043c21b830b221d064e20b8c52813f1b2c09340698406165a02dc0690b96171c2e686090db21b5402d809f1aca46848d191af1ab21b2c0e581c101ea1bd46c6905d1acd027e02d87230daa1b642e685c70b96016c7cc80691f16027c1f083eb0e421c540c983d11f3e3e3c6668f950956208436184e509d611645d2913f175d064e37a86551f2e3e8c2308f90813f42148d1405b813e01a42e585c70db20a046b2805b0326360c24489f6832716541d9405b9aca016c12b8281013e01a42e385cd0bde064c562859d2361064e188850517521b2c5b7405b8502027c03485cb0b8e1b6402d81930e61016e140809f00b6064e13d89f680b70a0404f85c70b9a1b6436a805b15b2310c18b8b4080b717342e580690daa1b6430485c7013e0a0414e819300b62d040c883091dce2dbc1f086cb10423ba20c9c5cb0b9a1b546a687ed0325016e36c86d50b9a452479d82c70502027c03485cb0c1200bc035805100ae014c02a824b00b62c3c5b781a71e720f8479b429d9dda35cc7ba8f7903820a7479e8b4100aa310c8738ad903e6382a140c09f00d2172c2e386d904f20a042db88090e620c3456686c50e3a2be2398cf4f1eaa3d64398865507c23d6c2308f50901316dc13c809f00d2172c2e385cd0db21b54621821715ae2b246b58f4f1eaa20241f08f509593171c2db86d50b9a1b64621809f15912b5e13c8ac90e633d643358f528b6f027c03485cb0b8e1b6436a82870e62359439385b71b06122423e8a172172281a2dbc313061a2b5c85c91ab15c21c742db86c50d862df45c0847d09fa36ba570cb5923722dfa56bcb5f23722e0a564c313061a2ccc38e86c50b6d1cc636c85c70b9601a404f82871aca1cc418c83b28e631c743988ac5a03a0a12398c5950b6f0c4c1868b632372) (ReplayFast.packedGroup 6 0x261438d8990834b068c25580c5034a2592107c96312ea13f44b2420587420e9422841d192ae187c4bd41a58af6029c38d897083470e7c1ee85a10b5236541d08d9107d2182c6cb40c5873e0e8440481a3018a06941f08bfb033d071e1f78da4834b068c062839f074220245ff819e83470e7c1d08809180e068c0cfc3a3074a067a0d1c3a1073e36546d183df1b5d067e2c781718b1a14f2062c3a1073e03146c883e51b2503161f583e11b4102b60448e54814f0e841d28896811301fc61f40858ab61a52039c7dd085d01c63b287eb096901a637685771ff9011e1729112807f184430a8250806f166c2d28636805300a401b803f00e6331403884a90f8601a4658804703a233c2038c03f006e01cc6628cef00521cc4297833f068a14d40388cf1166617bc2f984ef05f604d409b8c7518c222046014071807e00dc0398cc519de01c43e7813718c101c601f803700e6331467780290e6204bc14c81a519f216e40388cf70ca607440428cf480e700dc01f8cef005204bc14c87310bb206942938535056e092467c84c918c21f0c25780691962011c67885b900e2197c67b40718bee17e42fa8ce50fda01c467d4047807e011c014403f805204bc03985d9007e1aac81e40878d8e13ba039c02900e6176412485270a6a132401f903c80e700a4039803f0bb240f2039c029010e10145fc8029010e100c202873100e617f460781c917e501ce0148087080601ca043c6e5005201bc39881a516662fe41a2833f0bde17cc17d852f0a6a13bc5f98c1b1802302c16884d316e502160538cb080e7411c09740718cf643048408696806f11ec01487310bb214e42978189006e02140398c0f17ee021c23785f900e1021e5fb8c0f15ee01c2039c47b00e600a401f85390a5e20642384085805211ec023c0470e6100de23d80290e6200dc023cb33075d00de014812f08f601a43e180370d561b9201bc0290bb200fc293853513f500a60148047166600da023c029008e00de600803100ca00dc23d85390a5e1d0a023c03708f611340c48085010e011c60985d3040a2bdc5a44071838e2fca023c057011205c40388089015a05c468081890dde1bc41d08d0b0bee16d42eb8d0f0956015c01b81a50dda009c33a8651197211b410f8f15189e327c02380c482e30e8401b847b089a1bc437781890ba6081457b85b50bee32f40e38ca2815b0e8437886ef0312337c67085d30bee16d2044c65d006d021e04283a1006e11ec22681a50de20d24377833f0a4e14d40c48d0719b6083c2e98205186a2bdc2da8cb5084e326c2fb8d09049a089458983d5038a33f458e8cc909fe02242628b1a810b00dc0398667181d01ce018911a806f00a401b8073010e021467340878b9a2ccc60084091026021c6764073806e199403940898dde1bac2474087806218fc29c852f222211e2039c02900e633546758635195a022467380870cbe33b2043cc01106e07a41078c2d004e02246738635195a069431d84210a621efc39f8087188e041c0e38c94811318d42e98c01195a1024409866119d901ce5998073010b0214607407380e618d40428c1280e70d2419f8073011202143494089838e2fcc042c3ff214501ce8118170806f00a40c4844d19ca2ccc678803719ea174c1028af71962071c64c4037805233945998cf1011200dc662802919ca2ccc11e8cf0806f00a46728b3319e200dc64c80630ca633dc78a8084806f00a4672807319f200dc66c80ad0336446c60140ad966633c42ef81870b760e5c1d081a50de214e4377834b0a5e149c0c49073049216d467d8c610bee19ec3f2881519ed01ce0148ce5166633c437786eb0312175c3e78af7015a32640e48cc4806f113401b8c31033e33d403981a319f108f60e881c91962300c85b8c98833f1bc437590e080e7336421586f50d16336429386eb0a6a33bc26284ab179500de0148ce5166633c4107866519e900a61e38029089a165c11e83cd19e214ec67c819f19ea01cc6188085078e14e4297803680e700a42268597047a0f3467883c70a7633e40cf807319ea14e429782a110da0ad466281c91932194c2298cf6854310ac67c85270dd614d463084cd09622b9c3108bca833f069410785d3040a32c40e881c71806331464c80310f5a09240cf8cfb05423182044c65319ed01ce11e802919ea0f3467880731862080c042c669196101ce11e802919ea07a42cb83cd19e216ec0d2852f067e009c21580850f7e1cfc6018031075631240398089029e44540ba81788a7714e429785b71962081467a865319ee114c64c81c90a75068e2eb81a30062300a2dbc1d10a77300c8308cc4879b00a41e38f07047a00a42e686f10dde06242f685b5001e1bc437785ed0a760194601423d8052113437886ef0312170411e85cd0bda14ec2da800f079a19ac0328c12847b17042cb8029089a18ec3bd8d07047a19bc65a423d8c76341c2de81a5047a326c2db8ad70cae30d23bdc029089a18ec1e385390a5e199c60983ab08e100de01b8203211611c232bd0d1010918ee37886eb22d10a8614c82a08b2f00a422686f10dd6165c66d85cd0c7618cc66f463b8b2e336c0148cd9078e1bc429c852f0dda195c3378ce1195617b4328824108e117061e380291e0d16de1e385392321165e0148cd9089a19d465582050cce337a102c6f10dd6))) (q (q (ReplayFast.packedGroup 6 0x155c416807b0c3a111434f80eb102a218c2fa885a902b0c541a88371195e0c5407583710f621ecc3cc8759230a0a2c841890b127e0e1c13e8c3311c120264348925062a0d4413e83950f6a1d342ba859108f60342103c2070c9305940bc4207803a155c00a820710fa15e42c8888f0e3a228c1c88b2d130e0282103c01d001a03f400b855706b6192440488450af2164410388690742142c34f885a840f1a641034809862a215a324c01d001a03f400b83170c91125624a85908c93308c1038c230c920d6c375818d031e0624404807d00fe22e4469895102920dac89b834d04261d3c1b882570f620e5449048098c92155c34f80e7001a00540338d128d33332c351844109951926006801b012e307434c42078b62168c0f88ccb06d618da06ac0d5040e3c5a234d069120d088e44791371249005e00b88f10fea23bc3378648802f005c11188a9102a23fc088856f003a005409481450aae1bac00685b308f620242c686a311fa040c253849b09fe31e47258c7701d214f4444841506da38dc0b1861d087601ec23488f8902b088c006801d101220543518102902b155c2b98591001a005400d881511fa20641b68e3702c623c4225844510a223e404d820b04fa124c47a8067075235b240cc22302f1202666e81788447155c006801d101205dc07e822311fa20563518fec844723c4428801d001a05dc07e88891012435c074874f04461ec440a8c510c91205636b86cb1c4623bc5b688cc9013155c2bc81770b2223fc4288889001a005400d8c23092623e404c88f500ce01fc2828d1c8c931c7448142239ce6155c006822311fa13fc28588ff11ea15cc32442238aae332c35184cb0dca13241118dce8feb0c2c18788f08fdb003400e818f0312427c16147c7828e1bac1b690068f87240418a89328f7f0a2c85a47bb860e1e7a3d6c08100fe28d2275c4eb137a187c4e14783818a3642008c011000e02623bdc57b07a6219a3b6c6e70a921ea23aec54f01d2054c1d487670eca1f743f584310a3a12d2162c01900260b123aacbdd001641ba3a9c57509ea13cc23085230b211d0e1e991888e071b0c34d820d0e051cfe0ee808b016e393a0f1c41703c518f6264863d09891cc624e909a8e0715f438546cd8aca38dc66e867517091afe2ab869f892620b234ec5570ae6164466586a31dba375c6f7803d07f1192624985908beb0ea42858e7a84a315dc2ab870f0bea40c2077c54b01de0942321c1110ea9083632486430a010806100820d06991a5e88a82ce8d2b003400a80648d27036443745298dfe1484294870f200e0b7233ac36b109624c480c86270a0117d62fa90190c2214c2337c6c50f05199e38884b90d61197e2b98c8a8cbb15ac3b6858a8caf00e422583c50baa1c0a007c00f22b90b1600782c48ca7003c7c24651801e2af231dc00f1f4118d60078be48bf3003c34e4119801e0462001c00f000517ce007869e8bbf003c5f445d9801e3c322e0c00f228916f600790d28b77003c51645b9801e43322dbc00f0d9916d60078fda8b5f003c7a640b3801e02ca184c00f06110b4e00782d2815f003c05745a9801e413a16ec00f05b9168600786be8b2f003c7524561801e40822adc00f1bf514ee007907e8a63003c8314501801e16d200fc00f003d13362be8c2a896f00cc1df448f8de21bac2e3863288e3118c12a446f80ce00bc0b14453837e2fca0a9c0e902a511462f7844d80b6182a034cd6300d1083e00587528347068c1078e1d084a386a107c42908563eb20d1cfd11c3e109c7d94069974213fc5d3400f801e083c03481a2880715dc38543d584f6033a1e6c35f21a9073e1c28c5a839b3b640e781cb039a06fc7a241cf879a07040e743cd9e6a070c7ab43af9e2246321d5c56b0b150e961af8bde874709f40674069945616142c3818300d20e8a172c54505c90e8e3908727126d0e8686a80e918410e7e1b5901886970e4412942fb81d60a02172c58b0fea0792168c38123350ad608983b285430e047514251a26e37dc25b4249a31a0444887423d86da058a112c5611585083e06c8872833f137476740698dd6051c2b28ffc802f155c416400f80d2124c1d0839f081a005c0078064810b155c8054069810a247c042820f0b1e067c0348149116e217c05288e5203a08920cfc085041e08f40a3824910bd01a60cf80690dd6253c38c894a8493224c1aa847b0922250c13e8fe3064908f60cf86eb0e46252a107c575041e15642c842258e3a253a107c08507420e8c2ba84711126217c1aa817902da160c4728265041e0c946118942841f0dd4102c74f0f623a820e8c57309e1021600783dd002e019c04241a587c63d820d1c727044903161f083e91b2d029e6df86d50e0e370a042c3dd0b5216841d0839f03a202140d180c507420f841f78da50daa029c3518205041d029e1d0808503460f841f78da50daa0314282850d07420e944ba898509de1c542be898a810b068c06285af0b420e8405384d1034a0f84280820f010a08f44ac8633130a187c6d3423d873e0e943ae42258e3624f20e8d0fd0c1636ea053c0a7034b0e7c1d090fd1b760f742d085a90c15029e0d180c50b5e16841d0839f074a0f84053820f010a13142ae863303a2369a053c5a10742068c1f08dab018a16bc1cf83a5034a021426285210aba029c3198da70dea) (ReplayFast.packedGroup 6 0x208e0418fd3189905f6562817d01f91a4e34987210e4e24ca1fbc3f71301207e249847482fb081c40f86eb02fa0604142838d200d207e1b5828687f30e340e543f787ee0fe449c4819893a15ec1eb80868abf157c0bf48158ff6461a404cdfd1cc21c2a403c2931cb51fd624f81928fdb016c89c44f1905e207c27847e586da440a3e3c5c90b8e1bea3e1c00b000e04b2026c04d21761f92070c2e905be03823cec5ed20a517ce18d85f288cf14b42334201805208020a9c54b02a511160a4907a86b3154c22242c580160b12159c02917e107d60148c8682bb0acc0ae810083530d640fa4187830e06a2116c37b04591e5e375902c8b7b16ac2de4161864205822f9c3870be50d0e82a8d04851f0d0c147476386a22a822d4c31b0b5118c61b587968b6f0e2c2db444386da110c318809503421f3c67f47318316295a0e5c6eb22d907160e2800d002a019439841c58316003400a8189038a072c0328d4a84430e3c1a640fd844203f2398c18b0312353c0df8d5c8e570ddc8b78e9e8e4b0c1c65d44678a66119c27747178d261c9c38d89388d6b0d6c192437f84ee0dfa2face090cd6383a2d8c0a506bb12147f1901484470e1c1814207853a005a04bc223012e005c3f6832f0e46094c10342238e460d7418285b106aa005c18d891506e6088c1ca827710e916ce72b85908447005c04b85730b621ec43d9874f0eb2088c24e86ab1dba13cc071810902710d7604b86c30441088e86b8966812f1c8c04b801681df126c07740978446025c1b183a102f1025e11189770b62005400e866f025a24541ae811311b216c4006801b10ea025c138807d1bcd0d763378915061e0dcc1aa8257072a1ebc7f4918d118202848a782ce84470c6400b85ab031616cc0c782230d661b4c18d87ed065e0be41ae872313190d7600e80150252005c3f683630e3225dc2b688d90b62005c38c83790fda0d8c197818b001a063400d835d012e21d47018ca902da1ebc6e9883d0e1218fc115825511d5088e00b801d002a088c09685b1001a17d41b18717122a25dc4c680650d691c5e00b871912fa24640898d5f031e062407180e905921aac4b645f5802e007400a8223025a16c42fa800d002a019438b87190d6a245238bc98d1232236c43c83730ec637a22fac9770e3225f2111c18b0636088c17f45b18e46227a264c1c317e511a63618730874305241d0444b84b232ea222c5730b210fe638b893287ef1c9438f898c87431bb41c89006847b159411e437f84ea233a035c00d002a01aa1aec07d10e9088e0c58015003a063c094911d0259088639182078e3a263207ec3a11265030622f90e4813f154c34f4017802e081c060857301fa23f447885530442027c0bc422191e2005c40c890081fb03041038017001a00741108351062a088c0bb881501fa0d2c1ae85531fda1a2c1bf88a3131a44d448c437f8aa60c542b98719113e17d42c8435d92ce1c644b64223844203042b98207002e005400e904b0446259c2c8871912da19bc36181270f8e1c2a111c179209608840608573002e027e04f8591093a051c11184c702b605742d885a3031606340c48c2308c6118422c86330046086c19f82550e4623ac4238283118221d40528c44844303042b98207002e0054499892506ba154c24e8591044222c404f8223098e375c345837f09e60424813866f127242fc3b788352216308c490437f8d661b0c3658939120e0dfc83b905e813f15cc00a801d1bde027c32f42238b4600341fc83f70e5622141e042218182081c492849d0aa6005c499835d001a00740bb881501fa223c48384c901ce1fd4145868b226631f2060c445002e088c0bb844b0f860e843e18929044605dc4588111028a215c00b844b06ba1b9c00e8015025215dc337890708d21fd4145837d0ede1dc43ce87290f461acc16b870f071e030446e80a504420a1471347c3802e088c0bb8723089724043e18933118221d44bb835106ee46347f487af195d088e103801702f215e411189010f86227c499896710ea25dc1aa85530b2217d44c6909718a2112c48a45f586aa21d41bc8caf0f621d3c80a849112b5112e3598373022609f4403422382f215e400e8207002a1c8c492855307422cb411143a18e2a24e2111c2cf014211942c84207802e168c006801d0b6612a43588103089620240bc82231046425c40a83a1040e003400a85f4874324043e1889f12ee0d6c27f83a0856b13fc15a4823802e112c404817904461c8c00b844b101205e411189010f86227c43a891506b6435c1b9874f0f6232ba40cc7190696240a111c4a911e2223c49982230a961a443b287eb1d2e24a440a89070fea0a2c72e48158316063c1c481230d960c0a404c44b001a007425481030b4616cc00b86b1002a05dc2228809126617d634885f49013005400e83150e46230443a871d131a19bc0938915021e3154404901d11d5202613282288f8f118427a45f580ca34d2225c0eb088b23c400b87231201081e38c8902802f081c3e383711d3a38dc66e836d002e155c0068015003a040c0bb816300f6112c40484451162215c07585f504d223741c38127120e043c3fa8e470db619cc72645f5801a005400d8c230d3e026c033820b1a511116345837106a2111442280eb062a09f41ca87b10f32461414588ad0cde1c7446244458d16)) (q (ReplayFast.packedGroup 6 0x58c03a85a28e571c8c381855900e613c44a6894906da337432887632032173c48688e304ce3ca42b088f70e56251a3a8c4f10fad1c0e324807389e20e5c03987030eda155c0bb88430fae09f438e88a50c62220c31180810ea11f5e23e848510b91db6391870300e61f5a381c70300e621fc1b6871d118e1d8c45382671c6e19444578cdd0b9e1564278839703e2235c2b08ca10b4222f4095828302263aba039c76d00e6022638e887a80e71db44058089072201ca044c7230112230a039c5770e1e1c8c3b688770aae1b14561885500e6214a405c4f108fa2172044c4f1116a11f414e866f115622bc039c37300e501b6391871d0112257444a895f0aae15dc14e866f11f6243c183828b00da2554129832f03e21bfc61e895280db1cac3dd82670d6601b447340898e3a0ddc2788089131e22944a6847d053a01cc482408989e220b4405894908fa022443b480b8aae202c044884480e7153c1cb839b193a211c3b3866d00e5211e1aa831522123272422d01d11ae213c2d083a5109120b61bb88a10aae0a74337888b111a0d44183884304fa407446b8395110e16843d888830f1202043118e38901711ec4164763871e0942381c7231185154635981130ec513c624984f10aa21c0c35f88c30faf05dc45047038aa213c438186bf11851c0e2a885790e061ea443b47038af21ea42bc85510b2215542a9895d0e0625a23d4c5570b211db624280888e63152c074807121ad154639185508d5b0a3483c455189e2124c356857711660e443988891010a24d42a89057124d15462a884ff04a624aa2a8c551072e0e74074807119651cc6278817711651b366fb90d48d5b24ec35f87151269159e0a186e90ace3c4c35a856d01c623cc49586ad1db91a561b6825081130e5c1cd90150a9e0222278c6bf09e117e62b883850bf119d61b681788bf3316c27f86948acf0e5c1ce839b0a9e01fc3d587d70d99115e22b843089e3124c27886750bf2027c2b3873112fe258444d8cb30ec23fa480e88e90cde0e04489810f02ce029443547318dce05141ce839b0ade0444349896f113215443d587170ec20df433787308d2715bc0a2839d073613fc3b686928acf1b9c2ac85910ace15dc4b7897f1276152408883770e2d19d627885f90dce05141ce839b0ae219d4088809f12c215243d587611966226c3cbc5590d3d19d62b883850bf21b9c33a871689e317e437385730b22148c29f83d32312042427883850ae21c5a278c4f10ae616441e9882f0146148c8c48109213615641ac85f912de229465986cb0ec2246c7f4837d02cd13c62b984f08e63223465989108e2f05141ce839b0a3e1ddc0b445f98bf225e42b984930b220d642aa855912d2257445088770e0703a429f8397073601fc78987670fba1b3624284308bf31a7c2b7853f0aa625a427f863b0bf21fca34ac7710e6a18ea349c7f30c7513c61e984930d3e4074289852309e11a0e2aa84948ceb14fc34f46538ade18ec3fc877706da09441b88c5a8bf315bc31d87f90eee05142fc832918b519461c582508c770e741cc811109c118d60ad91810205189664e8ff70f7d17e61cd839d0f5117ce312801c81ff296438a8a5a8057013c1f090c1217600aa01ac03522c603fa2efc44120a9176626b84d31d7917066c281c11aa516ee01d914a8b73077412a45b7867240222dac575092244322d7cebd1d82134c75f45ab8b56039c0758a5c8b5728fc0748b468b53007431b86330d36388a2d1c611222d08362e7861300390036006820c8b43003433a4597801a1b322b0c00d0e0509460068250801f0034007455b801a2b82298c00d0ca514060068682895f003431d4453801a18d21fbc00d0bf10e860068acc8233003408c4003801a000a1bfc00d0be50bd600685de85bb00342ec42c7801a1702103c00d0b75073600685b8838b00342db41bf801a16d20c7c00d0b5d02ce00680b2831b00342d4418b801a1e5a0c4c00d05b905f600685a081fb00342cb4097801a1582035c00d0ab50136006880a803f0034298401d801a140200dc00d003d005e17a86fe801b00341038717002e09fc0c04017801a081c0c140159d3a040a006c04d038a1a4c00d806b009a005400e80170636241c00688b1024e043c04b400d8316003400a818f00ca215c1bf844508a60aca04bc18b001a00540c480651a7606fc69c401b80d6013413b8693002e025c00d88790e3221d200dc00d031a005400d86ed071e1942035c04d00d609dc12f884c80d72374026826110ad0136026817d0b56168c0c5801503121a4c03590f50c1642aa035c00d003a1a7c04f855901fd013600a801d009a01ac1fb873101fa0cbc58640fd8e62005400e83a1024d01ae0268015003a005c035831b024e2cb438b406b802e05f40c5818f0312073416082c7065e1b544008716809b06240c5817d009a1a54855404d82fa062c0c480fd1cd63bb479e8eb3038235cc7aa806b0db60f7420384011ef23d847b4804d0db23dea07ec17d031606242578e511cca070473386db0db203f2257c17d095e20f609981371d5912be0be84af106f04cc69e40fd831e062434980fd002e15dc5f182c8895f01ac20388370d1612bc26589670e46249241bc17d0db604cc75d473187161cc204bc207012d1c5e38b820701f91cc628986c5212e1cc2395c3510e55) (ReplayFast.packedGroup 6 0x96623489f3079a10c4391838f0d2a284a03ac9f3079a10c433789e908ae276c183828b06a211a41b98259072a1ec43c4879900ea284c3739125028a0eaa03ac35119ba38dc345861d054a01d474744df86d60942234c9f3079a10c423487231426155c1cd430d834e0c3412f8f3488d327044d083cd086219bc4f489f306e615dc22b89db060e11a44e78723071e398c3228a130e1e0624139870119762812234c9f3079a10c433789e9060e0a2c1aa814306e609640eb8cbb072a28143d787b10f4e1d3c3738515226e3cb45098a0b01c61a64042445793e60f3414e84378e46284a218ca150e3a27ca1e6c3cd142110be49882078b02081a1e6c72713e50916122843687770c9c7e49120840f1c3c35d8206875705dc4d743a3871a407a1cec25505de037402f812c8737235c2d043998a76393a0e2c46d059d01b62ea83bc801f003c1dd81c50e3624ea007c3bb038a01b4390800f04a61334361893506720e3c46f88d708a6248c1d288d1126216841cbc5611c620032007c1c50e420eec00783cd125622cc1d1839d1255003e1e6806d038a15141cb839b18a21acc495893508620e641d5855d1996003c318861d124623442ca842e88630714240845312450e7628181c4873301b40e28545073a0e643fb84de879b07142b4856b086224aa1ddc72703890ee636386bd00390c7e1b581f083c7184c80c41b587720eec0068457039a078c38940ad82da11ca03ac07b01c608f2036c06d015a01d20bac4d71f55036e2bf80fd02e902b61e680ad036a036c38f8509124d036e0da80ad01b614244b740db8e4206d400c831e813717242e387e4803316042b286eb028e114c66e8e3711ae168434d86a1041a158429e84a70032002c06d809b047906d639080ad036a3a744c7850d0a0625242348978836b1c8474e81b4875724ac27d8926815b02b438d81c4815b1384056806d075613c449a8721125d13c603687230e4e260a259c4a5023603c488243ab875624ec036872713110eae03683ab09e21c9c4b943ab86da07c403689270756150449743ab99ba38dc2e7856119ba1a2c1ce839706da07c449384b30fd2203c13f806d12e615341d544f199ba13c471b454d99ba38dc2e7848b0ac221aa1d5c3ab117913c62e7856089c3224403687271139115e22b8192815b02b40e283cd0e4e13820b0c16105b113864938e9d0e4224d222bc4a1031d0f36393889086530db42b28657047a00f439e83c50ba21f92056c0ad038b01b403a40ad8e3602b20dac71f126902b605681c5114a01b444e85410ad202b443f8397073a0e6462886b309be1fcc39a87e9102212d42c580eb11160ca44508367036a120444a432980da1c8444e41c5838a0ca4390806d0e4624ba194c06d13060c7e3938934820b069c08241c5863e0714393893a838b15042b48397073a0e6466e8e3704fe1a2c2e784b30fce1fc42708113038a22ba18fc06d131209fc45f40ad80da0e741cd81450ade044431d87f90e6a1ddc0b483291006150403ac0d910e101b603a80ad00da24ac278891d09fa0e5c1ce84571122050c2a580e9096a1f9c3f78fe90ed6153449d8cb3079a055449a88d1063e155c3188c5b116515361ce839b0dd215b43d5445780ea02b4036892b09e2247427e8177116617e4349893b0ca624d203ac06d08ae22cc036885909e22474244806d09e22474056892b0a0a216403a893b124e154c38189230922402a22bc0ad00da24ac2b78075127613c448e8505074718ec3fc877718b60e0480e88de80eb0e8c056806d09e20e741cc891d125622442b6817711660e14088850500ea316a1d1c6e9015a01b4278891d125615b4611892310b211fc22b40ad80da21641d180ad1276144c80e890911be09a41f98431869622ca1f9c37b021e02943eb43a380da15cc23d87510e76248a056c06d09e224746118923015a11fc42c40ad80da21640368c2312461ba4278891d0ae60e741cd80ad112205dc45981450ae20e8c1f987d10f561c5c2a3854d0212249c34e8934874701b4278891d0a16249c74e83a3126902b603684f1123a0e5c1cd814f0a9e02b403f8179126a10c438187df0a161dac2b389268e0701b4278891d072e0e6c0bb88910a9e01fc1f987030861115e2a7845687470e5c1ce839b0a9a0e8a22bc397073a0e6c0a1807f08ad02b61cb839b01591c5e3748571070a42fc38b87730a7e1f542c8847b07e50e8e30f8dcc811315cc8574075a0ce1382039c69d0d4618f2036c08900da01cc61188ba80db01cc2788c2300da1c74391895f00ea2572044c089184601cc2788941074614144aa834b0e3a257a1d1c07309e22504244827d07461f4c0bb858f112a01f446a871d0e46257c318895c8fa70e5c1cc87d2811302240398c1f10c91f5e43080ce8fa736bc7df91231f591db61e0919e8e573bac3e4919c87e70e5c1cc83f28df70efc1de800722a916a61de90550baa1bea1d1c397073203441f987d30e9501ce38e80730ea21c8c2d4898f0aee38f448b8377021e40744768877014a21841d147038fa61f6a2d4c72b0ea21c0c1cb839d0736337471b868b0c3a1db474e85a912dd1db6381807302ca108427880748b53151c21787db0fd6142c259407586da1d8c2bb8e3719ba173c3758559028e3a7446b869b0b5215842d0820d0a7a129c00980db07b6))))) (q (q (q (ReplayFast.packedGroup 6 0xe5e4988397073516c608d82968b4f102c019841086870ef42ea834283c712742778061215d062e0f1818a8acf1d0410b43f983ba0fe229dc0a10722261a20ac14b223d023e20a808f003514de29b899f01ce2762110c6ed03ba088210cc219042e00ec29d405980b2409a2a6c34b030115260528b06824b049408e801a8a4f0a5c2d390c28a0f0c6c35640a98a4602a2257c61b003911a631786290039105620a801a84c337c413042c185921b5c16044038dba0ae437143f3a00218ca155c02905550b560c784a505aa46220b1c16d07e602440b7811b024615fc1b4814707a6128c14b900108ae11a40b184030a46149c043906a88d34114017840e88af181c304801c88330c3c18a8b34821704bc08584c4882b14ec20c43f38242046c29d83f2880715fc1b484791d5210740b1809101f90fce08d836901fa040c04581630a4a01e21d5c02f04790e66081801b011608f21c5ce75231106e65ce858703722e4a1c1c08b0d310c8e14981ca8373125c28381b88503429c0a042318026001c081422f8aca1a42116c0f30732025a111c5c11ac108360d8822282d70c540739050819b033461183aa819f164c0d880ae819b01d40c383ab019a033c0b58075030e40742ab869f04fa08b45e88379041908b613e871d14ea2f0403f84af202905ae1b6876304fa155c14e8e9d02ee159c34f871d16ba2f6c5e08351062a03ac1ca87b72105033e0678187075601d406683f3163a0dd40b5820d853a2d445348355108e039c18a854b072a2f1c3d886a30e9e388c118815082d7033c066818700321c745e840cf819a1c7403a80cd07e6033c242816b041a29d459485b115710836066854d030e0eac14e807507e6033c2ab866f07360a0c04e8231184e08341168a3915fa2b043928b00845b1a4c052835d148628bc1168a4c841b1524510416b830e0eac14e807507e603340b5838b14ea2d742a7884682d7061c1d5807507e6155c62880a1072218c4337820705060274118881b0d42016c704877f0926261c2e987c320de42aa067c0cd0e3a061c1d580cd00ea0fcc242829d00320e2c5948b5d06a205dc55c80a5062a0e543da874d019d00661b681f1003103365cb8075030e0eac066822f153e05ac56a80810806121480e8bab08d2028c0bc85750aae1bac0a38cdd1d3a38dc350869b006e18dc10682f50b4614f423a84a70926004c1ed416b84f62e5c242836b0ec62eac2ba8557053a16840f89019167a19345cf861d0a8e05ac52a807f0d6a11a43b380a30fba10cc21a83a9082a207c5c6416b828e0dac0f88b9f0aae1684326829d167a40644258763175615c41c286eb01d605ac1408b6b070e06c41918839041608f20b5c50b02d50c8e0ee834d100a06c412a80a318c908be5cb83ab030e01d40bb8a5500fe0a7459e86b50ece1d3413d86f6819b01d45cb8485030e0eac2ab83f316161ba454f822f14aa153c1d280cd15aa18741cf422f972e2a7c05284850aae0db422b8bab070619043ca84690ede1dcc191832b00f61e643c9873720321bfc14e823d045e18743458b3d01c619e40e482a488af2e5c54f836d0ca2115c5b546e9830e0eac5cb807507e61ba452a807f053a2cf435a87670e9a1bde2ab90f102d51ba60bb83aa8d3b24c40c446998122006a349c35506a2290a348c693071e0db40a386eb1e521a4466e8e370d361a8401b82dd015e12fc1578297225608f2348c36d19ba1c04001869b0d211a4e49885a110961a4616e86c12331195e2b2839a8ca71aec16e463b8102188c0fc45f9862e04fa250c62d0c4e00721d5c07501b2128439383aa894306040c1827f030d100e13a8402886f1fb40c4440384fa2b521f9c26904fa2c2a1e6c6df08a21b92116c1d7014a0dd4183822d22a10e2e1bc8436836b19ec0ef41938dda16140c984a10fea0e440da4261825e1152118c231010201fc517423195d201f453442058e4203620c3c18707e601d45d4827707e62ea41028b27203a0e2a102c3f3040a2adc03a8ba904c208c41c5c71d17cd08c60528377079a0e2c5c0830f021e05860b081670d661dcc7f484030f261ebc31f8230879b029440086b302c219bc5c0416186ee0c3c08781670ee61dc47f487930f461ebc0b0420587e601d45d48bcf040a0f345398355202a1d3c3d8901d17ce0de4750420587e601d45d48bcf164e0dd41e68a7306aa081480a459580de35522b6c6ef2091159e1bc83771571061e6118260801f003c0c34561801e205a0efc00f104d04660ef811887e71c8c1f9454d86ee0dd454240cd80fe03322a4ca85074a29fa286c6a90dc913ee2a486910ded13c603f847f0a161d72270c37d021e03a486544af8ece1d3487843f384c20fcc52a8075095e308c5cb44af9caa01fc24287670e2a1d345d5901d161609a406844958926104a234cfdd13750fce1e6826107e61c5480e8baa87e701d454f855916161c545d585770cde2dac22b8b9707e612545c643f384d212241f9445784d212141f9416b8d3e2e32066c0a5019a1d1c3a48fe90fb237440b543cd82ee09861e68260886f0dd459443cd8e420f32218c09306ca0a3418d8e2b0e5e0b1425780b301190f363938ba88463413411843ab8e362eaa130c0d900e90966052838104c231920d3c1a705ad01d612c89cf00ea27044f98437079a11a42ac839b0861) (q (ReplayFast.packedGroup 6 0x28462886970a062bd412186d90c8104b611282990326045c146808d071a06e416780a10c8a3144798818900b60b74162812c81f703ec0ce8f18818b43bc24080c5038d0b7635482dd01410d966e18d4509ba368a063c0c71ae50a36146838d02920d942188e0106fd00c60188ff4851f0d0419990f6825b1f0c88a812d00be0a42059cfb909ba3b12046c38d0966024c059808d01b50816376858108ed08063938790839b45c4305419380d228aa078c273144501a6034872701e2045c2c3827f13aa08145a040f9983a0b0a078c72700d21cd206fc06f1ae501de354800c80d315ac3938587030616141c886ed0b0e09fc3a082ef040e206c03b806902f501de13f817b0d5201dc0c980f9099501a61b281490126105c2b180950342390c29e80f100d20a3c0c784a7039a0d342cf910117ba426481e8455040207fc46440778b0a105c0a486ed0ac614f41b28391051e0d3406f82cf00ee028206fc0df1bca16b4253456b8586159611281b8890f121c068451b84fe060a177d09705dd0ebe1bb83ae872f146c2b283971b6115961f583f11b2d157e6d88daf07d2368228dd1931b5d145601e83c08767362c6df81371a650a966b988371a510a8e1af859883e71acc3a841eb86be394a0d4c37306a60e543d8814301ce0a2c3cc874f02aa054415182a50a2a07cc0f581a885af13fc1d9429f883a036a0edc7af0a362d82072c3151ffe096a007c3610dce0a2c072868d053e1a3c39482d703b6003a217c27319750e6e498836b11ae10bc1cd83390abe419439686fc8abf148c31384a10df21a74344454386ce094228ec4932075138e22c8f1e897f19342ff848388c6093a191c1dd070e0c8a240c78321dd0b262e682c886171b0c3a98c2e82f705ec39387211735097e187825f1da6041209ec30b027a32721b8c11302222a42094d12b219204a217dc0e701d22d3a161c17b0e361c9c5ce417b8e4e05ea12dc31506a20e520bdc25b02f6045c17d827f05850bee12d87770b0e0bbc0bd90970e422dbc28185690a86120c2af42af8e4229620bdc17b0d4a3374345836d0a86096c1578a9f090215a4281858b1e5207c44078a890b7a2a72157c56502f61a9471b8cdd0b9e18741b681470dda150c12d856b0cae18dc30a861109020bec28181110b161974406880f06e21fc43ec870d069a1acc271851d086a01ec11e84bf055d0bee1b68f2903e212fc59e8b9f05f62daa32bc56502f6195c352c56504b61e4c3b587210a06150c2b484810b1620443ac86a48f27150c12d84810e42033428181110cba0e041be8fef203a2c0a3c8c72115451dde3908ba88ed71c8455b456584b606e40bd82c38aca0db466e868b019a1c6c0f88ac309020b0a2dec7e922e90b0e5d285bd168504f6073813c8557044c0888a8c81a70d8c0a4838906360a3471590f7058640043c882ab02fa034a3a8c1130c49120e241858b10221d643a8475d874e068a352c7511fde2a52294c1130222269a0d3c37b034d04661b186ed0d4a30dc49886270a51034e08c80d284d70d44135819122520cac15147578d26040a0d3c311034d1d4608987508b7b03ac2de4751862204fa12dc25b14560e340a4858702c61d04375858322fe060c08d8cdd1c6e0db435086a50d3600dc34080ae8e830d2c17744ed89da1b7239ec81907ed1cbe38d872715b50bee2b582fa8b83043c1be85c08b333134041859885f7142417d410586220412396c69b00391c5e3d689a50106271231dc2750c7513360a3917885770d6c26642ab85760aaa0c9c14903250bbe0dc8bac84670bbc11940c18af60302333c5d50ccd08a618382288b7b140c79241bf837e16f212dc72704b5125e1ba83791641096e2c3818104b60d2c24b45c181ce432a24bc4810e2d096e515825b069606e212dc72704b60d2c38d8b1084b7045c71b8cdd0b9e0db42b281630e5e1bac2bf81490b0e0a0c31b8e9d1586106c30886150e5a33cc29e816d02e617043658ce9232e125c7b7825b0f991cde04189b88e6b1c6c5a1472f84fe045a396c71b15b51c9638d8ba48e3f03a459d47178e362e72389c61f15f11c463bc86a900391c0e85083ab805a0eaa0decd51037a4622380c033078906f66a881bc8a2f1d5c3ac87e91022145c2c544498de2343210ac7450892085200bc6eb1c6e159400b84a08abb1bac2ae8022898f1274263870100cd131e019802f098d1c0602980571bdd1bde11890f4823b0e0c0ad811d100d1ba637286ad88161ab4208441f8dc6107c372444d8d8e1132356c033231d1a9e6b98d6b026e34a234cc59b0e591a4e0a590348d23441c29e46878b8214f233ccd51211213d2328c01121cd19068ab8d728baf39ac7aa81311d65107e2eb83b880f3078400d841f00f1185e1ec84f48c0f148c0548ded09dd174e388913a8b8314d4343834c80f3006c1c18078899b0a2c0739172872f0fbc6c9416382c6157c393871b13f2094c19c84cd0d860e5a2afc7270e4227da0dcc7270371058e0b18c1d0b0e1c9c2a681b882c71c9c0b1849d0b0e0c7c0dc857d06963a443618253099a13bc19c832f06760cf42fb8f090b8200742af86168b831a9c36e85c70b9a0a1410a416382c61c9c2c385c121b206e22e0c5870a9906e638d87211761058e51587270916045c38d834b0e422ec42b285a106522e940dc816322e1) (ReplayFast.packedGroup 6 0x415431985cf0b8e00c417d8343086e10c47b184ab1efd10c621b865b1f0612ac7b343439ee6196c7bb42fba2f600bc17d81a59ee606947b442fb85f604cc73683e91cd10bee75883e91d6900c614780c5006200bc15442db84d209f458442a9854a14dc33086731d190a9613e829784d213c210cc0ab04320a9414782970bde016c2804297852e1f24062428fa01a403c147429789160a4606282da843300d410c40aba1ce02aa147c9ed0e3a28020f3c4f506820a0c12e81e70b3a18541de90190e660aa433c828f0daa01bc148428f813a0d041478101054a0a5c2eb82fb0a160d0c6f38e05026217621a1c5170be62f2c38c8bcc8553097414184f50e661b5c36c867905520bec152803b21550bee04e8031005e10c42d582970a2e3762154c09d22f61804018802f052e145c17d8e6d0cb639c214bc4eb0a6e39ba00dc57f003614d429c847902da462201cc3e31cf5006e0a4834d0afe006c0b68f2709ea416c34280390d960a5a01cc01b02da12047938149069a13d4249857f1bde02fc05d85b51df619e401c862f00de438c27a844d050a0a94154834304b918be372844d09e90bce6a98d4f026a34e2156cda31a823602154c6e521c601bc14280c505b60a9201cc2a9055a1b542ca401b890205241a685b50afe323423c84731cea08dc754841d083643ac249811b0242006c17986850c4206f4363801d0e22067402d86e521c601bc14282650c5e00e4245825d215518be14280c50c570b6c8554621846e32342bf881504a913c651b8b0909e22c1a2d8c1230b6118460b680c085370da414d460980de0a92240c1e50901145e03f808101e112063a0827f8306145c13f84808c0f2dc452482c513c518067068e0b07de381a2f9cb9500fe294a2eccddd1bc60f841f58ddf08c637822e6c62b0be516f6267821a8b5b15cc3d4459f8e3a2aea2ccc58b07ce36ea2c5c55f07e20f946d245878e3a29e22c2cf471e96137475545818bb23e4a2b5c32f203515a67c48f95084e38621f9c371021e2ab2104c20907e501ce14e8557093a01ca0b5c35502d5159e80e825c8acb12742528102819f0e1c06745638ef230bc36186e30dbe17240064545a36a35ca245d0550acd005614e8014849339cc87a8d84848b13fc12440f181e228d438e8a2883b70b0c31e40f19452076c245866f144e0dcc0788a1d069628bc0898c510d660e4414e8251144a0d3c3df87a30f66264c114c373061e32ba078ca2901e21c7451a40f1891615dc71e8245144e28bc7488a2301e205fc512829d03b71c8c519417f821e05fc0ed822884930c540758248848b122c2bb8e3d144e0df42b7918d1fd21ebc3918a33053a2894122825b0d660b44078454181a23f840a845259a7e351409b8d26838f1c5c03e8a6c8233046431181c68903079438e84808a430b0c2bd8fed215e078c813451b8d3241d21e1c40700660f0a034c06916551236034848c8a2f01a44fa450f80d2143a284c06916e9140e0348ab0896701a45d044b180d22c8a24cc069171d122e0348a30890f01a4530448180d2286223bc0691785115603489fc84cb0b0c7f64161861e043c1bb8265014a0582224c6b305a110fe52c807f173510de5de871d17150bee17d8a6d14a21c645354431976e2e2438c8bb4882f02fc0bc43f983ba45ac802437f8b8e37ca1aec71515450cb638a8ba886131bbc378801c860f1a7c30482070722412a177c31906222782172cdff1ca90b1e16382d085bb155c2d042d1871e2002163c6531cc50b0e224873c81b301a406c806913ea1c8c50b426b84ce2742010c06900410806310861f15cd079603480d88373077400b417b81d6039c538413d899a033207cc9b31351023613e8273137d003e1bd800e80d31c9c07c82010e4e407404680f900d205ea046c08d01f304f40f2872f01f206e20f2c13d03721c9c38d89f90916079452d836d19ba07c4345826b0e49079609e87270e3627e413a848b058615140f2807d10520b743b380a3019a1d34243877b172509ae18b80eb0a1209ac0a042af9d2a2b42102c4630c0105fe18382d0827b04f42c3851b02f7161c00c817e827b407439382c70b0e28ac3a080cd0a0615a462886b3212e05240bd8299027a0abc2b1872116de0814089837b09321e943df42c78e4e40920c9c645058e10dc36f4145828a064a16ec5030ad20b92168c3511fe1080616e82c2811b0234184413d8e42140c2a28587161e0c2409e82d116de0bbc10042af8e4e0aba191c71f0627039c0758a52827b044c09e43098e422d0216ec5650e69005e1b48016831714b40c542d58a9640e2162c27d06b903ee35780fa8297052c19142bd82920fe2146c635020109be0a482d484d7150428b4017828e005a121c5210c0d062e292818a845b1e2c11642259f0e3e6c2588e7283d70c4c13541c78c422f5a0c9c28b065a3a7a0acc1591f9207aa0c4cad10c3e2b620b1c717141104b61ba8379147503c613380f082331c4c5774117857a40aa046c587011a0602049c27904de26e2046c08d0532064c08b858702c63a6404941178532064c046838d058604640bd4093871a05240ee836317a61594376858501420c2462880b90c5e066402d84a7230610fc10d408d8532064c05f8287011a045c794817a811b0a640c98225025a0c6c08b808d012603341c681b9059e))) (q (q (ReplayFast.packedGroup 6 0x1a2c08b9175032232345c64085853a071c38e8085177a03bc5db8b4d1402151c162827d108e028c646818a82d70a740c7415183d6389414e8e9d038e021403980ef02a205ac56781f1069e15e44f687a900fa09d423d854083d73a740bc416b9d3a0214039871d01dd0546073818e81df11dc07781c704e203bc0e381511d3a2f141378b9282a32f0407781c7177a05441488bc482a311dc0bb829d15522d341228b9281df2f0423b8291178a0a745a680e706b605445de84ff21aa03bc3b387650d161e343cd8e230efe2e4c572861d03d5054623b829d169a0d6c0738e2519962e4c572861d04e6280403e8151077605aa148c72317250a3e27f80e91e7e4352145c113061e0b5a138c177155103960728bb684df0ddc1ab86f3030e316c7f487af1dc21c64500426d97120b9454c42198a46373a108c5730b65066e1de9055033507fe2ab877f20321a6c19984ae83fb35a426b8d3a83f3347c26b8d1483cf145c533807d15cd060e18b8311165d05a621584291cf1058671b877f0305039607281e50e46059438e8bc502c2407458b40e583ca121413e837702ca155c14e871d03ce2d341a8831504b60ebc3d787b10f6603347f487890fb21d640bc8e9d19ba38dc21b868b0c3a03ac07281690656042431d91710b422b920f3c16503c300640bc416982d21464288843500f620ec11e41db8032076c80e8723162d076e0bb81618cde06440eb81610e4627fa0ebc723154d06960bc866f03220dd41a58c5102ee1acc0428ff9030e044c12f4085838e02140d2839b0922075c337819106f60a7418781db04ce06a4423854f15b9076e563844b1689075e0eb839b159d075e3378191053a2cdc145837b0aae075c3b482bb0d161dfc37f8331065e416440086c10b9a0e945c441a5834a407458241a5853a155c33781c702f240743188afb1396069455f41c782f2293c0e3871d14c9071e24381c714c6293c4cd827d053a28fc1a5866f18a2297c2a88190838f1c8c52741bd8a2606465b281910e462dda0c8c1bd0322071c54789e3014a00642298606838f142414e8b3113c605dc52481a515960e6c0dec71d16f10696073835104e201f40a8816b0ece0c9c7f9818b0f1a07e4163861d03371a843bf4191a03a2bfa0c7c71d166d062e1b9837916f105ce3388f7c82df079422a406580ca01bc02b840a82c744dc40e84fa822f404415d40fd83d209b40c88e3b1dc903062af858b0b32368a05dc6611da102d61f9837116f502be18480ae815707a40e381628083344c0998d148073163c060401f803e1db2018c0bb0e461c7450d401b803600c40b7838a806305cc00dc01b006202d40c780fd094a4622018c01b0afe0a7c23c401b80360cdc1998331090216d42bf8149006205dc0c584930142066c08b81db00820d8c1b581010156167420d861b08f20824108816d00721b640ff828f052e02ea055c031090205dc00d804106c604040ed83370316066c24983310b6a052436583b900b606943e481fd04220c7405541a580360cdc0c5819b0772016c02081db006212040bb8363022e028424985b5050a00e6080848b037a040401c89ed0b5630946ec4039820200e430081a50a6e142c2f941db80360cdc0c5819b066615fc2c180bf22fe09542748814822f006c19b818b033601047538031090205dc00d804106c604040ed83370316066c050849306660cc42da857f0292045c0f086cb0dca016c1dc841b0c3611e410480a302da079c0ff82a50e4609aa0ffc5d7107a391409a8e6683cf04042d5828f0c0e0c3c73341e1803601041b183370316066c365831c837b0aa4147411780360cdc0c5819b0dae045a0cdc4810b1e052430884f4822f00c40ed801b00820d8c240818b0afe128c35885c90336124c00383310dc641e484485948157001c05582910d4d01060ed84810316124c0bb803100360ccc2da857f013a0dbc0f0812302da39d408b862104ba0a0c0de804100de1a9a020c2b100de010476f90aa822f006c19b848103160524199817706de124c018811702ba0f320f0c01b066612040c5817706de124c01883370292160c12e82830c12045c0ae862e83b712040c5849302ee00c400d8333066205241b381cb0202076c2c1825d050618220edc01b066e062c1b381490902163c2bf812302da11e4060841b07721a843e3819d863a1b920c5c47302da3c9a090c517055e01f452840fb86460c4c51e40db84ba1512018c481003e154c0a482c2803f467c01e8edc803712042bf81490036007c25181e108f239d4754841d0836021c0bb80db003a00c407d81da8063006c1a484810292007c0f08ea9006203042bf84a31cea021c23c841b003a016c20e80db031605dc249812102460d042da81e7033a07fc10c4039807239dc74183ef1d0100e601c8e8907c239f201cc3e900710866240857f0946007402d849302460bdc18e859483ff0c7420f419d833a0b020f3c05b068243d401e803b0202031438890f70bb618e40ff82eb03ba18aa0f0c16d003d02ee4fb871513f102b62a98022806302b400fcf27090202840bb8237017602d42c1801b069216d40a4858f0926117401184f504de079c0f080310d8e007a018c01b090216d42c18237016a02ec0bb80a10b1e124c1a4845d0292008c13781e703c20d0414284f50afe105405081490432) (ReplayFast.packedGroup 6 0x26c0f3410580660f0425b859b02090b4e77681f5190a075c1218ee709ee3bba15bc4d1056e3bb215dc2ed1d250ac68378e9285031f8415841078bc617ac77981071dad09de2d782771f1a13747ce427789aa16020f7c1ef0e3a0cb20f7cbe70e462eaa0dec27106c9067e0cf81bc83d305ac01e818080cb01940b540cb8502032a07ec3d3038d01ae54e806b0e3a2ad2035c0fd14fa07a41b48503153a15dc0f7806b0ec62a4c4048a83050a0c340f2831c83d303f453e89ad153a09dc50f8355125a2aac60e82d281fb05e42818559153a0c640f48287135a1c741698ab503ca0db43378a8b063a03f20f7c2d31539070e7e780c10ce619947b78fd1216e07bc7a481c30085067e15d819f1fb10b5e1aa827d12590b4e3918ab285930dac2508cfe858b0d8449642c19d0a392426a8e7e857713542698ed4816702cc7d3426384f6098c4e442b789aa44bc1808ee885630f7424642af87ba0ec2154c3dd07590a961ee850e85470f741e7429f87ba0f2214ec3dd0795005e1fa8016852f181400b429187de005a145c489002d09fe1f6801684e3141400b426f89fa005a136c3e9002d097e1f3801684b30f9400b425387c6005a128c3e1002d09161ef801684870fc400b414586fa0512055c717015506960d2837e82f710fc4fb40c98bd60322039ce9d00e505960b2817a83d7172c1e140218a8600820f2c29d004107861bd825e83530c3c0d4416986120b4a064c04f019206b206dce8702d23782062c5cb0a2901de00b85451dbe45ea00cc1e1003215340f0855900ee1a7c00b40778a9a15f40f085590b22094c19e834b185e19bc03b86c30dda0f74185846701b61184290909d0cce174c83780c483c30d2c0bc41db93aa1c8c4ee41a3826e068a0ebc3eb002d036e2a6866f00ee1b0c18e86de80ef02942b186c300ee100c1838017185e17b4129833b06963a44337857d03ae0a1430588cb0486172c7f385910616118483e80da80ef1b0c1298339065e30bc3bc8077060e17b430586a90591075e15b86dd060e1e7203bc0770db907362858016838f124c417869e837b3f347e28ec909ea135c06641b9802e01bc23f850b1b5d06060c081650a49057e0af809c815702ac57741a58bda1ff41b584a10cfe1bfa0c8c4b900d90606292817b9b0a04cc695416f9b5e34b40998d4282d70e5c209801682cf11f400b4165826204d4697415988523cba0a8c17b148d045e6e584611b4d041602b8459015a0f6a05dc1050ce602ea082ceb90cb63ad2072c21d2119030620880c1002d03662b48e13084a3852067c0c5002d02960f2803e8043008401f40858752005a01fc18104fe036200bc0e5014a2e4c00b8b8d1822094a00bc0e5014a2e4c24c866f010a1084072803f1722005c0e38191019e09b44f640cf81ca02945c9819118a21acc06780e5014a2e4c0428017038e00fc5c88361064a01fc3b087670f421d3480e8b051876028c16781090209033e07289ec810b03940b38b88807f00fc04240a581ca1c545c880e5093205440b2808581ca029454c80170932308c04240a5802e192201fc0e502a2126201cd16522cd005e0b78c2302de03940bb8a99014a045c5c9801703223a740b5878f1715005e0728b8913da05dc54c80a5022e2e4c1c28159070e00e44dd90bf18b6028c08480cd002e2f5432681b8802f0e1c71b8cdd0b9e0db43758147007e077441f87c5002d00fe31b8287007d00e60728b8913da12143b9874d0072028c1ea403981ca2e24052817713da337408b8159034a38dc2e7863f01ca05dc54c811717260e141b686eb028e1c1c32d8e9d02d61a6c5c58643019a16b436580390b2601bc06781cd05be0c5c6c341a58eea21043b9874d0ede1fa407289ed02ee2a6408b8b93070a15c471b8cdd0b9e1a2c1b686eb028e1c243598e9d02d61a6c5c580eb05ea151c74b80cd0b5a069405180390b26033c0e682df0dc5069624283d482b3039454c8b930ae2121412c8b04822f03940ac40a581ca27b45c4848502ee2a645c881a5160a1c540528b93022e1dcc3a683d4834b03940b2901d17250596072871517210566608869481df152c42340e582de056438e8723178a03bc2b987a9140212440728aa902ee01cc042415982b205bc0ed81a482b305640b28a81072205bc3918c51162e1b0c362817704a205440668191038e0d3c1458b1482cb05640b2872303c22c5a0c7c3550515056680e81590e3a063c0728a00831f05bc248871d02de1c8c5e285ad01dd056680e871d02b206f20c5ccbb064e0a8a0acc1590e3a40740b78aa9140205dc0e3807d053a07545a641598e3a05640c58aa9071e063a0c5c1d70e3a062c80e872301ca30745e241d78e3a28040ac816f0aee0e3c38786b3031e07ac3918ae3053a3a443378ac703ae2b7a0f5c72302de0e3c26f89fe83af1eec0c8418f82de29ec26f81d682b305640c5871d0c9e063c0dec7231789063e0b7836b183a3884351808483171c7480e8ae482cf308c0b7415982ee05ba091c6df0ba61b8a08bc0a507023bf40b38187021e06f2042c1c7053a021459b8b8b171227b41ad85470d6a1d943f58159160a045c56782751259045e14e8b371c460b7415e868b0512045c8ba915f03222e3418281230f8905664f6829d166e1ad43b287eb0ece1d3403f854702b230ec56780a31c46)) (q (ReplayFast.packedGroup 6 0xd143c38231211e0c8c181859b00b61b2c17ac20d07b6033a106c69f01490416052809506d207740bb812f041a0f142e88104841b029425d8095028e15641068575099d09862f285e90bd63f2a0fec1fd0b09083605281dd06d204bc0bb8105a1be086a04ac0a5028e07741c383690ada0254130821b08d21b2410682f508820ed4235843d00de0be41a6810505c2033436e827103da0d9217cc0a50a5e415a106c29d211e0d1410642f5812a0bd20b8c0a50ab2051c21d817084c3029404a83690ab2051c0148347025e09848d6829c85eb40bc05242e5853a423c1a282f885b707746fa9004821702941b48559028e15cc2b2810b0b7900ae6a78d5d1b02363c6c2802b1afd08ae6b9822b1add09d609785bb02d50506138814083ef09c46a241d58ba21c020bec4b302fa1afc162417d93e209ec259855713e201ac0bc8443172a12141cd8ba503aa0dac80c862d0c4e1bfc1c285710aea079434d85970d3e0bd463280a305ca01bc2c88275041608f4071873903ee2da4084817d22b509d625f807683ab15c458482db0541000e4f8800304ea07545ca4275984612ca0eac275096605dc529835f1259000e4f8828b04ea01ac2b8838518ca0a840518b0913e212cc38a8ba303aa3104326800283ab079459d8b9501020752162c9f109660a2c61182c482af43740ab42c589662e5419682db058a2e8c0bb81e514a617cc07d8b3b06b61502162c2db09660b14195432d8966193c5d2832d065f1c545d1432d8b0602fc0ee838d0aae0af416e884b03ca19342d8839c865705dc529426b893613fc398426784fa09aa0d4cb9b0e3a2f5a0bfcdb703ae367201fca0f0e2a2832013c46508c6006a010c9ef0042275c0f281a8804327bc0138021135627bc1338a07065600fc337801913ca01d40bf879f08922732133c021135600fc38a8a090cde00644f280750ade170413389ee865727bc18a832a804327bc01080278e3a2822010c03f072200844de84df035100861c8802713ae00840d44267807e267413381771355099e4ce81a9007e1a541c789cd02ff099c0bf832b83ca275a0d4c723140d009e013899d04e600fc0d4866f13c9020e50389a30106270a188c05306210c9e873846e864b1c8c5c342098436173c104432382fa0c0a159cc0f09920aca189c1770149060e18c818284f310e401e82e72165098e13c82628623154c03384c70f850c3622f91528617116c2664301822604fa17dca9f021e2daa175c351075d0b9618b8b3a85a71c8c2cf42bb86ba2a9215ccdc51b4e09b46de42b78ae61fec40a81d0856336f46cc82911b8905666d38dbd04a2366206cc56902b20362154c35506a603c2152ca6f01ce0a8e5ac80e914890a7e2918edb209504fe138813e853b07741c38ffb0ead0a062368825059d08ae1288d6c800719d40014217808a0952100c38703ba433a0fac573232907ae13885f883bf0c1c20841c9a0961a7a0dac15b030105ee3728fed018a467a04dc1cd013503d66e482911b3d026e0428d9480d3346468d82511a39015e02b826d04a23eea02bcfd504a63ee2028c17b0e2a4242016cdad1b8609446cf4001808600b402b846300a200041ec845908c201a404d8d6d0d6e3b7c44280a480d335e46908bf717ea15ec2ae80ad036a093c6ad822b00d21b6c07a41b59c6a0bac857409b9aee35e430785bf09a2061436d8d7b0956026c1758d7d0e0e17840da409b9af234841278d5b045612c436d877f01ea2c9202bc0570b9600b404d8831000e0f04083cc230149026e02b80a506b215cc39d8ede80af35c40eb8d6c80a30534016404384e20332016cd6f008609446b6802d0bbe1b646be804f89a60126052865f0199010e6b782511ada172c00081851aee16fc36c86db1afa35ec26985e70cf6204c6bc860f0e0e077a016cd7104b235ba000c0011a99009e0bb803e800300b400084071dde013c89e40019dce026c0168eed004e37ac0218ee9000201243e587ff054a12a42568e5102b63f5a024c09b053e00b2000c02d009e009c6f580431dd23c740838f430001010e02b90e8804f3b9c04d804f008600b47768027084e01247168051039212b487c8e50839307241524049809e010c213807b013600b4051906d009200041e98ee880930124140829c8393404c154409b809e13440008043005a026c774840108da198a04dceed09aa3a4c02784d119120002027ceed005a1024777804f1dca072476b81371e463942027c1eb1ca200b41ff8ee9013607d401683ff1dd207ac0278e5083eb3bb426884d5040107ae01684091dde0ffc77484051dce3bb425687b90f821ffc0f582a4813700b42028ee707fe3ba42048eef1dda07d404d8e51095a1ee43e087ff0549026e01683ff1dd207d4027c4091dde17742028ee71dda00bc35c8ed7009e0a8c3e587ff054a12a4255809a8403220474941eb9dda134426a81eb03eb3bb426984d505763bda0f5c21d1d25026e77a82b90f0d00b60528eed005a3ba41368eef04a23b9c66b81eb04b2010c21c81f5190a041404d80cc820b15cc30c409b9dda00b477482511dce00cc15b82b0805b3bb40fa8c8505a6010c0528491020a3b9c1488eef0be2182c169804308b2321405281f51dda12440828ee705223bbc41080ad0b8e17247788ef5095642840168deb042e10ac1008a031796) (ReplayFast.packedGroup 6 0x402c052408981120292067ce630149027e04f80a48193467c0524095a33a0292048ce230149023e2b980a4811715d405240878aa6029203cc5770149018e2bc80a480bf124405240598b22029202ac58f014901362c680a4808f1564052403b8aae0292014c555014900766b982911ad9005605284911b7237241218dc2801702942ac814702ee07741b4800b002a00ec0db801d233a0e0c01483870ada06c414980af069a14d47f280e105ee451a014c31d025606d200ec0a50ab20da401d81b7002a002c00e831d014a0da40ee8147008e06c40bb90df014a0c24014814703ba0e1c1b4856d0ab2086c234848f0ba2173c0d2401d814a05dc00a803b212a15641b481b7001607740a3805503060e1c2b681b1009a0bc43498383011608ec00e80950435007605282dd00b2007403c80f70d9e1b7a02cc5c70b9e1b82026c0a5068a00a418482fd00b6013424a83690ba2011410d404d8612016c3788833005e01343724055814a05dc00a803b212a15641b481b7019a002c0ee814700aa15d43fd8833070e15b439f8493012e437c13a821304363c5411d918b08ea0a74309845703d1015613b85fd21860bc46618cc709aa31c201dc0a50076002c0d78183063a06cc02a805f00c6004c00a80cd06d205dc0a380cf008a09dc04586d31c7e1bbc11a403b814a002c0d7831d00aa017c1b48177008a467200ac0a500160da40bb8559002a467414d86b9007606bc02f831d008900ee0528383023a129415b4015814a002c00a800700c6017c2b281d0802b029402c800b03ba0e0c045823b0076040c0478015021500ee052814702ee0da400580590706022c11c8573010e077407b803b0436024411a81cb0a6a1bbc15b84f309de1b3c17480f30dc1024605281dd043615cc0438f1504760d1429382950466011c0d882c90d9e07ec37082bf044d022e1b481dd05b603dc14640878bfa1b2c86140598016004c25280d700b2430c36580a50ae613ca02cc0a50ae617f42ff84f8808b437c0c0402589260292005c0a5021a022c2b9804501220094005836902ee15640a385910192427408290fb00b21244132869f08ba118c2528123077e1054043802f00b60c22082c0a5001605dc1b4802501220114045810d0ab215cc2c880c9213a07740c18bf9021e437c813908f03c60414085410f814a0244005810f0306011404583690ab215cc2c88bf9233a080c1058d57024a19541d94125814a15cc1b481dd0ab2051c11f845b0d0d043e052800b02ee0da40128091008a022c08685590ae61644064909d003200c40ee824f04960cfc087827b0d4d043e052836902ee437c2b2900502e20fe2064c4d10302437c0c081dd043e060c04a82f3043606146aa8d5d021e03243c082ac821b02940458019004a05dc032410581160114005836903ba051c36386bd1c7e11a41a680950ad5022e0528177001604ac0228091004a0da40a38181019e033404580d5822604441558a950e322a5a045c12b0115033e05282d11c7e0882045c1831a7d0116005831c805711842414025814a002c16e80250bf617c418e86e2804b029416e85a508863a74194855910961bac0058177012200bc2f685ef08ae0094095857321d6105487d8478804b13d40de80cc801702941b481dd0ab2051c1c3800b0886072c0a58e9d05ba0ca401283ab053600ec146802b04aa17b42fb802e8057029416e86c91c46052c120869f01160b8402283d70056088c18b8319039a2cea015cd85039a00aa045c0a50aea1b2417f87a90db60812012c0a500160b742218e9d065238dc0a5838706d2077400a8399233a082c1269033040217b4017400b814a002c1b4919d0116156414d8025023a04943658616804b029433783690ab2002c0d0919d00f6051c0ee83870ada05dc066802501aa453412b8031019e029406887470e963fa43ac8065022246340e78b430d3e07aa06ac4c106fe0932067c28b021a115a012c025012301bc3cb80a480cb0b4c15d404b8516059c0104025814a1564012812f019a1a7c01ec2711e3500960058025005f103c0674025814a07742ac829b00ca0e1c2308470801702940a381dd070e0da42b681770ab20094005800701ee024401d802f007a086c367804b020a0354253819f034b1b7436482f4833f02942ac81470db2171c1818345033e06942c681710d2106960528591081a14b4227851a833f029434f814c81ab1b2c27a86dd0be20352082c0a5041e0bb4170834d0a6a07d436e80f38b8e156a06ac0a50a3a41d2025c0a50d3e0f32012c38706d2051c01282e5014a00940ee83690ab203cc04a80d5020a086c025869f20e9061669f81c11a750416052817721bd03560528025012a05dc37186e50d92130c25e83f700ca437c052814703ba0da42ac821b0b1a18a426740958b761f3c372404b814a0e1c36482ff0dbe1b8c25e85ed0be207d410b4025814a07741b48387028e08241a682e1053a0b8c08280950ada0b340bb8559043e437c02580250a56163426286db00c9012e1a385bb0db9009605290570112033425483690ab2051c10d84cf097a1b7428d840907fa069422b804b01aa067c0fe860d04c2170c0c281ad0efa0d9480b856103f219ec01282af1b3d08260528105012a0e1c1b481dd02ee15640a38535068a00a417c84c521be082416d42f98de2)))) (q (q (q (ReplayFast.packedGroup 6 0xa6045804100520162020c01f00de05ac01980b50df500fe002809b006900ce037808f003e041c019816b020601640858005088e06d40368eeb000213b40b78429008100ce1eb810700de007c231806701e607940398287063a04343658c8d006600fc36e817900560e1c350869b06da0b7c0574067803201bc083845900ce0f440558087015a0b0c15991a90db902ae03680350dba0734605818480cf041c019800501ea026c056803580ce1c74197401f8db21b6c03780ab0356041c0d280370002058401a847b060a00140bf80c90b9607b4058801f027e0332064c0010192132c06680e304e205046ca875b08561d3433680d082ff001476f809b02fe019a0d2c08b0e161ef400c846118a2033409581bc82ff187c38e8ba281af09c406b40ab835601bc36d808b020e040c02c810b006e00140238edf000206e40bf86f514de02ac0d28ba283571b6c0d5831d1fde06b20d5c1af0db207940d58178835f1b6c0d780cd04e201bc1898cdd036e0c6c19a85291a8906de18e8fef006106be00c86db035b00c40b08107006d06ae628803083531c8c2c34195893613fc25a418580be06b437d41838d9a0b5209fc2711b4630146048d1d09b2137426d842d084604fc3af851e82bb30345ff826d180d055e037802e81270a1c04981b082630aac17d409384f6024a06bc0d51a89007614282630039031e0438264816b022c08540ab8cee19b43308db306fe36d2052c1c50141001600480a503523fbc00c80d7020a00140b5904b014229dc10e82ce800b029400481a900f2042c0ae810501ae006401080cd209613fc0508ac5000a060c23680c6800b0fec0ea81c30cd6001203ec0ab00f9029600481a9009601e47f7801901ae042c066904b02ba09c40508c51050236bc0e98195096e43d43e1818505823b2c36a86d902620892004c1a9003203347f780790012008423d80b50e4629445b3836102260094138901d051e2c1c0ae826902ae05e403d80a10a76119405282851a4502d65cd8fef16fa008453583550032033418782290f661d6401283008013008418981a91fde006409580b5019a009480e82711a8a002471481ab0e46152454d41ab804211ec5cd8aaf04ce2c7c2b782a082e73fbc07b864b0c8a39641fb87ed076e3b8c265415d972a1c8c5e541598c660c7c31b41538aca46220a6c31505d5004e64b80131c8104564f08115135104de1738eea826709ec08ec48500fe4374789406180c2030208bc06f0181043e35b80c50129020e3518edf0e0e068203ec083021e145c03e8a6a821f020c28b8aec81eb303c5fe82911815030e00e814d045502a6045853c81130dcc0d5407193c226644fb89f106c20ad2032c737133101060208d1c80bb1b2c08e404980921c8c07d4057893603a40a9854b00e1013602681ee806f171c28d860b012200da027c7c302560c4c368404d82220192024c2a3053203ac152403f8506097400e4033981a301c1488bfa800f0a1c2dc8284800b19dc0b94001800200146d38db304b236f2002c05f000e000415c81591b7a369c76f86d9009e0012011ca470e3a28f2003cd891b7a000415c81591826017409b8d31009a09e40624001800e0e9c15885f1007e116423080490046017402b8c13061a351c045853d078e045c00383a7006636f40e6813504e2362406686d9093a0004383806797c21c8c5d2405781161e14832805b0741012602a803f800e36cc0eb8dbc806700a402f82a680471f1c0874007852e01746cc8dc51826172c08383bd0782021c0038831011e0124011401580de370c138803f002a02240338fc70066015a033c26d05223eac019c03300ce014c27a80cc811336b41368dc88093116402c401584e203340378015007e012460d8c190152021c22f80888153306401f80f5183601241de8eeb0b3634dc09981b71a91005601f806f002901266dc82431b9100fe01f8049005205d2024c05f007f01bc01ac1af1b86367c13881d71b720334000cdc3009207046a481351b1e02240998d3702ba02a40e684610f0a1b6c37f803f1b8601240e08d49026a363c04481331a6e057416584631a4a07342f8803502b6347c0618001029a33fc1434035859600d468f907519fe079a0e0cc19183617c40dbc055061906be02491271dbe03140038831010e30641324049835e09c4037802d00923b7a0dac08700521f220d8c1b11ae5067e569871d15e501de76f84b7033e01da0d9c66d057106c66b7826d1ae9068e30f8b9c834336a46cd82511b7d05d60458058803b00746ba40b3816605d426984d51d8d05d60ba8ec281b7068c06d4185834206120d7c06f1b8506b602a84e2834b0d5449641a1834a090c0d041a5834a09640eb8fa8834b06947d741a983521c8c38a8b9c834b09447e041a1830a09b41488fa4815702ac38c812082ff05fc6e0419f857219a432c8dc68337172402d86de830b06147d68fa704be3ec20c2c1851f7e094c7e74185848a09fc7e140a5862202920c1c1df014905ee0bd80a482ef450405240fd81fa02920b8c1c90149059e85680a482971afc052412f8d060292092c1c70149048e10c80a4803f007c05240ad815a029208ec2110149043e0ff80a4821b066c052410ba0ae0292039c0730149041618380a482071ea405240f7858e0292079c2dd0149038639580a481af) (ReplayFast.packedGroup 6 0x104010808106aa1d3c3d8808900ca034c34586ab030600d2038c10703ca001418980190a0e010404083550e9e1ec4010808900cb1c7419240338626052408380bf0b060e3480e8109006601940f2818d008201cc04087670eca1d343ac80ad01fa001c025803704ae0e4c1d181390c8e19340718070815b041c3e18de5013202b410e8beb017101960ee838d0b0602fc03280af01e60af4326839c815f00cc80e8313015502b63e181dd203a2f7488081bf024a059c0038069048e40da032c0330b064074189917f02360194055c0a5008101960488681057900ce2c18107000a00cc0f28065057a16c406640719fd605a2021c0710085018600c8fef0255014e0298060801f04cc007407d80fa003a052c2d7001d025e13d800e812b145c007408f8a82003a045c08b0b45020680a800e80ff022c41540758102003a039c07f001d01c6242800e806f03440074031811611e2014c1a31761008613e800f801e1c140398107006200ec0f289d500e226a4189899901ce083401089f119961a8c01b80288043041c01084a9039a0214080801f1cf501c60078705006200ec106800f0e0a00c432480731d3a27c4083802103ca27540758329039a021473d823121ea026a007c07313f23fbc00c807500e2003c023831302560454106800704e20bbc75f40718736023a007c0731332041c01089f70c3e003c4f8807102c62752038c073001e27c44cc89f7003201d47f789e100e226a42b784e081271f8c103805b0a1901c600780731fde006403a839118a2081c02d86a90dca0c14038400f811601cc80e89c913ee266400c80751fde042c00789d50d5605e41c88c51004a081c02d8028801f01cc4f0837b06c21b9c08380210a9e024c4d4811501f215bc0a290cb0ede1dc40ec88350f46003c885409383e63142047c0731372023c4cc8073020e00841d2901d1391023e00c8fef00e6041c18981310256023c31c822f17aa337414187850daa02ea047cfef0032041c189812b00e604c42b380211372188c03a8eb71d9a0a0c00e84ff019e05cc4f840738126023c18f871d00e609cc12e901d138901ce08380730126023c74e80970042153c64e874f0f621c7418a81f1069e332c30e831f0112062c4e28fef136d01ce38e8093011e01cc03a8e9d02f2025c18f89a501e23fbc62882730aa2265a047c095011e1c74507408f820e024c0f2809513b20c541a880211fde00644f3807506e602944df808d085e0ebc047899e814b0e6c04940978126332c30e831f03ca041c0108995136a208c38e89c7203a277a04ac71d0952024c01d8107004207941068007021a02140e68f87061e0c544ef8fef13a5024e391808b006238f400c89eb00ea0dcc18781130126268c18989b11d3e1dc47f487a30f5e025413389d1072a0c840d34095a03a00c2049c08b006238f44f5801900ea044c1878373012628341e881070042053c1aa854f085e05e44e18c5101421acc31281db0d560d8c04a815501c6132c0f089d1032603dc1db8006812b0dcc3b0874f0f421ec416c83950512088413340938116024c39180311c7a00644f5818f00e9024e04987231345024e0188723008e3fbc00c831313d601d4095830f09fe044c75f820d000d023e189806a810f073418a8e7280f305b43a1400f8286003a03bc08702f5015e27f805680db021c1614067810e1622009c4e50025019601d884a80c700ec1cf405f808e0a6a007c0ed001d01760908065004101662fd81568087036c06c403d9bb6375409a8de2806740740458583007a00cc2688025000e09c43aa8d85000a1c740f28418807b0c4c2c1901d023e00f4012800704e2001438e81e514da2d5418a80e7049100f6045803382060012015c08b020500a600386e4803f001c76f806d0dc9002600f8009000e05c40b583a7000e018c189810300b2042c0978041006200d429f800501d23c4c3b287eb032a4584066401f801203040528079228500260048019000e01e47f79143059e0e44050846d0b4e0392004c00900ba002418d8007060a033400f806306260e24081810b025e01040248237006200d4002807f014609ec27f80ca803f05c40034009800e052c003801f030e0024083809f000a00c401a84ff090a3b2a00fc1230e86001a004c007060a061c06a80630626042c0978031008200d4002807f09fe03a48584007803e001c08b806f0011007600c80428013007402f803d003e001c0ae802f005200ac80e82b904e207340668033036600d406380e30062002432a8665023a371c607830b008100ce01d8032807b007c003805f007a019c017841700ee07741b4821480ef02dc05e846508ba00bc0ae917d011e0cdc1b680ad0c7201da047c095012e0382033c03d00be001c00f802f050e105c00583692006038201ec043005301bc003801f0052017c01e4041835203fa01ec02f00560ae43328dba8067332c2d4402b8116168c2e881590bbd00a6003801f00de00a40158c0b00be011c0ae802f0e8a022c22e80bd016e04dc0c8809300160a6c298402b882e00a6037801d800e007c14282630361001e019803d00de00a42318833003e0acc00e8007063a0794230802b008216dc14384450669010680e85830081001e2318833070e1184003802a8083035c0c3403d806600a4037801f019a20cc02f87450079)) (q (ReplayFast.packedGroup 5 0x3ec137806f1a5d00a6002804100a200d4042826f1f6a3ee4383800a801f041c00f80cd001a012c00383130292003c01485ed01e60c240028051006a02141378fad1c36118422d916500661b7c059805500fd00ce22d81491c820122014c00d000e055c371867d0bf62094236912d0da5003e00680070336424c0ab86e3104a160a006c007020e028462886bb001a0a040cd87ed003e055a004c0010626041c012809f0056048c002801d001e02841c88fef18a21aec082800d0012014c02787c31bca2cb404c80dd0052024c36b85d51c5e010a014c6a903324312004c09f004a041c11b800908da1ba2007c02b000a003c01a401d80f203f2007c02b06260104074800e800305c40098107000e00743718001018a449c02f81788003004c000400b976200a40cb400180de001c00e86e30336041c30585f10bda068400081e502f2002c04b80328003146c32a80008047024407986d500b100760bc810700ca01bc0118825009a00647f7801d00b704c46a24023820e01bc03280628027041c0118179008e083402d806500de004a032c00706d203843c587ed0781004e02d8179008e0834009806388a200ba009c05b02f2011c106800702ea051c230882508b2013437680191fde00747ef80a9019a36146a2833900260c3c18a81111f022a1a026c047041a001c4128045030217ec079817508c61164083803f0fda08b418483d9027a01340fb405b82f2011c10680070dc6066c0dd8179008e0834037805b0f0a05e4023820d020e00541b48175000e1b8c08781a10e0e01940f280630016008414280c280cb05e41b4804702ea041c10680070dc6043c36f814705a600fc355806d019a0084391814d16c5016e0bc8047041a001c371819b1025012602a80a880670a141154023820e0c4c019807100b602ac0808023004a083401580050082008401a804900e602041aa874f0f620224032829f019a13fc1358e851cd6378c212820b1d15008e0038023092e008438e8b5514da03bc5e640238096023c031861d00461c7405281508047040405680730e3a008c0438a70815b040402580ad072634ac3288dda815b00dc3a4874d0e9e1f643da8081086604b4042825b1481023e0208021009201cc1aa808e81570c4c083831f0156001202dc39118a2081c02d809f000e1fb202dcc510722081c02d8fef020e0e6c00280a1003201c41898093167e175436b80ad0502055a056c101004a29dc35682cf22024594021409398a20e44103805b1fde0672038c36300e202b41c88fef0126314410380070dae1b640cc8025013e0024027805320522cb2056c071019a041c0f280050626) (ReplayFast.packedGroup 4 0xa2004c0cd04e20c4c03780111fde018402d4003820e00640048171003e000c0e6800d0016017400880130c720014042807503123eca009c1e507561c0c11e906f02a5004600181cd003e00fc04d8cdd17aa2e746df80a70cb636ea006c00902e200640018107039a429400f8007013a44ac8649177008a011c0a3803f0136302c093845f19ba2f545ce86cb005e020c016400b801205c400c8003039a00a2001cad300062e92004c10702920c4c04e805d00120094091801c8013041c00c801f0012004401a4009800e00ec37581e50056040407d8de31bba00f4128845f1bbd00060838013000205241898009000e0034005800f003e0b1400880f300460f5c37185ed003500460e6800500a200fc04286511c35003e003810700da01da005c00d020e012c0038313019a003c18f800500820144138854f00221b8c36f86030d161aac005803101ce3cb43b387650faa1d6400b813b09ba0052018c7151681004608380b5001a001c18987ed00621944008816d210e0602018c0cd04e200a60378d1c802302c400880290a66127c64b815700621b5482184cb01a600e2014c067007205da007c0cd001a041c189801f001e008c0028051006a02141378e1b0022439c01f400f801e041c00f80cd001a001c18986df0d1600a40f2817d0202))) (q (q (ReplayFast.packedGroup 3 0x11ec13881cd019a02340098037055205e43a4874d004e1d3c3da8c8d01020224525400d800e01a468e8d1708b209c409a80a9019a139c68a400b807601ec04a807506da08f411883270136067a002c0090006041c31c8005006a002c00f8085039a3ecc38e81188017041c0028639001200941068123214a011c0af801d00fa002c06640098006041c80e802105060034012802b00120012006c019019a09c406f4009820e18e4012820d008e057c04a85f48007041c00180cd00120094106802b008e057c31c800500ba002c80e828304ba17d2005c02b006a010427f875d00ad00260838003019a09c4004809d00ba) (ReplayFast.packedGroup 2 0x41c00f8007005611ec1e881e50dd60024005800d013a45dc0ad831319ba38dc04d818102ca01ac3508637011a04a422f8377006e022c3a380a30b8900360018009000a079401d820d020e007c0058007001a386c70b8085062a1c745ad400d8006001401d86eb005608341e88107003e00240f2800b001a)) (q (ReplayFast.packedGroup 1 0x25c14380de800b027c1e8800e8007000400181070012001401d81e5041a001c005871d179a2d540e6831501d639cc37b8d848017000c002803b041a) (ReplayFast.packedGroup 0 0x10006027c00280cd04e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25518 : (runProg 6 (evenMask 217) (s25518,get4 s25518 0) p25518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h56 h64 h72 h76 h80 h84 h96 h103 h108 h120 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25518 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1128,(R Z4867 u72 72),Z1128,Z1128⟩,⟨Z1854,(R Z5996 u4 4),Z1854,Z1854⟩,⟨Z2626,Z6959,Z2626,Z2626⟩⟩,⟨⟨Z263,Z4130,Z263,Z263⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),Z5225,(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨(R u56 Z2044 56),Z6280,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2928 113),(R Z7258 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z508 u76 76),Z4462,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1411,Z5526,Z1411,Z1411⟩,⟨Z2247,(R Z6636 u108 108),Z2247,Z2247⟩,⟨(R Z3208 u128 128),Z7516,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z4702,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1567 29),Z5696,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6830 u4 4),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3505,Z7680,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3843,Z35,Z35⟩,⟨Z1149,Z5067,Z1149,Z1149⟩,⟨Z1924,Z6048,Z1924,Z1924⟩,⟨(R u56 Z2749 56),Z7029,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z299 u72 72),Z4183,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1327,(R Z5263 u96 96),Z1327,Z1327⟩,⟨(R u109 Z2116 109),Z6434,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2983 124),Z7315,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z556,(R Z4518 u96 96),Z556,Z556⟩,⟨(R u29 Z1469 29),Z5558,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),(R Z6736 u4 4),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7541,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4762 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5733 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6848 u4 4),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3572,Z7725,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z87,Z3885,Z87,Z87⟩,⟨Z1184,Z5120,Z1184,Z1184⟩,⟨Z1962,Z6118,Z1962,Z1962⟩,⟨(R u56 Z2796 56),Z7165,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z347 u72 72),Z4246,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1354,Z5425,Z1354,Z1354⟩,⟨Z2180,Z6496,Z2180,Z2180⟩,⟨(R u124 Z3030 124),Z7351,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),Z4555,(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨(R u93 Z1493 93),(R Z5606 u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),(R Z6770 u4 4),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3382,Z7573,Z3382,Z3382⟩⟩,⟨⟨(R u20 Z991 20),(R Z4807 u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1761,Z5778,Z1761,Z1761⟩,⟨(R u49 Z2530 49),(R (R Z6866 u4 4) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3637,Z7770,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4013 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1207 20),Z5152,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u103 Z2009 103),Z6204,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7212,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z455,Z4382,Z455,Z455⟩,⟨Z1389,Z5468,Z1389,Z1389⟩,⟨Z2211,Z6556,Z2211,Z2211⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7494 u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z714,Z4651,Z714,Z714⟩,⟨(R u29 Z1510 29),Z5646,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2363 109),(R (R Z6811 u4 4) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3451,(R Z7645 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4838 u72 72) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1820,Z5852,Z1820,Z1820⟩,⟨(R u49 Z2586 49),Z6909,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3741,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1136,(R Z4875 u72 72),Z1136,Z1136⟩,⟨Z1863,(R (R Z6003 u4 4) u108 108),Z1863,Z1863⟩,⟨(R u124 Z2668 124),Z6974,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z272,Z4138,Z272,Z272⟩,⟨Z1254,(R Z5236 u96 96),Z1254,Z1254⟩,⟨(R u56 Z2049 56),Z6370,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z2942,(R Z7272 u108 108),Z2942,Z2942⟩⟩,⟨⟨Z512,(R Z4471 u96 96),Z512,Z512⟩,⟨(R u20 Z1415 20),(R Z5535 u96 96),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u12 Z2255 12),Z6660,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3237,Z7523,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4707,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),(R Z5708 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u64 Z2452 64),(R Z6834 u4 4),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3528,Z7692,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1160,(R Z5091 u96 96),Z1160,Z1160⟩,⟨Z1940,Z6056,Z1940,Z1940⟩,⟨Z2770,(R Z7061 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R Z322 u39 39),Z4202,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1337,Z5276,Z1337,Z1337⟩,⟨Z2136,Z6454,Z2136,Z2136⟩,⟨(R u124 Z2987 124),Z7320,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4530 u96 96),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1476 29),Z5576,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),(R Z6752 u4 4),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3317,(R Z7546 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z953,(R (R Z4773 u72 72) u96 96),Z953,Z953⟩,⟨Z1723,(R Z5741 u96 96),Z1723,Z1723⟩,⟨(R u113 Z2513 113),(R Z6852 u4 4),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,Z7735,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3991 u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,Z5128,Z1193,Z1193⟩,⟨Z1968,Z6140,Z1968,Z1968⟩,⟨(R u103 Z2830 103),Z7180,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z369,Z4314,Z369,Z369⟩,⟨Z1358,Z5438,Z1358,Z1358⟩,⟨(R Z2185 u108 108),Z6512,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3034 124),Z7367,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4583,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),Z5612,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),(R Z6777 u4 4),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3393,(R Z7605 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u20 Z998 20),(R (R Z4815 u72 72) u96 96),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1786 u39 39),Z5797,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2550 113),(R Z6872 u4 4),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3645,Z7789,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4022 u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u56 Z1211 56),Z5159,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u103 Z2016 103),Z6220,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 Z2853 56),Z7229,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u12 Z472 12),Z4399,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1394,Z5475,Z1394,Z1394⟩,⟨Z2231,Z6582,Z2231,Z2231⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7503,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z747 u16 16),Z4667,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),(R Z5656 u96 96),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2383 45),(R Z6816 u4 4),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3456,(R Z7653 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z1095,(R Z4843 u72 72),Z1095,Z1095⟩,⟨Z1826,Z5868,Z1826,Z1826⟩,⟨(R u49 Z2590 49),Z6946,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1141,(R Z4889 u72 72),Z1141,Z1141⟩,⟨(R Z1869 u108 108),(R Z6010 u4 4),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2708 113),Z6979,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z290,(R Z4147 u96 96),Z290,Z290⟩,⟨(R u93 Z1287 93),Z5249,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2058 103),Z6408,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2965,Z7307,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z519 12),Z4487,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R Z5541 u96 96),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u45 Z2297 45),Z6692,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3261 u128 128),Z7527,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u20 Z894 20),Z4732,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1595 93),(R Z5715 u96 96),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z6839 u4 4),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3536,Z7702,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1172,Z5097,Z1172,Z1172⟩,⟨Z1946,Z6072,Z1946,Z1946⟩,⟨Z2780,Z7085,Z2780,Z2780⟩⟩,⟨⟨(R Z326 u39 39),(R Z4210 u96 96),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1344,Z5293,Z1344,Z1344⟩,⟨Z2156,Z6464,Z2156,Z2156⟩,⟨Z2997,Z7334,Z2997,Z2997⟩⟩,⟨⟨(R u12 Z568 12),(R Z4536 u96 96),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1485 93),Z5588,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),(R Z6759 u4 4),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3326,Z7553,Z3326,Z3326⟩⟩,⟨⟨Z980,(R Z4782 u72 72),Z980,Z980⟩,⟨Z1736,(R Z5752 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2517 113),(R Z6857 u4 4),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3615,(R Z7748 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3998 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1198,(R Z5139 u96 96),Z1198,Z1198⟩,⟨Z1973,Z6154,Z1973,Z1973⟩,⟨(R Z2835 u120 120),Z7203,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),(R Z4327 u96 96),(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨Z1369,(R Z5455 u96 96),Z1369,Z1369⟩,⟨Z2189,Z6524,Z2189,Z2189⟩,⟨Z3044,Z7384,Z3044,Z3044⟩⟩,⟨⟨(R Z692 u16 16),Z4594,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),Z5619,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),(R Z6798 u4 4),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3399,Z7634,Z3399,Z3399⟩⟩,⟨⟨(R u20 Z1007 20),(R Z4824 u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1791 u39 39),Z5806,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2554 113),Z6887,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3652,(R Z7798 u108 108),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z194,(R Z4031 u72 72),Z194,Z194⟩,⟨Z1215,Z5177,Z1215,Z1215⟩,⟨(R u103 Z2025 103),Z6252,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7234,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z491,(R Z4426 u96 96),Z491,Z491⟩,⟨Z1401,Z5489,Z1401,Z1401⟩,⟨(R Z2237 u108 108),Z6608,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7507,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z757 80),Z4672,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1553,Z5663,Z1553,Z1553⟩,⟨(R u45 Z2398 45),(R Z6821 u4 4),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3463,Z7664,Z3463,Z3463⟩⟩,⟨⟨Z1111,(R (R Z4852 u72 72) u96 96),Z1111,Z1111⟩,⟨Z1835,(R Z5976 u4 4),Z1835,Z1835⟩,⟨(R u113 Z2604 113),Z6950,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1145,(R Z4897 u72 72),Z1145,Z1145⟩,⟨(R u109 Z1906 109),(R Z6022 u4 4),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z6987,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4163,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1307,(R Z5258 u96 96),Z1307,Z1307⟩,⟨Z2083,Z6420,Z2083,Z2083⟩,⟨(R Z2972 u60 60),Z7311,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z550,Z4510,Z550,Z550⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5550,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u45 Z2303 45),(R Z6721 u4 4),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 Z3268 64),Z7533,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z927,(R (R Z4757 u72 72) u96 96),Z927,Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5720 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6843 u4 4),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,(R Z7713 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1179,Z5109,Z1179,Z1179⟩,⟨Z1951,Z6084,Z1951,Z1951⟩,⟨(R Z2784 u120 120),Z7089,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z343,Z4218,Z343,Z343⟩,⟨Z1349,Z5302,Z1349,Z1349⟩,⟨Z2170,Z6476,Z2170,Z2170⟩,⟨(R Z3023 u60 60),Z7339,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R Z4550 u96 96),(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u93 Z1489 93),(R Z5599 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R Z6765 u4 4),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,Z7569,Z3337,Z3337⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4802 u72 72) u96 96),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1755,Z5769,Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R Z6861 u4 4),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3620,(R Z7752 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4007 u72 72) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1203,(R Z5146 u96 96),Z1203,Z1203⟩,⟨(R u103 Z2004 103),Z6184,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u56 Z2844 56),Z7207,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4362,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R Z5462 u96 96),Z1383,Z1383⟩,⟨Z2203,Z6540,Z2203,Z2203⟩,⟨(R u124 Z3087 124),Z7490,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z696,Z4604,Z696,Z696⟩,⟨(R u29 Z1505 29),Z5636,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),(R Z6803 u4 4),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3434,Z7638,Z3434,Z3434⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4831 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z1809 103),Z5841,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2558 113),Z6905,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3672,(R Z7830 u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z244,(R Z4046 u72 72),Z244,Z244⟩,⟨(R u56 (R u20 Z1219 20) 56),Z5192,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨(R u103 Z2029 103),(R Z6267 u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u56 Z2863 56),Z7249,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z504,Z4434,Z504,Z504⟩,⟨Z1407,Z5508,Z1407,Z1407⟩,⟨Z2241,Z6620,Z2241,Z2241⟩,⟨Z3201,Z7512,Z3201,Z3201⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z4687,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1557 29),Z5671,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2412 109),(R Z6825 u4 4),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3495,(R Z7670 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z1119,(R (R Z4858 u72 72) u96 96),Z1119,Z1119⟩,⟨Z1847,(R Z5988 u4 4),Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z6954,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1133,(R Z4869 u72 72),Z1133,Z1133⟩,⟨Z1856,(R Z6000 u4 4),Z1856,Z1856⟩,⟨Z2628,Z6960,Z2628,Z2628⟩⟩,⟨⟨Z267,Z4131,Z267,Z267⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),Z5228,(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨Z2045,Z6284,Z2045,Z2045⟩,⟨(R u113 Z2933 113),Z7259,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z509 u76 76),Z4466,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1412,Z5530,Z1412,Z1412⟩,⟨(R u12 Z2249 12),(R Z6640 u108 108),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3209,Z7517,Z3209,Z3209⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z4703,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u29 Z1568 29),Z5700,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6831 u4 4),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3506,Z7682,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1154,Z5088,Z1154,Z1154⟩,⟨Z1934,Z6050,Z1934,Z1934⟩,⟨(R u56 Z2750 56),Z7039,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z300,Z4186,Z300,Z300⟩,⟨Z1328,(R Z5266 u96 96),Z1328,Z1328⟩,⟨(R u109 Z2121 109),Z6436,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2984 124),Z7316,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z557,(R Z4519 u96 96),Z557,Z557⟩,⟨(R u29 Z1470 29),Z5567,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),(R (R Z6741 u4 4) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u56 Z3279 56) 64),Z7542,(R u64 (R u56 Z3279 56) 64),(R u64 (R u56 Z3279 56) 64)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4766 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5736 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z6849 u4 4) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3575,Z7727,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,(R Z3979 u72 72),Z88,Z88⟩,⟨Z1187,Z5121,Z1187,Z1187⟩,⟨Z1963,Z6122,Z1963,Z1963⟩,⟨(R u103 Z2827 103),Z7174,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z356,Z4247,Z356,Z356⟩,⟨Z1355,Z5426,Z1355,Z1355⟩,⟨Z2182,Z6500,Z2182,Z2182⟩,⟨(R u124 Z3031 124),Z7353,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4556,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),(R Z5607 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),(R Z6771 u4 4),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3384,Z7575,Z3384,Z3384⟩⟩,⟨⟨(R u20 Z993 20),(R Z4811 u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1762,Z5782,Z1762,Z1762⟩,⟨(R u49 Z2531 49),(R (R Z6867 u4 4) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3639,(R Z7776 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4014 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u56 (R u20 Z1208 20) 56),Z5155,(R u56 (R u20 Z1208 20) 56),(R u56 (R u20 Z1208 20) 56)⟩,⟨(R u103 Z2010 103),Z6212,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u56 Z2850 56),Z7213,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z459,Z4383,Z459,Z459⟩,⟨Z1390,Z5471,Z1390,Z1390⟩,⟨Z2212,Z6560,Z2212,Z2212⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z7495,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨Z722,Z4652,Z722,Z722⟩,⟨(R u93 Z1531 93),Z5652,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),(R Z6812 u4 4),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3452,Z7646,Z3452,Z3452⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4839 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,Z5855,Z1821,Z1821⟩,⟨(R u49 Z2587 49),(R Z6910 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1137,(R Z4883 u72 72),Z1137,Z1137⟩,⟨(R Z1865 u108 108),(R (R Z6004 u4 4) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6975 u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z281,Z4139,Z281,Z281⟩,⟨(R u29 Z1255 29),Z5240,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2050 56),Z6372,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2946,(R Z7273 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z513 12),Z4474,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u12 Z1416 12),(R Z5536 u96 96),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u12 Z2257 12),Z6676,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3258 u128 128),(R Z7524 u108 108),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4708,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),(R Z5710 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2457 u16 16),(R Z6835 u4 4),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3530,Z7694,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3855,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1167,Z5092,Z1167,Z1167⟩,⟨Z1943,Z6062,Z1943,Z1943⟩,⟨Z2777,Z7082,Z2777,Z2777⟩⟩,⟨⟨(R Z323 u39 39),Z4203,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1341,Z5278,Z1341,Z1341⟩,⟨Z2150,Z6456,Z2150,Z2150⟩,⟨(R u124 Z2988 124),(R Z7325 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4531 u96 96),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1477 29),Z5579,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R Z6753 u4 4),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3319,(R Z7547 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z954,(R Z4775 u72 72),Z954,Z954⟩,⟨Z1733,(R Z5742 u96 96),Z1733,Z1733⟩,⟨(R u113 Z2514 113),(R Z6853 u4 4),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3595,Z7739,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3992 u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1195,Z5131,Z1195,Z1195⟩,⟨Z1969,(R Z6144 u108 108),Z1969,Z1969⟩,⟨Z2831,(R Z7181 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z4316,(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1359,Z5444,Z1359,Z1359⟩,⟨(R Z2186 u108 108),Z6514,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3035 124),(R Z7370 u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4584,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z5615,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),(R Z6793 u4 4),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3394,(R Z7616 u108 108),Z3394,Z3394⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4816 u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1787 u39 39),Z5800,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2551 113),(R Z6874 u4 4),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3647,Z7792,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4027 u72 72),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z1212 20),Z5163,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u103 Z2021 103),Z6224,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7231 u108 108),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R u12 Z475 12),Z4414,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1395,Z5476,Z1395,Z1395⟩,⟨Z2232,Z6584,Z2232,Z2232⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7504,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4668,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1535 93),(R Z5657 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),(R Z6818 u4 4),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3458,Z7655,Z3458,Z3458⟩⟩,⟨⟨Z1101,(R Z4847 u72 72),Z1101,Z1101⟩,⟨Z1829,(R Z5956 u4 4),Z1829,Z1829⟩,⟨(R u49 Z2591 49),Z6947,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1142,(R Z4892 u72 72),Z1142,Z1142⟩,⟨(R Z1870 u108 108),(R Z6012 u4 4),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2713 113),Z6982,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z291,Z4152,Z291,Z291⟩,⟨(R u93 Z1292 93),Z5251,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2061 103),Z6412,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2967 u60 60),Z7308,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u12 Z522 12),Z4491,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u20 Z1424 20),Z5542,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2299 45),(R Z6714 u4 4),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3263,Z7529,Z3263,Z3263⟩⟩,⟨⟨(R u20 Z895 20),(R Z4753 u72 72),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u64 Z1624 64),(R Z5716 u96 96),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2490 49),(R Z6840 u4 4),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3540,Z7703,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1173,Z5100,Z1173,Z1173⟩,⟨Z1947,Z6078,Z1947,Z1947⟩,⟨(R Z2781 u120 120),Z7086,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z340,(R Z4211 u96 96),Z340,Z340⟩,⟨Z1345,Z5296,Z1345,Z1345⟩,⟨Z2157,Z6470,Z2157,Z2157⟩,⟨Z2999,(R Z7336 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z569 12),(R Z4546 u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1486 93),Z5596,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R Z6760 u4 4),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3327,Z7559,Z3327,Z3327⟩⟩,⟨⟨Z981,(R Z4799 u72 72),Z981,Z981⟩,⟨Z1737,Z5754,Z1737,Z1737⟩,⟨(R u113 Z2519 113),(R Z6858 u4 4),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3616,(R Z7749 u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3999 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1199,(R Z5141 u96 96),Z1199,Z1199⟩,⟨Z1974,Z6156,Z1974,Z1974⟩,⟨(R u56 Z2841 56),Z7204,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z406,Z4334,Z406,Z406⟩,⟨Z1374,(R Z5457 u96 96),Z1374,Z1374⟩,⟨Z2197,Z6528,Z2197,Z2197⟩,⟨Z3051,Z7390,Z3051,Z3051⟩⟩,⟨⟨(R Z693 u16 16),Z4595,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),Z5620,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),(R (R Z6799 u4 4) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3427,Z7635,Z3427,Z3427⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),(R Z4826 u72 72),(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨(R u103 Z1796 103),Z5809,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2555 113),Z6890,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3654,Z7810,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4032 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 Z1216 56),Z5181,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u103 Z2026 103),Z6256,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7241 u108 108),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z492,(R Z4427 u96 96),Z492,Z492⟩,⟨Z1402,Z5493,Z1402,Z1402⟩,⟨(R Z2238 u108 108),Z6610,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3158,Z7508,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z758 80),Z4675,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1554 29),Z5666,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),(R (R Z6822 u4 4) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3464,(R Z7667 u108 108),Z3464,Z3464⟩⟩,⟨⟨Z1114,(R (R Z4853 u72 72) u96 96),Z1114,Z1114⟩,⟨(R Z1840 u4 4),(R Z5980 u4 4),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2605 113),Z6951,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1146,(R Z4903 u72 72),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6024 u4 4),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2731,(R Z6994 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R Z296 u72 72),Z4167,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1316,(R Z5259 u96 96),Z1316,Z1316⟩,⟨(R u45 Z2084 45),Z6428,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2973 124),Z7312,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z551,Z4511,Z551,Z551⟩,⟨(R u124 Z1443 124),Z5552,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2304 45),(R Z6722 u4 4),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z7537,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨Z928,(R Z4758 u72 72),Z928,Z928⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5723 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6844 u4 4),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3566,(R Z7715 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1180,Z5114,Z1180,Z1180⟩,⟨Z1953,Z6086,Z1953,Z1953⟩,⟨Z2785,Z7091,Z2785,Z2785⟩⟩,⟨⟨(R u103 Z344 103),Z4219,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1350,Z5312,Z1350,Z1350⟩,⟨Z2171,Z6478,Z2171,Z2171⟩,⟨(R u124 Z3026 124),Z7340,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),(R Z4551 u96 96),(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u93 Z1490 93),(R Z5601 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R Z6766 u4 4),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3372,Z7570,Z3372,Z3372⟩⟩,⟨⟨(R Z986 u84 84),(R Z4803 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1756,Z5772,Z1756,Z1756⟩,⟨(R u49 Z2525 49),(R (R Z6863 u4 4) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3632,Z7757,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4010 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1204,(R Z5147 u96 96),Z1204,Z1204⟩,⟨(R u103 Z2006 103),Z6186,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z7208 u108 108),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4366,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1384,(R Z5463 u96 96),Z1384,Z1384⟩,⟨Z2206,Z6548,Z2206,Z2206⟩,⟨(R u124 Z3093 124),Z7491,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4614,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1506 29),Z5637,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2360 109),(R Z6806 u4 4),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3436,Z7639,Z3436,Z3436⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4832 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1815,Z5842,Z1815,Z1815⟩,⟨Z2574,Z6906,Z2574,Z2574⟩,⟨Z3674,Z7835,Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z247,(R Z4047 u72 72),Z247,Z247⟩,⟨(R u56 (R u20 Z1220 20) 56),Z5212,(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨Z2030,Z6272,Z2030,Z2030⟩,⟨(R u49 Z2895 49),(R Z7250 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z505,Z4435,Z505,Z505⟩,⟨Z1408,Z5511,Z1408,Z1408⟩,⟨Z2243,Z6624,Z2243,Z2243⟩,⟨(R Z3205 u128 128),Z7513,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4688,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1564 29),Z5674,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6826 u4 4),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3498,(R Z7671 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z1121,(R Z4859 u72 72),Z1121,Z1121⟩,⟨Z1848,(R Z5990 u4 4),Z1848,Z1848⟩,⟨(R u113 Z2615 113),Z6955,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3737,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1134,(R Z4870 u72 72),Z1134,Z1134⟩,⟨Z1857,(R (R Z6001 u4 4) u108 108),Z1857,Z1857⟩,⟨(R u56 (R u20 Z2647 20) 56),Z6971,(R u56 (R u20 Z2647 20) 56),(R u56 (R u20 Z2647 20) 56)⟩⟩,⟨⟨Z269,Z4132,Z269,Z269⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),Z5229,(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120)⟩,⟨(R u56 Z2046 56),Z6354,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u113 Z2934 113),(R Z7265 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z510,Z4467,Z510,Z510⟩,⟨Z1413,(R Z5532 u96 96),Z1413,Z1413⟩,⟨(R u12 Z2251 12),Z6654,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3211,Z7519,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4704,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),Z5701,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2424 109),(R (R Z6832 u4 4) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3509,Z7689,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1155,Z5089,Z1155,Z1155⟩,⟨Z1936,Z6054,Z1936,Z1936⟩,⟨Z2768,Z7054,Z2768,Z2768⟩⟩,⟨⟨Z308,Z4187,Z308,Z308⟩,⟨Z1330,(R Z5267 u96 96),Z1330,Z1330⟩,⟨(R u109 Z2122 109),Z6440,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2985 124),Z7317,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z558,(R Z4526 u96 96),Z558,Z558⟩,⟨(R u29 Z1473 29),Z5570,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2315 109),(R Z6746 u4 4),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3280 64),Z7543,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4767 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5737 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6850 u4 4),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3578,Z7733,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3982 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1190,Z5125,Z1190,Z1190⟩,⟨Z1966,Z6124,Z1966,Z1966⟩,⟨Z2828,Z7176,Z2828,Z2828⟩⟩,⟨⟨Z357,Z4250,Z357,Z357⟩,⟨Z1356,(R Z5432 u96 96),Z1356,Z1356⟩,⟨(R Z2183 u108 108),Z6504,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3032 124),(R Z7355 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4564,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),Z5608,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),(R (R Z6772 u4 4) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3385,Z7582,Z3385,Z3385⟩⟩,⟨⟨(R u20 Z994 20),(R Z4812 u72 72),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1763,Z5788,Z1763,Z1763⟩,⟨(R u49 Z2532 49),(R Z6869 u4 4),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3642,(R Z7779 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4015 u72 72),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1209,Z5156,Z1209,Z1209⟩,⟨(R u103 Z2013 103),Z6214,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7215,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z465,Z4384,Z465,Z465⟩,⟨Z1391,Z5472,Z1391,Z1391⟩,⟨Z2229,Z6572,Z2229,Z2229⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z7501,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨Z724,Z4656,Z724,Z724⟩,⟨(R u93 Z1532 93),(R Z5653 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),(R Z6813 u4 4),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3454,Z7647,Z3454,Z3454⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4840 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1823,Z5856,Z1823,Z1823⟩,⟨(R u49 Z2588 49),Z6918,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1139,(R Z4887 u72 72),Z1139,Z1139⟩,⟨(R Z1866 u108 108),(R Z6006 u4 4),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2681,Z6976,Z2681,Z2681⟩⟩,⟨⟨Z282,Z4143,Z282,Z282⟩,⟨(R u93 Z1281 93),(R Z5247 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2052 u39 39),Z6382,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2953,Z7279,Z2953,Z2953⟩⟩,⟨⟨(R u12 Z516 12),Z4475,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u20 Z1418 20),(R Z5537 u96 96),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u12 Z2260 12),Z6678,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3259 u128 128),Z7525,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4730,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5711 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2470 80),(R Z6836 u4 4),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3531,(R Z7698 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3856,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1169,Z5093,Z1169,Z1169⟩,⟨Z1944,Z6068,Z1944,Z1944⟩,⟨Z2778,Z7083,Z2778,Z2778⟩⟩,⟨⟨(R Z324 u39 39),Z4206,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1342,Z5279,Z1342,Z1342⟩,⟨Z2151,Z6460,Z2151,Z2151⟩,⟨Z2991,Z7332,Z2991,Z2991⟩⟩,⟨⟨(R Z562 u76 76),(R Z4534 u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1483 29),Z5580,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),(R Z6756 u4 4),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,(R Z7548 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z962,(R Z4777 u72 72),Z962,Z962⟩,⟨Z1734,(R Z5745 u96 96),Z1734,Z1734⟩,⟨(R u113 Z2515 113),(R Z6854 u4 4),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3613,(R Z7741 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3994 u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1196,Z5132,Z1196,Z1196⟩,⟨Z1971,Z6150,Z1971,Z1971⟩,⟨(R u103 Z2832 103),Z7182,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z377 u16 16),Z4318,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1360,Z5452,Z1360,Z1360⟩,⟨Z2187,Z6516,Z2187,Z2187⟩,⟨Z3038,(R Z7378 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4587,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),Z5616,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2337 45),(R Z6794 u4 4),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3395,Z7625,Z3395,Z3395⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4817 u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1788 u39 39),Z5801,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2552 113),(R Z6876 u4 4),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3649,Z7794,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4028 u72 72),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1213 20),Z5164,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u103 Z2022 103),Z6244,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7232,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z476,Z4415,Z476,Z476⟩,⟨Z1396,Z5479,Z1396,Z1396⟩,⟨Z2235,Z6588,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7505 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z755 80),Z4670,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1536 93),(R Z5658 u96 96),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2394 45),(R Z6819 u4 4),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3460,Z7657,Z3460,Z3460⟩⟩,⟨⟨Z1107,(R (R Z4849 u72 72) u96 96),Z1107,Z1107⟩,⟨Z1830,(R Z5964 u4 4),Z1830,Z1830⟩,⟨(R u113 Z2602 113),Z6948,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1143,(R Z4893 u72 72),Z1143,Z1143⟩,⟨Z1871,(R Z6016 u4 4),Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z6984,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z293,Z4155,Z293,Z293⟩,⟨(R u93 Z1293 93),Z5256,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,Z6416,Z2067,Z2067⟩,⟨(R Z2969 u60 60),Z7309,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z531,Z4506,Z531,Z531⟩,⟨(R u12 Z1425 12),Z5544,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2300 45),(R Z6715 u4 4),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z7531,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨Z908,(R Z4755 u72 72),Z908,Z908⟩,⟨(R Z1627 u16 16),(R Z5718 u96 96),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2492 49),(R (R Z6841 u4 4) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3542,Z7707,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1175,Z5101,Z1175,Z1175⟩,⟨Z1948,Z6080,Z1948,Z1948⟩,⟨(R Z2782 u120 120),Z7087,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4215,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1347,Z5297,Z1347,Z1347⟩,⟨Z2158,Z6472,Z2158,Z2158⟩,⟨Z3018,Z7337,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z575 12),(R Z4547 u96 96),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1487 93),Z5597,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),(R Z6761 u4 4),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,Z7567,Z3333,Z3333⟩⟩,⟨⟨(R Z983 u84 84),(R Z4800 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1749,Z5759,Z1749,Z1749⟩,⟨(R u113 Z2521 113),(R Z6859 u4 4),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3617,(R Z7750 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4003 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1200,(R Z5142 u96 96),Z1200,Z1200⟩,⟨Z1975,Z6171,Z1975,Z1975⟩,⟨(R u64 (R u56 Z2842 56) 64),Z7205,(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4335,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,(R Z5458 u96 96),Z1380,Z1380⟩,⟨Z2198,Z6536,Z2198,Z2198⟩,⟨(R u124 Z3080 124),Z7395,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4599,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),Z5624,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),(R Z6800 u4 4),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3432,(R Z7636 u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),(R (R Z4827 u72 72) u96 96),(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨Z1799,Z5810,Z1799,Z1799⟩,⟨(R u113 Z2556 113),Z6901,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3656,(R Z7821 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4042 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 Z1217 56),Z5182,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u103 Z2027 103),Z6264,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u56 Z2859 56),Z7244,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z502,Z4430,Z502,Z502⟩,⟨Z1404,Z5501,Z1404,Z1404⟩,⟨(R Z2239 u108 108),Z6612,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 Z3169 64),Z7509,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z776,Z4676,Z776,Z776⟩,⟨(R u29 Z1555 29),Z5667,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6823 u4 4),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3465,(R Z7668 u108 108),Z3465,Z3465⟩⟩,⟨⟨Z1117,(R (R Z4854 u72 72) u96 96),Z1117,Z1117⟩,⟨(R Z1843 u4 4),(R Z5982 u4 4),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2612 113),(R Z6952 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1147,Z5058,Z1147,Z1147⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6030,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2734,(R Z7009 u108 108),Z2734,Z2734⟩⟩,⟨⟨(R Z297 u72 72),Z4171,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1322,(R Z5261 u96 96),Z1322,Z1322⟩,⟨(R u109 Z2110 109),Z6430,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2975 124),(R Z7313 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z554,(R Z4515 u96 96),Z554,Z554⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),Z5553,(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u45 Z2306 45),(R (R Z6724 u4 4) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R Z7539 u108 108),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨Z929,(R Z4759 u72 72),Z929,Z929⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5724 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6845 u4 4),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3568,(R Z7716 u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1181,(R Z5116 u96 96),Z1181,Z1181⟩,⟨Z1956,Z6114,Z1956,Z1956⟩,⟨(R Z2786 u120 120),Z7092,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u103 Z345 103),Z4231,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1352,(R Z5420 u96 96),Z1352,Z1352⟩,⟨Z2172,Z6480,Z2172,Z2172⟩,⟨(R u124 Z3028 124),Z7344,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4552 u96 96),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1491 93),(R Z5602 u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R Z6767 u4 4),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3373,(R Z7571 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z988,(R Z4804 u72 72),Z988,Z988⟩,⟨Z1759,Z5773,Z1759,Z1759⟩,⟨(R u49 Z2528 49),(R (R Z6864 u4 4) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3633,Z7761,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4011 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u56 Z1205 56),Z5150,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u103 Z2007 103),Z6188,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u56 Z2846 56),Z7209,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4378 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1385,Z5464,Z1385,Z1385⟩,⟨Z2209,Z6550,Z2209,Z2209⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),Z7492,(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u80 Z709 80),Z4615,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1507 29),Z5642,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2361 109),(R Z6807 u4 4),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3437,Z7640,Z3437,Z3437⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4836 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,Z5845,Z1818,Z1818⟩,⟨(R u49 Z2578 49),Z6907,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3675,Z7844,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z261,Z4122,Z261,Z261⟩,⟨(R u56 Z1221 56),Z5215,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u56 Z2042 56),Z6274,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2921 113),Z7251,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4442,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1409,Z5515,Z1409,Z1409⟩,⟨Z2244,(R Z6632 u108 108),Z2244,Z2244⟩,⟨(R Z3206 u128 128),Z7514,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u96 96),Z4690,(R (R u80 (R Z826 u76 76) 80) u96 96),(R (R u80 (R Z826 u76 76) 80) u96 96)⟩,⟨(R u29 Z1565 29),Z5678,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2420 109),(R Z6827 u4 4),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3500,Z7673,Z3500,Z3500⟩⟩,⟨⟨Z1124,(R Z4863 u72 72),Z1124,Z1124⟩,⟨Z1850,(R Z5992 u4 4),Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z6956,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3738,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1135,(R Z4874 u72 72),Z1135,Z1135⟩,⟨Z1860,(R (R Z6002 u4 4) u108 108),Z1860,Z1860⟩,⟨(R u124 Z2662 124),Z6972,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z270,Z4135,Z270,Z270⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),Z5235,(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2048,Z6356,Z2048,Z2048⟩,⟨(R u113 Z2939 113),Z7267,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4470 u96 96),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1414,(R Z5533 u96 96),Z1414,Z1414⟩,⟨Z2253,Z6656,Z2253,Z2253⟩,⟨(R u64 Z3216 64),Z7522,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4706,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5707,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,(R Z6833 u4 4),Z2435,Z2435⟩,⟨Z3510,(R Z7690 u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3852,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1158,Z5090,Z1158,Z1158⟩,⟨Z1937,Z6055,Z1937,Z1937⟩,⟨Z2769,Z7056,Z2769,Z2769⟩⟩,⟨⟨Z321,Z4199,Z321,Z321⟩,⟨Z1336,Z5275,Z1336,Z1336⟩,⟨Z2133,Z6452,Z2133,Z2133⟩,⟨(R u124 Z2986 124),Z7318,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4527 u96 96),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1474 29),Z5575,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2316 109),(R Z6748 u4 4),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z7544,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨(R u20 Z941 20),(R Z4772 u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1712,(R Z5738 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2512 113),(R Z6851 u4 4),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,(R Z7734 u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3990 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1192,Z5126,Z1192,Z1192⟩,⟨Z1967,Z6136,Z1967,Z1967⟩,⟨(R u103 Z2829 103),Z7177,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z363,Z4251,Z363,Z363⟩,⟨Z1357,Z5433,Z1357,Z1357⟩,⟨(R Z2184 u108 108),(R Z6508 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3033 124),Z7360,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4567,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z5610,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2334 45),(R Z6774 u4 4),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3392,(R Z7598 u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u20 Z996 20),(R Z4813 u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1765,Z5796,Z1765,Z1765⟩,⟨(R u113 Z2549 113),(R Z6870 u4 4),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3644,Z7785,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4016 u72 72),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u56 Z1210 56),Z5158,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u103 Z2015 103),Z6216,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u56 Z2852 56),Z7227,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u12 Z471 12),Z4387,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1393,Z5474,Z1393,Z1393⟩,⟨Z2230,Z6580,Z2230,Z2230⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7502,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z745 u16 16),Z4666,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1533 93),(R Z5654 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,(R Z6815 u4 4),Z2382,Z2382⟩,⟨Z3455,Z7648,Z3455,Z3455⟩⟩,⟨⟨Z1091,(R Z4842 u72 72),Z1091,Z1091⟩,⟨Z1824,Z5862,Z1824,Z1824⟩,⟨(R u49 Z2589 49),Z6920,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1140,(R Z4888 u72 72),Z1140,Z1140⟩,⟨(R Z1868 u108 108),(R Z6008 u4 4),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2682 49),Z6977,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z283,(R Z4146 u96 96),Z283,Z283⟩,⟨(R u93 Z1286 93),Z5248,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2057 103),Z6402,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2964,Z7285,Z2964,Z2964⟩⟩,⟨⟨(R u12 Z518 12),Z4479,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1419 12),(R Z5540 u96 96),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R Z2263 u60 60),Z6680,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3260 u128 128),Z7526,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4731,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),(R Z5712 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2476 80),(R Z6837 u4 4),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3533,Z7700,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1171,Z5096,Z1171,Z1171⟩,⟨Z1945,Z6070,Z1945,Z1945⟩,⟨Z2779,Z7084,Z2779,Z2779⟩⟩,⟨⟨(R Z325 u39 39),Z4207,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1343,Z5283,Z1343,Z1343⟩,⟨Z2152,Z6462,Z2152,Z2152⟩,⟨Z2992,Z7333,Z2992,Z2992⟩⟩,⟨⟨(R Z563 u76 76),(R Z4535 u96 96),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1484 93),(R Z5587 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),(R (R Z6757 u4 4) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,(R Z7550 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z979,(R Z4778 u72 72),Z979,Z979⟩,⟨Z1735,(R Z5746 u96 96),Z1735,Z1735⟩,⟨(R u113 Z2516 113),(R (R Z6856 u4 4) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3614,Z7742,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3995 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1197,(R Z5138 u96 96),Z1197,Z1197⟩,⟨Z1972,Z6152,Z1972,Z1972⟩,⟨(R u103 Z2833 103),Z7202,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R Z4326 u96 96),(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨Z1362,(R Z5454 u96 96),Z1362,Z1362⟩,⟨(R Z2188 u108 108),Z6520,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3043,(R Z7380 u108 108),Z3043,Z3043⟩⟩,⟨⟨Z671,Z4588,Z671,Z671⟩,⟨Z1500,Z5618,Z1500,Z1500⟩,⟨(R u45 Z2338 45),(R Z6795 u4 4),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3397,Z7633,Z3397,Z3397⟩⟩,⟨⟨(R u20 Z1004 20),(R Z4820 u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1789,Z5805,Z1789,Z1789⟩,⟨(R u113 Z2553 113),(R Z6878 u4 4),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3651,(R Z7797 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4030 u72 72),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u56 (R u20 Z1214 20) 56),Z5176,(R u56 (R u20 Z1214 20) 56),(R u56 (R u20 Z1214 20) 56)⟩,⟨(R u103 Z2024 103),Z6248,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u56 Z2856 56),Z7233,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z478,Z4422,Z478,Z478⟩,⟨Z1400,Z5480,Z1400,Z1400⟩,⟨(R Z2236 u108 108),(R Z6604 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7506,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z756 80),Z4671,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1552 u96 96),(R Z5661 u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2395 45),(R Z6820 u4 4),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3462,(R Z7660 u108 108),Z3462,Z3462⟩⟩,⟨⟨Z1108,(R (R Z4850 u72 72) u96 96),Z1108,Z1108⟩,⟨Z1832,(R Z5968 u4 4),Z1832,Z1832⟩,⟨(R u113 Z2603 113),Z6949,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1144,(R Z4896 u72 72),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6020 u4 4),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2719 113),(R Z6985 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4156,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1304,Z5257,Z1304,Z1304⟩,⟨(R (R Z2082 u72 72) u120 120),Z6418,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2970 u60 60),Z7310,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z538,Z4507,Z538,Z538⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5549,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u45 Z2302 45),(R Z6720 u4 4),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3267 64),(R Z7532 u108 108),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z926,(R Z4756 u72 72),Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5719 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2498 49),(R Z6842 u4 4),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3563,Z7709,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1178,(R Z5104 u96 96),Z1178,Z1178⟩,⟨Z1950,Z6082,Z1950,Z1950⟩,⟨(R Z2783 u120 120),(R Z7088 u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 Z342 103),Z4216,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1348,Z5301,Z1348,Z1348⟩,⟨Z2159,Z6474,Z2159,Z2159⟩,⟨(R Z3020 u60 60),Z7338,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4548 u96 96),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1488 93),(R Z5598 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),(R Z6762 u4 4),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,Z7568,Z3335,Z3335⟩⟩,⟨⟨(R Z984 u84 84),(R Z4801 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1752,Z5760,Z1752,Z1752⟩,⟨Z2522,(R Z6860 u4 4),Z2522,Z2522⟩,⟨Z3618,(R Z7751 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4006 u72 72) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1201,(R Z5143 u96 96),Z1201,Z1201⟩,⟨Z1976,Z6172,Z1976,Z1976⟩,⟨(R u56 Z2843 56),Z7206,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z434 65),Z4336,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R Z5459 u96 96),Z1381,Z1381⟩,⟨Z2199,Z6538,Z2199,Z2199⟩,⟨(R u124 Z3082 124),Z7489,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4600,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),Z5633,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2358 109),(R Z6801 u4 4),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3433,Z7637,Z3433,Z3433⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4829 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1808 103),Z5816,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2557 113),Z6903,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3671,(R Z7825 u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4043 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1218 20),Z5186,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u103 Z2028 103),(R Z6266 u108 108),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7248,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z503,Z4431,Z503,Z503⟩,⟨Z1406,Z5502,Z1406,Z1406⟩,⟨(R Z2240 u108 108),Z6616,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3183,Z7510,Z3183,Z3183⟩⟩,⟨⟨(R u80 Z807 80),Z4686,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1556 29),Z5670,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),(R Z6824 u4 4),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3467,(R Z7669 u108 108),Z3467,Z3467⟩⟩,⟨⟨Z1118,(R (R Z4857 u72 72) u96 96),Z1118,Z1118⟩,⟨Z1845,(R Z5984 u4 4),Z1845,Z1845⟩,⟨(R u113 Z2613 113),Z6953,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1148,Z5066,Z1148,Z1148⟩,⟨(R u109 Z1917 109),Z6046,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2748 56),(R Z7017 u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z298,Z4182,Z298,Z298⟩,⟨Z1323,(R Z5262 u96 96),Z1323,Z1323⟩,⟨(R u109 Z2115 109),Z6432,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2976 124),Z7314,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z555,(R Z4516 u96 96),Z555,Z555⟩,⟨(R u29 Z1468 29),Z5557,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2312 45),(R Z6729 u4 4),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3274 64),Z7540,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4761 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5732 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6846 u4 4),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3569,Z7724,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1183,Z5117,Z1183,Z1183⟩,⟨Z1957,Z6116,Z1957,Z1957⟩,⟨Z2787,Z7093,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z346 103),Z4235,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1353,Z5421,Z1353,Z1353⟩,⟨Z2179,Z6484,Z2179,Z2179⟩,⟨(R u124 Z3029 124),(R Z7346 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),Z4554,(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u93 Z1492 93),(R Z5603 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,(R Z6768 u4 4),Z2329,Z2329⟩,⟨Z3375,Z7572,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z990 20),(R Z4806 u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1760,Z5777,Z1760,Z1760⟩,⟨(R u49 Z2529 49),(R (R Z6865 u4 4) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3635,(R Z7769 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4012 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1206 20),Z5151,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2008 103),Z6192,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u56 Z2847 56),Z7210,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4379 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1388,Z5467,Z1388,Z1388⟩,⟨Z2210,Z6552,Z2210,Z2210⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),Z7493,(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u80 Z712 80),Z4619,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1508 29),Z5645,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2362 109),(R Z6809 u4 4),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3439,Z7644,Z3439,Z3439⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4837 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,Z5846,Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z6908,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3679,Z7846,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z262,Z4123,Z262,Z262⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z5216,(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z2043,Z6276,Z2043,Z2043⟩,⟨(R u113 Z2927 113),Z7257,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4446,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1410,Z5522,Z1410,Z1410⟩,⟨(R u12 Z2246 12),(R Z6634 u108 108),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3207 u128 128),(R Z7515 u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),Z4691,(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u29 Z1566 29),Z5691,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),(R Z6829 u4 4),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3501,Z7675,Z3501,Z3501⟩⟩,⟨⟨Z1125,(R Z4866 u72 72),Z1125,Z1125⟩,⟨Z1851,(R Z5994 u4 4),Z1851,Z1851⟩,⟨(R u113 Z2617 113),Z6957,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25518 ok25518)
