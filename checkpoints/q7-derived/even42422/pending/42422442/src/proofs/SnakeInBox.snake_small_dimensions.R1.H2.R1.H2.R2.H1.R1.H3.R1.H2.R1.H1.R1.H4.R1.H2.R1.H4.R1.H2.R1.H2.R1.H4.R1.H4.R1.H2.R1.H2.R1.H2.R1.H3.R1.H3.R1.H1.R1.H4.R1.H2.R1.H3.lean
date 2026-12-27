import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s30912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 3825524773) (lf 7379409277394614468624) (lf 3825524773) (lf 3825524773)) (node (lf 48933703852101) (lf 7379562419573154644020) (lf 48933703852101) (lf 48933703852101)) (node (lf 1621353597059760200) (lf 7674728314962298044424) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 900799099506311300) (lf 107212987154456) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071961176664227982) (lf 1144001175226662936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1843409) (lf 972862740790706184) (lf 1843409) (lf 1843409)) (node (lf 16577880275) (lf 108861718052886) (lf 16577880275) (lf 16577880275))) (node (node (lf 5435957261) (lf 819741998096760862) (lf 5435957261) (lf 5435957261)) (node (lf 7010591510958326464662) (lf 1080959578549895196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972287513) (lf 16845930564) (lf 48933972287513) (lf 48933972287513)) (node (lf 208914457788476) (lf 17181884534) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 48932092846089) (lf 131953610481718) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362592287) (lf 9371846796239801221150) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942032) (lf 1130531062973005892) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424565))) (node (node (node (lf 1335435) (lf 3187075) (lf 1335435) (lf 1335435)) (node (lf 860217) (lf 8264925050528321617936) (lf 860217) (lf 860217)) (node (lf 114912455614601) (lf 8265006136212335362102) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177963) (lf 1153055654153191432) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887652990688889487364) (lf 109964249595928) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12148170899) (lf 131953072652312) (lf 12148170899) (lf 12148170899)) (node (lf 123709085524113) (lf 891797947766325260) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 107763145932836) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 1144021518340046878) (lf 14161191059) (lf 14161191059)) (node (lf 4362543129) (lf 1080969474154692636) (lf 4362543129) (lf 4362543129)) (node (lf 2056415) (lf 16846340214) (lf 2056415) (lf 2056415)) (node (lf 17249067201) (lf 8560118003799113007142) (lf 17249067201) (lf 17249067201))) (node (node (lf 103914386137229) (lf 954873083104755784) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325167) (lf 7084369473998944649260) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 1108004263508508699) (lf 1990887) (lf 1990887)) (lf 3178821))) (node (node (node (lf 13221568645) (lf 79169333690384) (lf 13221568645) (lf 13221568645)) (node (lf 7315234829) (lf 1080969473349386256) (lf 7315234829) (lf 7315234829)) (node (lf 8560262142083443753096) (lf 9371900858127027437632) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 140203907735783) (lf 114358739402766) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11611119757) (lf 878288799225069596) (lf 11611119757) (lf 11611119757)) (node (lf 101716973740197) (lf 954868679756480536) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 1130534357884059662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249001717) (lf 108863999754296) (lf 17249001717) (lf 17249001717))) (node (node (lf 117110136283283) (lf 1144021519279570988) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 7379472335485979164702) (lf 1564851) (lf 1564851)) (node (lf 14832803997) (lf 1107975678689460260) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 1153030369411907652) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140077751713934) (lf 131956429054048) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 9371954890327439704108) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 5534689829625983565832) (lf 7852564517) (lf 7852564517)) (lf 3211601))) (node (node (node (lf 11208302727) (lf 900799095143686160) (lf 11208302727) (lf 11208302727)) (node (lf 7449468971) (lf 819740897712504856) (lf 7449468971) (lf 7449468971)) (node (lf 16040845521) (lf 1130481580922486792) (lf 16040845521) (lf 16040845521)) (node (lf 132507192107217) (lf 17181081620) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10671480971) (lf 1008892084880957468) (lf 10671480971) (lf 10671480971)) (node (lf 65424767508503) (lf 6715326497336932417564) (lf 65424767508503) (lf 65424767508503)) (node (lf 5973270551) (lf 1130494776001740822) (lf 5973270551) (lf 5973270551)) (node (lf 17248886969) (lf 17181491270) (lf 17248886969) (lf 17248886969))) (node (node (lf 100615985488019) (lf 954862087988478004) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 1080962877219045406) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517712) (lf 1130538757541249062) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375389) (lf 1153040265822011472) (lf 3375389) (lf 3375389))) (node (node (lf 1026915284114751620) (lf 1008885487810838544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736542807803314182) (lf 1080969475362652206) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986864231) (lf 118756383326216) (lf 7986864231) (lf 7986864231)) (lf 3375457)))) (node (node (node (node (lf 286727) (lf 3309933) (lf 286727) (lf 286727)) (node (lf 319497) (lf 9371657637358869921808) (lf 319497) (lf 319497)) (node (lf 48933166948361) (lf 9371810779537410097204) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241481) (lf 7674737322161552801800) (lf 15638241481) (lf 15638241481))) (node (node (lf 109960827576452) (lf 107214061027352) (lf 109960827576452) (lf 109960827576452)) (node (lf 532527) (lf 864785690750451736) (lf 532527) (lf 532527)) (node (lf 16174948553) (lf 1130533257969762312) (lf 16174948553) (lf 16174948553)) (node (lf 7852564565) (lf 135249997512726) (lf 7852564565) (lf 7852564565))) (node (node (lf 114908697059469) (lf 878307491057238046) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651826838) (lf 7379508363183486566428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368585) (lf 13959913552) (lf 14564368585) (lf 14564368585)) (node (lf 69826975227967) (lf 8781397866791225835556) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10330573028832560988168) (lf 900825489529700416) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8523341879) (lf 9371954882630858309662) (lf 8523341879) (lf 8523341879)) (node (lf 876645) (lf 140754334285892) (lf 876645) (lf 876645)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 7379508356586416799760) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906181) (lf 1080973873946099766) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057823917) (lf 101164465455116) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95118293049483) (lf 123156241842200) (lf 95118293049483) (lf 95118293049483)) (node (lf 16308920467) (lf 900818886352863256) (lf 16308920467) (lf 16308920467)) (node (lf 696403) (lf 1130531059214909452) (lf 696403) (lf 696403)) (node (lf 69826975162423) (lf 127554355527716) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1220629) (lf 819749701120606252) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 1080973872201269276) (lf 12953526453) (lf 12953526453)) (node (lf 1126021967398977690) (lf 747687708499165220) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 17248952545) (lf 8560262118987189125158) (lf 17248952545) (lf 17248952545))) (node (node (lf 990895282651873420) (lf 131954817695811) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047702584) (lf 7822284272944942678060) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 1130533264412213352) (lf 1925315) (lf 1925315)) (lf 3293509))) (node (node (node (lf 11074183301) (lf 734173610343907344) (lf 11074183301) (lf 11074183301)) (node (lf 103915460010125) (lf 1080973871395962896) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906513037) (lf 8265096218100487585864) (lf 15906513037) (lf 15906513037)) (node (lf 140203907735727) (lf 7231862345302922264590) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 25840603766799) (lf 810737553593761820) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 954873077803057176) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237781) (lf 1130504671472320532) (lf 121510599237781) (lf 121510599237781)) (node (lf 17249001689) (lf 135252279214136) (lf 17249001689) (lf 17249001689))) (node (node (lf 117110136283269) (lf 878307492130979886) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466539) (lf 9371720695450234617886) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 828753601303609382) (lf 8523620447) (lf 8523620447)) (node (lf 3195149) (lf 8560262135479863541828) (lf 3195149) (lf 3195149))) (node (node (lf 417827) (lf 139654083887139) (lf 417827) (lf 417827)) (node (lf 11953940565910847266882) (lf 8264952088618760306734) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15638241477) (lf 7674512142180183867400) (lf 15638241477) (lf 15638241477)) (lf 3424597))) (node (node (node (lf 13355835527) (lf 1008885487810928656) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810447) (lf 1008892084880637976) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040845455) (lf 16845438984) (lf 16040845455) (lf 16040845455)) (node (lf 141303419347177) (lf 7674674278363839266836) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745222791) (lf 131951864864796) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 8264852999531353325596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856315781190) (lf 1044920335768289302) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 1153056760913526968) (lf 17181573200) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 100066162565266) (lf 131953476263988) (lf 100066162565266) (lf 100066162565266)) (node (lf 499757) (lf 7822239229252087496734) (lf 499757) (lf 499757)) (node (lf 1585320401457315920) (lf 882806692436803640) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522845)) (node (node (lf 3691372583) (lf 6420169578360718196752) (lf 3691372583) (lf 3691372583)) (node (lf 1035937878814244998) (lf 1080973873409228846) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 17180983304) (lf 16040927463) (lf 16040927463)) (lf 3490145)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 7046750217) (lf 7379472327789397770256) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874249) (lf 8265096207105371308084) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960523) (lf 7969930263337716285448) (lf 7449960523) (lf 7449960523))) (node (node (lf 9597722763) (lf 100060054863896) (lf 9597722763) (lf 9597722763)) (node (lf 368657) (lf 131952938418200) (lf 368657) (lf 368657)) (node (lf 16174948497) (lf 1130538755527983112) (lf 16174948497) (lf 16174948497)) (node (lf 16443662549) (lf 1153011674626949142) (lf 16443662549) (lf 16443662549))) (node (node (lf 936828446616682632) (lf 1008895937332641822) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825655861) (lf 7084369465202851627036) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 16846094424) (lf 761939) (lf 761939)) (node (lf 14093884494345342271550) (lf 8781532974780047196196) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1286299) (lf 1008911876090257472) (lf 1286299) (lf 1286299)) (node (lf 12953575607) (lf 7084333445201925619756) (lf 12953575607) (lf 12953575607)) (node (lf 876611) (lf 1130534361642156102) (lf 876611) (lf 876611)) (lf 3522875))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 11745452171) (lf 9371756716550672252944) (lf 11745452171) (lf 11745452171)) (node (lf 119311039013001) (lf 9371954895824997842998) (lf 119311039013001) (lf 119311039013001)) (node (lf 1957999) (lf 7231862344203410636812) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 16107462680) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987412501) (lf 1144013269854748696) (lf 64324987412501) (lf 64324987412501)) (node (lf 1089987672217763986) (lf 16845488142) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 17114783987) (lf 135250937036836) (lf 17114783987) (lf 17114783987))) (node (node (lf 29139004497941) (lf 900827139401121836) (lf 29139004497941) (lf 29139004497941)) (node (lf 516147) (lf 9371900838335818137628) (lf 516147) (lf 516147)) (node (lf 6510321693) (lf 1130511269615927332) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 1153030368606601272) (lf 3162371) (lf 3162371))) (node (node (lf 10551960965571011592206) (lf 1008922875703066708) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1153027620231151800) (lf 7822320301741961707564) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 140754334580840) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227975))) (node (node (node (lf 1006706695) (lf 783715955024183312) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763674276) (lf 9371900831738748370960) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15906611341) (lf 9371954905720602493000) (lf 15906611341) (lf 15906611341)) (node (lf 16040943791) (lf 6789077440436839301140) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 878301993364799516) (lf 9731956875) (lf 9731956875)) (node (lf 134702322458773) (lf 1008922871206674456) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 1130522263658627092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577667257) (lf 118760409858116) (lf 16577667257) (lf 16577667257))) (node (node (lf 954862087049461892) (lf 1008913530592428078) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056363) (lf 7379481342685233922078) (lf 2056363) (lf 2056363)) (node (lf 8523603999) (lf 1130517866820010022) (lf 8523603999) (lf 8523603999)) (node (lf 3211535) (lf 1153035867104346182) (lf 3211535) (lf 3211535))) (node (node (lf 1466531) (lf 711647907975200784) (lf 1466531) (lf 1466531)) (node (lf 14295834821) (lf 7379517380278345973806) (lf 14295834821) (lf 14295834821)) (node (lf 16443547845) (lf 7969669054559328321544) (lf 16443547845) (lf 16443547845)) (lf 3424599))) (node (node (node (lf 1122313) (lf 131952335257616) (lf 1122313) (lf 1122313)) (node (lf 105015105872015) (lf 783713199668314136) (lf 105015105872015) (lf 105015105872015)) (node (lf 130856783577230) (lf 1130494775062216712) (lf 130856783577230) (lf 130856783577230)) (node (lf 9445818464107210014928) (lf 7674728321559367811092) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9346855575561) (lf 774708756708950046) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015777091751) (lf 8264916049926136627228) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288981) (lf 1130538756467507222) (lf 6510288981) (lf 6510288981)) (node (lf 1153055660596461752) (lf 135254426697816) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 13745439023113) (lf 864791194952532022) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559197) (lf 7379562407478526738462) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490641) (lf 1044936279022436408) (lf 141302345490641) (lf 141302345490641)) (lf 3490079)) (node (node (lf 127005875364007) (lf 7822122127965194256400) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 1080987067548958766) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 1153011673687425032) (lf 16577847527) (lf 16577847527)) (lf 3195235)))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 1204359) (lf 1204359)) (node (lf 3825508361) (lf 6641611572038928285712) (lf 3825508361) (lf 3825508361)) (node (lf 128106595147973) (lf 9371954894725486215220) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 1153040260990173192) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 105557613084696) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 864786790262095896) (lf 3691421747) (lf 3691421747)) (node (lf 16175079633) (lf 10403020812) (lf 16175079633) (lf 16175079633)) (node (lf 16443547829) (lf 1153035863883120662) (lf 16443547829) (lf 16443547829))) (node (node (lf 114358941221000) (lf 131951999082526) (lf 114358941221000) (lf 114358941221000)) (node (lf 3825655833) (lf 9371765730346996776988) (lf 3825655833) (lf 3825655833)) (node (lf 1810643) (lf 15973179502) (lf 1810643) (lf 1810643)) (node (lf 9445881521099197104318) (lf 1153040262869221412) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1286173) (lf 131954483134528) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 7084360466799689891884) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 1044953871208480856) (lf 1990885) (lf 1990885)) (lf 3440961))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 7315234859) (lf 9371765723749927010320) (lf 7315234859) (lf 7315234859)) (node (lf 7969930299079227113608) (lf 1080973874617188416) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1648378493627318318) (lf 82472901722126) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 11611021453) (lf 139646432993304) (lf 11611021453) (lf 11611021453)) (node (lf 64324987297813) (lf 1008906378532012056) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610133) (lf 1044920335231418382) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781943) (lf 118758396592166) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 1008913530458210348) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548467) (lf 6420241643651337650206) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 1044925283906158628) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 1153055657374416952) (lf 3318163) (lf 3318163))) (node (node (lf 855771350710796430) (lf 131955624009812) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 8265096202707324796972) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 76974940848136) (lf 7047258181) (lf 7047258181)) (lf 3195211))) (node (node (node (lf 4764852231) (lf 878301992559493136) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763625100) (lf 711654505045000216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 129757137731724) (lf 1144046260975550548) (lf 129757137731724) (lf 129757137731724)) (node (lf 17114718383) (lf 114359142055956) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938927759) (lf 900827138327379996) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002839869819446395028) (lf 1144037459110920216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 10403102742) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443580633) (lf 114362497499206) (lf 16443580633) (lf 16443580633))) (node (node (lf 30238650343447) (lf 819754099167117364) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362575925) (lf 9371729702649489375262) (lf 4362575925) (lf 4362575925)) (node (lf 2089183) (lf 1130531060959739942) (lf 2089183) (lf 2089183)) (node (lf 3375385) (lf 1153051260267364422) (lf 3375385) (lf 3375385))) (node (node (lf 99517413499013) (lf 819734300642705424) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369674949) (lf 9371765740242601426990) (lf 15369674949) (lf 15369674949)) (node (lf 7449944167) (lf 101164197019656) (lf 7449944167) (lf 7449944167)) (lf 3391835))) (node (node (node (lf 4899151881) (lf 89620666875928) (lf 4899151881) (lf 4899151881)) (node (lf 855780147877691534) (lf 900806791724777496) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 184723389874192) (lf 1130511267736879112) (lf 184723389874192) (lf 184723389874192)) (node (lf 1153054011731804368) (lf 9003056024455457079316) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 44531361898505) (lf 810737553727979550) (lf 44531361898505) (lf 44531361898505)) (node (lf 100617327796375) (lf 7084333436405832597532) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288921) (lf 16845684774) (lf 6510288921) (lf 6510288921)) (node (lf 7852630109) (lf 135255768875116) (lf 7852630109) (lf 7852630109))) (node (node (lf 48932092846103) (lf 954863187500105782) (lf 48932092846103) (lf 48932092846103)) (node (lf 864795044384964764) (lf 9371810767442782191646) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345441489) (lf 891820488761327684) (lf 141302345441489) (lf 141302345441489)) (lf 3326247)) (node (node (lf 1035923583015338118) (lf 6420178585559972954128) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 7822239241346715402292) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 1153012773199069192) (lf 16577781927) (lf 16577781927)) (lf 3342691))))) (node (node (node (node (node (lf 90117) (lf 3178861) (lf 90117) (lf 90117)) (node (lf 2617548809) (lf 7822131135164449013776) (lf 2617548809) (lf 2617548809)) (node (lf 57729796874309) (lf 7822284277342989189172) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145191) (lf 7969876220142187741192) (lf 16175145191) (lf 16175145191))) (node (node (lf 900799099506311300) (lf 94568939094040) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 385069) (lf 783720896249823256) (lf 385069) (lf 385069)) (node (lf 1974481) (lf 1130522262853320712) (lf 1974481) (lf 1974481)) (node (lf 16577880243) (lf 114359276273686) (lf 16577880243) (lf 16577880243))) (node (node (lf 5435957257) (lf 878301993499017246) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 9371729701549977747484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287234073) (lf 13288128539) (lf 53332287234073) (lf 53332287234073)) (node (lf 1711431637323710524) (lf 7231871364596804927524) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 10330428896601853558792) (lf 131954483052598) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8523358271) (lf 1080980469405351966) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564909264) (lf 1130533261996294212) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3506485))) (node (node (node (lf 1597579) (lf 3219847) (lf 1597579) (lf 1597579)) (node (lf 860169) (lf 1080959577744588816) (lf 860169) (lf 860169)) (node (lf 119310502125705) (lf 1080969475899523126) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057873069) (lf 78074720927756) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 86321394720907) (lf 116553869975576) (lf 86321394720907) (lf 86321394720907)) (node (lf 16308936883) (lf 1144009971319816216) (lf 16308936883) (lf 16308936883)) (node (lf 132505178546321) (lf 972862741059141644) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523800691) (lf 108862657576996) (lf 8523800691) (lf 8523800691))) (node (node (lf 12013723795) (lf 783720904101576748) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 9371810766343270563868) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826971) (lf 2097179) (lf 1826971) (lf 1826971)) (node (lf 141304358904033) (lf 1153022670817132582) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 846763051944411276) (lf 954873085252239432) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325151) (lf 7822239236948668891180) (lf 17114325151) (lf 17114325151)) (node (lf 1892547) (lf 1130538760896692312) (lf 1892547) (lf 1892547)) (lf 3195205))) (node (node (node (lf 10000375941) (lf 107212047581200) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 9371810759746200797200) (lf 59926403915789) (lf 59926403915789)) (node (lf 1486246156182241290) (lf 1080987068756918336) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 16175194343) (lf 135249460641806) (lf 16175194343) (lf 16175194343))) (node (node (lf 6346382602072256233604) (lf 774708756574732316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 99517816152213) (lf 1008911876090232856) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 1130537656418992142) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577896681) (lf 114361557975096) (lf 16577896681) (lf 16577896681))) (node (node (lf 99516339626117) (lf 819750800632234030) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564843) (lf 7822194193255813709854) (lf 1564843) (lf 1564843)) (node (lf 1810589) (lf 140748494503963) (lf 1810589) (lf 1810589)) (node (lf 3211529) (lf 7969930296323065118788) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 131956428505155) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 1144046258291195948) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 81372987424776) (lf 6778560549) (lf 6778560549)) (lf 3244369))) (node (node (node (lf 13355786375) (lf 900827137522073616) (lf 13355786375) (lf 13355786375)) (node (lf 3154436111) (lf 864776894657298456) (lf 3154436111) (lf 3154436111)) (node (lf 16040730767) (lf 1130484879457419272) (lf 16040730767) (lf 16040730767)) (node (lf 141303419363561) (lf 9002749779680795328532) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11745222795) (lf 1008913529384468508) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258007) (lf 7084261378811794538524) (lf 65424633258007) (lf 65424633258007)) (node (lf 7986683927) (lf 1130504671606538262) (lf 7986683927) (lf 7986683927)) (node (lf 17248755897) (lf 118761215164496) (lf 17248755897) (lf 17248755897))) (node (node (lf 100615985488007) (lf 1008905283517022260) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074909) (lf 9371756724247253647390) (lf 4094074909) (lf 4094074909)) (node (lf 12986944728738600517712) (lf 140748628738075) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391773) (lf 1153049061915164752) (lf 3391773) (lf 3391773))) (node (node (lf 1026919682161262724) (lf 131951059206160) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503794375) (lf 9371810776238875213870) (lf 15503794375) (lf 15503794375)) (node (lf 7449927751) (lf 127552476479496) (lf 7449927751) (lf 7449927751)) (lf 3408225)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 860199) (lf 6420241635954756255760) (lf 860199) (lf 860199)) (node (lf 57729259970569) (lf 8265042163909842763828) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145161) (lf 7969885227341442498568) (lf 16175145161) (lf 16175145161))) (node (node (lf 1138699) (lf 98966985670680) (lf 1138699) (lf 1138699)) (node (lf 385041) (lf 900814488306286616) (lf 385041) (lf 385041)) (node (lf 14027399313) (lf 1130534357481406472) (lf 14027399313) (lf 14027399313)) (node (lf 7852564533) (lf 17181098006) (lf 7852564533) (lf 7852564533))) (node (node (lf 114908697059465) (lf 900827138461597726) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653868811560468630) (lf 8264952078723155656732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 16846028880) (lf 15101272265) (lf 15101272265)) (node (lf 1720444884563640414) (lf 9002758795676143108132) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10330573028832560971784) (lf 900827140743299136) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228243487) (lf 1144046257351671838) (lf 4228243487) (lf 4228243487)) (node (lf 827459) (lf 1044943975603830854) (lf 827459) (lf 827459)) (lf 3359035))) (node (node (node (lf 872488965) (lf 3441021) (lf 872488965) (lf 872488965)) (node (lf 11745468587) (lf 7822230214356251344912) (lf 11745468587) (lf 11745468587)) (node (lf 119310502109321) (lf 1080980471015964726) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177901) (lf 114358605185036) (lf 16175177901) (lf 16175177901))) (node (node (lf 10537246859) (lf 123151745310744) (lf 10537246859) (lf 10537246859)) (node (lf 8929043885775664726162) (lf 954862082686615576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 1062934733606715404) (lf 16309199059) (lf 16309199059)) (node (lf 8523800631) (lf 129753378816036) (lf 8523800631) (lf 8523800631))) (node (node (lf 15944596496403) (lf 864785697394393132) (lf 15944596496403) (lf 15944596496403)) (node (lf 105565532897460) (lf 9371846795140289593372) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810525) (lf 828752501791981604) (lf 1810525) (lf 1810525)) (node (lf 17248952513) (lf 1153040263003439142) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117414155484147122316) (lf 131954818703432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197728441) (lf 8265006130714777223212) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 1130534363923857512) (lf 1925283) (lf 1925283)) (lf 3342661))) (node (node (node (lf 13221666949) (lf 711647910458277904) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884133) (lf 9371846788543219826704) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906611397) (lf 1080980472223924296) (lf 15906611397) (lf 15906611397)) (node (lf 16175194287) (lf 7305649321597894688782) (lf 16175194287) (lf 16175194287))) (node (node (lf 9961448974183116652550) (lf 878300893853155356) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915996881045) (lf 1008916274136809496) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307415701) (lf 891797948303196180) (lf 119311307415701) (lf 119311307415701)) (node (lf 17249001657) (lf 17181376568) (lf 17249001657) (lf 17249001657))) (node (node (lf 810733704834072708) (lf 900827139535339566) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1466523) (lf 6641611579735509680158) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 1130504672680280102) (lf 6510338079) (lf 6510338079)) (node (lf 3244301) (lf 1153040265016705092) (lf 3244301) (lf 3244301))) (node (node (lf 1351843) (lf 139654084190334) (lf 1351843) (lf 1351843)) (node (lf 11953940559313576148996) (lf 1080962878292787246) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638241445) (lf 8559955857719852957704) (lf 15638241445) (lf 15638241445)) (lf 3539285))) (node (node (node (lf 11208417415) (lf 1008895936393117712) (lf 11208417415) (lf 11208417415)) (node (lf 61026049777679) (lf 131951864545304) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783577286) (lf 738675560167014408) (lf 130856783577286) (lf 130856783577286)) (node (lf 132507057856721) (lf 9002839851673342902292) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11745353871) (lf 131954482839580) (lf 11745353871) (lf 11745353871)) (node (lf 93696104703966975552176150) (lf 1080950782456741916) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12617996333166321254422) (lf 1130531059885998102) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 1153056760913395896) (lf 127557845188696) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 100065692762246) (lf 131954483036212) (lf 100065692762246) (lf 100065692762246)) (node (lf 499741) (lf 8264961087021922041886) (lf 499741) (lf 499741)) (node (lf 1585320401323098192) (lf 1130511270958104632) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3359007)) (node (node (lf 3691307015) (lf 6641530507245635469328) (lf 3691307015) (lf 3691307015)) (node (lf 1646665) (lf 9371846805035894243374) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 6789140484234552836104) (lf 16577798375) (lf 16577798375)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 466981) (lf 8264916043329066860560) (lf 466981) (lf 466981)) (node (lf 57730333745161) (lf 1080980470881746996) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960235) (lf 8560226073697495678984) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 107214597963800) (lf 11476770955) (lf 11476770955)) (node (lf 4362444817) (lf 1144008871808172056) (lf 4362444817) (lf 4362444817)) (node (lf 15101206729) (lf 140747891343368) (lf 15101206729) (lf 15101206729)) (node (lf 16443662517) (lf 1153012774138593302) (lf 16443662517) (lf 16443662517))) (node (node (lf 936828446616682632) (lf 1008893184392585246) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772813337) (lf 7822239228152575868956) (lf 31339772813337) (lf 31339772813337)) (node (lf 778323) (lf 15570526312) (lf 778323) (lf 778323)) (node (lf 9445881521099734106334) (lf 9076680879959936892964) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1302683) (lf 1008913531800387648) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 8264925065921484406828) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 1130537660177088582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3350935))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 15772016811) (lf 7379517363785671557136) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035209) (lf 1144046258962284598) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826438324271) (lf 8560027917512914272268) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9731940485) (lf 16106676248) (lf 9731940485) (lf 9731940485)) (node (lf 31339638464533) (lf 864791188308672536) (lf 31339638464533) (lf 31339638464533)) (node (lf 1744981) (lf 747682759824424974) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 17181212708) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190542357) (lf 954857684640227372) (lf 46731190542357) (lf 46731190542357)) (node (lf 516123) (lf 1080987066340999196) (lf 516123) (lf 516123)) (node (lf 761941) (lf 891802896575283236) (lf 761941) (lf 761941)) (node (lf 3187075) (lf 1153035866164822072) (lf 3187075) (lf 3187075))) (node (node (lf 10551960982613777399830) (lf 1008922871206674499) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140750441922748) (lf 8265042159511796252716) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876069) (lf 1130537662727225452) (lf 1876069) (lf 1876069)) (lf 3293511))) (node (node (node (lf 1543577607) (lf 810737552788455440) (lf 1543577607) (lf 1543577607)) (node (lf 1062944631225090188) (lf 1080987065535692816) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129757137731780) (lf 1144046260170244168) (lf 129757137731780) (lf 129757137731780)) (node (lf 17114718439) (lf 7969669061156398088212) (lf 17114718439) (lf 17114718439))) (node (node (lf 87420906365063) (lf 864780749122306076) (lf 87420906365063) (lf 87420906365063)) (node (lf 6936804533563976614036) (lf 131955623100440) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8117540287063797563540) (lf 1130531059751780372) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248985321) (lf 127556503011396) (lf 17248985321) (lf 17248985321))) (node (node (lf 7822230220957683957892) (lf 131953073610798) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056347) (lf 7822203200455068467230) (lf 2056347) (lf 2056347)) (node (lf 1843423) (lf 972868789379727398) (lf 1843423) (lf 1843423)) (node (lf 3244303) (lf 8560262136579375169606) (lf 3244303) (lf 3244303))) (node (node (lf 1351717) (lf 774698303697911824) (lf 1351717) (lf 1351717)) (node (lf 15369576645) (lf 7822239238048180518958) (lf 15369576645) (lf 15369576645)) (node (lf 16443547813) (lf 1153003977105915912) (lf 16443547813) (lf 16443547813)) (lf 3490135))) (node (node (node (lf 1677860873) (lf 131954482741264) (lf 1677860873) (lf 1677860873)) (node (lf 131404458746023) (lf 810734797835190296) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783495310) (lf 828747552714588168) (lf 130856783495310) (lf 130856783495310)) (node (lf 1153054011731837160) (lf 8560172037099036901396) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1140973581) (lf 878296495940796446) (lf 1140973581) (lf 1140973581)) (node (lf 101717107859607) (lf 1080958479038251036) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 11007123492) (lf 5973385289) (lf 5973385289)) (node (lf 2089211) (lf 17181638744) (lf 2089211) (lf 2089211))) (node (node (lf 31337759301653) (lf 864791188510081078) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 7822284265248361283614) (lf 12685058221) (lf 12685058221)) (node (lf 123709890961617) (lf 1130531062167699512) (lf 123709890961617) (lf 123709890961617)) (lf 3522847)) (node (node (lf 127005338427527) (lf 8264843985735028801552) (lf 127005338427527) (lf 127005338427527)) (node (lf 40136939708425) (lf 9371954891426951331886) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 7969741112153366380552) (lf 16040911047) (lf 16040911047)) (lf 3228003)))) (node (node (node (node (lf 1335431) (lf 3211639) (lf 1335431) (lf 1335431)) (node (lf 7046897701) (lf 7084333429808762830864) (lf 7046897701) (lf 7046897701)) (node (lf 110514274869385) (lf 1144046258828066868) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742765) (lf 1153049057083326472) (lf 7315742765) (lf 7315742765))) (node (node (lf 15944059559947) (lf 107215269134360) (lf 15944059559947) (lf 15944059559947)) (node (lf 7717969971) (lf 900815587817930776) (lf 7717969971) (lf 7717969971)) (node (lf 15101206673) (lf 16845471756) (lf 15101206673) (lf 15101206673)) (node (lf 16443416757) (lf 1153040261929697302) (lf 16443416757) (lf 16443416757))) (node (node (lf 1543675923) (lf 131954482855966) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 7379562406379015110684) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 16846274670) (lf 2056413) (lf 2056413)) (node (lf 9408965512754617893054) (lf 8781695104366632828964) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10478164998020038606868) (lf 1144019869408149568) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292319) (lf 8264952087519248678956) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 1130531064315183192) (lf 1876163) (lf 1876163)) (lf 3506497))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 7379562399781945344016) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560226109437932765320) (lf 9371846814931498893376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203907735787) (lf 90169483231246) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 95118293049477) (lf 139651063988248) (lf 95118293049477) (lf 95118293049477)) (node (lf 93089501971846011145191444) (lf 131953609588760) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327135043605) (lf 1130531059349127182) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310421687) (lf 127554489745446) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 83418980840614172431630340) (lf 131952939393068) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548459) (lf 6641602572536254922782) (lf 1548459) (lf 1548459)) (node (lf 1843421) (lf 1130531060825522212) (lf 1843421) (lf 1843421)) (node (lf 3416479) (lf 7674737355146901635140) (lf 3416479) (lf 3416479))) (node (node (lf 999886538786652302) (lf 1144030864524427348) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 1080980470344876076) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 6789032397843495747592) (lf 7852630117) (lf 7852630117)) (lf 3244363))) (node (node (node (lf 4765048839) (lf 864780748316999696) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 774704900767711256) (lf 1433647) (lf 1433647)) (node (lf 129757137633420) (lf 1144046261780856928) (lf 129757137633420) (lf 129757137633420)) (node (lf 9372026984762366017710) (lf 118757188632596) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10671497359) (lf 954852741669879836) (lf 10671497359) (lf 10671497359)) (node (lf 9002857884217955877012) (lf 139654083887128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834291348) (lf 16845553686) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443580601) (lf 118760544075846) (lf 16443580601) (lf 16443580601))) (node (node (lf 2080579607) (lf 864790095440904244) (lf 2080579607) (lf 2080579607)) (node (lf 4362575917) (lf 6715425577628246376478) (lf 4362575917) (lf 4362575917)) (node (lf 1826975) (lf 1062940781927301158) (lf 1826975) (lf 1826975)) (node (lf 3408153) (lf 1153052359779008582) (lf 3408153) (lf 3408153))) (node (node (lf 125906229502117) (lf 864770297587499024) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295801989) (lf 7379562416274619760686) (lf 14295801989) (lf 14295801989)) (node (lf 7986815079) (lf 107761266884616) (lf 7986815079) (lf 7986815079)) (lf 3490139))) (node (node (node (lf 79791760533807327459983364) (lf 85766403489816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1071961176664260774) (lf 954849988058529816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513262256791027728) (lf 891797947497889800) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1153054011597586640) (lf 1153055654958497812) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5435957263) (lf 810734798842003486) (lf 5435957263) (lf 5435957263)) (node (lf 135801968418967) (lf 7379481341585722294300) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973286937) (lf 12349300792) (lf 5973286937) (lf 5973286937)) (node (lf 7852630077) (lf 135255903092846) (lf 7852630077) (lf 7852630077))) (node (node (lf 31337759285257) (lf 954863182198366262) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 7822320294045380313118) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005191888) (lf 1130512371275055172) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3277107)) (node (node (lf 1035927981061849222) (lf 6641539514444890226704) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745223) (lf 8264961099116549947444) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 7674674271766769500168) (lf 15503777959) (lf 15503777959)) (lf 3178857))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 7046750245) (lf 8264852992934283558928) (lf 7046750245) (lf 7046750245)) (node (lf 44535120437257) (lf 8265006135112823734324) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 8560172030501967134728) (lf 15638257865) (lf 15638257865))) (node (node (lf 109960357789828) (lf 95660598911000) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362461229) (lf 810742494416699416) (lf 4362461229) (lf 4362461229)) (node (lf 1712273) (lf 1044920334828765192) (lf 1712273) (lf 1712273)) (node (lf 9224480056519836713138) (lf 118757322850326) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389073414974177288) (lf 864780749256523806) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651925142) (lf 6715425576528734748700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493385) (lf 13288824902) (lf 123709622493385) (lf 123709622493385)) (node (lf 2089087) (lf 7969741127546529169444) (lf 2089087) (lf 2089087))) (node (node (lf 10330573011789929414664) (lf 1144014371850010678) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228309039) (lf 9371900839435329765406) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214430691536) (lf 1130537660042870852) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3359031))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 7046897673) (lf 9371729694952907980816) (lf 7046897673) (lf 7046897673)) (node (lf 128106595147913) (lf 9371810780636921724982) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726061) (lf 81373255860236) (lf 15906726061) (lf 15906726061))) (node (node (lf 95117487743115) (lf 116559171977240) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282388627) (lf 819754091852234776) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353681) (lf 1130522263121756172) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986896951) (lf 114360215797796) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161207443) (lf 878297596391964716) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 7822320292945868685340) (lf 12416639157) (lf 12416639157)) (node (lf 2056403) (lf 2097307) (lf 2056403) (lf 2056403)) (node (lf 141304358904001) (lf 1153029267886997542) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 990878240020267148) (lf 1008916274136809539) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9371810785588483047582) (lf 8264961094718503436332) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892515) (lf 140751985139800) (lf 1892515) (lf 1892515)) (lf 3227973))) (node (node (node (lf 11074117765) (lf 734172510832263184) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 7822320286348798918672) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906513093) (lf 9371954901322555981888) (lf 15906513093) (lf 15906513093)) (node (lf 132507192058031) (lf 6125057700878335901710) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1171471) (lf 878296495806578716) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 131954280759320) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530389) (lf 140754333843470) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577896665) (lf 118759604551736) (lf 16577896665) (lf 16577896665))) (node (node (lf 117108525670533) (lf 878301994572759086) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564827) (lf 8264916051025648255006) (lf 1564827) (lf 1564827)) (node (lf 1826911) (lf 140748495478820) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 8560226106682844512324) (lf 3326217) (lf 3326217))) (node (node (lf 319523) (lf 131956429316192) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 6715425586424339398702) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 7231790284410349322248) (lf 15906709733) (lf 15906709733)) (lf 3375445))) (node (node (node (lf 10134610055) (lf 954852740864573456) (lf 10134610055) (lf 10134610055)) (node (lf 7449468967) (lf 900805692213133336) (lf 7449468967) (lf 7449468967)) (node (lf 14966907023) (lf 1130485978969063432) (lf 14966907023) (lf 14966907023)) (node (lf 132507192074449) (lf 1153011674492731412) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 96217938911367) (lf 131951864602652) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633159703) (lf 7379409283991684235292) (lf 65424633159703) (lf 65424633159703)) (node (lf 7986634775) (lf 972862741730230294) (lf 7986634775) (lf 7986634775)) (node (lf 15638143161) (lf 127557308317776) (lf 15638143161) (lf 15638143161))) (node (node (lf 819742003734659206) (lf 1008905279020490804) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499765) (lf 7084369466302363254814) (lf 499765) (lf 499765)) (node (lf 1585320401457348696) (lf 140748629696550) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440925) (lf 1153055659521900632) (lf 3440925) (lf 3440925))) (node (node (lf 8412526040113556504708) (lf 1143993478645219344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512007) (lf 7822320302841473335342) (lf 13490512007) (lf 13490512007)) (node (lf 7986798663) (lf 134149546344456) (lf 7986798663) (lf 7986798663)) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 1106053) (lf 1106053)) (node (lf 3825524745) (lf 6641602564839673528336) (lf 3825524745) (lf 3825524745)) (node (lf 57730333810761) (lf 1080973873811882036) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080992019110461640) (lf 8560181037701221892104) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1006739467) (lf 98960543219736) (lf 1006739467) (lf 1006739467)) (node (lf 4362461201) (lf 954857684640038936) (lf 4362461201) (lf 4362461201)) (node (lf 16175079633) (lf 1130537656016338952) (lf 16175079633) (lf 16175079633)) (node (lf 7852433461) (lf 7231862349700968775702) (lf 7852433461) (lf 7852433461))) (node (node (lf 114908697043081) (lf 954852741804097566) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515577) (lf 1080962877084827676) (lf 1515577) (lf 1515577)) (node (lf 123159866671304) (lf 14496235547) (lf 123159866671304) (lf 123159866671304)) (node (lf 1720444884563509310) (lf 1153012775078117412) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 237595) (lf 954868685058244672) (lf 237595) (lf 237595)) (node (lf 8523341871) (lf 6641611587432091074604) (lf 8523341871) (lf 8523341871)) (node (lf 942183) (lf 1130531063107223622) (lf 942183) (lf 942183)) (lf 3391803))) (node (node (node (lf 4630585349) (lf 3506557) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 8264952072126085890064) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 9371900852629469298742) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 129751768203276) (lf 15906676909) (lf 15906676909))) (node (node (lf 11610988683) (lf 123158389325848) (lf 11610988683) (lf 11610988683)) (node (lf 1482805) (lf 1008905279020367896) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 1130533258238197772) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 130852890460196) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004465171) (lf 878307491996762156) (lf 29139004465171) (lf 29139004465171)) (node (lf 516157) (lf 8265096193911231774748) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 1130504672546062372) (lf 6510321749) (lf 6510321749)) (node (lf 17248821441) (lf 1153049059096592422) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302559) (lf 1144024267454660680) (lf 1302559) (lf 1302559)) (node (lf 106115624304824) (lf 1080969475228434476) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 1130537662458789992) (lf 1990851) (lf 1990851)) (lf 3162439))) (node (node (node (lf 13221798021) (lf 774708755769425936) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 8265096187314162008080) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832672909) (lf 9371900862525073948744) (lf 14832672909) (lf 14832672909)) (node (lf 17114718443) (lf 8560027918612425900046) (lf 17114718443) (lf 17114718443))) (node (node (lf 87420906365067) (lf 819744752848519196) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702859460773) (lf 131954817695768) (lf 134702859460773) (lf 134702859460773)) (node (lf 121510330671253) (lf 1130512368053829652) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577798361) (lf 108864805060676) (lf 16577798361) (lf 16577798361))) (node (node (lf 954848892909928580) (lf 1008901984982138926) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 2056371) (lf 6715398556030482104350) (lf 2056371) (lf 2056371)) (node (lf 1040479) (lf 891803996086911014) (lf 1040479) (lf 1040479)) (node (lf 3293453) (lf 7969930297422576746566) (lf 3293453) (lf 3293453))) (node (node (lf 1368227) (lf 139654084452478) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 9371756733043346669614) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 82472499068936) (lf 15906676933) (lf 15906676933)) (lf 3359063))) (node (node (node (lf 13355901063) (lf 1008885487811190800) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 1144000075715018776) (lf 131403384971431) (lf 131403384971431)) (node (lf 122059750949006) (lf 1130493675550572552) (lf 122059750949006) (lf 122059750949006)) (node (lf 141303419347153) (lf 1153022669609173012) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 6420178585566483398790) (lf 1144003926019784732) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104730989123407757334) (lf 9371657643955939688476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856315781142) (lf 1130533258909286422) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 1108019664322756792) (lf 130856380121176) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 100066162565254) (lf 1144013272338382900) (lf 100066162565254) (lf 100066162565254)) (node (lf 12953559221) (lf 1080963976730689566) (lf 12953559221) (lf 12953559221)) (node (lf 123710025179345) (lf 1130512370469748792) (lf 123710025179345) (lf 123710025179345)) (lf 3408159)) (node (node (lf 88859811120685952352403462) (lf 6715317483540607893520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 1080980470479093806) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 7969732104954111623176) (lf 15638257863) (lf 15638257863)) (lf 3539297)))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 1597573) (lf 1597573)) (node (lf 303113) (lf 1080958478232944656) (lf 303113) (lf 303113)) (node (lf 99135754527527676485877768) (lf 9371900851529957670964) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943787) (lf 1153035862943596552) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 105557411520536) (lf 11476787339) (lf 11476787339)) (node (lf 532497) (lf 810743593928343576) (lf 532497) (lf 532497)) (node (lf 16174948553) (lf 140754333794312) (lf 16174948553) (lf 16174948553)) (node (lf 134706483601589) (lf 7969822184643240591382) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114358941237388) (lf 131951998820382) (lf 114358941237388) (lf 114358941237388)) (node (lf 4362543159) (lf 8264961085922410414108) (lf 4362543159) (lf 4362543159)) (node (lf 12765570287955020955674) (lf 16846225512) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9445881521099734106302) (lf 1153029267752779812) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1269907) (lf 131954281570368) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 1080959579623637036) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 1107994367903711259) (lf 1892581) (lf 1892581)) (lf 3375425))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 8264961079325340647440) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906121) (lf 7822320312737077985344) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826438291503) (lf 7674674273965792755724) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 95118293082253) (lf 16107724824) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864357) (lf 900819985864507416) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327403610181) (lf 828747553117241358) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114783975) (lf 101166210285606) (lf 17114783975) (lf 17114783975))) (node (node (lf 46732801155093) (lf 1008900885470511148) (lf 46732801155093) (lf 46732801155093)) (node (lf 11584834534455200006170) (lf 9371954881531346681884) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6241820701) (lf 1130512369127571492) (lf 6241820701) (lf 6241820701)) (node (lf 3227907) (lf 1153040264211398712) (lf 3227907) (lf 3227907))) (node (node (lf 10551960982613777399822) (lf 1008922877850550356) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140750441922744) (lf 1080973873275011116) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315726437) (lf 140754334629998) (lf 7315726437) (lf 7315726437)) (lf 3342663))) (node (node (node (lf 4764803079) (lf 810727102260609040) (lf 4764803079) (lf 4764803079)) (node (lf 1062952877763674252) (lf 9371954874934276915216) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 120960239304844) (lf 1080987070099095636) (lf 120960239304844) (lf 120960239304844)) (node (lf 140203773452463) (lf 90169885884436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96216999387271) (lf 878307490923020316) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857885867424759972) (lf 1144030862041055256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834406036) (lf 1130533258775068692) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248985305) (lf 135253084520516) (lf 17248985305) (lf 17248985305))) (node (node (lf 954862087519248516) (lf 1144009973803499566) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9224227824150015983770) (lf 8264925058224903012382) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 1130522264866586662) (lf 17114603743) (lf 17114603743)) (node (lf 3457297) (lf 1153040265150922822) (lf 3457297) (lf 3457297))) (node (node (lf 3557138469) (lf 783705503086870544) (lf 3557138469) (lf 3557138469)) (node (lf 13490495621) (lf 8264961095818015064110) (lf 13490495621) (lf 13490495621)) (node (lf 15369543845) (lf 90169080578056) (lf 15369543845) (lf 15369543845)) (lf 3539287))) (node (node (node (lf 40133852274697) (lf 1144003925214478352) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403384938639) (lf 819741997224149016) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 1130504670667014152) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 7674737328758622568468) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 44531361898509) (lf 783715955963707422) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802102669479) (lf 6641611578635998052380) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 16845668388) (lf 5973385241) (lf 5973385241)) (node (lf 2056435) (lf 135255500439656) (lf 2056435) (lf 2056435))) (node (node (lf 48929945346069) (lf 878307492667850806) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 8265006123018195828766) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474265) (lf 1130538758749208632) (lf 141302345474265) (lf 141302345474265)) (lf 3309861)) (node (node (lf 819750800901554310) (lf 1080949682139791376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 1144046258425413678) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 8560036922513145774088) (lf 16040911015) (lf 16040911015)) (lf 3260771)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 7046733833) (lf 7379481334988652527632) (lf 7046733833) (lf 7046733833)) (node (lf 119311039013063) (lf 7379562420672666271798) (lf 119311039013063) (lf 119311039013063)) (node (lf 7315693613) (lf 1153051256106614792) (lf 7315693613) (lf 7315693613))) (node (node (lf 24740957888523) (lf 109962102112280) (lf 24740957888523) (lf 24740957888523)) (node (lf 92487031301390908245950482) (lf 954858784151683096) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16174948497) (lf 738675560435449868) (lf 16174948497) (lf 16174948497)) (node (lf 134705544077493) (lf 91270471270436) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3422724115) (lf 1144003926154002462) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542169) (lf 7822284264148849655836) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810587) (lf 16375832692) (lf 1810587) (lf 1810587)) (node (lf 17249067249) (lf 9076843009546522525732) (lf 17249067249) (lf 17249067249))) (node (node (lf 10478164998020038606860) (lf 1144019866924638272) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325175) (lf 1080962878158569516) (lf 17114325175) (lf 17114325175)) (node (lf 1876131) (lf 1130533263338471512) (lf 1876131) (lf 1876131)) (lf 3522881))) (node (node (node (lf 10000343173) (lf 16107724835) (lf 10000343173) (lf 10000343173)) (node (lf 3020201997) (lf 7822284257551779889168) (lf 3020201997) (lf 3020201997)) (node (lf 8560262138234951729288) (lf 8265096213702441074752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175194347) (lf 101164599672846) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537246853) (lf 734173611149213724) (lf 10537246853) (lf 10537246853)) (node (lf 93091568025198314593337364) (lf 1144014369366392856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 1130533258372415502) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204310323383) (lf 129753513033766) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 99516339626131) (lf 131954482970668) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548443) (lf 6715389548831227346974) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 1062939682415673380) (lf 15101304989) (lf 15101304989)) (node (lf 3449251) (lf 7969885260326791331908) (lf 3449251) (lf 3449251))) (node (node (lf 999903581552459926) (lf 1144030866671910996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 614467) (lf 9371900847131911159852) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 1152998479547695112) (lf 7315693637) (lf 7315693637)) (lf 3293515))) (node (node (node (lf 9597689991) (lf 900799095143424016) (lf 9597689991) (lf 9597689991)) (node (lf 3154468903) (lf 783712100156669976) (lf 3154468903) (lf 3154468903)) (node (lf 16040730823) (lf 138004279394331) (lf 16040730823) (lf 16040730823)) (node (lf 132507192107241) (lf 134150351650836) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745239183) (lf 954870333855924252) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424645268) (lf 6420178592157042720796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7986683987) (lf 738675561106538518) (lf 7986683987) (lf 7986683987)) (node (lf 16443449529) (lf 127556637229126) (lf 16443449529) (lf 16443449529))) (node (node (lf 3691192343) (lf 864790088998453300) (lf 3691192343) (lf 3691192343)) (node (lf 4362575901) (lf 7084360459103108497438) (lf 4362575901) (lf 4362575901)) (node (lf 17114587295) (lf 1071947981182058534) (lf 17114587295) (lf 17114587295)) (node (lf 3424537) (lf 1153055658313941062) (lf 3424537) (lf 3424537))) (node (node (lf 810742502000967812) (lf 900799095143333904) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670170696942895236) (lf 7822284274044454305838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274567) (lf 108860778528776) (lf 7047274567) (lf 7047274567)) (lf 3539291))) (node (node (node (lf 110510650499207) (lf 107212852920344) (lf 110510650499207) (lf 110510650499207)) (node (lf 1071952929991475342) (lf 1008893184392282136) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513262256791027728) (lf 1130512367248523272) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 1990771) (lf 90170020102166) (lf 1990771) (lf 1990771))) (node (node (lf 1140957193) (lf 878300893987373086) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 7822203199355556839452) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 13153894427) (lf 53332287332425) (lf 53332287332425)) (node (lf 208914994790460) (lf 135256305746036) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 48929945329673) (lf 1008906383028650038) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362592311) (lf 8265042151815214858270) (lf 4362592311) (lf 4362592311)) (node (lf 1013431976714764496) (lf 1130522266879852612) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3375413)) (node (node (lf 8486322024707295297670) (lf 6715326490739862650896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 1080963978207084596) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 1153022668803866632) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211625))))) (node (node (node (node (node (lf 155655) (lf 3260781) (lf 155655) (lf 155655)) (node (lf 466983) (lf 1080950781651435536) (lf 466983) (lf 466983)) (node (lf 57730333745221) (lf 1080969475765305396) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145189) (lf 1153029265873731592) (lf 16175145189) (lf 16175145189))) (node (node (lf 109960827576454) (lf 95668450738200) (lf 109960827576454) (lf 109960827576454)) (node (lf 3154485265) (lf 819749693805658136) (lf 3154485265) (lf 3154485265)) (node (lf 15101206729) (lf 1130531058946473992) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 127553416003606) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 864777994370547742) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076626847213796245654) (lf 7084360458003596869660) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 16845946950) (lf 15101272277) (lf 15101272277)) (node (lf 69826975227999) (lf 8560036937906308562980) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10330573028832560988180) (lf 1144014369366499382) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4228309023) (lf 1080987066475216926) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 1107993268392067099) (lf 843877) (lf 843877)) (lf 3408183))) (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 7084360451406527102992) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 8265042165009354391606) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175177957) (lf 90169349013516) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731940491) (lf 116553870237720) (lf 9731940491) (lf 9731940491)) (node (lf 16308953267) (lf 864790088797028376) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 1044920335097200652) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 118758262374436) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 810742501865848876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 8265042150715703230492) (lf 12953526455) (lf 12953526455)) (node (lf 1728667) (lf 2097403) (lf 1728667) (lf 1728667)) (node (lf 141304358772929) (lf 1153035864956862502) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 990895282651873428) (lf 1008916280780783688) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581121) (lf 1080963977670213676) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 140754334449752) (lf 1990891) (lf 1990891)) (lf 3260741))) (node (node (node (lf 13221601413) (lf 878287698908119056) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 8265042144118633463824) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027366541) (lf 1144046259633373248) (lf 14027366541) (lf 14027366541)) (node (lf 17114734831) (lf 6789140487533087719438) (lf 17114734831) (lf 17114734831))) (node (node (lf 17043571204107) (lf 878297595318222876) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716973625493) (lf 1144019866924613656) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 9932333076) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249001705) (lf 127555697705016) (lf 17249001705) (lf 17249001705))) (node (node (lf 117110136348821) (lf 864786796906020910) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056383) (lf 1080958479172468766) (lf 2056383) (lf 2056383)) (node (lf 794719) (lf 140754334023716) (lf 794719) (lf 794719)) (node (lf 3178765) (lf 1153035866970128452) (lf 3178765) (lf 3178765))) (node (node (lf 352291) (lf 1144037459110920259) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 7084360467899201519662) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 7305577260705321746440) (lf 16443580645) (lf 16443580645)) (lf 3391829))) (node (node (node (lf 11208351879) (lf 954842291477438480) (lf 11208351879) (lf 11208351879)) (node (lf 7449468943) (lf 954848888546885656) (lf 7449468943) (lf 7449468943)) (node (lf 16040648847) (lf 10402988040) (lf 16040648847) (lf 16040648847)) (node (lf 141303419363537) (lf 9002758786880050085908) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671480967) (lf 131952335355932) (lf 10671480967) (lf 10671480967)) (node (lf 93694038668630720082395158) (lf 7822131141761518780444) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7986536471) (lf 1130522263792844822) (lf 7986536471) (lf 7986536471)) (node (lf 1153056760913527000) (lf 135253889826896) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 86871553228934) (lf 1008913530995081268) (lf 86871553228934) (lf 86871553228934)) (node (lf 4094009373) (lf 7379517371482252951582) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348688) (lf 140754334040102) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490077)) (node (node (lf 1368103) (lf 5829873768000938803216) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 8265042160611307880494) (lf 15503777927) (lf 15503777927)) (node (lf 6912794663) (lf 135249057988616) (lf 6912794663) (lf 6912794663)) (lf 3473761)))) (node (node (node (node (lf 1138821) (lf 3244399) (lf 1138821) (lf 1138821)) (node (lf 7046897703) (lf 7084324422609508073488) (lf 7046897703) (lf 7046897703)) (node (lf 48933703852041) (lf 9371846808334429126708) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976939) (lf 1153030365385375752) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033287691) (lf 100066497314840) (lf 5033287691) (lf 5033287691)) (node (lf 532525) (lf 1008900880973791256) (lf 532525) (lf 532525)) (node (lf 15101206673) (lf 1107970729612066824) (lf 15101206673) (lf 15101206673)) (node (lf 13724904574675183108148) (lf 8560027923010472411158) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 79724123619464) (lf 954849988058832926) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558581) (lf 9371756723147742019612) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 14496784472) (lf 778333) (lf 778333)) (node (lf 1720444884026638398) (lf 1153022670682914852) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 253979) (lf 1008911880586788928) (lf 253979) (lf 253979)) (node (lf 8523341855) (lf 6715398563727063498796) (lf 8523341855) (lf 8523341855)) (node (lf 843843) (lf 1130533262130511942) (lf 843843) (lf 843843)) (lf 3506491))) (node (node (node (lf 1409392645) (lf 3539325) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 1080962876279521296) (lf 15772000427) (lf 15772000427)) (node (lf 128107668971721) (lf 1080987068085829686) (lf 128107668971721) (lf 128107668971721)) (node (lf 1080994218402152620) (lf 135249326424076) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 86321394720901) (lf 16106414104) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638579221) (lf 131953475354648) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309182611) (lf 10403037198) (lf 16309182611) (lf 16309182611)) (node (lf 13798732086116386390070) (lf 134151425392676) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 15944596496389) (lf 900814488306475052) (lf 15944596496389) (lf 15944596496389)) (node (lf 499739) (lf 1080980469271134236) (lf 499739) (lf 499739)) (node (lf 794717) (lf 882795697320525860) (lf 794717) (lf 794717)) (node (lf 1157564758318907584) (lf 1153029269094957112) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 10551816850382935736334) (lf 1144024269602144328) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1153027620231151800) (lf 9371810775139363586092) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 1130538761970434152) (lf 1990819) (lf 1990819)) (lf 3211591))) (node (node (node (lf 1105927) (lf 878296495001272336) (lf 1105927) (lf 1105927)) (node (lf 846771849111306380) (lf 1080980468465827856) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15906414733) (lf 1080987069293789256) (lf 15906414733) (lf 15906414733)) (node (lf 140203773485231) (lf 82473304375316) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96216999387275) (lf 819740898585133084) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702859460757) (lf 1144024264971190296) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470204565) (lf 972862741596012564) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577798329) (lf 114362363281476) (lf 16577798329) (lf 16577798329))) (node (node (lf 954862087519248530) (lf 1008901980485607470) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1400987) (lf 7084333437505344225310) (lf 1400987) (lf 1400987)) (node (lf 778271) (lf 1130512369261789222) (lf 778271) (lf 778271)) (node (lf 3162383) (lf 8560226107782356140102) (lf 3162383) (lf 3162383))) (node (node (lf 1400995) (lf 702640708586242064) (lf 1400995) (lf 1400995)) (node (lf 11953940565910645915652) (lf 7084369475098456277038) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 6789077433839769534472) (lf 15906676901) (lf 15906676901)) (lf 3408215))) (node (node (node (lf 13356032135) (lf 1008913528579162128) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971407) (lf 774706000279355416) (lf 131403384971407) (lf 131403384971407)) (node (lf 130855843971214) (lf 747682759421771784) (lf 130855843971214) (lf 130855843971214)) (node (lf 141303419314385) (lf 7305793440084505690132) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1187857) (lf 1144021518205829148) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 7379472334386467536924) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777753) (lf 1130537656955863062) (lf 1777753) (lf 1777753)) (node (lf 1153056760108089528) (lf 134154915053656) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 819742003734659206) (lf 1144013269854871604) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 9371765731446508404766) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490649) (lf 1130522266074546232) (lf 141302345490649) (lf 141302345490649)) (lf 3440927)) (node (node (lf 100617059360903) (lf 7084252365015470014480) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 9371900848231422787630) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 9002749773083725561864) (lf 15638257831) (lf 15638257831)) (lf 3162467)))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1138823) (lf 1138823)) (node (lf 860197) (lf 9371720687753653223440) (lf 860197) (lf 860197)) (node (lf 119310502125765) (lf 1080987067951611956) (lf 119310502125765) (lf 119310502125765)) (node (lf 1126030764565946538) (lf 8560262102494514708488) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 765696608578928779) (lf 105564055535640) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 1466419) (lf 819750793317302296) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 698136016963354636) (lf 14027399313) (lf 14027399313)) (node (lf 16443547861) (lf 1153022669743390742) (lf 16443547861) (lf 16443547861))) (node (node (lf 114358941237384) (lf 131952335372318) (lf 114358941237384) (lf 114358941237384)) (node (lf 35737953558553) (lf 1080963976596471836) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 15838961772) (lf 1827037) (lf 1827037)) (node (lf 9445881521099733975230) (lf 1153030367264423972) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269899) (lf 131954280783936) (lf 1269899) (lf 1269899)) (node (lf 17114341567) (lf 9371729710346070769708) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 140754334302278) (lf 1925349) (lf 1925349)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 1080963975791165456) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 8265042170506912530496) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13503584176538450182190) (lf 1153030365653811212) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10537279629) (lf 139648916504600) (lf 10537279629) (lf 10537279629)) (node (lf 64325255864341) (lf 954863182198259736) (lf 64325255864341) (lf 64325255864341)) (node (lf 48933972254741) (lf 891797947900542990) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783927) (lf 114360350015526) (lf 17114783927) (lf 17114783927))) (node (node (lf 29139004465157) (lf 1008900880973979692) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564861) (lf 1144046257217454108) (lf 1564861) (lf 1564861)) (node (lf 761885) (lf 972867689868099620) (lf 761885) (lf 761885)) (node (lf 3260675) (lf 1153049060304551992) (lf 3260675) (lf 3260675))) (node (node (lf 105014031999119) (lf 131955623100483) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750441906360) (lf 9371846803936382615596) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852597349) (lf 140754334679156) (lf 7852597349) (lf 7852597349)) (lf 3457353))) (node (node (node (lf 1543626759) (lf 819744752043212816) (lf 1543626759) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 1144046256412147728) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 129756332327052) (lf 9371954912317672259668) (lf 129756332327052) (lf 129756332327052)) (node (lf 16040911023) (lf 101165002326036) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 900809546141335580) (lf 9731956871) (lf 9731956871)) (node (lf 9002857885867424759956) (lf 131956428505112) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 140754333892628) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17248985273) (lf 17181474884) (lf 17248985273) (lf 17248985273))) (node (node (lf 1237015) (lf 1144021519413788718) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1080959578684112926) (lf 1548349) (lf 1548349)) (node (lf 15101321375) (lf 1044926383417786406) (lf 15101321375) (lf 15101321375)) (node (lf 3277077) (lf 1153049061244076102) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414894044026257412) (lf 810727101253746704) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377215173) (lf 1080963977804431406) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 91268592222216) (lf 1892455) (lf 1892455)) (lf 3359067))) (node (node (node (lf 4899086345) (lf 1144021517400522768) (lf 4899086345) (lf 4899086345)) (node (lf 131404458745999) (lf 864777994168942616) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750363153) (lf 882790748243132424) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153054011731837136) (lf 8560226080294565445652) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1140973577) (lf 878297595452440606) (lf 1140973577) (lf 1140973577)) (node (lf 135802102669463) (lf 6715398554930970476572) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288969) (lf 11141341222) (lf 6510288969) (lf 6510288969)) (node (lf 2056427) (lf 17181769832) (lf 2056427) (lf 2056427))) (node (node (lf 31337759301641) (lf 900827140072210486) (lf 31337759301641) (lf 31337759301641)) (node (lf 12684992669) (lf 1080969474288910366) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474257) (lf 140754334187576) (lf 141302345474257) (lf 141302345474257)) (lf 3227943)) (node (node (lf 1035927981531652258) (lf 9371648630159615164432) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874311) (lf 7084369478396991160372) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 9002758780282980319240) (lf 16577781959) (lf 16577781959)) (lf 3309923)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (node (lf 466953) (lf 7822203192758487072784) (lf 466953) (lf 466953)) (node (lf 128107132035271) (lf 7822284278442500816950) (lf 128107132035271) (lf 128107132035271)) (node (lf 1639370194860933164) (lf 1153052355618258952) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 24740957921293) (lf 109955995164696) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282405043) (lf 1008901980485435416) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353737) (lf 747682759690207244) (lf 132506252353737) (lf 132506252353737)) (node (lf 1103514964915290292) (lf 101166076067876) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10134659219) (lf 1144001175226966046) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 8265006121918684200988) (lf 3825639449) (lf 3825639449)) (node (lf 1827027) (lf 16510050422) (lf 1827027) (lf 1827027)) (node (lf 17249067233) (lf 1153049058962374692) (lf 17249067233) (lf 17249067233))) (node (node (lf 85837127663780156267462668) (lf 1144021520621748288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819226783) (lf 9371756731943835041836) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 1130537661385048152) (lf 1925351) (lf 1925351)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 89619861536784) (lf 11074084997) (lf 11074084997)) (node (lf 7315234853) (lf 8265006115321614434320) (lf 7315234853) (lf 7315234853)) (node (lf 8560262142083443769480) (lf 1080980471687053376) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507192090799) (lf 108861181181966) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11610988677) (lf 711654507528044572) (lf 11610988677) (lf 11610988677)) (node (lf 93091568025198314593222676) (lf 900825483422728216) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762089264516544363790356) (lf 1071941932995690510) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144050111280365750) (lf 135251071254566) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 117108525670547) (lf 1144008874291871788) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056381) (lf 7084324430306089467934) (lf 2056381) (lf 2056381)) (node (lf 1810645) (lf 1130533259848810532) (lf 1810645) (lf 1810645)) (node (lf 3514795) (lf 8560181070686570725444) (lf 3514795) (lf 3514795))) (node (node (lf 999903581552459918) (lf 131956428505123) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 680003) (lf 1080987067414741036) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 78074452492296) (lf 7852564549) (lf 7852564549)) (lf 3178833))) (node (node (node (lf 10134560903) (lf 900809545336029200) (lf 10134560903) (lf 10134560903)) (node (lf 3154468879) (lf 810733698323546136) (lf 3154468879) (lf 3154468879)) (node (lf 14027382927) (lf 1130480481410842632) (lf 14027382927) (lf 14027382927)) (node (lf 141303419363565) (lf 135249863294996) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 96217938911371) (lf 1008895937198424092) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 6641539521041959993372) (lf 1499191) (lf 1499191)) (node (lf 7986683975) (lf 747682760361295894) (lf 7986683975) (lf 7986683975)) (node (lf 17248887001) (lf 135253218738246) (lf 17248887001) (lf 17248887001))) (node (node (lf 3691241495) (lf 900818892459933748) (lf 3691241495) (lf 3691241495)) (node (lf 532541) (lf 8264952079822667284510) (lf 532541) (lf 532541)) (node (lf 1843297) (lf 1130537658029604902) (lf 1843297) (lf 1843297)) (node (lf 3522841) (lf 8560262142076933308496) (lf 3522841) (lf 3522841))) (node (node (lf 1026919682631049378) (lf 954842291477086224) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 8265006131814288850990) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 114358336749576) (lf 7047274535) (lf 7047274535)) (lf 3318163))) (node (node (node (lf 79174032212100) (lf 86865915133976) (lf 79174032212100) (lf 79174032212100)) (node (lf 1071961176664260750) (lf 131951998779416) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712329) (lf 1130517864806744072) (lf 1712329) (lf 1712329)) (node (lf 7986913395) (lf 101165136543766) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361882121) (lf 819744752982736926) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968320663) (lf 8264925057125391384604) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332377) (lf 13154607172) (lf 53332287332377) (lf 53332287332377)) (node (lf 208914994659388) (lf 17181868148) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 48932092846101) (lf 1008906378532118582) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592303) (lf 1080973872335487006) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942040) (lf 1044942876092203076) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3391797)) (node (node (lf 319525) (lf 7084261372214724771856) (lf 319525) (lf 319525)) (node (lf 57729259986953) (lf 9371765743541136310324) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 7305793433487435923464) (lf 1908841) (lf 1908841)) (lf 3228009))))))
set_option maxRecDepth 524288 in
private def p30912 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17e40fb50d18ab611aa7c0c5431f01429e0e690a68f8f20a43e3508f877216e484744cd8ab214a2263c4cd098d0f361dc83cca19f17741f050cd81c600a2853c5f9214d400632c9000898b131429450cb88ca14a2864c3c300da0fa2804c5492011431e2df84bb0d1d1d3e410874e901f207440750c5848216f485a509b8b92426a861c723218315542c0509b8996426a3c5c8330f160cd285fc3970e4a0eca85ec11b02ea12de25b80370275161e2c383e09f7b00f404044db839a3ef226bc4d70a32136a85dc03d01090f761e083dca1730f8485bc0cb0ea61ec2854c54103491e8e3d1882300b642a285ac60f0c3d42ce2d28028a163113429450af8bc60f82856c05507c142ae35885b08fe3208c3f885928f5307340fd47398e721ea2854c7af209d429e17a81faa14b0ee401683cca1370f0484d50a38ec61db2850c23306a9427e0169090a137012c84d509d8bde3fe284dc42907b942661d190978aba404a84ac4cb029920063d988010c01424e2d3865a90031f7c4005091877216fc25a83cca06f0f0c20d9036a11f12dc1e645d187821742846c05f01090c262fb806307d10c1e183834106111d4e40e8752a11716b42d083e8a11300340b35087886a021a16ec48f204d0b6616e833905b142160c78549071e1c347b981b29f7b01bc7de5083891a42062a98580a0ff156432387129f970e847e5416d86be0da45cc416982da00640b44ff78d6e3fda83ed07d20fe3aa410c8ec6a0ff08741128e9ea0fb378c6ec821b1ba941ee77f8eb30572398283ccdc31bca0ae46ea5077839601140ee5075863e0c4418d8ab2a0e741cc72d8ec502e63a12839d0731cae05e4727507382fe05d473f5071823e052a831c50b20c5127e24f850b0e52160a282c5390a0a15f27c0c01f01563e02837c5d503c9131e2638528a0db0244061506b81c200a2834c3c10baa079409e80ab0051419e1cc8300a0cb047c0b345978b2a165c32d50638e5a160a0dec193204606f27d6c5cd1f591cce39987faa0c3047c0a8505f812203b27c8c1931f2214a282cc13f20b107f60e685f903f9417628b846a8b0b154c23541bd8ab606f22c1c5850a2e160a3c8c3350f3e1e4282dc2e9106e1e2640f8788a0b315040d341bf873e06fa0d4c1910351415e2ab857ca0ab12ac3425053839e08b401447ad87260eb2399c7330f5a0f82828c01b0b61413e2f383e187760f8240bc811102d413614f8354a0970cf41a7824ea09307342fa85b0a08f049425850458aa611b2821c5f500c207e2820c22b04f140fe02e846ca07b12f441587c9903e1f2281dc65901da11b281cc3c1085640de02083dc904f16c437a86810a511cee413873b0fc6159281ac35d07511bf61af86fc87970ee41e5503390421eb2818d0311d7607fc7545031842e082c74e502f80be0202816c05d2057018c236502993b2057c4e850278aa615f2812c22b012a03b2811c11f029940862ae83a30e31407e29f83d108a9407638a82f50501406e0c7838702b206ca80cc60b092a19ea80bc3970de61ac43908716a02b1fa43f5879aa027064c0de5011872e1c62807c4ed076f1cf43b74155831a159425c819a829f053c0088154876b072c01f85d30592078a044c3b7066e0ed2043c089001a021a806c05f010d402e37986b10e2e147c34250098ace401e387900590621f82801c7e50ebb207c3ae500187421c6a7ffc5cb0c193ff60e681f89ff307347fc4ffb839a17ec0fc4ff985e607ea7fbc39d0e293fd60e685ef03f13fce15383549fe314fc22c4fef8d361bb27f6c29f06053fae02581509fd3047c0b5471b8de61c6a7f3c1cd03e933061e08cc09fcb0f040e5804d0051330623f83dc903314fc294480b9042202a39cc739103132fe6608cbf0a511f4e3ef87a8812f065c04b476b8fa61daa7f1c53b090211527f0c45f08ba09fa3a0c7730ace1d043f64fd39fa61daa7efc63104fd3f7637981fd0bea17e438d4fdb8bf207ea7ecc1cd03f93f5e08f81649fab03ac13f4fd390661f827e8c145027e00a27e7c22b04fd3f3629f84d2837f156c0c980eb037d3ece0c88fb29f971bcc2ac86590e313f260e685fb03f93f1e1b883b29f8b1e943a5c81d0e953f0e09d87a70eaf20443ab4805903a20127e0c53b08a93efe41187a29f7b17ec0fd4fbb900a20743d24fb98fc21f3641987cc9f6f1d8c3f14fb59ef21f8a3e9c83310491f463f587d28e7b1cf43e84fb38a860dc40d44fb186de3e627b5c5431ed51c5637987149f5f1e8c41187fc9f5b184c3174fab8f02207c4154fa9845609ea7d3c73f10593e9604c86191f313e8e0a483db09b53e8641888249f3f0dbc1d64f9d817a06a27cdc1cf03a20d527ccc22b04a93e5e524829317693e567c183a89f271e5c3b1c8290ec53e4609281bc8eff20a43bf4f8f878a14a27c6c4a909d93e2e094868709a93e2614f8f8784560dcc1aa4f85831a14dc0cd4f839ef21e5a7c0c1a9034a0dd40a84f7f8a6e1bfa2e8c5d107b91e763a0879c8fdf1ccc3f785929efb047c0144f7b832606fa7bcc829104d3dde3ca8f7590661daa7b9c8390ee31fac3b84831906620c27b8c36d07593dbe1b982509edb20c441987949ed70644060837703511cfe39f8766834f06440d34f69831a14c41ae819a8ad7063c2a58381036515a62b5850f0ad13d9e30b834f0a51) (ReplayFast.packedGroup 6 0x1a6c26b50f584920772879c5ef0b96438e3d48ffd03c63e240f050bd8baa078a85bc28513a542462ea81e0a03b017c03f4fdd807e07727e2c04101053ebe01b83b90236002c85e4f1d80c610940414f1b8ab6404a789c041085a020a788c05d00fd3c1e1ba8543034d3c0e7df83ca9d5b18ac33a4ea1a0ba1152722c3e11c8a1ec212cc11f04b24192747c275103913261cd8304898b13242624003800638ea746c391075d161e01985868f7f15943c787e28b0f11e43e087bf1f7e40cc2c34e7d80b2422c13390b690030a7c16947c3854e41522edc2330b610b7e28f847080b71ff430040038006016402d82df0bb61f0c86c83eb1d4e3ac421a842b0bca3aa475083e10b7220023ffc2670c711f0e2ed82df1d3e3a9c21a901c8bb70b7c00183df09de176c1e384371d66137c3638eb08bb7176c16f8ea1085a3aa22edc00300b20b7c1f585dd07c240cc3fd85db05be0fac2ee86010b6e438c757474f87be11ba2edc2211d3d16262ec85888007000c7478ea288f7185404982348007000c7468ea280073a8c75280fb00b60b7c1f5841b000611ec3e187ff04423a842dc86010bb63a7c86c8eb08007106c2fd806109b63ff407d855f1d423acc00186590c96088474f83270e5d000e2dc825b07d63ab42ec86010ffa1fec7df874f0f3e39547ee8e7d00ae032c00184f107993a3e16f84231d4d16263df87c310161ffc31c85890c013a3616f84251d5139367d786009c8b1f0c23c4753872a0eca02dce3b1d3a3a9407d8e4505be0fac8188435085a3a84753805900b6098c3d887530196000c3d78fbf2122081c74f86db1d5d39262de808d006609040508fc50795391616f9031084a3a8a719c39d06a938c63b18f688f6b0cec0d447778b6a18023b3c55d1ef5179e29d845285bf1ddc16f43098282049a16fce3b1d3a38c471983091cfa016c3da87790bce01643b38e4b10660b7c7224e478b7e0f323b3c76702be391613181ec9c6340c48578ea2906705740ad8b668ecf392c53c43099d4a0c244198e4500c21fd43b38e4890670c244198ea51c621b9418482071c8d38c672690f31e0d0c26184877780c2021401d8115010d1cd639a80ca86130c2441986e51d3e081c74e43099d1e38cc752806306121fcc84783e90bae3a3402b8085010e010401d80ef1e0638c40468f1104d63c4c06582e50ea61dda789cf1d08063c4a788cf1b08063c42746c7671d1943ce020906980c60212419cea51066018c3f99068a1e30dc40d350ef872a06e2876c03b01053d9e03080829d1f3d9c75247358ea61cd2746ce8f08063a32875c7c30f4943a63fd8600a1cf3a7474f820f1d5143962e68458899f133c2e850e38dae3aca857c0630fe534d62ae81c09a6734cc69a85289c97156c0dd45878b0e0f2a724ce4b07da3922719c05f211a00443fc47778eee07b2718ce33080638c2847c5f307d1393672683f71c953c1e72684031c913c0e78384031e0541a6754840d1d4d40761108ea8859f0b3c2684fdd823e1fe27d1c51f08d93e761cc83029ecf3aa41fb8ea290673a9c1fa8ea29053028c01448238aae3dea410c53d0349207e29d8580903b17d47fe48138e560222408c55b07463dea005c75700151fe60b3816b0fef0e6c2ad8f7a8feb17ec1f447f38bda0fa20aac53102a907d603581f48fd7072c83447e9873a40723efc1cd1fb91f7637b8f668fb714fc7d1419b831a066a0d7c18f035d06d60c781b483af150c7ce41c38386075a0cec18d0339067e0c6819e87930ee41e443cf87720f3a0d9c18f036506c60c781b083db07140f6479f880e423a3b9c79f0ee51da63cf87688ebf1e7c3af47b98fd61ee23c9c7eb0fd11d163c987448ef71f7c3bd47b38fbe1eca3a6c7df0e991ede40987b68eab204c3aa4781903e1e023c7c8290f1d1cde41487368f7720cc3dd478590661e1214ec8110539110e40e84428f8720743e1478d90461e323a4c8230e911cc641087308b271fe42c947d98fee164a3ebc7f50b251ef63f985928a2b1f7428a47bb8fae14523dcc7db0a291e3e3ec851488871eec221478d8f72110a3bdc7bd08850cd63c783348e6f1e3419a429d8ef60a72005c73700151cd639a800a8e631cc400545a78b4e18ba854c1912151422e02c90aea0af14f482b507f80da422a184c3c3061141be0e5906ea0ab1bd482a5047878a411a827c6f320fd016e02d904e9f3f0e4c7cf50118de640427fcc06b1ff13ffe2f78ffe824f065409346858dea1a1211ac1cf04691c4e37987128e2f1bcc38b47198de61c620fbc1cd03ed068e0c881a2834b06440d241ab832206aa0f2c1cb03c9078e0e581e283bf072c0ef41e18396078230bc6f70c2d0fa61e183e88557074415544b1878a12c20eec1cb03b906ee0c981ba8383064c0e041b9832606e27bfc36b1efd3f6e0358fdaa003156480050e18bee432284ec06b2139408637990209f9301bc7e450df86920d0c18141f98052168c0fc41f5839a05a406c81f484b30334014425384a60cec12c50dd8c9619d2847c037211d436e06e8114a087145c2364f8987323e223b3c041010909ce3b383350fd61e3a0fdc061039a410c2fa826d04e607ea86cc061214d1de63c98778a1af00f486941fb83f60bbe1778354a1ab0104215908c8e67177439950d380c202127edc1cd05fe3f6a17ac1cd05ea)) (q (ReplayFast.packedGroup 6 0x333e723909f199d34ae10a821f1a5532fe0ef85c50cd618bc2cf8cbea40f0c9416b466183be184c330920724161714317520ba40a344a903d2051a2617a40ef8661067a0d3c12785cf197d48161118c66a403065428e8197225f3f9422a50f98a4611aa73ec08d01e639f285cc059217135fe30990489ad30f041e1843c9a6f07641274cbf88fe1832659c5230bd217b42354cab8cd6183264bc1950326059a0efc1df1a2d1f7604680f30141077e64b81df1966319a0efcc990fba325c0ef8cab197e34dc1118463197134de1118d371afe01346aec2151a7134de07e83f31c9132fe22e82231b1532ae28e845883bf08540ef8071195631ba0efc21f03bd32d63a480a083bf1f742f480fd192e0cf41a78255032a065c7478ffd0f5232fc7f2912f03be18fc7ff832507d632d47248d68997f34ac84e90a719ba350437284e31a6d077e00a833d069601242e5912f2092077c63bc69305ad077e1a58527214e077a3eec51d192e148c29387dd069e0d146ae827b18ee0854111821f197e116a697c8090fa60f2a0efc1df0d0932fe00980150696149c0268d3921f234aa63bc34f068a357413d851d0a46149c3ee8c97002600541a58cbf1a5e0f1c63b82170426321463990f98bde172485385b10db61a12697c51d08b532ce28e8cb298ef31dc026804118d531de63b803f1a5d35766558cbf1aba31ac63782231ffa17bc69c4d5d997e32ac6378215042e3ff42f78c849ab7152c8f34d3d832e064c9034cbf8a3a325c659c04108b532ae28e8197032a3f9422d4c97867a0d3c12a9209192d07e60e681f8993f0f0c2394c979ab60cf41a78255032a0d1428e819708b2116c1e08029039a09ec64e8c9f240232cc64b8caa996708f41208d3c993f327c13382631ab9327e291851d0a4e32cc1328cbe993b065c0c9848501d9325e64f8c97193a098c11f92009ab70cf41a782551ab6482c90281950a3a065c87c82412412480c90680291276199422c520d8a460f0c49e866508d948260ca81972411482e28e846308b143e664f81ff0416327487c8ca6a41307840e5859b005134a61c083a898df34a40ff821518dd34a6694820918d5480e9018217041634a2901cd3903fe355a6add205032a065c6ad92030052072c0ff8d3ca40714749015207821603b2902c1950a3a065c0e6802924070f0422d5201832a065c4928923005106c60ad81b0a24717ec0379122a3ff051c19541df8592077a8fec6210c4e16c28fdc52f1f2a1c028fcc6f70a5147de298914ca1ef052487b51f5892a0f5422051f38782114a8f8c39b02c606e28f7c53123bd47b629891df1f6e15928f5c53123be3edc2b351e9817a06aa8f3c1b523cb3f4c2b251e390623dd41c791c3036a18c40628472a3c3120c23851df86ce027c0ce4f459e8a384c1f98f4ea3bb12a427a84c0a3b71adc1ce91d98ab21c5a8ebc48508a90a062e981e484fb0a041a1827ca3ab0374325827ea3a7196439747238e46473e32491cea3a3155438f91cf87421c6241bc8370e19473605b81a4a2b71cb48ad51cb890215f28e4c0671fcd471e26d846ea38b43843fa8302a33b467441551c3871e154438751c18aaa15fa8dfc5cf03c145960949164a127168484942dd8a7a0b728dec1210d0212c2860c72721813f7e0628fdea37714f48b051b986520ec2808c559202146de0358fe6a36b173c0ef51b38e6e1e1c17351b186e2454a8d7c72b22a546b624c853b218546ae3908fcaa353121408a51a786e20ec28d2c0b71f65468e2aa871f0afd46862488116a33f1c743248ff6a33b1f24260506783de419a8cdc6290c4616c28ccc3830e19465e3949082a32b1ca48c9c48d0b05464629c918f8a0e0b728abc72b22ad46361b2868d0dfd1f463e884eca317123c2c051898c8e19da8c2c0b12309461e11580dd0cb20e8413f5185814a00a28c1c0d1012d460614f82d6a2ff17341ee517d8d42055c183516d8e5245b27d5c3651f561bfa8bdc7890edd45e62fa81f6a2ef14f40d351758aa612342be516b86ee45aa8b9c8310e1d45c62568126a2df07bc06a82788f971da43e5516d894a160a8b5c53d226945a630c8700a2cf0dbc8a251658d0e0b5a8b1c48f0b0545862479080a2bf04a416c515d80ce00a28adc5530afd456631580b904a9455e1948088a2ab0e5c39083b2a2a70e4419383b0a2a30e3c386914f9ee606d28a6c13103353eae7d582bca2970d241285149868609428a3c147034d45161c983b2a2870e4c13f51418a7a43c289fc6ab0e1944f63969138a2770a643c551398a0e14e42bf513781b209fa3adc75b03051f463e88838a26b02d40d4475b8ec61d6a899c39106463dc20eec04903b944c60ab86a1060944be2e581dea25b14f40d4512b8b9644a601f81e0a15f10948574f7d80ca3df2893c5550e2d391e25d8e469d1f019c74751258cca183288bc5d5222d444e0249112a247175402690e2a243012416581dd06ee41c288fc0490ba60b440f1511d8f9e13a211ac6150469446e08f82c702a1446620b87f4a22f01341ee5115809a43ca267c04b099d444e2e59111858e078a887c82f0e0544362e183caa2170a7c182510980d643ca87ac2c521e9441e21a803f211944162e981e2a2070a7c1cc8304a20316540f050ff86e63e6287ec0b908ad43ee01f806121e543e62e581e0a1ef) (ReplayFast.packedGroup 6 0x99c307863883af06440eb50eb8ab643aa7fdc3c31ff5424602690908feb01bc3fa506f809a41ba909c1a7035202447e85207853e051c90352118aa220947ba8831241f06d4902c2672385480e1c7870ca2cb0dac29b87631ef2066c8b28f7ea40314cc099836b033544fe2a6913ea2bb1acc35c91fca29715541ce8716a25f12042384d2b8a7634aa87cc5511eea20c40d982e10e1943ae1cf80eb038143962fb83e8a18f15242b250aba1ca1152828c2a11a99412e35b8304a05b151c2988564994b192438e9020994732946518528a01f14ec240857aa00b403c0d9400b811a00bc0054faf8a9e056c0d94f678ab6366606d8f7a9b171594802870c9af313c47c64d5d8aba0e8c38b4d538c8e40826a6c27b04fe02448ae4d4586e6452c16a4d418a6e0672389c6530d6a1c4a69cc48108b134d63b4882f0e0134ae246857a83fb019c0fe4d179a2e11c2263c04b098e45fa68ec5430351346624184589a2f417c034846a99ef0e5c51d83a117b70a2c5ed47158742192438a4ce98d6a42aa665c3a30aba408438b8641215532fe1d18d3485db112c29442eb85da0cc417546378c1e18da65cc4212129329e2e7824b03c1106620c806f0fe532862f78f67192f12743064c8f80be3fa217ac195032e0bd263dc3d1088131ce0368c9682df01940b74c6b80ba32823a8ccff1a1e0fbc682474982b23362330c01d20a1149e29389d7026627aa293c139026a273a212c66b197d0bd60e58045005104ee7da87008197345c015c13b0cc23464065824d03be01bc09d8661019609340ef8d1900ce00aa065c2231ab900ae330852308e6184c09d834b0a4e34642128223042a362c65c8d3900aa03dc2e7824d03be329c00e800d0056023482481e303c20b2411b868505ea096c06587510e921f72212c22318f504ee212852318d609340ef8c67027617ac6478c7300de019c665865d197e337e23f846c999731ac12681df084a319c6478c7300ce01bc9074c8f8d9e04ee647842518d6093463381df00d631cc09d81df00da148c032847299270c940b44c8f991e109463385ef18e61b846a04c8f98d609340ef800d0b8a078c2128c67191e1b8409d83251a820d3c1a2806704fe07da647c5c518d609340ef800d03c600742128c6703960d3c1a2834b0a4e0c14639806703ee09fc30985b10d261a12639c209191d0936022824c98d710946658c6b084a084c6498c729997085469586e11a89324e3708c92996f012c68e4c9d8086044239cc739218d19862128c66849b173c12681e0884b32dc67b8061084a077c3308c9c996f10941038cfa9943041c0ef44258a46109465b805d00c2018c02f8cdf0416328265bc425032a064c0b38cd88cc309343304ca199d204ec2394c858a1615f2212c425001a00ec0ef47c1829a0b6a2c3c195032e161a212cca1199632dc650808500fe1f040838c852406109421a8d4d03fe000a642c1950a46065c0e68c849997148c8164cb79942148c2e781e1049a40b40ef4ca19aa604340ef807d00c232dc2e781e3058e328265bd04b1a261714335860d0b3e18ba650cd53021a077c0318061021611142e781e319421b946894ca183be013c6a681c51a1e0ab42708cb71af2332c650808d1f5d354e043807f086210cc21080611a9a082c6c584e11b3135366a984e11a9942b637282d6a14f0fcc1f05095821a43b27fdc195032e073403780289ae3064428e81970186011c2294d658aa206d26abd0eb0795352629b836b0e0135061048d649a7b3ddc1d44d3380de3fea689cd13041633da68ec1950322425268cc2090446355a647c21f1a9104ee00d801d0bd2323a005c00b027533763c587e0999f1f842b14cbf8b8a183264cc1df193203cc07e8caf00ba319a2c3c59b0b3a00a20efc587197e00fc0ef821719e532fe2c3807f0f82161c65ac4970109077e68987c10b0e077c1a78523068a171433584330c1a17a42f785ed04f634f42394c8580520f0c23647c18a3a161c3e081cd190932ce1e1846a993b33cc1098cfa8f83161c0ef92010f8243e490185c51966109430686691a491f0664e87c108ce341264ec34f067a480412781df0a4632d42ce85ab08e232749014cb58b0e1474642c455190306540cb83c1008200a23e0c3df240243e490181df0c260cf41a79201049e171464e4661807e48222c3c661032a14740cb8ccf190244bc635400587da00cc23c85870f82001465a4c8199021984291846b067a0d3c0e9824f03be48143308c850b8a32fa667c2150cc248146408c850a4614742938cdd1a6631bc6678d2a99bb19849004ccfa13a429c66e84e71a8132fe3098c9d8cba18ba642cc85032a14740cb8215225e34e2640d2051a26198428e8455190210643fa4c8f8b8a0d2c29386130b621b6c3678684990319840ca851d032e44bc6374c7b843e35c2330d2051a26077c2e2866b0cc2327465f8c7b0c1a10bc64084df191e1b1c6494c9d8bda17ac64e86df192532766478c7b09be3202330cc9d0cc2148c66785ed08e5333e64e866103be19ac2e2920f197f107c3064c9d867a0d3c65f824f03be19ac3308345199e0fac7ff827b1939333e0cb8195067a0d3c65f824f1fca198467f802d1a321ebc7df821f19f61b6c3729113199e347268ccd1908be34142f190aca41f148c239520d94462904905c2851429))) (q (q (ReplayFast.packedGroup 6 0x19da95dc8130bf1351e8cd8c998c2e16c22fcc28b17e1171e14a932326624c3c2e385f90cb20c94610830d03ce08ac13f933d16ea0e1c062854f02be06d43b7878925a60baa2fcc5c7064a4aea2e3d30f052a4cc44c789932646171c37985f903de32622fcd32304564c3c2fc85c7a61e0a54998898f13264c8c95d829f03de07c464c933503b6487c2e3872f1a8d4aee99882952576308299bc4a920094aee9988295188a4cdc5ba8551071e4c8c11592bb04fe18c499c52bb96ea03140da876d25763dac58f530f852a4cc49918fa926764c8c115930ea6734ce40ac8ac2a67b4084365924ea6772dd432c8f7318894ce662292cb871e154496591c2a66f06fc991533599321bd437b85b08bf3196480085f924d14cce1f88e08a6630ca49984f73871e3dca95dc36b25754cc67cf9322a65f0a7c1805323852a4c8c931532d848e0d52995d01300ca3dea991c329264502ee1b981430176068a994c831227d4c9e01d807ea64b41ac0dc505f98ea088464345c786e6171a812d02520be0952991c29506e60eb493152eba5d637e2916c5412459171e0ed85c705a9351e6bb8db10436351a990c05d00fe003c076531f8a9e0e3c89f815f25954c7698e8219041a3a7298ecdd70402375298dd31b041e08346f1531b9d7608946eb475b86d61d6c7c2531985860d5298bcf231bf208647865315853e1adc181531380be05aa95cc36b25714c4601d824ea61f03ac13c4c999f124a740cb8c99017e00a27b9c22b04f23ea406286311ee63592986c1db1a894c2e03087a89ee73dcc8e147598f0a1d6296bc3a125ad4c2635b8d5ca60f12d47975305878e12fa981c22b1fa93e1e1cf8f86a43f18a490f4fd5873e3f52980c0bb049d4bfe060824ea5fb055c7c6c4f51f194bee0ac82e8a5f3055c80952f79016200a926c54124994bd632392a8a5db45e497652f38aa2406a874c7ef21d14bc606092ef8a861162976cfc9239211ba975cdf1040a386a974c71d0e314b6e14f92b51f121bd496d52e786fa0c5c1d446bd82521af2972c15d0d560baa971c321062a2ae2970c35f0dfd4b7e323871a9fab192c7ea52dd86820a848358f7aa5b70a7c7c483990dee489a96cc60b087d4b5e32a864f24dd4b5631582529997408431d8ccaa5a71a848004767874615743b347198c8e1c62968c04503454b3e91f883aa0a30d041a49050a59b192c2418678a5973dcc0d95131a40644c40d952c78ab6192c96352c98a32116a963c0eb23c149ce0e89272a58b08ac1d086490e2a49a42fc8fa8a58707c47d452b187064ac27efd1c31fbe3592960c835227d4afe6928d271f114af67d38d40a5773de43b185371a821c0404c861921fd4ae67bc876306e614dc8b28d410e024aae1a492aaa56f1bdc1178354a56b0dcc0ed869905a94ace3188470a4b7154492d52b1904a20bc87cd0f9247d4abe02e8082a55b03040d152ab8132186412a52a98e3a3fda953c6b7249d41ae073906a8e33156438c52a5844e0942951c5370e014a8614b878aa53f0e2c0da50cd81d2433294ec19505423e1a94dc53706d64a540cd52998d321bb293fc0e524fd47a60a191e8a47b03241c5923ca52f07a475a52959f4e3dfa949c4951d594a461e984569f773eec30f528f827a050c0145271873a0a7c305871d20163fdc35b92710c7619046ae8303060a1984824802702cd1f7e1bf838116a91d9e3ef80670ecd4a362588528a51717d4944c06b1ff94a1e1468bf0a50b14ac7c745db86920cec1a785daa507057c53e528186920cec16a527f81be00a293ed0131f2205aa93dcab902b62daa93cc2a30d091ce639c8e46a4ef0b5416b804903c124e649a89390b6149d64e089c50b61402e1518693201549ce1508028a4e31a64374526f86e63e1c7cd82a30b6134d61b485371a6a48a2936c76324511af634382da8d771af435d526b827a00a2934c27b24ca09fa2edcf9b0bb60d52933c28d05262e4a932c0670f51498e1458bdea4c31c746a9525f85460d5292ec3c1078610da92dc0c90369095e12b82daa4b308bc2d8525783b6094a92acd3d20351a0634085b0a4a70a546214fe780c23f9a928c2c106a9493e2ae83a30e3549360a381aaa49719542d846bb8d7616c2924c53f2461484e2a09212a48f1c747e5524588fe115a90ec1290d0e142490e52438d6e4002920c37d1f2948fe3ce83a8a47b153c0da523b870206d291cc47f203d48de1bb80c104a948d63278616a4670e6c1aa523187a2114a8a3c375228d48be0af854f036548b61b98147018206aa915c509028e4872914c53723bd489e2d8922503e20c0a12bc34904ad489635986b90b61488e31e86430b61132614f84c8a4430dd40d3521f86e6076c1158250a43b0f4426b520b8466185a322c63f0c8a16c2650c433194147ee1af91fa9f03003c7c047eb80961faa903c69b240d35e62a38d78a2a30a3490550a780aa429a0d8c54f036139260798e48a29b15448a8510d86c64532018c03122190a760e4829c88870ef4221478d877a1e323bdc3bd0ef5480e2a89202a27f0e2489f512f8aa644ba90dc553201d35061b58d408e2715643894d398a7634e265cc0631971486601c910ca31b14cc8c6509f8812427a723c0371c8d485e02f9064a26b0ddc89a51478a82451a87ac04521e944660369118a42b0e5441145e38bc6) (ReplayFast.packedGroup 6 0x515e1c58faea8ab476ca2a85f9234a294aa2acc17289a51446cc8c5b16662e1c617831128822b5a8dad091236a41dc22b5453863e2b5aa26c3270111510614c8131278a51341019440a78b0a641b1813125e64f1415d544d871e0564a2654518bf2294aa27c36b0ec63de46a092a30132508a6ccc55b072a3662a26d39325e53e867d08700a8930a64a1a5437a0ee07740d1527b9d16494e929927aa85b0e1ca1b5381a84e50b42d85283a0de07942e7845285570aac1aa416fa89205ba929c15d25050bee984816a85570bec15545f9a4a64e042fc83972809512e01f807ea893007c00c80ec8d033e3c3408528a85b198401180eca78f0744012801b02ce0c2a341c38706220a649e342ab82461a0c15553cf823e06e29dac55b25f14ab61bb92ac8bf3316c2e38c1724a62b5c18f938106de17e4115839322a630bc14c8389279e2ccca198b87276a3dcc0ac876f03ce50b2a23c3951e351c461c48710a4b70e3492d544586de454a596c13116593f7e1cc8fdea88746d483b906f257551061c4855102b2060e0c181b2a87f0d7c380543d8d0e1b9aa1dc25d05cd209e2fb8826a87304d48ee54378ede1e2497d543584520d8439b543386e21d4a91bc62b246d4bee14c831325f550c61b28702857b1db43bf82bca85f003c00f8150a85b1e24173542b863a395aa14cf7727a54f669b4876c9f0b3a7c9ec8f84a84f008400d80ec8e370e742ac94210c9a1c6aa12c31305d1508e30c8252a2770e1489d53cb86c604c49e5910ca84315642d886bb0ca61c6a9f3c39306de4f9a9cfc38f273d507e1538302a83b145c238539987064e62257c4af0d09416e1c487110d56057482d541b9c5204047615419a81e1c3a7d5c68d0a6604d47d5541786260aea9e7c131279d1c462a68710965b04d45965415a7ae3e9c8c6540f86d6503aa09c31d268e4432a08c4831d59503e41a883b281b4da491f540b82ba4fd2a04c2a506090ac6412876106c63e141588f7ea79f0d8c29b93cf1f09501e1ca940586de0ecaa01c37d070630c2a00c15b030d4ffe01080130185389609c8e24a7fb17b42d853fb873a1adc9fcc7210e2d47661ce86b70e4247629bbd3770ec94f7638e9308a6d30dac9ee426f81324da211ac26f04694fde28486f0a7eb0e24355905b227d4fce0f78278a7e3094402293ef8b96078a9f6c2a727d71a4482a53e9807e078a7efcf75106244c41a48fdea7cf08ac7d288350eda3f7a9f2c1310eb54f8e30c8456a7c3058c8e253df8c564d9a9eec7631ef23e1415b8f7ea7b7192c98753d985723dfa9ebc3630a6a04e40cd53d58f2e4f4e1be83a89f4b0dac29b87631ef23e927efc38f1fbd4f4601e814aa79f1d943b48781105e0aec38081d30c320942917c387245d3e966a08fa50e014f363b1819aa17b013485e53cb8eca4f263c082baa78f057c2a782e922f606ca9e2c7810edd4f0e1c983aea783004400c807e8d2f1a5c2d8510f8a6e0dac8878d40a77f095412893bd808a44129a0d3411d8d4eee91286c927730f141e084d0a76f011402182d2a76b2b5c9798c5aa6d74dac3ca524b8ab63e3a327c64f24954ece16b804905a94ec6011801501854ebe2a8838f036535961c78d64a57714fc22d45c78b8e0ca495d539f87523ddc97952bba576171e2e3939ea5c74b8c610831915854aee95d93ad86da1eb29d5c3191cfd4ea61078df8a74f03ac23653a58aba03ac875865920024e8e238847308fe43829d0c2310156025a8afc68722bd4e7e14a829117554e7631880c504f9471e8e3827ca7370f447e65399a59e1c3a9cbc231012d4e560e781cd04f54e4e8bd82e6a29f470c1c78551229d1c463558710a7234d3c387538f853e1a643499226a1431bdc85046518ca2195c2d8538da70641b29c5c3d109a14e260b1816100514e1e07590eb270b4cfc035827885c70e242a8920305c606ca92fc6f524bd4e0e021804505b14e061488bbea67f4cfc13f537f9bc6375c1028dd4846b025411a537da64e00ec00b80c2a3d3150c1ba91e8a6f7191c23853798ede4dde3ae8186a4d7451c1ba81910a86075c7c0926b24414dd6036846ca6e706442a18f8ea26315441c78f75106244c29b8c2d30ba60b5a96ec39b06054b462ad92dc82870dd40a192d105b14d86036816aa4670a7c9195267a4ce4d829b7cf7503614cde2a784f5266d0cd63b88334a6db0b542e7927683071dbc3ae8182a6d720c490153698c324d9e2418ff0a6cb050416b531b872e4c6a9b1c72126114d865ef828717554d7e2ac864723c13e0e7c18f7ea6bb0e547bd535b8a7e114a9acc7650eba06129abc68725294d5634c869324454d4e699846ea6a3156c8f04f71872a3dc29a7c73f10714a5694a9228a21f1da4887534d872e4d3296cc48925b14d3639283b0a697149428d84d2a6371c9438c4f21a6363c846ec534982ae061a9a3cf93075140162a79004a68714d49a153458a6a0d749a1c13303354d061028eb4a67f195c3d48278a4c70a54931532d86e60b04996533d82664772980c37303b24c02988c37303b24c4299dc015004e053299cc3950761171e14a85c725760e4c1d0839f1ed6310c58f8c4516ea15441cc8c2106f618ac87f80991a821d847ba815f03653c8611182091e414cd68358e4aa6630dac7c2532387c611ba95dc29524c60ca495d530f8906)) (q (ReplayFast.packedGroup 6 0x1b472551798b2a0fa263dc4890a12182c63d414182821fe472550b3a8da20e2836c287175d41561a0833705a940968bc91f11ff91a7615192228d2b003c2ad935d037e282a0ded351001f003c32f86630c96190c31e81bd06e61a74836902500ce3c8434a86670cbe1b2c9ad83d927020a8c82a506d837a003c34e80e701c2198c7478f210d36197c1b98cb30cce1b2c371853f26b60f643ed91f3244649cc82a469d8e561a72828c12102993ae68e1870f13f20e144fe469d8d3a003c3318d179d1e3c82659c1cb29111a7600784670c96198c3718e8f25b2524477646958d3a1a549c044798c96282a0dec00f0c964dba007c483037a003c83684790c56487c115869b21fe43746a280bf0c061b1c0e5853f23e6351c828905488f3003c315800f037a1a6c659906d284e0dcc33a90251a8a180c30386c7003a01a482e8d191a2e091428f92791a8d0c261e180e98a4211aa007c48320da06f434d8cb3001e03a40719147271a0314a38853f08aa42ac22c83c107b6188493981fd08f2132c261816905b20c247f244798cd2096c38e8fef0d4242cc23c41fd87324e549dd9055244d003e83681bd0d3632cc8a3938d001e1c74a38853f08aa11641e0866903fa132c8df82d883fb509c0628fef0d42457485981fd1d7142ce782914d09f22742659d06d037a156c07580e70d3642cc92685a3196619bca4a524d86e6493416a82d903a20524968524d86e6039c07081cb03b241ac9399364a167120c0de869b20da451c9c680e701c2156c0c98cb30a7e407c22a90ab08d60f6c8599273067e49da866c375249941b639584830dc23ab437086750dc606f434d9493228e14fc3ed906d237e11541e08a0b206207348668c93095a0c22a49c48301d61cac3708ead1415523603a818889a70a8c269546387c617f2919c19324654a360a682d88b13518c4ee444ba0ba47ca0dec4830b123ab40de94930b120dcc225866f0c06181c36386d30cd235140e581d9291a08ac94685190a2e49e46598d46837b120c0de54959ffa3c820dec55b292616246598ead01ce038430186c70da619a46a281d9290a06f2a49c5890dc25042a48cbdb0a0613f44ef828b1539417e82f948f843e088c6b9548d89063ab4315800f204a4a34034905ca9174a3c0d34f4986ba0672794cf291e920fcc7a95489839e0942a37cf291c0643961f88e0a9e530ffc2058f3c9ddb3ca46f04589890651bc33a85890e56157c225871d141603a42868eed21ca1bb4349948920ba41f4126911708a95226a4383c323fa17ec79050e58c32120c35090e508d615146fd852f06be1c04412883123320a547825487839641f2a37c72b0896120c3348a0b01d21fcc82e928d08a6011c22c4eed9bc2087c76245898e56112c241830d064a1b8437186750c32282c12d847928de0a546fd44799dc637847768eeb020610442c48478a8df51bca34c50309fa277a9b7c72b1415326630186070da619a493b81d106923262794c20904463ca275cceb904163baa946c66908a617241ee4dfb89e213e45604a17942e28941428a42889712243058ead0895095e02682568897112c244860b08764b64371909120f936ee6dd81011bf506f61b980e124e64ad416b814d095e06f40a68343004a351a8fac9d109fe280a782c4f913c9362e4f884ff139d136e2a48d8a88cb0a84946444b9e0a0f8c1e184890c1619d48fa844b08821b8c36486d526de119419b8ca720620b6426d902306094dbe0e8936e88cb4db416a82d7256a188c0e5814d095e16c2225c4890c1619d430c80cb07c611941e185cd08964a4c31081e12062073469984db04e243348fe8827053e0c949c784aea3eb0f8c1e18489002647d420b86e30d921b549c1845523fa146493c536f854647f28fac60b23e94a361a682a325193c161ba80690786031438e91e91e0a13bc39586e30d921b54a42801f0122038407181671a6606a418394690a564dbaa42c37524e60b5c16a81cb251d3c161ba84890c1619d4220844b089e06a26f9cf051be607fc6f64f05842a082478254838a86114a9b7c54b1ab615941c783870fc24dbc55e548186be34a2a3fc6190ce951be519946f147502ce059802886130a8418450b38a7e115486583e907b612b4859547d8b9e44a27afc0f701f6377a269c69520a90b4684884d305a21342007c00f001a03b25edcf5f052a2f6a7afca3b143b0a2450e4e2b8ab2493c1d190e1202536e63b1819c81ff3d347af83ff1c2103d607b80f31b7103c607f80f51c5603c46ef40f581ea03e46dc547b80c651e601f8082a8ef3f4c0d940ff9c82388c07f8dbea3cb152c8f281b2a8eb00fc9575251858a4942719c6f3053e38caa39c5470ac9512e848944b0881095e1b980470096095aa38d4711c5603f46ef54718202040c6dc546f86fa47eaa2ec06500ce4cba505ca0b28b951b63c98566a8bb51745c882911435282e14a8a0aa8d718ac24192f0a8d351ac14a9468a8d727e414489fea8d30a2c5a74d1d816e3472a33c54b0702159c7e981b4a8cb0e2c6ad51e78a960e048f34a0b85120a3c505546389fe2912a30c28d05262a0a274c54709d1517e1b48b90a8bb0a2c1418a0e8d2f150489a46918d221a5aa2dc0b9090a3fc27b3c39b1ecd51661c183811711515606d8810a8a30cdc38b527ba8a23664a2a816924f5) (ReplayFast.packedGroup 6 0x4cbe36386cd0d86181c968932f187e1a349aac4f31ec94ce679a84fd2436310a997c6c70d9a1b3c30385c925a218242e5932f06363cd420083ef081239b436386c30d9e3ce2736cdfd1e663c3c79882b900c639b401e848501054cbe9978c3f06363cba997c4f31e954c7619b833921c21fd4180531588ea4d6a978c51f0af54b66a298c16a5a31b1c3678088a5471f4c1e7529fa55e11ca93cc53f09a149ce0308ffca4e3084c78c4dd39ba606042048f2e9ba7381c6fe83ef02f2383c8708dd2a49b02e412952358a72134428f857e9e2f3c5c1f78f14a4570e4419383aca42305641c391e49f6b14dc2b08fb51efd48263f192078ec63de46a08d4901324f8a851d331214606ca8fbd10d23eb428c7d751e38532502a8e4c54906be0e0c2b387e10fc61fb44188f790f3a466437f83a90d421a1c18686eca33b4634346919ca38b0d8c0cd51bf80ce3fd28d0c38d09b544661929314a06b0c9493850078d3648aa7c0c371267108ce11992349ebf0dd49034f0586c647da257c0e3272d0aa615484ae9a9b0d3c0658619067a095223dd3951a9911062a891e284b3019412c42c180da4712007c2c1001e124477642c5858a30d427f8abe858b140c27e8ac08583003c2488eb9058105061ae81408583003c24881190882045c06e83250dc24724160824d20610b06220800f09221cac08b80dd064a472438e83a50dc2035c08c867508f640c416282c09b730d9c6dc876c85830b04848804524120d5428d84528883003c24884411ddb02e408c4eb981b6045a720ce4112ae51944904e419a8a0e3c1c688f68c4f0dfc90844418c4e11026a2c549200e159268bc38306fe0df45ec4441801e124408b80d70232351468b8e230cd2113c220869c9c4719d42c4c6030b11351600784910232388c3348d449c47003c248811908de035c06e86750c0e1b4c7fa938303c236fe98e8dd9042a3a7a267c2d5099e0b4a6c5c3690dfd345e68b8669001e124408c8d45849a41f268bc00f09221b7c33a4a1786ce0672313c6631a2e189a4f6d34f1ed125de9c8819c86af0d5c380482782761592313d1a1001d188627b83e389e2268a0fbc977135e4c7c4854141a68e067200bc52f0ac9003e0fb865f0cce192c007872b25e2282a007c71d03ee197c333864b0c62005c2778141001e1cac0de81fd0dc61b2429785650fc21f8c41883e30c4227dc8e189e68c430a7c3b18d4122ca026419b845908ae0c147f6911920850f8e0fe85650fc220c43f188271d7227b450b42df819251920fec5490a9628220fbc017001e157c36a86e303ee06448a3814309063e04237850d07860f94a4241f782821cac00b86c90dc61b540fb84ef001e1c742af848308de507416f8675037a0f0c93c86190c5618843138d45053e0f8c28681fd14150f8e31583c307c6105c8fe93ff08a93516297882706d61c044168793205932661c08fae97b701ac83249ed8ec6350404c837304aa0d248b2482793ee27b498f89e68ff30e0481a47eb84ce359234ac7f508dd095e064929e83ef1b7c00bc72b03ee005c331864b0cce003c0de82570d2a1fac23c46958c9634cc79042579bc23b8c7758eed082234cc96c8bda802f120c00b800f1d5a0dcc33786690d2a0b7c65983c30bda181c36386d324e507de00787f90cce06f412b86430c961a543f5832503ee209a12bc72b001e1fe433381bd0c961b8412b8d33104f11e477642578ff2199c0a0801706e6197c659864b0dc20f0c38e83e508821b5c19286cb04ae34cc1d290311a26076c160922324be12bc82947f98dc2504400b46958cde1a523f5c489087e1a56331846e8b13182c1f442d1a8ee159a150c5fb0b6105262a587610ec63dd43f181b501f6159a078d1311049005e150800f002e198c33381bd0fd611e496c83e50d29005e24182a10b120b447f791470d36003c237941d05be1fac2fb84d502921fe41f48479002e030c07847f98b121a6c00782df283a4e2a34ad44b20f90b462c4869b0542003c337941d05be0b44940905504fe4dba2c4c4830b1103d607a8dbf01fa388a2c4c2a1001e11bc2c4869d001e11bc1e182df0e560a8434a8337067609fc50545898b12003c0a0872b05421c7430587eb1bf647842a2835f0cea06f430c91f51b163c14951838f104a3dd441881b309c646623f5cde11d8a08947754589801e11bc1e182df05420dd42c486950d3b1fd479046958d8e1b4c93c8c988b1350741ba81a9244211bc305844107ca1fac83e447989ee13e44ee42a189060a82226d4690b110a8639584790e560c9400791c7141506f67af8dbf020639020a0c00f0ab61a541b981bd0cce0a84226869d0dc61b540a0846c8d3b1134150855f0a1911361508509054206f4333865f0d2a156c00786e30daa1b242368d4503b2076c1b98cb307860f942269223058612bc0a6802920a602a412a444d86e632cc6a282d703b61a72150c00f037a199c2ad846d001e1a540de82a11c960f4e036908e85430dcc32f8cb30c7a199c331855b03264b6422083e51ad24d5412b82a10dda35140ed9223104e0a8c16b844d04aa0d0c9e7905285430dcc32f8cb326aa1b2c12b83d32446392c96884af0ff105063fa8141249a0b5c1a082a1237d49ce93c8d478b6208bc6a3524d853e0e6c9f0932ea1cb380c8728e16a37f4d840dc41418282)))) (q (q (q (ReplayFast.packedGroup 6 0x172c78e806f06a20d1c6388fff04f62fa41458a4898e3180c2e5806f0dee1bd40e585b110c601cc4504c6186a231842e58f1d068e042464485ef04f631c40934c898b961bdc1a886f5067e072c2d88cab002a09540f04c71a37e082467c41278b9601bc093824d18e210cc78e8c890216346c6588e7d19353226638843328ea3182638c1270cd611fc7ff8c71040e31d43708c94824f049c2e583df0a4210cc8958f1d0b2651d42394c618a420f7c2e58f1d08e5164e1a8833f0b25049e0938c910d8e3252093cc950dbe137c641406f98c23c9c85e83eb222e049c0378c892136341c63483fd1a213c9e093806f1a0e31a41f98d009e3b17a48924c8b8a361154126845299130cfc28d834d0a4a1a6c85684d498c3318468a4c7f9e3a31f41f88c7898c301bc0938d0707fe31a23bcc66d0765164e0868254824f049c02e852100de11b403783eb06a20cfc043810d1a0e164c1f88d011e4e42422c9c06f024e017400e85210dee1bd40e58d150b9616c42f48472824f00fc1f5808480df0fac093806f0b25049e0938f25044636042efcf250396175415082091ab1164e0e5812718f217541f3c2a118e23c941058c8683db3cac848412787861bdc37a81cb03da16c41f381cb03da0a8479a840b07d6049c172c20b18e1049e0e583c306a20d34292803f28f6078484690bb024e00a48c2918284d7082c6aa41ed9e6a100c203840b07d6013c63f806f807e41a2027c5d30b9e16e41dc8347069a117c8bc804f00da01bc0318c6518e2320c6448c8d18c2177c22e8c8b0c1e09ac0f68c910da20c0479941ed838a19fc17285930ef207b279acd151e4b072c2e58f249e671bd437985f70d7d3a666d68d811b5e334c33f8e9885431bdc37a83c305413cc6024911a9e5f0fc47234f2b86a20cfc2238f27888a0952792c6f70dea0f0c9fe4f1d87fe102c6bd4f198dee1bd40e583c10baa16c26c2c5bb096a0f226abcd8d1b020fcc64345b78b7216dc6c2447d8b7a355c23e4f1780c251e21f0c72b06524f0a000c3ed0b7a0f8400083ca9e2717a4331860c9d330adc39c4e6da6fe08741088e9c993b00f464e4e3782664ddc9a14e218a76420a70fc49d1c3318ac33b4e078de64b5a2f5c5eb0c1937e609993311f6e17122e0c39727f1070e2ab8395202500d601a85c1038536f621890949b4b0b249de480780be42ea33ece071bf2383a100c3eb09e617ac36686c70c1a19f400a800d0026201c02082010fea3ff43d48da5244a19ac332920a84031b1c78a867d100e0104367804d040136966d28dbd1eaa0fe47b04dbd87fa103c7a84da59c3238541fa8e0e84034c5c10682011be1201e33e8807007e1b3478a86c7215e084c736480787d63c5436686c71c0e36f233ec4f30bd60fac36386cd1b4a201c3618f150cfa36f66de8df90fea387c20482091e55387e1038f249bf33d042048f549b7b3c543638e0f040e1fd46fc480789e61b1c36685eb0d863c546d2867d1b7a201a70ec2091e4d36f610f8f14900f1b1c70786c7083237e41038f148cfb0fac3068e0707820f742598e3707ea0ff47108e15088e11143328dbd1c3a387c12085bb0c1e187c4038817042637c40e593ef03c20ab41b9868f04aa19f492c4e379c320fe42418f609c0f381c70c83f31e95381e1f783fd1c0d369636686c71b4a38dc77983ef1dad39b678b8f189c6f369436686c71c6e3b8465c8e989c6f369427985eb07d6183436186cd0d8e3c4c7a08f551eba38dc2df8401096a00cc736866b0cca3d647ad90c525462022789cf1d09e617ac1f5860d0922369436686c71d333bcc76b84011dd136966d286c7215e3b826d2c6c70d9a3c5474c8da51b4e081c1098f2b21f63c6274cc3eb07ea3a6427985eb0c1a1b1c02f8f13093a3ba274cc6c71e5e138474c4f2f89e617ac241860c9e2b1b1c3678eca9a5f00cc69790c49cdb3d1c1f78f509cd30ae473446098746404a2e2c4f1205913ce96886070c1213cc2e28c3906422b326e9c53b2345171636386cd09e6084c78a44f38b8a1b1c36686cf0c12181c2e492d11e6a3cbc6e984f3267230fc87b8f309ba71b1c36186cf0b921b34304860725a23cd461c8e6d18964c1c79c44f38b8a1b0c36785cb05b21b1c30486070b921b3479a8e6d09e62b4c7978dd3007a3cc2736c6cd0b92171487b86c30d9e172c16c81470d8e18243038f350bd63cbc1af82d902523cc45948e6d27a63e4c9984f3187de102479890691bf939b67368f330d6e30a427d8aba9e67314c27d8ada9cdb166438286bf053e4ad416a931d1e620a3c1f78bb48b8b181c9688e6d180e17141908aae8b8b1b342e48f650c0e18247368c0d0d8e1b3c2e28f351e5e10041f784091e663cc46fe8cb925753d963038e6d0d8e1b3436786090b9617246098f65246a4c1c79a52359826303427992709ecb181c3048e6d181a1b1c36686c326a939b636386cd0d861b3c30486070b924b447368c3906363d94625868d1e713d9618d8f651e6942ce2a490b323313d967b284f915993d9691a8c4e9cdb1b1c36686c30c0e1724968932f1cda4d747b284f7246a310a736c6c70d861b3c18d8f390d8e1b3436785c50c12172c2e4831b1e6a3cbc98a8e6ca6bb1b1c36686cf0c12172c2e48f15056a3cd479784011cdb0fbc2048e6c9e2b17242e58f191e2a3c5c20490af1be1) (ReplayFast.packedGroup 6 0x175403790371e3217c40e2820b079a353a0e2c06f000e07142168d14838b11d4003806f1e6a0134290903f010901be003806f038a0a842ef80071e3236342f782091a9d0a8611181c5800e01bc2ea81cb07ce31f2037c3df08ea1bdc00383c10dea175409380071e320a840e2810300aa001c78c85d700de39120e2c3df08ea071464342a184460b92085c5f101d1016e2fe84d4800f001c23a8c8a809f36147df87fd0eed001e003806f1a16016c30c804f058e042c6c68d81190e16f465c86050541042e2e58f2518fa10cc8958f1d0b26042c6c842c7809e001c1638d8d05921b846cb42c9800e087c6b642c79e4a3454027c04f1a16001c68382a188ba346a085c03f0c62148494f404f9a16016c30c82a1009e00fc031842128f6164c8bc81e0809f0b2468582a10bb2016c2da806f1a5e0b1c1118c5f1b4a323472685d900de391c63185fd0216320c20e804e858f17fc82f42a1800e341a02dc00700de0a846bd8d8f0b9e0f246c6843d18fa00fc0f182ad044235b41da82c71b26016c666443d8792088c6c643c98b9e19ac1e48c7d0412353c23f8ffe879300fc6508d4f040e365c3708d6c8543072c79283c91b52173c1508d590412321c01f8063084202121e4c351068e0f24218c20b19f10f267f08d3280b716e472387391f7e163402d41f585e607d20e2c5e901d1001e0038c8a824f412407440018ffa1fec7df903300010026305925c800f049c0e28007190e002426f84e11b5e33ac7ed8d59041a35cc3658db0838b001c0e282c9844631e20e2c127001213bc00386f520be07142e9911f05924d2c34f41c58012001c2ee806f0216088c646410b896a0f22003c1270216447c1da8d15038a001c1108cc8838b049c08583b50b663452003c00902160ed400381c50d8235da0e2c4df1ae9001e0378127001200fc0859105055a34543cf87a120661e9c3ab817f096e001c867410b824e34540e2810b0862082c6704431807e017c65a901c879b137c6b041c589c20022085c00909c200240e2803f06a20d1c1e6810b09be33c2085c061203a0bcc085933f1fcd0f3600484ef038a049c37641c5801213847ed90d90442338a004c1c5079a15841e681c50012349c36482211ae907160048d210da200240e28da287971e8c72341c58d96369a019d3c102a1002609383df0b6e00240198d9b079610f2019c0090b6e1794093806f0dba10c401981c5190e32342dc86010ffa3efc79784e718c6319479884b30d5d07162db8033024e07143718db0838b01542f2806f0b721ccc38440338dc63622004c5b7001218dc68086dd0bca01bc3308033038a16e437c84b31e621bec64687090ff640cc383470980de1802383c5e5214d1bee2dc85e5097618043fd9033214e318a37cc1c50bca1abe03783c98b7218043fe8fbf07910716093866100661b742f283bb00de146c2928dad190e16fc33f86af0f421be437d84d90bfa16542e78ff91b5235640e287ef0c1e36ac3338db08df72b242868073094a291237cc4b309763cc466946af8b7e01bc72390a519a612cc798466189ce336a31bc1271b3616dc1e58223190516de2db8d108c0b34bc65445b7824e139c82f803319b516ce1108d6a801300242d986e31a2116ce2db85b3001116de00481271b361b8c82f803309ce33aa1e5c03f1afa16e42f2806f0a3614941da84d11b3e18043fe8fbf1e5e139c668911b19cd00ce01f84312119002600485e5024e01bc6d88db51b1216e430087fb2066118c86780591989002609380090b2a0f3401985e50d4201bc1e585b70dd218043fe8fbf0bfa36dc6c48f2f19ad17f6024911087970f3401985e500de447c6c48cd70b7200dc1e54033879a1a84318812707be00242fe85e500de00cc6be85b90c0a18043fe8fbf09ce339c03582f31fd2334472386d71b3d18161e685b3806615861108d6e80671bcc2bc872f0dc600ca1e6c1271a2900ce19f834707590026302800903961bd437b85b1002a078c33081271a2a0f342b0803320bd158603789ab08621b8c64a43cd879a084437183250f52359a1e6c127291d00ce21880848013049c2e985cf0b3616cc2f2806f067e146c0e580091b52360c6d986010ffa1fec7df90331e5e139c8458cd519da32f4024811f00ca00a40488cad00660f3425981a92045002630785d30b3616cc30285e50d42049c23a83bb00de072c0048c5d1b5a19fc31b87070e1236c42bc86e31ae63a6402486af0f5e1fc40e381c9137e1be437d8cdd0ac11abe3508347069a139c8458ceb1976019408f906502d649fc7fe83028c6f19fc37989c90fe22b6c40d8db10d5e1b8c18c8d728013183c2f283bb0de618043fd90331016139c84580090fde19fc6778cc300ca1a8c62986370862096c6468ffd0422357a004c5e50c021fec8198009219d18162f286a1024e0eec0378d9b1afa16e430285cf0ba636746cf860f0cfe18043fe87f1038a139c6aa86ed1ff2339a302c5b900de1bdc37a85210a361bcc29281cb0b6218146ce824d194600cc1e5ce4d07951816307883d139a1a8c874412798c210bc093860509be139c6738209043e355484e8d6e8c0b318421781270b961bdc37a81cb0c0a16c4330801527de31c43678c891fb6087c1048d4a9913087c6b784e119c531c663887a9064a087c6ba4c7184123582630c12718c2)) (q (ReplayFast.packedGroup 6 0x3de48c644d98aca13642b346058c1623aa26cc62107860f0423a860509b11bee1ce91188df315248cc46c18a8619aa2c6c53b0b191abe7b5862e8cfb248406489568cd700e446a4661872641022bfc5570a7a15fa1f3c3eb002a007404283e6880f0dbc85f43e787820f0c203866107d6168c2cd860d07860f041f384070cc219bc33e46619e520ff420984091e7d101e1f3866b0cc219bc35783c30782101c1f783fb1c0919861e183c10cf90f9e1f386608d5f0f0c1e090e48cdb15642e0466b8cd60f041e1946f1c2e0fac2cd85a30c1919ae2cd85a307d60f0c33683ef0cd519b61e083c307d6168c2cd8dff1c060fec3068e04880f37fc2038e0c8cd7101c3068e0c8cc30f0c1e086611c06382c1f68e108cc30f0c1e0866107f2101479e466187860f047a183f31e990ebe1c883af06da463446542d18a960e1c16846058c1610da2f8c15b1c9d15de01c88ea89270e7c7bd40078a7600e40e28493090215dc003850b0b1b12048134007838a236429e85610b52168c1e183c1078a154c294800719ea03a4236865b04ea07fc67c4577838a00e48cb853d093e23622bac53b23e515c63078fba8a4719b412844b58aa614a2249c19111b2124c291851d190907161e183c1096a15c40e287511a0a0fb429245718786341c1f883ed040234520e2c58d096a0f142b881c50ade15d429441c58786181410081c48ae30f142b885770a51163625a83c31dc216d41f785251de512d625a83c30782340476b8ecd19fe0fd42f88ed0807316341e083c31d9a00e431b82011da60ffc6ed83eb0cc1163601c858d07e218dc10083eb07e6378c00e8015010200e42c683f10c6e08042428ee48cc3007400a80848b1b00e41e1863704023b7477084071db60f0c37182211d8108061f585a30b360f0c1008ed90b1a3b82100c66107d600541f9866b1bd20804780908d09ce3a2a335c66107de0fac2d1859b0dbe1634771466187d6168c2cd83c11dae1634767463780720f0c1e085b50bfe1b7c3028ecd07ea3b42302c40107da3b6a2ffc3c3078217fc76683f71da517fe1f684031db916d61e183c11dae0fb477043e787ce0f0c1e085b48baf102c99945b58b6a37fc1fa8e008b6b10041f78e0887cf10241f3458d8cde183226fc5b5266110f60e381c90e6d10764a2922f11ed0f861b683e08073175c26f843d0072066420e858d267639622c6c9b5026622b220ec4df087a175c4da94150b1a122c20e45258a4a342468585f11dd110f621e841c8baf107428485d68bef0f0429f849708a9175e1e083c51f9a15cc2eb44df807214dc26f841d07821f8c3b18f791a82352404c86192489179624585b68baf14fc9dc44b58bae12d41e085710aee340467f8f8e8baf0f04767443d8926175a01cc41d06d614dc21e80390b2613bc2858509115a26d425485e48be315d42b78f8e8b6f0f0c2ad85b68bcb4d0c09985df8eca1f2425f45b781b611b22c9c43d09de14dc2db84d58fc651ca23ec36d076500e620e843d08ea14dc1e0803909aa11f490484ef28e5135623a85d688fb26d429f84d48073107421e84ef08ea0dac29b81990b36009c00a83c1096650542c987e30bbe51cc0a6858d115a03bc9a181330ed220bc6a4861921fa11f401c81e11ca9177e285843d88ea0f0c1e084370c1610f22e9c383075110f621e84750ba6175e29d84d48ba716a42d1859b0b5a49d22c6c86f0b8e259a21ec4750782151c904847507820f0c21b85370aca182c21e84d989e226e220ec4d90b1a269c20e84750b6e1f8c21e85c5134510762c689a70a6e107426fc5470acd107626c83c10fc61d8c7bc841d26623dfc094868709ae268c2c984de8b6f11d41e092068b6b3e9c6a445b38c8e11aa2c9c7631ef24cc425d8f7e8b1b14ec24084d48ae71a1c094929a89b313bc26c45618de615547c745258af234942b944d989b214942b0890b032615cc2a389a68ac3152c24089a68a4b0f0c26a853b134e152c2a4890b135e434432389aa89b314dc2b084750a4a16342b989a70aca3ed426c87e30a7e1d8c4d184bb266115ce2bc856d0ae6349c7c7458d88ea147426c89a70af2349226cc53707820f142b28fb50fc61a1c3b19331025212ec26c89a28a4b14942b0c5370782135429d89a724121592292c525134e15e425a452588ea0dac1e085690fc61d8c7bc8d411a92026430c92bb13464d0c45044df87823b4226ac3c123e6115430c84b9813212de95e8d48896b0f0476b443d87820f1429f84d126b6115434386190132443a210c4f9114110767bc876307823dfc9988687025212e426b89a287cf0f0c1e0840f07fa3cea1e7c49524b90bc625d83ce85df0bc4177410d821a4c9a1e6c4bb1c8e0adc7e143c986e24512172c371242507160e28eeb1dc60fdc76d42c985923a042718ede8593137c163c4e11d1107b605c9090838b071477283fb1db1071620683f51db9049e29c857c8217085c1098ec680df013402d8ffb2245016e02d8d0b03da001a02dc0072122013423a806f00b610ac042808700ba02e408a405b800e3c6402d85f708ea042a02dc05b024e07142ff80071fde42f2150c36b1f2a352202dc12700de001c2ea851b0a4a0ed402d426b864a3fba093c06f08ea001c2ea83c10dee1bd481b812708ea001c2ea806f206e03a400385d500de40e40e2826b000e) (ReplayFast.packedGroup 6 0x1ce42a4852b0c620f0429790090ace0cb41c183890fc623544688f790e0218649ad88dd0e560c9c1d746af88c214ac333849500721ddc46c457589061182295c3c108ea15d422994830a5600e423085b311de11d431883c30b6e410c4608697818a453a249c0d9092514ae23085b30e7214ac23a84610c62211c23b803911b2002432584ef0eae231a33ec4ef001115d62ba863708c21974315861908ea16cc31883c307821a5c3d486af10ee14bc23b89af086e192c277867d1c811abe35788390ee220d47bc84610a5e1c041b488f3109e496c32589248d5f1524230863123861c3c1c6864b11ed1a5e47788c5118214bc1b48fa1238515d623086190c5618dc2ba865f28661a5c2fbc52f0bee1c0234bc4610c3218ac31b85750cbe50cc2d9882510621a5c4a0899f050a4b1c4ab469788c218c42a4870f07060e3432589488bef0d7c1b4892c8aeb11842d9863111de23142a4852f06d2192c38088c7104a0e348b9452581320452230c4610a4a17da2b0c3c10d2d1496292847508c215842ba45938e3e16022b0c6190a76032c2b045258d5e14942d681b508c318c42d485a30786196c23088890b26264c45a88a10b5a154c29d857508da186413a897501963e3a450c8eb123627341c785312011164e2d484610b360f0c1e085931141264e2d4859b08c20f041e188a19142410c4c1c62f08a5228623085a30b52196c2cd83c101ba220645088808b27168c2d4865b08c2222448d89cd0b2609dc13a8f728b2722d447583c30782410c23684550aa602e42d6859318c525d602d8d5103fe3a92230c48108c125ae63f8d5688c3168c2d4865b08c21abc23a85ad09de15a43f089cd037e0f0c220891a92070d9c120819c91fb016c1a8833f04a122d61e0854301821152444c3c30ab64e9a357c5770d5e2222450c62f290522261f389aa910316a42cd83c1276218bc22b46978a861a5a42cc541277119ae1b883ac8bef06d42d6456382f6394a0dac1b50de615749b985b30aed10e603f8438883b036440841b58b66107433581b50ab217dc2a588b51332260c4b58563062e0d64a1445f78de6220448188fd12120c4c1ac93d30f2e1d8c7829373118106d60da91da89b332647bb8d28836b16cc48d9243004e00740b386b7036a168c26c85f70dc63ff418345f787ce17dc0ad88a08bef009c00e80150046222437081f9060d13662a5841d24861564013801d02ce1adc1ce81b50de60f0c42c8f750fc225d41f389930a5e159c26c847508da108423a83c3078210e408385f693273394942856492eb13bc3718565060a14ac1a58f8e90b3152c2b581b3071625222ffc5ff07860f047678ed907e23b92335c6f310b225d433580390ab24dcc43e4975804e00741928167107919ae20e8027003a05944ba866b13260c8473f49938b6606d437186e107ce26ac444c3c30782122c21b48598b662224192885892eb24244ba894589f2224e2979210911300740138167107a16cc42cc8b50cd6009c00e81671d1519ae0ae815b1205158e80d8faf070225d220ec01d004e1c840b391d9083a2204481815d1d1510763908fcb23b2158c20e8387134d158e44984ed82be3a2a20ec54b0ab217043508faf0ede3dd439e87e109f2056c27685110ac906d6638854b18fa1564634866b0e4240449fd85c108c61a8420e838b036a210c42c901b02b213e48028f750a22333a20ec5590cd6170435087211f964fec63e8c710a96107444489451eea13e40ad83870fc2158c2889004836b31f42a586f301920e2c0da8f750fc200740138165078632bc71f8e391f1e14ac27085628cd731f44c985590de619ac0c886c11f1d31f623a8c68932731c42d988b50a9614bc4c94c718b66246a20ed1db1f9610723bbc3c10eee3b5a423c039108d31a62ac83c3003a008c81d846a98cb00e44604c6390e611dc4d54c6187fe38022d9c71d0b6519961e086650cba520a2d9c5590b65182617d8608932713e44c98c9893730e844dc45b3a39e0f0c00e80230b65271680a83a88b67191c23985b31aa603b22d9c4910b6526d619d934c934f0e2c4a2486387ce24e443149939fa6158a4b3c38b23ed25460ae8e3690df0c640ea8299279516ce1e185590b651f2e02d90e289834f5c3e584c08b5b318443785ad052a264a49cc60b1ad1238e8cf92c4915b1a3472e47a98782150c24e8697816e11522d6c03911c60dc42d485a30b36009c00a85ad18c62714638893912ce1ea405a869702a2068a3d4c86f0072238c1b881910b46007400a88ad00fe01cc63481ff0516375c4a889a70f51259e2d185a90b5a166c6388939002a318c0f1803911c600744b38697115a3194437496792ce166c2d689b50d3e31e63468eae98e300e44718291234a21ba632c07f00e637524e2c8131389318e8ab89c498c300e447183c10a8602dc8eb4c5f816e433262ec1591c9d272630580849373192413f49a784560bba4d1c543016e06aa490c3231d191fee1b687fa9197150c8e6483d853e0e74825481b9e1608246f747fd9f26066a3fdc29f06460b5a3d7c35f25cd1e9e14f83230f470e4418047a1872a46e23cfc60b0cf51dde1e18ee104020fc477b4757871a35123a8cd271a4a3e3a266c6f309991ce601c88ee8e673bbc76282b51d4d1c2627192028d5f16a42cd83c108fe1abca4147078fc6))) (q (q (ReplayFast.packedGroup 6 0x1c909447b800e11ea3bbc00719d11d46003915c8d83001c6bf467d800e466a337c007244d191600386448cd3001c9124637800e47f2310c0071fa1096600382588c23001c8294605800e41222d8c0070b6100a600380288bff018c20d83e88bef0c947f64049809243ca0dbc06b036e0bf47eb45e58a5e152441345c58642166a2dec4a90b6f14cc8ce456182124232290c5610a4116ce3ce8545861e4f4a290c5210a8a016c2d98c75042631b22d9c05b042a087c69645219a2a349c2a28347067e0eb4290851b0de616dc2d991cb0e5d16de36f8d268b6b0c5c9cf45b38a4242bc331866f08d516a629b81408aef085c0ff8d588a8b151468a8561842e016c67a45458dc2349a263c0070a7a154c07084c7068e0cfc80981d71efa069a263c007090214f40c885530a52131c05e906b0a4704847c88337034d131e29e819108b21154263882082930e041ae85310292067221cc31d09b1108622c84c708a90f9e003839904560a7c7c4929d032e35349db802928ba4fca1e1c34906760b4a059c007014e02ca1e0c007015e20a21d7ce7f1bb205c472b40a3800e327401480a3029500e66fd803885eb001c2e78d7e836b001c17a81de821300448444039987a13d4561401d8b8a2ab200ac30d1fbd002630886390f1a2032003c7a900720ebc27783e7000e002446c81b511de14bc302801c80130ebc277801510b2001c084852f00120a54439401d87860f0400e843680130ebc0da85770c42001c27780090c16007623a91c8802b1a1c003852f25c220b43c98547075e13bc1f381090786007400a83c10ace11d421c8420800f0ebc00384f911350ebe00385a90d82001c2d481b50a5e15143f08f75007223540c885612496001c2d489990a5e15143f18f79007223542908523075e1d42291c5210072001c46a81090786007400a83c10bee1864a4184950ea219bc040896b13150ebe0c88f8f06a2016c1d783c306ee148c23545a98b5204240da829510ed16b63508d788b5304241c18295108614bc1af90c70fda1e7419083a88b4714bc8634545875e0f0c2a2459b8a62431c80a81f68a8b15942b4854508ea11aa2bbc8bb09fe26f22b8ce310fc511be1ac846e8ac3001c44d899f03ca2422237c31d07511146192913087c70e7c89b41c5a3ce099c6a24109838a16b40da810907ce001c1f186df0bfe124439741c5838a04263d480070212262c2f28007036a267c484838f11360ebc1e1848b08de14bc06284f91ab504262b0845113561584228890b02120314210852f23cd1146297845107860ebc245846f018a31948f3867d0aed15862f289ab092216da268cfb72685114624b856087c716d43bb41f786ba174a003c00703ee15da003cf6b000d008e1c88022878b0c8c7f64109875e0f0c0844309816a093a0fbc00706de1cac8a985b3075e007400a83c5280e0f3c04283e3061216d40fb4309803a168c003836f0e56454c1848fd91c3a38521f1c49107890f3e251844a878b1cac044801d002a01fc2d1800706de1cac8a983091fb2166c19481e3078a1b9497583e304463c7a1e2c3e710c624e4145894a8613001c1b79153075e168c1c9822b24d10426248846e800f001c1e2857681070d9c9a140238646442a003c3c50046001c041847f021214341f341e5871e3eba041c0830e56020c8d28541228e0c2400e801500fe166c0f2802320fa042437183e681070f14011847501050f16241802286131b7c1e083c50da61342100d0e704264d020fcc72b0c161bba09dc6df1e01020e3bb8108804f037413e40238b52166c1e0813b110204ec0118083078200e44628543004e115209dc023234a00e44624023875e0f0c1e080231d41009e1e1801d0782182c993843a8047020c1d783c3004e007400a802308de04ec08380dd079e377c10481f91d6d04ee1d783c320ba0f04229861908de434404180070b5a007400a8023018603b41b8839304020c24277852f06d204eca39444b8c1619e21e7c3c3075e11bc06290d10782026400385ad234a041c21d83cf0c16246c47581b10a6236e21e7c63710f9020e04182018b52166c1e08983075e0f0c82e4083875e0f0c22585bd0402186400385ad0a5e15c44168793079e032c1f384ef010611447c785450ac916f61d783c307823a822b8c7011a920da4462420181064dcc2a283c1290618642b083cf07ce13bc00385ad0ae211dc10085fe8ae3213c1b4852f104d0f3e00385ad0b660f0449889af0a9214bc1b4803911b2520c30c8701105a1e4c29784210ac903a62de8d2e81070ebc1e1808301d10c261e786690765020e241808307ce042623f89aa8107148428d80830dbe1d42041c309067e0d1c2d4859b01061de4317408391420c2428d83c3003a00541e0845b021222d42b883eb010515c602d83c10ae234c411f893d092a24c22b8c3af118216f402d8dab1a76486411f85709183007402d8217044636f463648b580b634fc10b8da8914314841d78c9e8107020c4b54309875e0c22444c3f7082237fa423c7290b010ebe1d787a9800e16b239cc533095204d48ce46af8736404a1f1c21503fe085c6fa400989de0f9c00483e28ccb1cac1e4457586da2482295cf1f04163c32230c6a128790ebe295846107820ebc33285430aea520c22a865f1ec6085c1268ea4875f00e435784610b66) (ReplayFast.packedGroup 6 0x93a304c60d0c12216c8c8889712b6167400980250b5e1a7c0a88cbd1319182600980250c1222b40a888cb0c12183442f48ad8c121834456885f90be20fa456c6090a7a463a304c59d002600942d7814b19921a7c49e8609119225840998e610e5225a2304c609026a219609888da8c13006c0128e5d0d1a328c38f88eb0c1205944bc8c5d12192116429884510ca04c44564cc98c1a14e428391a32322214c41f8845129221d2662c1cd003600940e8816725ba05aa42fc013004a163428381510a16217c4298cc512d1217e00d85a507d2167400983dd119621c4432808110be04d424c8c8c998b1ca48dd460d8c1a127c2ce8013232a141c1ee802502a216bc34f80ef0036020439481cb134212ec661c07520f6222a25dc1cb1bb6370c83c8de5097625824d0c013004a05442ce85af0d3e22744af89a1197b04d4456460d8c1a03bc0e680130036072c2c6850b0dbe020465c4c9b8aa614f40c88013004a16bc89c81510962069c19f8528927b326c452460d8b4a167465e893d0c19182600d80250aae182265ec0ef1977004c00d807f039a072c65cce6d26fe3aec1018ea8996b1d8c7bc93691f0932ae1878caa996307340e88f9c995f154c89c4cad862a25623d1c01b004a059c3d14caba89e4f52462c7631ef22312654c8450a6e47dc1c7838710ea23ac42b47a3839a07443d14ca391b625244dd4ca18d56319264fc381070624724a8c4f512a132761c18c83990646322bdc5390a0e15ea64dc88b282a21e264ac133026a2322648c54f02b624e2646cc8d192239d42028e6e99230fcc1fc8e70991b371c6e283ed1b91322e18f94409913129c25f4c8786220c6c4b84c8586c6504a641c82f0f3a11ba63fc013004a07440e582d505a61a6c0a64c7d818638a263cc927110604c44614c75848208f47554c7183aa31e2636ce9f03fe3ad2634c879013e220a632c2992849318e032806d20851b0613f86c104f1273613f9395105125ae9bb933091e734f40d94579853e419a243c5330f1d0a062ab8280837706ec5eb84870512308a21cc48508b106ee55d81bf16da121c61181bb17fa10561ac8438837706ec61788f3146e06fc5b6848718460e0406e8579219a2aec615852d09fe0a3c5d39187186610546a248f3890e0a5461147b789ee15a623b85688d03056c27c91e48c9b036c72545bd873e03640dc45799ed615e405b8a36882b18c420a4579890e308c1498ba6837716342838c2b157606ec5fe81350b7906ee2438c230a162aec3268a37185201d40dd85790dc61a042b7853d06ea48848968fbd11e640aa340c3211bb106ee2438c230c9a1a0455d8a370a1630a403a8507185614f46f48eff12121a347458bfd02b60dd49108b6d225a155c47981ba8d03141c6158533157628dc2858c2900ea1a1c36a86dd1bd23b2c970890910563a2c3e4817323b9164e2aa85928c9b0b744658d1d02520dd45fe85bd89de141c2de8c2a890f1edc5b68abb0c9a30bc243852f09f2056c8f2838f0e4230ca326c72d090f2aec3268c2f0a7a46ec51b85530b02121c6148075010e37a2326c64d234a28da326c7b716da152c326896b0fc23dd412b8bd71f960794619464d8f6e2db40c8898108ea469451b8543137a30cc3798397202215643298fcb0e2e19345eb8681050e42ac0608ba6937b0e3c4d7cfaf0a963dd43f0852f135713e42b249a78d4240124cfc553090216024c5c0cd000d1ede4c087b7185e262c3f18f79133e30ac1ca918d17fa156c99588628f6f0dc429e912d0f6e069a4cfc39506e226044cc498b872a0dc44c0898b185626662ad89939ef64cac3bc498b957613fc4c1c54711a925d627885470fc623524b5c52f0acd007e00f80191169255e27c902c921714c48634909a626004481747b78386242490a473b8a9214b439d918c85eb47744858fae81c708ac13c8f9905ea093a054c22b0152038c04b448b8aaa1c9c1cb8716882b0d7c1c18549238e11d4245856718521f843f387ed1eea20c43db879d0ad6480c1d4821f0442138c27384148ffb0d743fe81f6927b142c49e494b9eea15aa4a4c38312830d6429b9412927b121c2c14939870224c69bc81b2925b1d8c7bc93311f161bfa492c38309b5248629e91c0898314d409c84c09237056c99b490b8f921dba300c6530c9a16c2125c24704960d522dcc5dd0b720fc430040a184820282484c0910086001a47bcf7b066e06a2479c05d020e3ef22cfc59f064a0a7c2d085950cdd23be16c9091257523ae35b914a91bb08ac7d4833704a1184e30985f30b6123667738e4301f2379a46ac52d0ac9002e998800b1a8123062a888c091a31d8441288c4918f0f5405e8454898f120482b81910aa614ec2858521098e14a4411846d1c9604941cd9360918b35046a480990c3234e2460c38f1eea20c46b2870f018a18c4897434d8952151c27542cd869a0cfc02d82d30d3d0a0629d918a8493011412482cd0501001e0038f7c85cb001c17248bb800e522a45ac007290922860038d469137001c9474691800e1a42440c007271121f600394208e37001c38d4877800e4cd2439c007271d194600386508c9f001c3274863800e49aa42cc0072445213e00393249087001c8354829800e49fa413c0071c0d2086003926e8bb7001c2ed47a9800e332a3c6c00725b51aee00386ba8ef3)) (q (ReplayFast.packedGroup 6 0x1f0204fc6d10d8a0b6200dc3a70c12006c1868c7f06e60c841478882804307440e582d50ae60b4a00dc3a70c1202042d281cd0026006c01285af03a2008416d86bf064a31fc19b83730602059c224893f0d7a027c2be887488930e9c30480810396112235ec57d18f911261c1835d0a6e221a16dc3a70c1221e4040888f06e60e9c30488bd08920b6c45b444987061af216dc557130a057416d875b12d601cc03c84f510ea26b422489ba85b707440e582da917b07440e58c9f0d7a261445b891d02ba153c85182db825204cc16d869b1375223e1d3860910f202041ae88c9117a327c447828f127d223e1d48795106244fc44784d911fd2326464838306ba0ea43ca8831227e24a41498856919324fc1498874917b0e9c2be86088d7b0d740e881cb0a6e211435e87fc910f21148af87fc90f307341928cc5060d129625290c28e471554391408190f2020447388d711be14bc45e88ed09f20e0c297835f039e072c86385e50fda221c30c879d1ede11bc46448bd91be21e400d80250e3a243445e8d5d05f64c24466831702ba13e474b86d11d35243646f887911eb0e0434048d78a76167400991750a0e142c1ee8fe30172221a40dc7951eea20c440d457d8aae004c01281cb093614ec140857d0dc6141c36a928c8103239c65d88f510f2004c00d86e50c16235c04080791bc2465428188de91eb0734009801b039623d430580811b7d23d6009801b00fe521a46dc7291a55230e1af92410dfd22a678781ff1e45221e14788c290cb31d47168241047e389a42fcc8306623eaa429c2991f55212629792e0908b3e0c1d443ab83260eaa41fc35d268e4d1240dcd65273a470a3d1c64904f514ae0e681cf073e14aa3c3c5490e1d18be4738f051161160e3688d5c8aef13fc46a43ab8de60e8c7cd40ed875603b445243ab992a21944b040c381860ca404483ab066e030c0e881cb06520b540e686d3040105962978d8a8187030c1d5839307220e5c1bd8583031e152c0b2896d127e26144aa836504520a6439b876d203622da132c54b04ad05962c18577075609941c8839312860e5400d802502ca221c0ac8e8a84cb030c2c185770a5e0eac1c8839506f6006c012862f238618c43c3816504ca1a04447426586ca0a640c781cd039609941308f0d1d261e440ac882f110608fc38047878b0615dc061852f07560e44493895912d21e1c14388528f0f0f3c445895f0e93140c908462f8b06030c1d5839110721dc4317895925e6222a317c8390ee2496c41a876307560e443178857111e469478288cc8c5f20e43b88835031e0eac1bd8299286a4bcc44145838aee030c29783ab07260e441cb839506f607340e588f111f2247447f88f506d2152414c8229122e160c41287010c3218bc3878835286a08fc6a1462f8c624c3a2c1c8310f161c3c1328d628aef0eac1ca872b122e1cac49d872b12d21cac1d5839713961cac1d583911302063c1d5872b0726254c14c837b286a4b02061c0c307560e4c1c8839506f624d4488897d129a258c14c818f286a1e1c4548159062614160f482e68977125491843ab87560cfc1d9858309431b842504431839a072c21885771a7512860e681cb206111262508504875707340e584bb0892160c1d5874906da0dc431786db206118be0e681cb2062006c00980850c5e072c372860b085a1e8c458896909ae32544324749875612ec0e781d106aa072c11f8cf28757073c00d802503a20eac899836d110624a41aa819311e205943a443ab8b060eac1d9872b127518be009802502950eae1d58371002600940a58c791cc1160e2c188131275160e1d6837106da12ec044872b0396004c012814b116225a441f88e6889312ec2c1862f01120dc41b6881b039a072c22486db197120fe09887a2903720fc63c81cb103520fe3438013004a072c0a5883f20f6249a41fc1cb047e399240dc23f1d651e8e11f8e548c5f0ecc2c1c1cd039e07440e5858318de0d522c1c3ab039a072c6df44498892206a295c0d904f114760e681cb0a5512ee0e581cd206212ec2d5859d039a004c00d81ff042a375c75e89c90c5d12ee0e581cd206216ac2ce801300363a7475582090c5e27246ea402b839e07441b78cb300560d52224c21503fe37da076c0ed111503d629d899e81db04e443c40c38c121cb406191bb0c12030c07a84490b3a16bc0e584bb0d3e03b4445888318e2229225dc72d0a0e458a076c0250026052c2ce85af0d3e03b44d040f58942418a076c59d0026006c1f58079010a0f7425d40c3889218242ce8013003600942d7851d06e2052c07685070a161a7c04089a107ba12ec06180751089030e0098021018600940a5888b107e21e46348e25114903b6304872d01da155c80740ed8c1203b419387a281db006c304872d0b06112400980210a3a0dc406183370b4a073c03f884901ea03b423192688a3b18240e7885f0a3a074428d8355072a0e4ca1384490026008446d80c30036212403f80f490bf217c8ad860891b718243968c9a90bf004c012850711b605448bb44498c121cb464d86090e5a0dbc0e781cb10be236c2c18cb30892093a46dc0250026052c304872d22a6167400d85af0396141c285869f134205ac1ee8081038612ec66188498c121cb4429883f19522122456c36f0c5632ca42fc60906de18360e781cb0172) (q (ReplayFast.packedGroup 6 0x17c7f2808b00de3afc03f81e103c64484077861105860d5417e81b71fce390c12d90b880df00bc107806f1d9108760ff8de7215e11120ffc02f04463bd40ff8eb122263b2468f804b043a3a243d1821a843b00bc1118ef521363bc40ab82c9005e088c77a81ff1d62444c76484190437083475f41ff84463bd40ff8edf083207d20ffc02f04463bd484d8ef107be0b240ff8ebf04463bd484e82191d9108160ff8eb083eb07fc75f4059805e0164764806f1d6208741028de721ae3afa037c5d50bf90166112821b041e379c758804d90e23afa017c06f1d62013421380591c860174017842b010900be223842700de3ac402680591c8600bc77882c91dea40740fa82211d9107d60fa8428888f109c01784459dea17fc2fd8428884f109c6f341ed842e3ac202cc0591d6201be01782171de901662ea804d018a00bc77a8d1f084e379c222806100de1f2c76f85f500b23bec0f683eb219e39f43d88e2f101e09342f18ef883db3c5c0f691a8888b00bc77a842984163afa213c02f0143088c77a402f805e3b7c8578de708322272017c87d1c86397c2148ee7088e38bc01784471c5e023407984270b92111477c80a10e8e202c78e85e31df510a62e4874f111e0f7c68f842d0852379c77882091d7e0b24035909d0f523b241098eb08e9f21f423a874e90fb21f403280691d123b7c27088a182763bc2447cf131e0121f643e8eb1111e379c68f87a9113b082475f488f809a10b4042488b840e3b2243ec1ff1d7e21f444582151f8a379a445c42d110f08546f348839d1e3bea43ec0dd237d21e676486e51de116e636c8efc800300042dc48758d660a9c1824873895620620b5c011001a05aa438c03f21a521ae27c8d4490af0e0c2a4941884a7094c428d0bd08ad213644090ea82eb0d743ca87971eea1d8c2b58175033518261928608897714fc25d42cd8dea0b321a6c4f10699092e02d824a907b150c463404980b601223d0c36d0f41206e0c98f8685e300dc17845d78806175a3e0c31323c511a674784688f53016c88a47a380b644223c6c05b21e51d6e01e901c803f004400f43c587220f12368c43521ad1b16192883c806b0ae401a425d8686097234fc05b21f51a5e0dd8b168cdf1c7c475465f8b964fa2317d32b24f918361cc866e8c130e6443945db86ea22ea234c5f52049119642c88a088930d2c232444186264f121a8c39d10f90c261cf938685b7016c99642b3864a1e32157c05b24a109861c392fa84bb0d442ed414b8e3a1ea204fc79508dd020684b898b102100961159236804327142b2401b81724b52009c44900260dbc0e781cb049e03040e781cb06de093c04c8cb30c3212dc45688e68027004c22481cf0396008465982531ede0ddc00d89470296072c926401b85b6009414680b9003602040e5886b0c5e1a7a012c01b0102072c12e4021802611240128619039e072c13084410612020400d8021129a12dc04c824f06e6027c16d4021839e072c184802084c309844a9828d10e109860e581cf06121834040837305b618bc34b425d929a027e317809f128500861bf808106ba063430c81cd039635241508825105a0c3439f802126620b6c15782b30f1609741308f0d0cbe3c22220c289052a214213cc30d247d052e145885a804b052c22440138892004c01281cd039e072c0a588dd1966094c19b8377013209e44698d410ec21964075846908ce266c2208904829718ac4ca402580561122009c449039e072c3048013061a066401083a706360b6a009c6c500260cdc1bd8cb30c320a82009c6c503320e9c0e681cf039609ec3258537002618646a4882d0e7e350404c824f06e60b6c88688b08027073c0e6827b03320e9c00d8013004a072c1298f6f0132052c16d8d410ed220bc7bf868723a641ea362c1cf0396182630480808d7b0e841aa469f813e215a34bc01b1382027c4c0462f86ba32aa304c37725fd0c261bb830888930734061892b08920a24426893b124614ac0e888f1127e0d7c2d7860907320c544944609903634a22d7c1cd039e09ec13c86310d2d16769028d648a3b073428e81ff042e3cb20e8c1cd039e07422becc87195a256a224c295052224aa218c4c3208d0eae27891e485b70b6c4ad41d187421e8a015c39322ce3e7c01586e10861027e0e881cd013e1adc1ce93c6813f0b6c04081d1193e027c224835d06360ea20e8c2db013e02041cd83ab089207443508573116e0e0ca0786f88ae7054c78241d1839a0744181830b061a055c0fb88b7026213e44b544498a621e5c3cd87630f263c146a080990a8e40b42b384f708ea407c44e43ab85b6020435b8d5d0e3a0eac3f6895711610eae3b4862e85b7027c00d8081074e072c4b182db08921f843f187ed1eea20c43ce85471116326447c839b0ae625b41d5944f06f115ce0e681d1233207dc350830d060511264ab888a85b7256418a837d0a620d749e982a102821e6c30c80990f264aec1e8895f01db13dc816409f8102027c07689611bf2222a076d41501da22947b481538ec61f8c4ab409f8b3a16bc34f80250026054c00d8081039a072c4b189b10d1a04e47318e671cf60c6c1028e6b0dc239e2010c3730041006e00d83a70c12374c38f8555013e514416d414d8e3e1c6204fc013004a072c283814d013d0b6e63f8013004a07440e585070dba) (ReplayFast.packedGroup 6 0xeec0ad84ea831701cc18f818a855f156496f4245848a0aba106cf371c360834796404584560ce415282511f32011401443cb98ae2cd4a0a8c1887833dd4418859c876b0ef41df878e86a3120482242fd89fe46342db882d0a261e4c2bb42f980d21fca178c2190f6a025a177c55703fe404a172c53d0949001e2ad854303420b3c1a3833f2026001c0d342cf8322148c29442c98c563ec2163c48108d90b0e35589248567154c240846a84e31a1428c845884b3041c993401380262662123c013109902060098080847b004c309422380261802110c0130b3d087e0098992843b004c263421b80260f9a10cc013078102ce00980b2800f004c003421780260b92109c0130bb5083e0098464840f004c44d420580261a420ffc013110107ee009835083eb004c38d41ed802621da0f0c0130c1107460098650839f004c32741cd8026218a0e5c01310b106de009884e8343004c421417b802620a20a5c013029505c600982b28277004c35d410d80261de207bc0130eed03a600987508187004c33e40a380261832050c0130c89023600986688117004c640407b802618da038c0130c41017e00985b08053004c014402b84960782009c05f0942017c0e681cb0402004c331802b00f62652015c05f039a072c10080130cc616ac2d280c30e4200ac32d4013839a073c038827b002501c600981cd0396080402f86d320aa01c465883930afa31b2038c1cd03960804363805e8027004c0388237018501fe28b901280bf017c0e681cb00fe022c10382131e19022e0e681cb115101fe038807b00fe263c29780130522265442d81d10a56266c482808b12e20e642d7408b8a3a265430589890e92225a03fc07b0026147414886e5132a45b442d407180e201ee147801280e3251c141801280df191c33c405f818608dc009405986ea347202ac0b70a86156c06d88f680a7121405b92ee80a3156c238403790623dd42a880370365013e1b98e32809b411c294404b8aae126442340498c32346201bd17d240500d61af85b4806314e48ba402f85fa0be41aa402d839600a4118861122023ff2002c057011a1cd2000c0051dea00bc76a80010816379c1f88edf00c60fac01a4001805a00046f3402d800a0282000c0051dea07b40008ef900623afc030802d1df6001477a8d1f1a4209342e7803f28fa38bc0f187cb194e091c11085fb1d923b7c16d82ef1cfa3f9c1388e42805b001477a8d1f1a42088c10582170442379c75f8eb11d9200fc65381fa8003001477a802f1daa088c10582170442379c75f8eb11d9200047178e4901d2220c7214001876a3bf40308037000a3bd40178ed51a3e348487a81fb1df617640008edf084600b2000c001021a3b9a000c0051dea176401780011da900de0028ef5006e088c6f34037800a3bd40f68031009900d610b8085007e3ac2018c00504163bd2016c04f1de100160028ebf040a00d477886e5005a379c01a8ef1220e3a240248e5f023600bc76a803700623b240b983cd0b7101260028ebf2226222a01ac0491cbe444c01a4049809600b46f390af1dbe00c40028ebf005e3b541da8048809700b46f380051d7e42bc76f8031005e3b5401a8e5f00b201261e58efc806b00140168de7215e3b7c895865f06e634842708e89191e485c86f9232806300b46f3802f1daa0fac09d8ef108020fbc7738edf0bda00c475885cb192e51ea018c00503e900b603f821b000b00b47588005110d00b601680051bce347c07e80f71c5e390c02280670f1900b601880051bce00bc76a802d1cbe00dc01a8e4300a201243d5874500f6087c2048878809300146f381b700dd00d601a8031000a379c0178ed5005a397c01b845f1dbe0fcc02a807b0e863efc723805e806b00146f38ee7009200d403740499dce040c6f34035800a379c84e8e8900a600bc76a8405006200b472f803700f61d0c7df8e47011500c60028de7005a397c0bd81711d9242747444005805e3b540168e5f006e17bc68f869f1d62012471780051c8600d47218e2f1dce00bc76a823d0fba04543a587a50062421c2008ef0806b00bc76a80370866109477c82430fba00d43a68edf101211748628efa806b090c0178ed5006e39243ee83ef0e9a3bc43ba86d9006a3bf2002c0491c5e00bc76a8d1f0d3e3ac42e185ef005a397c7478efb000a3b9c219845f084a3b7c77c80e9218a0fbc4048ef10fa61b641788efc800b08f40178ed5020200140384049807601240258071a15e3b7a025c06107be0b2477884350109012668f869f1d6242741098ec8805b17bc0e6802f1a3e3484025802d1bce1b44030930b007a42bc7788ff507320b2408f875b242e0be401482591ef608c428f851706aa025c0d080a3059e408a016c04b1dce00bc76a8d1f00e200b420281ff1d12014c1078eb12226012488f8ec900ce3bf40bb88d90b7e01ec7818742841f086403fc07f1d91012e0258de7043a10bc20f820f1de10876450804b1bce1fd4107c2c903ff4274037404b8da210cc857804a836f00bc76a86e50db63bc484f8efc81171b6c77e407f8dc23c02037c21f1d91017e77e80598da63c02025c0591de100be10e802f00963bd484d8ef103fe379c2168059900e0b22025c1ed00b2087476f81ff1bce10ac77882c70baa07fc6f3805907d6087476f85dd005e012c68f8d21023e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b1418a897e866710a4390839708fa106204fd10d12c9019e2148333013e26cc03384f51155027e214833311560ccc214809f12260eec470806709de13ec1f289a4886b15349cc43e58a824e6c1e8847f095a115441e83b903420f947d1409f87760ccc21488e10a8210d42148333077623842a0809f10da069c1bb851e88670ddc05a81aa813f0e0422f83330852238421990cd12ca027c7ba8c9888bf0ccc21488aa886b43c44c8443388520ccc05b88e088331c8498d927a877710a419988e1083222ac0a3813f08520ccc47080b7077203044368429126e25941dd907700e6075475180631ba910be146886c883310a419988ab00ce13ec91c89a487af11fc92443338666019c27c887a877302ac05e80288667019c19983b9079b13e427888a6877314bc1dc84f906e222e43908d232866454c2a383b510fe22443b6922e87730ee41e684f9117213dc44f88b30e3a052c1eb8ed6879b451c29783bf077a0f3448f88b9133a25bc0c7854b07021eec04f43cd8a5e10bc0c7854b076a1db427c88990ad648bc27188910d6e0002040c3a301010cce03384f709e213e41dc8333114e226444f83d111661cac76b433389f213c427b841909423dac19983cd10ce0a4c49943cd9ed60ee467e83d110c20a4c49743338a9214bc1df83bd0f760f343ca8332885f13e443f4419816e229c44f8417892e407a200c371072a075c2ad80071ef50f361af83830a9214bc1df858f0b1616441de87bb0f1e209441a828d0e021c3c149863925ee42d2003c0e1000d0cce1c1885508de2102197c3910e563f1a157c3970e4a3f1a10bc72b286501fe1cf817b0371019e2148067115621ec29784291156151c1df83bb00fe1a84274873d0fca10a42b288aa80ff10a4455807f055e085c45c42af885222ac1dd83bf00fe13a43e7854707720ef43c7818f1b2a361c6d0841710fd01fe03f88b9079a2244197816907460aba197c4291156151c1df83bb066613ac0af832e879b01fc45c839d055d0cce1df83bd0f9e1e3c0c7832fa13221fa157c2af116501fe21488ab0a8e0ee41df83bb0d56224403f88a7086a22341ba8325065e055c1a687cf0f8e12fc25e81290d0e4602197c29f085222ac182839b066621fa03fc4291156151c7af888d065e226418d807e85e3034c1cd85410372058410c82f10a25034e06991f086670efc1de818f0f7d0cbe1b891530e5622ca10bc547077e0eec27484330e7a0ccc41b4067885e056c03388bf02ba233c1cd93b480ff14bc1af807e80cf0f342a3842f065e056c0ae8067042e0ee41df83bd0a5e0d7c3df807f08be33f468681730996331a10bc157120e25cc1cd8f1a8353106440c407f877e0ef401083330f7d019e1b8815b02ae019c0d385410802243a033c15702b601fc8d2806680ff0dc40a28043121e06a41ca807e80cf04a40ab815b02ba151c03390ef121e212c8a388fb002e1f94034c75d0315019e0ab8067042e511c487406782ae00640348067094a05443d3897a894b0ee41dd8ecd09963b6a20bc417094910be1e683bb077e151c275873d0fca005a20cc4ad03410f36197842911c226cc2a08419138e451c4b28523122610bc2a783cd13221f54878875f025246940c5886c8a4710a493089c28a2701c485444878e5e17e220cc54d0852121c20c8912890f10a48a389650a821f044bf839b0a2621b44658145027e121c0dc91f105e207fa243c0d3090d144e214851313223dac28fc293126d144e1b883950025131e1b88395043d0cbe214832f0a26238421484c710da34741ba873912c9131e29984b308520ee41df845f0b8e131c4b287c5026a12fa289c32f0a2612cc22f451d80c645e481b445f88520ee41dd8d0d1a06117c67e45138a5a131c3f089828a031cac3d04401872a01fc878432f88020cbc48f8429138e151c29983bf077610d4280898312de1a843f087cd09d6055c0ae898707360c94885432f8a6610a41df83bb065e244c2a38435130623ec3f087cd09d6055c0ae86c51201117e20b850c865f0cbc6ae86a10a6610d422f8501877e0eec2748fb913050cbe3908533086a0ee41df832f097e1f1c3f1898308bf10a42808964865f14cc21a8429077e0eec1de832f12ba25941af854711aa1efc3f087ed06661f343ce845e865f14042a3832f11a9140621485c728aa21b2197c3bf07760ef43f087ed0f9a1eec3ce84eb06660cbc0ab815d02e60ea4362897289c307a4175442981ea1cb407a84290e52265a263c3bf077a15343dd44c58a6612fa219c3bf077610ca25cc56d0a7a43c40c886f3098910661c784191f5d129640884671c5512868a388a6890f033403888ca824f141c09343b7876e13aa232c8c111a1117e2758173075110a6214845d8e523882163c55321d603ac89782c70cae4322223c71f01e910a61f789a91166111c48c858d0a0e087421444478b1a13bc2174429936e10a428088b2888b1e740fb443587720efc8c6868d207910ce1da911c885323a44598429136d10be2a783cd076e3262215c317107d10a61dc83bf0a6a04cc2ef9344884f18643384425a492186425c901e87e30fc438044018a9e063c1df83bd09ea121c200441f831e0efc1de85150ee606ca20cc76f0e7a0f32204d3af03660e044ce44018f9e0f321f8c61924910fbe285858c87cf1db46b243cd877e) (ReplayFast.packedGroup 6 0x1f5e31492568f731ee428184ff17c9173e1c68a708ae305cc2b842c98e560b221ddc387077500ae2e7802a82eb14c40ba47d3863a217a2cbc5970fad1d1e14687d28b2f03bc2cb423da12608f2165c2cb0e8d10660c984188b4b1cac2d2480f89e2260a403c6f510e5012e29d804a8e7313d439c477b8712201a28ec3810ef5106e20d851c8b5f0db42d7425980ba0962110c399044120361b58cb490170d744224809870223ca403c15d1941086e1b9821a900b0dfc1c1838116b11ffe1bf838314491f1629787c48fe30c741ac80208fdf0a1454847dd86b64b9a3ecc30d04cd1e7e27f873a8947128c3cf47d797c21f4e1438bac8f9f41b45f147cb9ef60d0c04b4597a2a20a4c5ca423d8b2e08f23e2c35f0041011611580448f7b140c52543c3807e00f41e19310856b400ca4642a7856a39a2022c1ef008a06d41aa4045854e07c4022466183de1982327ca7124062a8a108d3f104a90836106864f1bfa0844791417782ee370a3ddc07326fd1ee654e84fd15351ed68fc865a891309542e7824e8897122422547b18fc61d8c3d5cb21187e480456247a98aee3edc90047a78cf219dc30180c28c0b181486f47a58c5a4c323d1c6990c0e1bc23bdc38306fa2dba3bcc5310a5a2c723bbc3db017e115a3bac48308d51dae3f187ed0f3a19f2129c0bf04a51d7e5bd84ff14f11d6e5f4828d18711d4653f84ff17051d0e3a180ad0051149e29389f113be04c451546bd8de608ac35e4421a55a06442a180c108411d3e1468aa086173a3c185474d87061f8487c87ec86170a7c185462d8c5a189402f47438e8600a23a5c38308dd193e327820c8e931b5437182d68e8f016c98c47459e8a175c6308f3a85fb04d417e47438c22025a2a2c3590a891d0618988528e6f0a2450c47358a961d0413247318d421c52019c03d00651c6e00c83e88db7162433846d98d62073a217c4ad085d1b4609293608d770c94881469f80e61a4618f81888b670d642d9467d86be4da469440f38a6e03ca334c5bb00cd11163f187ed26d211120cec3630339169e2cc85a68cbf1864964406780ce42d220cc6f30aba206425688730746106232bc77b0c1119463b5918c8c9f08949d4412182423faa31cc639101e1832322c5bb0d1e205c2ff46378dea3fca310c61f00cf2014306401180220f72002c0670009002e033800a8c27019c398460d80ce1ef2304c0670fb1180603387f08bff019c3eb45fd80ce1fba2fdc22d03fd17d61bb82ee8bdf0be433c45ed898620622f1cd3922fe3f8a2efc60324d117761b791ae8bb714cc346943085930f841b7862b04560b249f8867a8bb3148486545cb8d261a640e545c3873e064c31583730456487c87f925f11fa02fc050929d139916fe30c84530a520f1c644451b8266428a13fc37505dd084e29b910c80270ddc00940e5870a319206fc22b06ee0e7c0c9921f24be4c04050827f139a039406f929d0a36084a055cfb303ae416405581ff00fd16e623a84248b6f0e34a2444278fc21f8c4188f790e1e1c04318842684cf1d8c7bc91651a824aac6a4410584ce0412295c31724a9052638e852a81e70524079810128cd16c67d287e28b5f0e5c39091b88a2b0a7c8b24323864614522d5c0c11f61038e7cc824f01c60a9c12545a58c5640622cfc80d0ffd167639094328973450429e81910de6155424587272182248425c91bd0a51164635083c580462f6c1e242ef8a7a44b40d3804307360bbc0488822808b030c022458f8eda1dbc39b87892875162ea16901a80230044258457d8e5a03d22b6c475084a11e2295d04f0c8e1ac438980c3041e181c33845238e3e3f2a158c2b12869147e3938fca85c70e3c0c78f7510620b8c3c5451586da0a7c8b283bc89d314dc3b08825094b240c6a4442f827e4e6a20fc33b22a50f3619493ac877f0cdc89843bd8eda20d490193af0d42055c01143b58e5a454a018c5070061027e1ae92e680cf12941e6806706d6027c298818d077e0ef420f85150f720ed43b4882d0fc6350438085670132186421744bd88fe1092252c09f00ce14c41df83bd031a151c3df442f88ea3fc21e6c3cd013d10a60ce80990e0218647f8441f8a8e027a204c69b0ff5081610286e90c0e4fb402f43e58c3210e2199c55b01b60b862428470813f019c29b842907ca019c04f89910666271c1c1818d077e0ef43dc88390e1e18c417089130812253c4e1855b23c2036c217440988520b8448983e5077a0efc19989c700ce06343dd87950ec2027c4c8835d070606741d48099081225942e3886d1386036424e8114881310a404f831b13210b86214809f13220f9419989c700ce06341de83bf0f7220e48cc86a10a2a1dcc3dd879503ee107c204830d129e055c170897f22060c6c4b2441f80ce10a404f89910666271c1c1818d077e0ef43dc851510721dcc907409f885222ac04f84290666271c0338d99122615441c7815b0a6e107a250c36f2455117e1938812813f10a4033886d0a6e10a41de83bf00ce06341f287bb0ec222ac03384290b8e027a1f2c429066615344e343bb86ba057c2a788f2866710a41f2886d07764e944a78333051a264220cc3d907b6088c0d481b72746493a1f2d455077710a4489854f00ce10a419989910a6e0ef41df818d0f761d849988381083e055c412879506d64b8469482b712ca)) (q (ReplayFast.packedGroup 6 0x10ae6a28aa317b210ac5f746c7892e109232cc3a30de614fc32c86d08557169c6164271817218ac22b87d7055508be05c835d0a920dcc8ac87d7069208bc138863111021e1a138c0b9093a18ac70f8ead0c061b1c369827100bd233e06d91a8919b14bc27884f714ce0fc4532486b8a5e21aa464c55b01b60dfc1d3848508e218c414287ef11862f0a463c4251515230e29885491a8a4e643c3817f13d91d667bc83f0820344fc355883521661d8c0808f488e6f1acc9f646f98df21cdc3a793dd0eb22a544ea8aa311861f8c7bc88490d0e17eca3048c38a9214bc8638567101e13dc23a8a9d1536451c2128a5c8eb30a344eb88c30fc63de442486870eb1230e40789df0d361d662fd88c08e6f1be439b8759052a288a3acc52f051a28bc43887e31ef245443ac88488e6f1be49ee8737052a28943ff854909f2214619087c48e6f1be414687370a5e0e9c43887e31ef2212434385fb14151be637c88510e9f1d3c4f148518df2169c51b828d17ad1be693086f910a22a5c14689d890a30c8468b835f0a5e15a41d446f9a4c221442d38aa3110a0c542a4837d06be14bc8fd93d311864e642dd87950c1e20c437c867f0d5218e2428c5a7062a2142460c28d216d21461af93d30f2a20c489f879b851a27922d3c52f0f5e15a63cd879310e1098e281856884bf0a4c54241af831e05642c781af04c6097c8d9410f893a02e431588510035010e8388043007a043a0fac543016e014c2d381f4846b064c37983a3204235744088235213122fe950913090830e543958840917b12748da48bba8b6201c31648b98a7e3fc47d68454916f0a640f4922f02be4e4a155d037022108d611a82aa87f7384c07f83fb1c1122ae621828917e109f606e81d104f902be2a680ae8c9b124432640278c96009a422d36b03ed034e24e80d28373124442240d38736034c0dc88ab022922ce06d81b8916341dc7ee810e8b6f16dc41a48ad97e607a461846598746036c0dc865902c622ae0b080b29153036c2ad8485115110e606d84850ab610e4454c471047a11b2257c0d90ab643ac242847102c6058423680b3211e12bc22a83d5048d229e1cd80db0ab606e4242847102c6058423680b3047a10e2452c3db08a91b462ad819301b606e424285290da23e8a32cc48508321152170c55901ba0b820fac485215607d2170c65905c1228627a8e368d830d2415186c0845b035c01441c9845a460a0e3c1c703921e2a2e7c38f0b9d227e1b2836b14bd193632680db18c650748479042913b1c7c81047b38cde1eca3f7c7ef1589226e39594069133181c05048978aae44f2448c31b14bd223e18a831b15491c46388922e911b181c314867a89831a34260488b86d624b21e0c3c10ec1221e7b38a8691074b3c8cc4881a7321f6441a487d861e298241bc0db02291fae5318ac102722a9a276c30d0dd5046e0b484ec8017046c00547e9861a520210fc377043d1ece29e87b28cfb0e0ca0791c30cfa1db43f547d1863652023d9c55d07461bcc31741fb8a5e50fa09dc52f10e1043638e810c809f0c9414f81930276013c11792b50d2607ea066c7250c920332288c4f90a920e2435586410a22136a3c8c38f10f91d6634385fa8c8344fc0ae87d08c131d6441b45718f3a1d2a289c4f9095221c43f187c7097e1f943ae87e10f9a468435086a7221618240ab87b3069a429c0c2429d871a46843c886a30d4e0a72178cff70df64a2c362421985321412102c15d02b62d92086c29f073a1adc9549035064a1c5431d8641040a14342b840cd93721fa44da40af82ba1aac7c6407181a60bc4066810d0a2601c419c80af043207fc8b8487f83de419243ec6ab123521ee34694388bf70dcc0c9839b064a0a7c8c093b305aa4adc95a82cb011a17ea43cc1691d091c463b888390e2121de34d93f690e71adc36286fb2516493a438c547135521b62cb920c90cf190402f48638922052209dc193009e0c9409d928090c30dfc237485f8e3a238a185c377061503960ae80e48a0b0e14282485b86323a5a185c3a30aba087a0edc36f22a904ee3798373246608b41ce829f03264adc0ed81d9027607fc927830b197d216611888288fbb201423745ff96921f745b7429d853a17fa425c28916ad17ee2fd84c8859b04a44254151a0c250240a840138736004a016c39b064a0a7c95a837303264adc046910b02c2058c0ab8fed00e60614094918105a61a6c16681d9005a48ca28ac3250a2906260ad81888a0b0c64282485582ba20da3e8c6ab0fa1214e0f492e4909f03840ff484d864e3e7a425c4f92801211e1b8922a908b190c33c484380fa044a420c0d908be16f48a2833b270920f61c786808ddf0d048b245718dde0c14181860325110d4e5f18b7904730e2c340417989d20d7c95882e3047235220b8c17106a605e2295c3810a5505d61ae85310a960e040ba8565004215c48f2483780e60c640c4441f8e560e4c8ea841f043520b61868fdf150d20a61cc904c8437192c06e8828828b0e640c88377045602d47cc84890c6e030c05092c2827f051409f80cf01aa00a2071c39903220ddc11580b501c63f3a022c05b008905e6192821a82eb0d7441681751a521d840bc894a905b3da41ae817502fe34a2414c491238d09ce0c6827323bd1186305846083f30c9c0fc48238a062faa40bd16515d9) (ReplayFast.packedGroup 6 0x366400c8007010230242a48aa70c7a015460187a9160d006600380190a1a3dac09d89d70a5e27ac2a388710f521f8c51587631ef235042618d488277001c040801902762a9c98d8aae8277143400380191ed6197c09d87e50eba1f8c3b1855d27f6405c2e086b50c5a13e433485470f52350404c81b710aa2fe2334c8551609197e00380810032498460344c3813218640db4019800e00642868f6b155e28bc27c8c1b09862c32294c2011fba3c821cac3950cd5006604080070032226c286c0070a1911a62ad8d3308d21dd2286c2830516283200cca27154e006460384f91812130ca358b068033289c1438b98800f001ca2a801889a32c846fc8c3e85832e840418c1e849713442bb4019800e16bc00c41b788324aea0d0cd411a92026432f4019800e020400c9261034242642ae804f0de6064c408816b0a8e06a42af877900721ec42b241a18aba0e8c379855f003221cc3b3819323d2150c06092ad245a14a409e80390892068425881b70b324d84989846d19be3304286845b049637ca00cd26110d9003e89f8c22800f020400780071b32006402c8a62803301645908059003207b631e8b1c8033016427c8b230a9212a432082c11621001e00780810da219a45318ac523d2073400c855b090607b400393748cd31b4437486f90cd213e41c6852f1a8a18c43d14513871a13e42978d450c66468435186870d12460409485128f4747a400393508cd31b4437486f909f247a4288852f071a46846a286970d4218c41cd83250bee132442786688ed306849a846f98a5e2c842ad838d09f214448d08d4516221a84318839b0bee34cc3ba46e98da22c8c6238a4328d61f3a369c0af149d1b461948f708cd3156c238847308fe1fd232dd45d23e11966186885288733de43b1836b1a824cc43808099025218644774271a27e2aca028cd99158d003e0078531010209c41c684390a0218f424e855f00a110e6138838d0a62366421c855f090a014602886310072351221cc38d0a9214c429f848500a210e4318809906d625da31ec49d0326156c321805084e3064c32c849d01b6156c028846d0c8609c4141863c8cb33664623463d9b322eba261c38d0a6235148d086330c6a1a8c2a491ed0a9214c42b287e31ef235140c6836b0bca1bfc21e8668801f020400784c309da14c481687e30ec63de43f2875d15b6311c52b836b26621bfc09486870ff6188642a8c3289db0a7427c84f7159e11fc13944c3898615242988199058a46842b286ab0fc61d8c3d5836d09da145455d44ed8ec6480428a8c2a898712cc1c685490a6206342268d452342159431986350d461f8c7bc836b0bca1bfc21e8644889b13e427b84bd15990b1627c84f115a5003e2988081001e0b141b5844d205a1f8c3b18f791a821c0404c861926ce130c2808ac689870dac298902d0fc63de437f86870ec64cc409487e50eba37e46208a510ff6215461642c5871a14c40c6836b089a40b46a291a10bca1f8c31986350d460b12226c4830abe13e427884f7089a12ec2808038897718ac241855b032610ae321877708564782226c8c71519003e2a3800f00920a748f68a511bf2279214ec4f909e22b52024c367090614c429f8273205a1f8c3b18f79142e1c0404c804884e713e427b8425159d003e114838d001e09cc08ec38d04520d9c298818d205a35148d085e50fc21f8c3f686330d5618743c58763087a0a7408e819a84e708dc2af84ef007213e4278827306521cac4ef860b26ae1bc2007c38d0ab6064c241864323c2039c3ba854706ce14c42c4869b001e1134277902d23da109c39589da889b156c0c987db085714840d4400f8a8e120c29884f912ae17942138619001e4d9c25d90ec858b3de421e86ff0b761882139c3670a6213bc162844d06da0ca43958273252a1e8c14b868724ed0aae23b91ea810310ac1558bcb08560aac37c808100aa2bd2040c6f909860d7437c842b05562a5424e8bcd0706230c318805181b6014201ec0b71196020401e8118898712742ae80db26f510ae21594550df110ae21582ab0df20dfc02a80db0ab612142388b0f14be18c4435442b85561be41bf80db0ab6121423886310856130c5588df91829130e1ae8531118635142788aaa8857156c06d848508da11c42f9835d0326190c45d88c887ab2fd489f8bd685571be402c8289055629741ea926116010f5602c84f90a8e2c0c1a6c38310a10aae14486f905560f5432c855d0746036c242846d11660f7c0ab842b12ae1f843e6834d17d910ae1f58a9d069a3ee481643d5a4c20aae15584c307d610ac1cd80db0ab61214454846d114e22cc23885f318c60584864865b0166185422b918307aa07fa215c0db0ab6121423886311a2e14c421544c38d3614fc29883a70326157c06d855b090a22a423688070872229c238935b0be61afc04c8d170f6a1cbc0a084c309d9108e30c85e487d713e436942ab893a064c06d855b26a20b04318864305550b0606d93510c7a172c2ad849d08da0e6c14f832511660b040b081630c1602cc1f586ed0dd2108c00743eb81d24a4404642ab8a62345c1558d451546169c5ec42ab9a2e1ee41f586d105561b4e2788a9c85570d740bf88c3107e0aaa321c643100e072c03d83d926b51b4668b835d0a623da43b187690f2e20bc1d48315152e2f4427f83f117a5))) (q (q (ReplayFast.packedGroup 6 0x48443f1843918451a2604086710a8e14bc5758b770f52169c4ab8b8316da1f8c34d8439864a10e2228c399053e1142338c2ad079a002a24bc54b02b20c5c27c893885830b0458840cf87020e1c55940a7892e210a04bc231019e029c04b466981aa1b0232fc29f1052016c16a464f84421a6434981e104ba01ec0508616895714fc93c84ab08a518461c188c2895712ac03d459fa79a1f8a2c1c6e30b050ebe1fc8f52844b13e413d4177a14207820b9c3af044a05cc0bb42259d0e08946e64349950e44fc549427184e22b1a13dc4f109ee2b220e7c3490546073c13d446b84560dcc69b4081855a06fc005c00b22ae0202226c5990b2a1afa040c0070032002c23585af089a167c8d280808c0309cc536408186da29fc56d808114d5167e308852f0b3e29fc3008a6b09ee1b1c327465ba45e2aea327cacf263e2ad2308d1470a5e167e30184f10c0229fa226c5af065229fc2268391053e18443b087e1101e2b4c2048f5f02524cc4535444d94fe167c7ba852f0fc2180440784f70c06193c2268a6a8c9f401c56646119eea44c491e89e48c070ef453d4601871647940af8aba8b3f48bc13289d881af1a4c2e5826e81a314fc06b80d10166229401445638252428a289c5631ba113862a387e10f9a3e345c1446b80320fac005800700320db423591af23b20a7c19484f906da13842048f5f078a14bc35088712342205c3f144e1a3b20a7c1c8832906da14bc43887e322ca1384575829f06524ad41c8836d03224ab495b808d078913865c18b8b10e21f8c7bc8915168e144c6c5446b8016001c2d7915704d72db42888b8a82770dcc1af931f245e057c536876d0fb2202201bc2851525002e00c8289003211ac0038a770716225409d85470abe14bc01b84ef09e213dc01c8abf0c161384563931f156609ac7af86a114c61c34842914d06d64d3c00544e18c161a6c53b810d0e3a2acc22d88770dce057c3b7830d0d421e242704037871614bc2a3855f0aca47946ad82df0fc2057c06289db15661244192810d158e1d5c01b863126a51626559931f158d11ae09d8019000e11aa286c6310e2111ae14483eb0a5e21c43f1846b0a1a2dcc91684fc8a1b151c3d48f6b15c511ae29788710fc62cfc235914709fb07d4571446b8a5e21c43f18f7906d21c0430c8d8b0d0e1f1c27c85470abe2dcc3d484a915c60dd42a1822f07760c948c0812909064c14229422f821a1c740b482051d1504ee00c8007027608bc23544c395a61b1c566446b85122b12117c46b1ed60fac1bf852f10e208bc575446b8a5e08e45bb445b94ee48bc559413b8032001c09d87ef07d714bc11c43d5850a29ba1decab7263e2b521ddcb6506f714445bc4083967e2dcc0418ae284f314bc16f426f8cee19e4301807a84cf0dac2a58d5b23ca15947db800a845f0dcc1af87e30fda09e4133419b8e3a12749af86470ab2413c38980d708d61ac42c4819a83eb1d8c7bc8d4104de35220cdc07b0ce1055627e815515dd05963af84fd0a0629ea09dcb77050a2d1a040c5150779015e18a83ba804714bc2a5838f031e13c425485e509b6356c3df861d0c361a8c35380c70cad002e02b800b033500660408023152a001c5a58bcb0a5e20f400c4081800e008c5a58bc7070226bc54a40238102001c09d802314e216bc551872b06da4c7c8a98a968277001c040813b00461cac194836d0a5e1a041bd83b08277008c2af813b16b21cac1b6851122a62d3209dc72b065204345a6816902ba216a011caa10b5e2d5c27c852f2422152c29785650fc23dd45fa838f09b64ebc350815700462f5a040c00701022a640fa8a5d02760f54551816514e203cc4ea8381045e2a0c2748f75106215ac271864e87ab29c42af871d021a046c54b41f5800e020409d8a9902ca451c1f541658a5e29c42a58381110a157c00b87c523ce1f843f188311ef207ec42485bb02ca2a8c3278d450cfe178430786010b3d05960868315152d04ee5508081800e020409d83c70abe07d4297810d02c90f1e29788f483eb25145e7413b969e04ec5ac880509f215244288b4e8277157c08685a716990206003808103ea04ec5f041f590962d3a09dc17516010206003813b0102317c5ab81f509fe2fb20fac54b0a5e15943f18f7902ca07ec0dbc61900a5059641e8be28277001c0408c5f0a5e04ec1f5854b0aca1f847ba81650d8a055c2b58be082cb48445eb413b86ea268c09e91e903222d3c2d38b4d0d8a38cc37d86b700d618440fa40819ed621b2016c0f314b9006698d8bcc800f02040038019005a36645f0402d800e00b400c8bca805b04ec00c8007036e2a84511840106da0f1c0b287e10fc61f94418875d005a14541ea402d89f22c0c288802d15ed0f1e27c8b010a620f1c3f1876323de2e5c28a8511171d0f1e2b2854917e906de2d7813a82cb255c580413b8032001c0408be08033498400c8d990032001c0408bc71532016457c8be30a921ea431e8bdc8033001c00c850114322a545e6854908022bd427c851123da2f142ee8b8c8033001c0408bc717c6286c54c852f09f214444388bcf0fc61f943e38f790eba00b4192839b0a5e15245c8945f23da05942f28af90d0e18641ba85431ebe007c8c08bdd025212a425f83c708b6196c1dc4007800e515400c403d893a00f2003c0191b32001c0408c070032) (ReplayFast.packedGroup 6 0x29a119c28f173908c62118458845f0a6418793f484434aec837880c841b4b1c00341f3a6d2174a0ecc007039f1c1c407419786fe0e0c5814175a27e3db42a2417386f21c7411a41558fc220c489f81ba82770344238410d832a12b426641018bca187404740d5877e1452067c1f50fc500561c0835b0a96159401080cf002a1f82067c35b0a9615943a68696800b4ebc0028d64814f057c4044081832e216200fc01f055a002c0b88097003e0dcc156800b0456456400f82ad0016025c8c3801f055a002c04b8373045602e412a86190ce2008c0408a7f019e162455d831523f5025e00f82ad001605c404082ad0016007c1e6802301aa217c04b91470a5e180c278880f0fc23dd422d810d07560a548144097803e0354156800b10be0f3401183730102029c080813b14c2025c4ec413b8046007c06a82ad0016217c0408373079a029c0808547027504062978a8113a229d40808a58821b2a041618a7481ab0ab4005801f079a008c0408f6b14fe2b144f180f314d5029e22d8a631f4a1db204bc0f30b11008e00f82ad0016008c27c86f306e6020404b829f1f12349468786c50df621fc3a44097855a002c00f802300923dac04b40498de60e8494e8373017201246a686bc812f020400f816909f20ab400583cd00461bcc1d0929d06e608ac0538099017e11ec32a809702b633647458e8524be209c36a86e30f49025e29788710fc61d8c04b8f490b4e2b82053c3a106e608ac6a682550912093c35e925f0c5a0b6c36081cf03b20b2c78881f30f1a05ca04bcfa515c501261b9822b0172025c2358255091219a40144023803e0dcc156800b01020f34024802502e213e405380230a3a26ba053c01f055a002c27c8171079a02041dd85a702ea2dba024c01f055a002c1e6855f0e5e4afc2af82ad00160f3439780810092056c051c1691d150126040826a804714bc2a592110aca16c4588401f803e0ab4005804901aa007c01180a7228e028c30084f7092a2b3a051c01f00460354053869b01020ab400583e1228e151c29784ef02aa07ec0868399053e0c9411091310fc2159c23a84ab07b2028c35993ea821b162427b810c83f713dc53c41558d3612541e8842509562964110931f14c1028e050829f064a0884051807b04ba185a053c0d5055a002c011829d02aa07ec053827a83f70354011801f055a002c1f0855f007213c40bcca8d0526277a0aac01f055a002c1f080d50abe00e4040802302f20d7c2a3852f09de07ec1cc829f064a193c89887610fc2209437f828f151a055430584950dda03a486e41fb89e2180a0bcc4f114f504365458ab502f2299206ac01f055a002c06a80498e3a012206ac2ad0016020400f83e10a8e008c29780d5021a2b1c0f0c28f152504362b287e31ef21f847ba82ad00160e3c26d93af0d42055c35d858906be07ec42485bb011f063c2b287e11eea1f8c1c78d4509b635949d7843d0c1e178435184e50c1a1efc047844281ab29bc1478a76814f025c78380b7040e035405340498742192438a900b0d6a01ec11980f70c0e19ca011c4f900920f1c011408386421362011c0490a96008c00f82ad001614bc90885650fc21f340f08083228e3c1c92383750322309462083250c9e0e6432f823102b6081c6bc81ef0d4217da041c1e10092152c29785650fc63de43b192110046007c156800b021a08348cf8082841b14bc2b287e303ea2c8a086c01f0abe0b040868b230f5231020f0c9bd0091020e2978ba1094a2c42024c01f055a002c923855f0102007c0118083045e0124783813d228e47a42978b8510e202045a48375032214bc156800b0fc21f8c3f687cd1ef21e746c585ff0d0e0e6414f83250cbe08c410680288093020c00f8081055a002c0f0924715da01245a4422f845e2de20f0c081055a002c9238aed1bf22e12041c0230102152404181e1069a2cfa0f0c52f0a9215943f18f791b161a1c14780811e0e451c1ba81910a9215943f087cd055a002c5b981e116ca0e6414f83250cbe08c4103820d83de419c2fb81570b590786040870506f5020e011852f0a9215943f18763003e02040ba84fd010505d62a4834c8047007c15683e10015007e00f817500462b14548829300b2278a00fc1750abe02040118f07027a04a48a3801f23d20dd40c88199055a002c29782d10d2e0e6414f83252142078432f8231005207bc83386fb0bee485c397808d09e60832168c55f092e00e49084023803e05d48d2832d0a5e278c548802315a63d7c8038abb159a057c23b82d080470da4457880f00461f8456d8f7523b2196a1d5c60307560e3c1c38abc865b007c0ba808109f2056c297883d0d0221c4908832d0fc21f8c0dd87cd1ef23d7c8ec86ff18b21a1c6bc85910ff5007e0ba837503220204156800b003e451c783852f025229fc5bb87511706151c00b85a70fc606ec3e38399053e0c948ee86870cbe08c410381ef20ce17dc0ab86a109c1007e0ba91e901020ab400591a514fe281c29784f910e21f843f287cd0eba007c42a8b6c803f151c1c9832906ea064414f8f5f21422e0c0f087fb0cbe007c1e2823100521a8497e906682eb0204156800b0ce205d453f8a9114d62b142748f750ad6055c21c8adb0d8a196a21cc4e902f2114455d41758ce21a24297817511ea2c820bac52f02ea134434d84f912ae)) (q (ReplayFast.packedGroup 6 0xfac4fd42c98c8e0b4482742b58fc21f8c7ba8763245e1a5c8f78ba6831313e40c44097812e275a12ec4f9056a0972161c3930c96120c1d9944d04de0cec2d09268857f182c24a8c7b07a21424217843700c60ee480f42b183aa01cc6ea80872642125400141aba0ee07740d5427b8ec6067212ec54706f501a603487648487063c161422f8c1214120f9d07703ba06920f6c36103aa0c7c15f41e186220e2c45b41b38c96009c06e869482bf48bc0af818f06b20c3c14c845a827712a4260410d9172043409d411d863a0dfc3e241138226007c00d8aae8227515406cc055003636645628485039e0ccc2ad80db08da17cc31880d921d6432408988570d8e2b52089d0eb02ae3664533822f0a7e12ba06cc1cf0036151c06c837f14d6215c2718ad50c02005a00dc01b023a0784297811300460c5408780190472110c59d40cd818a0332089c01b023a078401184f90a8e14bc2b287e11eea044c8d281b316ba079460441b389f2151c29785650fc23dd4011835f19322d8c19080208227006c08e81e109f2151c29785650fc63de43b187e11eea008c24e81ed03e62c3c5b187a91a8235240d8810f182a026430c80c5173e4d6c0898243036507ce00d811d03c213e42a3852f0aca1f8c7bc87630046144441e8b5d15be2d6c6a485dd12062cea0f6c4f90a8e14bc2b287e11eea008c64c8b630b8a2b7a0f0c11d041906ce8378002823b066c1b2801b0a5e13e42a385650fc63de4380861900a604720cbc4f90a8e15943f6879d0fba0d4a08ec3650a5e006c27c85470aca1f8c7bc86ff0d0e1c0430c87e50eba15cc39c849d023a00dc39584a30cf619dc303819715da2cac0ad80790d21065e31884f90a8e15943f088310a2220f4385875715c22b9c3508add0f86028201bc573006e05ce27c85470aca1fb43ce8573107a1d2c571411d9b3214bc00d84f90a8e15943f6879d0ae61ce4963811d1646065c237411d8e9607b201bcb23082a2bb200dc01f003605cc01b931b156100de24e801b234a14bc0b9801f14be227c2a38037059221045428a730582040455484f10d8e2aaa01bc01b234a007c0b9889f14be14bc24e85470756006498f8aa50722177419391af150a0ce408e82c1226213c401b417380364c6c00d841f0036469424e81cf036605cc5368ad504e6033c8164173803e127400d91a5039e043c1b2852f02e604041358761104a1c0448188cc82e7006c8d28a5b02e62a320d9c01f003646940e7872b021e06cc2a38a59150229c453d8a6f0b9e0714387863103ea0f3c3f181fb205907160c6883510620ac20d9cd99003500de554882507e22aaa00dc037003e2a9c0d9801b051e2a120d9c01f006e2a9c087856a806f066c01b40d394e20dfc25b403781a612742a38037158e29dc2978365039e2b040d9946b15120b040808abf04d620941f841b3806e298c0e78ac101a629dc56381738a8e06ca01bc0d303e600dc01281e102e60a3c0e241018a5e151c08041c582ea14bc0128359150e16243ca87d082e700941478a6e806f05cc551946b006d05ce0e7852f02e6071454e8627036f06dca1f41c58a5e0d6424e946b04ba189c0e2828507e213dc545425d851e2a0a0b9ca7102e60f520f9c0d3093a151c0f981cf04ba2a045368ad504e6129212ec547070612dc00d84f309c6503c00b825d27b209ea279c28f14b512de0e7854714b229ec27180170d8e07ea0f9c173039e07cc54e8285151907ce0698173100a07cc11f828509c603b43638a8a847f0a1452d41f394ba07cc40780ed153a1b1c54d4173803e043a06ccaa310ae2972069c055003e12740b9841d01b2124c2de8117022a034c28b81570076026405c84f3045e4a0c001823f096d05ce2c8801f093a14740b945918b2216b42cf8ac7050a2a8a2cfc5910b5a16dc5318a99031a3d9c2cf45b78b2216b41428f6709f916b65448a9302ea221a2c8c49d0b2108be5318a6d045e29822cfcab30b6e09c22c8c0b9106d163e98f8aba8b1309ac7ef830d0041005698f826b00420054416456b803e00641428a848a8b073c560451d8e3a22340a544fd95322a8c0ba8a9683e71fb43ce87e306ca2a6452e81f3154513ce5498a89045e2a1a1d5c00b000e29ca111c1c5075619f2068c5590172121429f945b021a42ac31280d101ee11c4329822311760d2c9f544e58c62215a271c3630fc650343f644a58ed6005a00dc62b0036129405c90fe845b029411644e18906190a268c54d0c8106a62ad81a8895714d499e4469a58e11a2252c10f1179125e2478eb888d714cc43d410d8a7e043219ac381066902c6058846a88f700645e4400b855a002a0e4c2ad0031029605281c8838b0dfc0e2445b870a163a0d4c1930351068623a85670fc61d8c7bc81a111151146241842488870a0c00c43e18f5a0cec1f044398a96167c2b243e181ba450a1e6c1cf187d00862a48020877f2e0c1ddc1cf16c10eae135879486f711dc2b3434d8c164372010c3830041034624280d0866b0e3c1c58be2865b463458943158e3a1274324871505a31ac413742cb906a1db43f1825d0ac903e671d800301f23752161c299066a48ba0d9c38f0a6207d441a876d0fc6480c0d984e30ac90b0627b8100800b0e3c0e3800484f70d7440484e3108909ae7ba883104bb1c249d74255a7ae1d8c4ba40a7861e) (ReplayFast.packedGroup 6 0x50545694239818e00244de800b00362abc1b2852f033629ac114cf7922d2014a063c0090036031a0fcc02d18b1031e2978239018d07260168c1a818f00b456d409b816e105a004c0090136006453880c70ae62b72063c09b001200b45ac801914e20bf45a989f90392031c15f8b5104c61fb43ce87dd169e29c44fc87c1169a177459c94430561026e004800b018e026c0fc82290516099613285490a5e27444fd8f050f521d8c50187e3097a15942818a0084cb00b45048a8116c63c1417e8763170a1f8c25e8263170108a64f38a5915be0bf457384830e563ba423b807315ca37a42d2937d247107e6297800b001207e41148265051a07f2132c9d113f625244ff4229801600b45408b6316f2201464241f9813600240fc89e683fb29dc2b98b5c83f30a34571409b8516026a069ca7b039e29ca04dc009005a28244e8800b13f607f4063851109f227f408e832f13fd0026063800901a6026c29780c9033620f40fa8a5c819300640168b030ae62a8a04dc00901a607e411482650ee220e42a5838b0e1e18cc064914d0bc21db47bc800b031e1a8c29782df0e6a20f426e8475113e1e3c04d88cc845300b429782df0e6a08e423a860083f3034c00480c7045207e213cc11d13dd08a6297883d033607d44e741f98a5e002c01689e513ee28c41b28131087212f43de409b9ef21d8c1b58d411efe352421e809a8337152c16540d38012031c06981f9033600642a58229071e0afc29783650d022a6c1608a82845300642a5802d154613e40ad852f0aca1f943ae869e83f351ac063419b805a28944de89d4820b0d942a5818f0fc21f8c418826b038e3de4387870d0bca1bfc35386a30c1e1a2c31c40d38012031c7b580d3057e0fac1328f750fc21edc1438a8a81a73dac00f8009018e034c15f8479020a0fac4e983650201041601683eb13c9026e04d85bb0cad0026082819b071e07e429780090d022a720fcc0c7020a066c11480c9229a1a841328771107244fc297828d05be08e456084ef044a07e455b422984ca3dd43f0880e833700b40cd8019039e2fba0cdc02d0a5e0a7416f4105820a066c00c8a1f0f3e27520cdc38f003e14bc34080d3039e277a082c02d14a2002c4f282fd1461031e063819b045214bc0168b8b16ae0e3448a800b14fe2d8443884f906ca1f8c3f3875709b617947bc87550c6a18cc35186190dfe0f5c3458b7f0bfa11dc03a8803020a090430f4229818e2e0c00583ba8337281c063c01f033608a41c7852f0d022a82004c38f0a96063c29684f10952136c6ad8d450f7e1a9c063800884d3006454c82fd17b908fe00c81cf15f908a60cd8223805a2fd20cdc52f03360b7c27c822883b713e4569419b944603b4297883d045104861c5854b031e15943ab8d5b0fc209a445f410d8a5e088a076c02d14ad019e345806681cb1c7417840d385a2275a016c2b5003e039401680d3155e0f1c9d28b6081cb00b40728c0681a700b4003800b16c2002c016801907d62aba068c293167500b615a802d0ae60344a2a802d0ae6034c0df802d01a60e8c08680e51022157437980ed0a7e06a420c862f254e09e405f886c81db0bf459740d3805a15cc068c02d01a2043420a8aea81a300b42b980e5021a2c82016c02d24c203440df802c81a300b4a2a874f0241029e1be84e2805b0ad401682e1033604340e780d3014e1dac07684c2814f0b840868a6714ba034411f402d83360434016924314fe151c1ac80a714c203cc4ec402d8336043453f89e3051a00b20cdc2b502430394562410d8242066c0909455024202dc08681da824304849308f6b024203949d2886c827f14bc2a38359063a13e443892ad01821f143f1812906621dfc7bc82bb0e02074ca114121856a04847b5813f140e0a4c5a3413f8242105409f41db82420ab40e783bf082a2b4a090c1db016e0484086c559090a03440cd810c824303940ed855f007214bc2a382ad0aca1f8c7bc8543016e064402981210c320d5c4d1427988c611520edc1db24c209e407293a5061621b213cc0e503b649841e641db81ca151c13c9001248e490c3508ac503b62dda13cc0e5056a2b145208b7717c213e413c42b589061c741644243839e28f209fc9e305262a42090d1d702421332071c433027e038a072d1ab01c9076e2c581ba81cb076c00580e5000e0064297931b04722d82072c0e51b324c6c0ed80e5234a15cc2978b0104722baa072c1db0486001c297931b0ae621c43f087850aba100439093090b821a8458080e50d2d090e0ed800b04860064390854709f20b4413c852f0aca1f943ae885523b62d6a121c1db048613e42b987210a5e0ad443887e50eba0b3418892ad0252062a188d44510aa2b82166c8710fca1d7427c815b0d3d0ad62978573056a15cc11c887113d21f94956831f0eba0b3215acf6b13cd090e0ed931b0a5e0c4443887e10f0a15cc390931b072e0ad45ab8aeb0ab2476c38b824303750ad643891db05690c462978a070472288a121c6a101c908a62978aaf13c60d9412141db83b608a2121caaf14fe073c39a826515a611d423b876d0eb22b32114c2430b3a4c6c5508243000e007c44f931b152229ac1148d9913c508a60c68229263647bc3b0913b0e424c2455d42438e42476c00f931b15422abc98d8a7f26362a441b2838b263608a41218aba85a3)))) (q (q (q (ReplayFast.packedGroup 6 0x192c007c22b073218dc7d481f1008a030c12840098012044c00d8a7f0012006c0078543016e0664003801500a2163c071835f082e2b3427b852f00250146004800f003e4694553852f06ca08a40cd40158012006c0078543234a06642978017226a0d7c00a8ad2802f007c2a28aa68027001c00990c6802b001c4078013802a1f82007c02d0012002e00d8ada8013001c005800906e200b44f2931f13b246bc4f1400b837e2742004c02d13ca276c1c18549012e00244ef89e3063601443e24009805a279404b83590a5a13c418d8020800f003c00b8483002600242ad800b000e064c27c80c9035214fc08e401780ce003c004855b0326005c24184e1100e1cac137401780ce003c004855b0016064c04d8197002d026e004811300162752033c0670027003c004855b0326120c2a181210012004c200800b000e14bc1348359063a026c27c80208137002c0048007005a0bf45f74013801201542ad800b000e00b44ea809b153a131c54c84fd0026518204dc1d90011003e004809b001e002c0038573160106a60058009000e15cc11f400f8136003c0048007080206a411187c10b2e0024200800b000e004c09f8bce8447002404d8401001e1524005800709f214bc13483830fe106a6004802d0136100402a800f0a92002c0038a1b0ffe039e18e84f90f89026e0058aa080cf002c004800714ba095454e401795060a4c54c400f8446002e04d84f9001e005c004852f0906156c005838d0a92001c2b28d450fc618c47bc91e10eea039c29783650e02186439586da802f026c27c80170b46002a00bc09b0012003c200800b0352152400387e30ec63c14472852f050e019a007c0090ab6026c00580070326003c139853f09f2005c241811d89c211c41b28423018d005e2a4811d002d09ce04d800f00160024003852f10e208e63f187ed0ec61e74782874b05fa2c7208ec7e30fda1d8c3ce8f050471003e04d84f90016152400b809b0a8600242ad81a900160e342a480070fc21fb4418879d0e1e1d2c3188273001e120c08e91e0818f114c1ed80c6801f003c009874684e709cc0058549071a1f84418870f0c6200242ad877523c2039c003852f09061f8c7bc83650e021864711427380160024003809b0fda1e743a581c585fa30fa0d4c009013606a42008d990a5e0714241855b00160e342a480070ae613e44388d450fc61cac17e83650c623de421389f121a247841f882f88353071404d800b071a15240048007035209cc199863d0c621e1c41a883910761d8c3c9879d1e0a15dc3a58b1c84e706a404d800b0a920024003857309f209e20d4c52f0012156c0e2809b0326001c0058549071a015427c827309c24784a358543090621c43f6879d0e96283c1b085e50a4218640d480bd08b109ce121852f0fe1071604d8009000e07142008d990ae627d20e2c09b0012001c2b981c50012026c005838d000e27d419986310f0e20ec3ce82398e962c820e2c0090136015400580070a5e21c43f685711481026e11c809b0012064c14e872b0ab6201c24184e104dd026e14e82730472002c0048007013614c4395838d0a9209541608a8d23da071494a84ef044a118438642c19146152411b85a500ce1edc564409b8012026c00381cf14cd0a76139809b001615240048007053a14bc4578a6b05821f8c936806685831edc2b385b915990a761318a6a84e708e404d800b0a9200240038d990a5e273c13989e303ea1f8c2b2845108f109ce4e7941513bd099e3158ff0847308e4146809b047200240038a63158a120ca0a8ac103ea1f8c3db8425157d019e1b2838d0fc21f8c4188f790e1e1c3437f87010c6a18cc351806684730024003802d01b20024003800b013614bc1c68549139e276ca0a84e31216277c2b68566832f120c315842a818f14840d4409b8012100404d8009018e0a342a1855b03262b14241812189c24d4408ec521035202f445240c78012001c0e7809b051a2b0204dc09b0802002204dc00900aa276c00480550016001c0e789df02ea276400988c080a30afc23c400b805a002c004855b00a2001c1b282fd0a5e064c2b9887116621f8c7bc87010c32148440c84ad166e120c270936726b6011c3b4405180121004028809b0012001c1b2852f0016064c2ad84e126a221c43f18f790e02148430c81a9017a4d9a04dc009000e002c17e852f005a31042b4886080a3002c0048007005a151c27c811d188d002e016800b00a20a2c4f24051805a0144004400b805a0024003800b14da505456a852f06fe138c2a3902d0ace11d41394019805a311a005c009000e00b400580d9005a1e6a005c02d08022b1a004c0190012002c09080190012026c063801b0ae62baa04dc0190012002c04d812180362d8204dc009018e026c086c36500a6186427c85e4818f0064004801b14fd026e00c8009001600b45b18a810a5e15cc0cb91a515d9006600480c7003214bc1c7868100362a8200cc0c7003200b4551852f06ca0bf45f7809b160604c421c84bd1045026e01680c70032002455182fd17de152c8d2833517c60c743e2850301362faa063c009018e08e44de800b090a0a7400d84b306d614bc1c5818f033604347bc843d04ce0fc427b8aa8821b0dac297931f0336043455d8f79158a0e4419383f102420ac627b8acc853b006c0058aaf04c7) (ReplayFast.packedGroup 6 0x1c04d872b0585026e004829115e5023e004845f13e901fe1938f9f000d01e603f854900f214c42b284450a6215242b287e31ef20d9400385e51efe1a2c04781bf03f901e603f80790a5e005203cc07f001214bc03c8a6280ff01fc04d802d0ae60a54563409b805a15cc4f2407f805a0024591829513ed01e60048007037e05ca033c01514c5008e01685470ae627948f68a92802714bc01180130a9215943f087e310621d8c0338f0527ae44fc55b4067801214bc00985490aca1f8c7bc87e11062008c89f832c804b002411c8a62804700242978007002615242b287e30fda1d8c3ce802306c63c140ce91c527ae026429385e526d248a430c81f7151a3ec43f5402380260024297801500462c7422f8b2e80471cec009401983260e64115836f1f620d5405f80ad054a05ec33080288027004c00c402186de16c48164019801200b40e78b30802f0c7443e401586b20024010831d1121004e016857304aa2b52004c00909f2002400a80b7234a004c2a180231ed605b400c849d046200240118013002e00b41478b9e8033002401180131ed608cc00bc015234a004c00480230036301a00ac045002600240118019002a001c0128b3b0522005a00cc017000e002400a8013004600644de802d004a01e200cc009137a019c00a80130012008c0168c090032140c15f8c0e8033004c0048023005a00541b8852f0031019e00b80070012005401280130046019c0688067002e001c0048015004a004c01189bd005a01e61498b9e80cf005c0038009002a0094009802300ce0a4459d4067801200544de802d0012004c0118c09182a0dc429684ff003348448d78bfe802f14bc0098009004600b4518883d13f5005600980090046072403c800900462d84009c00700ce006400b8007002602dc24e92390365004e0098009002a0e0c2a480e6802b001c0168017004a00540098b490526282200cc007002e4b1c00b801500260d64004831d0a5e00642a48383273200843188165092a182ca3f91fa803300b400c4067a58e005e0048017021a019a00bc02d0012004c1d3831d002e019c2af872f00fe01c446591ff1d9501fe00a802d1715019e0048013063a151c27c806707061f12033c009002600b452b813f05262f0a00cc2fd1709005e00480170a92004c1c180e6802f002417e81f8802b002420a80138152019c04d8013001214bc00a8007002e00941b891a50a86008c27c87c110e21f943ae807f13fa2cf415f801880ff0dc42a190f1072a075c82c8129061a4d2403f40a980ce026c009800905fa005400b8511042e2da204dc01300f326f40044067802a0cbc00bc00909f2005c00480130f8206ea029c3270a5e15242b28fdf0fc1005e00a8013002e002400383650bca18642d583270a5e15242b287e31ef21bfc34387e11eea0dc48d2854300460794029807900ce00660d58087003101e62d583710a1250dc3994067800e002400a80130a9214bc2b287e31ef20d942f286190b56005c3f08f7503ca014c04d83270dfe1f943ae8371234a150c0118b4100ea06ac043831f03160ae46f54053864e0d9429786ff0d0e002417e8371000e0e4c2a18023170643c47c081d7286e1ccc3648150802f002427c8015234a004c2a48007002e14bc2b2805301360552029c52f001220f45034017802a469400482fd149d005600484f9000e0054963801680330c7c0398018802f002400b80150026001c012805306ca179429785490aca1f8c7bc86ff057e18642a18023107a2dc423b848308a63b8c774906f09961b8c1538ea480a70d9417e8007175204049638b72802f002427c83650026179430c8053002e001c0048015004a008c15f8a3b141e510c043831f00f200660ea8deb1be21b8c6f6401786ca004c2f2861900a6090a00ac00909f2004c2a48009000e0d942f286190a5e159400a87e10f9a1f0441e8b7703221484075855b21d64e8440c880702ae129c27583df08e607441ec92c9017a091c6114015838a0022009c0070026199401680070012004c17e8c410036290c1b2852f10e21f8c3f282bf1ef21d7461d86ff00ea00549638b78802b13e40ad80150311004e0098017001214bc01684f910e21f943ae8620802f004c00c91a50a5e00b451c91a50012001c01684f9242206fc50440138032004c1b2800905fa14bc016800709f221c43f187e51ef21d7437f87010c3207e404d8b8b02b60f5c629807504ba005615b8184802746940764009800e002400f80a900260054553802504bd005600980a9002a007c00380c3154a4b1c98f8a728027002400a8013002e14bc00380a9004a019c23b8175039e034c55b40678a92159c14987ed0b662a1a00bc0c9001211dc054801701c6085c03340e3839e004c064800908ee02a400a802d263e0ef4069c2bf1569032629780150a92159c3f088310a5e004c0548015000e096c016913f04e2085c53a838f0209019e03382bf14f1004e00482950025005e0548017057e2afa009c0a9065e004c054801f001203bc5448017057e2afca21808703aa01dc6ea40c3865e02a2009c007002602a2055c01f155d02a60048f6b05222a4204dc3710155019e00f80d280a306fc5394045837e001a00ac009005a00541488a92802b00b4003802515b5004e1bb81910025003e11583990c6e028400740138152)) (q (ReplayFast.packedGroup 6 0x145be41d7800a2ba20e8c00516d5073e0028b5e839300145ba41c7800a2e1a0e2c005140906a60028ac28343001461b419d800a2e6a0cdc0051459065e0028aac831f0014608418b800a30120c4c005182d05ee0028c1882f3001455c4173800a2b620b6c00515ad05960028a6882ab00145654153800a284a0a8c005174904fe0028b44826f00145d5412d800a2efa090c00515e104760028b1e8227001459a410d800a2c9a082c0051615040600289f281e700144f040ed800a2bfa073c00517e1038e0028bde81b3001459940d3800a30ba068c0051889033e0028b888193001462d40c3800a295205fc00517e502f60028bc0815b001462740ab800a3142054c005148d029e0028c0a813700145f34097800a2eca01bc09b006e306c98f8bfd012e46c4603409b800a305c3968c07012f025c14a8a2e812f001460b8097180e1cb400291bb182d025e0028c170a7a44d45ce835b01062aba01bc005182e14f438f803722c228ba01bc005182e12e401b408f800a305c38f8c1b161a00142328c1680ff00143968c1680f300142c68c1680cf0e0c2d4400f8c3218a4065800e80a712fc1f9818480a31bd437b805e808b1c7c02283a1224d011636c91d0807342bc760402d8a7a4882012c00517be0a0c5d54023817234e2010c005173646345dc401f800a2eac0ea8c04803b00740029266803b001451f8a13050a288200dc00514420a2451f4019800a4a1a00bc0051885005600285c6802715348cc400b800a294a004c00518a9001e93d8005803e002c00480191b320054009854906d6005c12580190012001400383330c621844601853f095e14445fb4019800a2d8400b8013002a14c441e4017800a2aba00ac0150017006c004c0090032152400e80210a62002c00b8005107a13e48f68024803b006400480210a92002c002855f150a47bc1558d350ec62aa430c87e307ae00745554021800a002400c80970a62005c003883d258e0992004c0050012005c52f852f000e006441e92c715bd00660058005001200b45188b0f15622e7c0a991ee8017008c00285470032008402984ef09e213dc555800b1551006600480050046005c003852f005a2c3c52f883d0a2218ac56f8b0511fa0062011c02306d614c40c68045000a00e4033838300a237e427c89570c2224942f287e10fc6183c35386a3038e3de43228f7e80a303cc0028051000d019e00b8023000a2a9c6fc8957019e300a01cc023008a001404b8a2709f21712012c20d1675008e002800913d60a545834017800a005c0098549002a008c0128b9d23da0aac60684ef0015009600980150072005c25980250041014e27c8020808b00240168005000e28c45878c0901e606fc5b14039800a008c01bc295180d008e0028a2e802f00540098549000a304c3d480aa802b00140048b0c80270724002c0130036001427c80170026001400a86c70561005613180168027001400a8017002650542a484ef000e13e427b8023006e00e40058a8b052634d40228abe8073001c2af8a8d02f234d401c80458c321cac9ed403789f214c42a484ef000e00dc00581f52606066c0fd40378abe089430585a52526139401c402389ee13e42a484ef00460b12012c4f709f2152427781db00472b34005c53f0a62002a009c017000a0054a0a85490a6213bc27c84790026277a00bc015000a0d94004800709f213dc5328a6b092a2334412826b258e296200ac005002a00b42764015801200b427c8a6c802714fc005c3d103421092002c0070026005400280230a92002c0c6853106c615943f087e30ec63c140ce93d70132005c1c482991a8a1e2c318822707c6011200bc02d01b229d2005c023000a0054009800b006e14440048d9915c1002e00a8023002e15241c485110012002c53140178a92002458883830017005c3e24005802a004c005852f107a03bc002838f0a9600240038a610a5e15946a28d5b06ca1f843a68631018a0b8c5318227228500162a5818f000e096c29883630872159409b812d0fc21f8c002827a801700540098009004a14c41b184390262002a012c02d14da224c58c4015802603bc003825b0046152400a818d0a620d8c2b287e10fc61d8c782819d238a4f5c04c8137025a00140128d99008b29ec29f83e50bc90096003825b01de063429883630fc21f8c3b1819d238a04dc09680051e0a00b406c844514ed00167ba8004802b004c00a80251b32002400d8aea806f002401680d914b10096003801500a6008a00ac0250026005429f8007095e0024016852f006d009601180090a5e019a00ac0230a9214bc00a80250ac9008e00980230a620114005c02d00150116782876309a9008e009802d0012006c59b401380f2004c2a480230a6215943f087e310621d8c7828045004200b489f834923de2762022c5490a6215943f187631e0a1f84418802d26d2166c138402380f2004c29785490aca1f844188009227e298441e804515c1004e009807900fe008c004802d14da2c644fb831306ca14bc016800910e205743f187e504ba3de43ae8b2b0dfe48740c3407f80f201fc0168573205a2af40538ac680ff00240168a6d1632169c5914079802601e403f853106c60c9c04785490aca1f8c3b1819d013200842f286190441023e03c807f0047008c010c021000d01fe03c807f011e) (ReplayFast.packedGroup 6 0xb0e16180e3071a0342161c38306fe02fa160c40104f50aae055809707120aaa15bc47b051a062a158c133031d0aae3c5836f254908d60c581c38556047200dc25f003506ee18d81968363068c1fb8e16834703fc0c2840d07ea38320c2c411081e0eba0a3c6fb0e5d03fe1fd80ff08260ff47a7413d911e41d45534111828e1d142eb8888817737146e484031b9502d605d8373016a068c09e822d02220dcc05291350346081c0319042828f1d140a3840507da38320a3ce0507f23cfa017c02f236d035603c8135165d00d61c18882801703543cb800b006a23144fa4035801600d410e8a0681ab0354520800b028e295c3378a370f5e278a0a3c0d514820d7c1c183a90642278a06ac57d001500d64f1803501aa105452040d58a9e00d4005814714ae122c350858b01a9051e01a838f028e27d40bec53723ed051e01a800b0f8228dc09dc371076900d603c89e3006a056c09d403593c606b40058a37006a295c38f816902f900d60a38035148105f60be89e28277051c09d8a4082fb056c7454147828e278c0ab832900161cb40d685af030a295c0b493af07220f143fd84090eda469c3438a4f0f8e12ac4fa41478b5e295c1c785510652002c39689e302b64ebc3b7873d02fa27d48d391410722051c3698a3682fb002c85181290266293c34d850705b2135c37586f102fa175421685ea830b1a840ab81ad0b5e295c1c7855100160ca439689e302d2246c1c88a4f234e10242b189f4827704ec52b93af1eea1e541909480827719bc00540d58cde28da066c72d158901a63ad8a48806f12a4268402d864a0a7c3ca80d50f2d004e096858d025a13bc285850715222ed45dd8013168e01a4090812d019a04a409a802d006d03362a7815b095201a409080cd175a32643b7873d09d61d743b687c7030a0fcc26240cd825a1cb41b884b922a62f0c3c88ba680d304b40478381071e0e2c5d68bc30a3e2e52009c12d0a0e2eec54884ef002604842008bad00d21ecc5e1406989523274268807904fe06ea009c12d0a0e2eec2858bb5152213bc099806900f20dac99887610eca20c43ae80cd061a04ec50a8075030a055c0ae81c3174e2eb433784c917861a84009413b825a14ec5488507177604cc99887650f9214d42ab819309de126c26f85210b7d033609685571c6e055c0ae86af174d01a609d812c80a704840988069019a014c5a3813b036214e48d18235178506c609080cd00d2014c09d8131055a053c5dd84f51cb504ee27785070599014e0908053232a13bc283813b1685014e39480530a0e464a029c12102620ab40a7805303622e8c0ac81691c9d06c633782b11779014e098849f0a6a4f5c3b087651eea1f343ae87c9036219bc15b82c10a9e056c254805309d50b060f28bb6856f1ca42779192836305a42f840cd80d20484096813f026214dc99887611eea0ac405e8967193248bc0d8823f026e03340a842b1826208d699887611eea0792034c069025a04841099261017a048415882b702a2513411a42b78ec21e143bd40698aae01a4277812105860adc29c82c122710ade15b80688587155c03484ef0e5a403a15bc4f509f62eec24f8bb080d3048415b82c300d2141c16482c505961234166c13b17750b2e3968557103d0b262838131063a395c2c186dd1cba1a344a48bbc858b012c5d64069825a01a409042c3856e0ab4090814f0a0e04b4034c2c300d236640a94069826201a499842c382420ac411ac137055a04841bc8949046a02f215bc12102620ab472d814f056e155c29c9139112e0b068d18729178625245d642b7824204b477982b18e3a1cac05e8949026d09ae39687a082432bcc22e8120847b1c8413541df837e07120c0ce571bb24f049e8417f8902154c1a8823d08e105f60be8513030205fc6e0417d9b9e3a540be8e50836b126433d40cb83be06d41a7833d019618641288d70835703cc15882b70e4a0dc420081c5048e066c3a081fb0a8205640b4840702a606ac0ea8e908563091c0cd82b105731c8400342b7848e066c158c7c101850aaea0a81f683130a640989416823f17242e6867a80af071c06c80d300ae005a057c0e303d2083203fc491231101e60c4807f0a0e01e203fc0af031201fc10e8b60815f304c08f8c1b155e13d40c4807f16c2155c586814f02660aac51792011cb61d843b2850b0f9a1d7460680af00ea2ff40c2839b25f10aae03f8b6105563d9c5fe42ab823e306c2548aaf09ea134208fc07f16c20aac077807f16c2062438f930907461bcc55784f50aae426499582fb023e0ac458681331cb6142c4848c0d00ea370a158c5570a7a0b3a155d455145d023e2a7815b0a3501fe03f8037011d01fe03f8c070556326455742ab80fe1db43b181892436301c01b8b0d03122abc9a28507182501fe03f80f50311001600287de854f001459642a5800a22aa14ec005115909ee002848684f300141e54273800a4b62138c00524a509ae00285f884d30014a2c4265800a500a131c00525c5097e002926284bb001453e4255800a2a3a125c00510d1091e0028a3484870014510423f800a2e4a11cc00516a908ce0028a9e846300144df4229800a28fa112c00517a9088e0028b14844300145fd4217800a309a106c005184107f60028c4883f7001452641f9800a2b420fbc0051879076e0028c5683b3))) (q (q (ReplayFast.packedGroup 6 0x2ac0b6810d06ca14f4878813b025204ac1c38313053248bc0c1876d0ede1dfc3c482bb04060b9a0becacf189a05f439c8c0e82fb2b3c0b6810d189a05f461d835f0a6602ac29e8375030e0a7c192827f17023264629876d1ef2067c094880105ae445c34387030c321264229419f89ea0c84648418786ea0d7c27a80ab0a7a04ac0ae8317034e04a40c3875d0f324f4a0becacf02da043427a80ab0a7a1004878813b170204a409588330a9e0e1c18c893082db2b3c055816d18761cb40be8c0f065209ac5c0815b033d068e27a813326b24d0a0cfc575025605a49d5417d81561cb410987650f9211ac6578c4c82db05b40be418182ba0c5c450417d852a292a0b6cacf06d602ac62987290502020c5c041398a324bc205dc0bb027239c42088e728273102c2028e76825f0c645fb41239a660c1c181806d0246059a096c321063e062a08dc0c102ca065c09c81f881830a9c158810480d318543024045874e01148d68068808b1c8c0228f97018208ac1bb8488821b04b458d810d02362b940978a65025a2c6c086811b15ca1ce444b8b24823704b458d810d035a05b4095931f16561c9c08d416d825a2c6c086872d064e29940968b1b0aea3b2c18f8b08828f114c88b84ce825f09ac584412d825e2994096812b074e043459481470e520b24584832506423b2a0a3c031021904b6096812f96520434391828915f504b61af8b2b14ca4b9c9948794825704b460e835f02562d9c0418ab4825704ac10b8c290e5219348b0412b82563074096c57d042d04ae519821702560b1c1468bd082572ad41908b6703462ad2080d22f03b103ae11984150471039e0d5802c80e34f9c082404f9ed600b60018071005a226c08080f3009e0dac123802d049608a4930837d062e030c2a680d99292202c41f9399006a0a8433f860f0d521912027c0d9045201c4016810101e6039c0618811009e03ac0cd824306fe2502073c949033617ec343869b253604cc0fd40d9894201c60018153020203cc03880c301b208a41c180e7048e0c5c03382410541039e0a98071018603641148383005a1534080839b01ce0c9427488310e1a1a842348fec81cf01c406180d9045203cc08089490335036622f802d0a02054c03880c3048e0e2408080f30a6e0d9c0c6819b02620a640ea81890efa1e0c3c0878b0e7e20ac0cf823b0e010276141815280e349840164057a7ae3e9c2ed402d838a0404079805706d601c4061809d045225242da819b005a091a04ec17d03360ca404e80d3a75a090a04ec32904b6002c3958575048e07a418c81591d6a46dc73f4071856a000a016c02d06421fe202bc1c5070e0e041c782470452476406140538172121408a811d01ba0a24076404986be0da409b4019a13201944084017827e1004090400980a60672003c72b0007002400c82ad000e000c39080088007000c06980c900321f040b64009803205b400180d300121f040644009842a039c004800b083a071c00c8071002d002610a80e70032005c1ac800301a60df40b6846f0f2a1e1400481c70b6a098496980c88013005c00482930259002610a80e7073e005c0b680190006034c1be87c1019215744a0874101b2087c004401980f200640b6800301a60c64024832906da39fc3d680e70006034c8db9296809305b4001815d01a5006603c8019002a016400540198006034c0b6815d00f20054005801706be0c5c06c88a10a6e0064379837d04621ebc150880b0282015c3ca87970b761e143b19331025e04ac04e86a50d5a1a3c40a85fd0c3604b4024828901cd027603c800301a605b418b837d04620bac14482e903d6039c14b829b10361a3c0968815013a184a00cc00301a605b400b831701921aac2a68034800706c403c8003002e00640e38071882a05b2001c071028e0e440d8866b01b214dc00180e70032071c03c896702d901c60b6800b03020dc41c881470759006611a936302da09b407381b100f2005c1bf80190fa62504004807101b1006600b826d0032002a136c2350aba09b4249800a84db05b416680b3080209b211ac16d046a3d9c136c181001508d67b382c1001506c600a800b02da06c47b381c6842b096c15241b1802a002c0d8801703bb0d7c04141b183621c842ba41b1819206c46cc81c683630c8c8d280d88303036400a8079026203bc0a3831f00e606020a3c327028e06c413d800a836305b40d88327002e051c064832500f2252406c80710e7200220d8c16d064e06c400b4147828e0c9c00b4147828e0a54005414782da051c0d8c1c7061a068e1af84d8828f42640b6835f074e0c340ab82f705e635740a380790e72002403880d90426250409893e50eca0cc410a93c8830b083489f80d0824b08a42a180150a7e08d207fc0ff034606140d88e0a8217148416840b380061cb4a26400388be21340b69133000602cc1938f150a520bfc044810b0d923a7c0ee907281670c3404491330e5609ca001c32707c2000c04440438552059a001c26d059e0e6433591330f5a0ce419e833f06de0c0c1828275116202cc021800302da01e418f8e9f1cae07540988120800722c43338663022e042c00140b389360454059812505a314ec25a42cf873245ba136c26d21bd0b36921827a859711ec18d80e285932c6c5928c9d1655035603c813101a90b1618b831d0441) (ReplayFast.packedGroup 6 0xa2c57c407781de0a5403b410b852a0a445d64101984605645bb40b18eda3dd495c87950fd100ae14f83731a9a08ac05890ff073200ac12740ffa122179c1268fc081f303e475240518c7e0142011c62b0045033e06780bf28ae05ca03bcbdd051628f2018c077006103f6201803081e7103c01840eb89f600c2073c3ff0061037e1fc803081b30fdc01840d787ea00c2069c4110061031e29f80c6819b120c06b40c3819a000a05dd31b057102b624881b281570e140d7405180a22082054cc3f00f2505459040a7839e09744a081d6807b0b1401e409d81d611ea04dc28f051208fa04bd0df0bee0c0c19c8210812b005400c407580ea00c2034c0691b75024e00d84670cf1022614a828b17c1020601880bb0fe63232038c01500e20204001931b02f60e3c1c4838d039e088423d8fd5067646ba038c0030102005404a819d012605ec038847b012e1d843c2872b0bba022432c8220812f00540cc8d41266202649ef811a812b0054038828708f5024e040931b047a0202038c015000601c496381ce80e3020400a819900064c6c0bd809308f601c40ce91f52451024e2a880150332095c241876d0ec6350499892290132046c133819c810300540018081039e00540ee818a810300540c58293033a4c0c15b4069820603f471a406782e6065c0ba817880b706a40b9806702c9013e09681bb035100f60bc830f032d00be2269298805b10fc07f8030803710ec088803080330064016803d06ea06440278e330d8a1bec035801b20ca081c2ae809501261f2a00dc03d005a00647af81fb01e60c94017804f0a661adc0c883751c6608a414f918126e21a1c349806925c2493c412801b0389013e01e802d00320a7c1ba8191009e054c02d828304860e640bb405b818600bc114804f070600f400c8325005a050c02d809d0485016e01e8019064a00b41ba829f05aa016c0798f5f03f602041cc88b50af2058c0f784f50952055c0e289a70bed00be00c91330079006e0ad854f1eea1f34a2b8f8d25a6090a00cc03d003600642d78228803300bc3ea877301e6006c01e802d1932071400c81cc805f00bc35080970cda006a04bc0f3048e006c114835f062e13640e28d5d0e3a000a017c24701e6057400d802f03f63e342a781c5011f4984001402f805a451c01e401b848e006c001803d0652023c12d802d080207141ba81910e560ec40798343068e056418c81e91d2e00bc791408f81a600f200dc01b02a60a3c114401b8186000c114835f0a9a091c01e802d01e614ac0e280df003500f6027803d0452066c079831d06b2023c26c81de811f00f400e4045905604d43c081ec807b00b442380e6806b14dc1b587631ef210a2018c031006a0684240853b007a164c61d403d806200d40d0803d0a0e00c401a81a1007a14e48ba8c38807b00d4018803d008a2dc201ec38f007a043401a8031186a023c55f4035806a1cb407a8035800e000c0aa80a90eda025c1b685750ea604ac0ec92f30069025e0038097289a04aa04bc003014e055401e810d04261d8409884df0c321d943c080970a6e21ba04bc03d021a0d8c0aa818d012e17741b7812b053206240e982ab04a2217c113913b013502a60aa803d021a1d8c0548213014d02a6003803d021a0db419486ef08f901663968006807b0164001803d00b23dac04b872b07920a0c04d40598afa00f601881a1007a126c02c8c350aa6049a02cc03101522dc40d0803d0936150c2c9813b071e232c0948059180214cc34682f5157d02a601880458342012c61c403d806228ec0d08553090201140548c3b0de63f2c01e84210b2d02a601881a10322042c01881a1008a486c10e8b71157e02a4318815b259502a6253855109de12042a982b308e20f7c0628d6502b60eda022c03103421ca461c403d806233dc0a64035a63602aa018c031021a0d7401a803d0cde04ac0228dd30a0e312c0c08acc808b46b401a4031807a00d40188044813f188c31d86768063027c01880a905122faa054c035015a1ca4054809f0aaa0b94337857b021a0d7c09580d9153606045f240d9806a19bc09580ad05ca0d7c0868729015215542bd828502922a2c0c08bb0815b02a404f8031006a2fa462982850aaa1c7c1af8bb50af645ac6258acd021a00d40188c530cde060409540a9891e00d204fc03d0a4600d201ec13b00630a54018803d051e2842041c32b1bb100c614a8030806f18ac0da4031806e00f400580351ed60434a0a8031148900de01e89dd007a28a41b9800b006a153439481dd1402020c08682ef0afe451c09584ef006e2912041c193007a148442e80d902563e2450e403d806a00f439480f5006900f601a848f159a00f40ee8b7e807b00d42ab8127189612a427a84d102f900d601a8295015100d60aa835f006a020c0ec4035807a00d405593dd015900f601a80ab02aa04ac1be8317007a043429b883f054205040fe86190132027c056849d08ae0f640a5409f82aa00f4086812b013e1e547ba8100807b05540958317006a02ac1af803d03b24f4c29587970a1e3de40db403d807a02b206cc31707060d7c06c403582da0d7c2a68183006a1aac0be418382da055418b817d9ece04aa0b6c15503ba076209dc16d021a05f409d9147181d04ee055816d021a04ec10e8b8082772b3c09d8415187504ee567815b0a9e)) (q (ReplayFast.packedGroup 6 0x120c7e791b5013a03e2037c047023101a611c801d0449005e00b813f033214040044053851208e2025c271014500ce05f8441044900760448003258e012c00e80030c7a00ca025c00300660e6c315855b0fee120c80980e10eee07fa019c00300a603bc22f800f801e006404a8033032e015403840338066003c02a81c28067003c01981f9056a076c4a48055000d00ce00782b500661f4c0b9403380323274a0a80070526028412a400f812a00640078007056a00cc0ed81f7031e25240fc4033806601c40cb4033a82a001a007c04b03ee062c0d48135024a1a3400781a71cba06941bb8249003e3952007c04b031607dc3468365056a06a409a80d10392013c007820d25e60a6415e400f809601a40718019285e062c0fb868d035200cc0398de5223e375400f83770456003c9df40698032012c0c581f7056a03440e4865124b5012e7b5804a807b09c443c4005800a218c38e904f0e3201bc03f8341066e1b3c361936c800b4bd400282af007a49840b48271065639fa002d2610e0a01a498d800504e205a4055406f892201ba055c14f0182393a053c8670f4d026e0fb89510419015602a809a81430064200809128d609ea04ec19703aa095204dc401043a00c400c40978642047a041c6750005014619b9148806f02dc028402f9fba44ac0179128804b026c012402b805600dc7b3809480a73d9c00c4037800e14dc0028f67003209ec241862b26061fdc06382790032001c08d828d05961ff2015c005000e09a40158037052a006405c848521b6045404e80c50a6e014c0118c8502f5014e0038d6507821db4998800303ea046a01bc269014d00ae01b8095051202e40158238806f001c00280950172121486d8115018a02c46b280ce800b490c3828083012e001c01b8053000a14dc642828908f5014e29b80530391025e9ee800280a706a40718967031500de0728002800f00dc0908097000e014a04bc00700320a5408e4037800e0a3c08e4007800e006401b80ed083e000a049cd99003100de01b8283024100de01b9157000500de04481650142041401b80ed012e024c08940a19136000a049c22303ae024c979917b0431025e01b80ed020a02241118721280e07840eb4037806e044c42f82b8806f022411181bf03ae0e1c0b2809307260414189829925e61dbc3c482e703ce3dca003c0370222001c8b340378006025c0eb803701421c94a0340a18112088c00a810502ca0c4c076829902261cac0ae905b045e18c422580ea806f00dc04bc089002a04141b280ed04460054082829902ca0c4c055404b80320a4c09f81dd04a900f601e804b0351024e111815903ad01c6038810480eb15f4034809302f201d498f825c80eb01d444d800a8127128403a4089864e204c00140758afa01d412a8003083e0a0c11940758afa0064148825480a3126c29d8553204e049c03b400b800614ec240808300a2022400582dd016e141c03b405181061c14001800b0a420142005c093001501462a98193037e036c03a8e4a80170144005409381260e9c061409381ea000a048c7050105022653f846514d5020e011844700d3008c034825501060224390839708fa02ea044c233050a06a2041c25501060c540014083a356006414981a880d3008c041806904ba08cc044833706860e5c1ce81a902f2057c0cb809522b2000a044d2e90005020e01192610006204429d859308c6227203ac48108e20b440bf858d0bce424c218402382e6020c549807500462b6a03ac075158e0a544f2408380ea0a3c5634077a3ae42ac81c811880eb15f40b940698006217c0b9404b807a0834189818a806f03b41438016806306fc14a825f006203bc505855701120e6c394804b038218ac46d80370dca46fc36680968097097c044808300d200c40778a0b0bea04341b5804a80d3127c03a404b81de282c044862b04be1264041803102ae058c0b081a300ee1ddc7f881ff01221d0a018c04b08fe00c2028c2951589012e049826300963b0c034805081270fbc018404b81de012a041c29505162a62034d41b01f6096471e404b812a0caa018c0cd025603bc0258031012a020a028cec302063762025c04b021602241158309025605a414a8031158a04046e6404b825612640de804b08ce1ca42f7404b81de04ac0258a0b093206f439480a100a2033407f8069089e024c32e82b281ff04ac0de85a124ca1ca419582a30d2603fc00d9091052a0a443dd8a8881ff1b9436781390d090146077804b14161ca49ed404b825612640de80cd00960cac394803705f20142025c729009501467608ec301be3762025c4991c3218c401b85e9025606f444680ff00ea0a540258c6700a1012e07780eb00ea04ac24c81bd019a012c096815d05162f3a096cdcf0dca3742028c27700a103fe14a8ab305162a6439185c3158e1c4453b40cd84c604b414a80cd15660a2c1488ac515322a2439484990e46170c70c8ac70a1a29da066c12d04c60c34077812f0a0e033409840a184de226405040cd89321ca429d8553019a112409d8a0b01fe192c966928120aa177a09dc3730c56051a098c075052a04ac085808904560c240b482051b9904be14a82630a760c648ba8c228097012c0b7412d852a047e09e9075025d02860498679023e0282095c0ef010d04a61458291047d04461488120821b) (q (ReplayFast.packedGroup 6 0x3492006c00f0fea00341a5834518e60c04002400d8062003c008800d22fe148402440118062003c00f83e9211e16842ca803500221762002c00f0062445c65b833d06960b4c004800519f5002602c80368007000c1e9800921aa00543718020802b1484018800307a6002400a801f005e00e4032803a802b002401280290062000c29083d3006e00cc01c8015007a01940658e8f02120bb41cd802d208d00ee02383dd0b0e166402640038062000c83f8c73006a411c00f85d8805300a4004803102d645fc00a4029801200c402383dd0b32411c290803b216200a40b4403b832605a2012c00921aa00c408c804707ba166482381170a4201942c38042801300c4012803b00364384864907f00da1fd4017803f18e61654823827d008a4194040804b19261b8c00481b901aa002a025c03f02460d1c02140458076009401f816880770094846803b119e1582012d00d0062006c83f8c73208e14840214021804a011401080df1c3500967b18f5101ce3852010c0d90089002600480210049012600a8043008e0f742cc85950e3612c2022cf5701a6383a001c5850005010e1688002807f125c001403d8bc6000a01cc351000500de07a8002806b44bc00140338ade000a018c507000500be2a9800280571ca400140298aae000a013c481000500962c08002804314f4001401f8a76000a00cc58d0005005e00b80630031005e00185210b1a005c7f18019020e423c897401d806e000a00cc0030a76475c0838350802f000c24d853b0aa6005c1a8810718d617b403b40178006154c031841b011617b200acd390005003e28580028013123c0014007a102000a002c0970279000e00180090032124400f8eed003e002400c810f003e005c00480190922001c00a80050e3a027c44680f709a6029a003c01f0012006419283c3004201f4003801f064a0a7c95a800900320294014800f0396172c35982a8801f182c00f8325053e4ad41b980090032124400780830c460234183946320ca31dc02f400780120064010807d002e0074072801f06e612440079273103a4c8c06280b5000e00ac28a81c907ce0342010c01f064a0f0c14f92b5003e003c2b0808500c20c1c35c86b3041d007e00b801d0049005e98d845f22ae002400c91a5003a043c00b82330506095200bc007003a007c00b80bd02a2322c0ce401f800e007c141847a803f003c14181d5006608e200ec00900320074248834d0159007600480190436002400c80b3233e007c1af801d00ce008401381ef03e20e6430c800f005e1bf434380e900f6010c43a402f801e2094417879d07523f7c190825c803f008400480190166467c1cc861901a200bc00f8031026d007e0048019016605c40a2801e806307dc299800f039208dc1b480310e020a7c0784021864a0c340048019016618640178021028a001c08d84de80430124018806707521e5c7bc828f004100c60d48137031607dc2ed868d008900be01381f10e6e01ea013c009004e0062016c6b3283d007e00381f700ae062a00ec0150012006400e80dd073203243258fcf051e02f200ec289017d005600e801500050076001946b000e002400c849104364bb4131801d1d6a31b4105829d015e3b1c1448233044a08240078dd9007e014c9f780b125e50076007946b00120064248821b25da0e94131832b003a026402d801f0c161b94075803c803f40c46898244803b0cac00480190922086c9768d4d022a04643eb801d0dc21b5c3659031007e0b6c11686750552072a00ec00f00950056004801904360092007c00900323664007801f003a1b7c372802c801f003c00f802f0dc6005428480090032000c248801d037e098c7618ec70416036475a8fc91d8100be0048019000612440df867b0c560092016c2631d9500560048019002a000c8ab849100620154003802d01b61492016c01d0a6e0dac0cc808f037e0b0c02d81410135007e00480191b32007a011c04100dd007e0048019003e0154003836b011e06fc161830d00061244016802f07521e5c01c8023107e00d40ed40398012006400f8055000e023c186836b005a00bc001849101b6156c9598434805f00740c2402d8012006400f8055000e0dac04781bf05860c340018491106a20ec3b1879d26620ea40d48133006a07da00fc01f011e002400c81bf002a3dc416180030922007402a800706d600e401682011e4200bc95c88350f2e0ea40c2402d9f923f9c016401f803e00e600a8f7100630074131401f8062007c76240318012006400184911d85007e001860b01ae03cc01c8dd8802b00540048019021e000a00ac1bf004a003e04980098006003c00480150e56120c44680508013007c00a804f0522002200fc003001e1cac1e48f6b0251003e14a800f00620722007c295000603bc092800f002a062c027807300d21db43b18213000e3dac15f81f3003e021c6ea4069809e0a5403481e501a101a614a800300d24bd41064069852a00540c580030e3a0784341873101c5019e033838106fe0df40348ca5233e0742033c269003a0992027c0750352013c1498254809f000c027825d01de12ec007404f8122013a028c0030c56501412981e300a1013e03a817301de06a404a806703520d7c0778095071e01c43ca804f075101c61468233073215440018f75106248ec8e180c50c62) (ReplayFast.packedGroup 3 0x32009c00086e30dca003c01880031dd23bdc07e80d31dae106c6f44003804e000437186e5001e3ba477b80d91dc1000601380010dbe00da000c00f0002000c34e801a8007000c031805d0071000e000800f0006005c8764003803e1154000c027000600740004003800a0006007800d006e1b7c36480030002001c2738ed91dba034c6ee8041255e00e2003ce811d0e03647414005803e001c0078031004645fc2e89117249a14840028009005600cc005801310ca42c482882d900f20354a1580a8800b00140ca83450696064c00a816700d600441814015868a0d2c18280118d92)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30912 : (runProg 6 (evenMask 217) (s30912,get4 s30912 0) p30912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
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
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h43 h56 h62 h64 h76 h80 h84 h102 h103 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u107 := (R u43 Z2189 43)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s30912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z991 20),Z4774,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1829,Z5598,Z1829,Z1829⟩,⟨(R (R Z2649 u56 56) u60 60),Z6840,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4056 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1199 u88 88),(R Z4936 u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6002,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u113 Z2933 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4207,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1407,(R Z5111 u56 56),Z1407,Z1407⟩,⟨Z2257,(R (R Z6312 u16 16) u80 80),Z2257,Z2257⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z585,(R Z4498 u56 56),Z585,Z585⟩,⟨(R u29 Z1556 29),Z5276,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2485 u80 80),Z6548,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z4821,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1851,Z5658,Z1851,Z1851⟩,⟨(R u102 Z2763 102),(R Z6882 u64 64),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4084 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1286 93),(R (R Z4975 u56 56) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2074,Z6066,Z2074,Z2074⟩,⟨Z2999,(R (R Z7401 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z441 65),Z4252,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1430 20),(R Z5144 u56 56),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2320 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3297 124),Z7582,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z714,Z4562,Z714,Z714⟩,⟨(R u93 Z1594 93),Z5443,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2512 113),Z6645,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3975 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1111 24),(R Z4855 u56 56),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1870,Z5737,Z1870,Z1870⟩,⟨Z2818,(R (R Z7074 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R u102 Z293 102),Z4124,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1335,(R Z5005 u76 76),Z1335,Z1335⟩,⟨Z2159,Z6156,Z2159,Z2159⟩,⟨(R u124 Z3079 124),(R (R Z7435 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z495,Z4368,Z495,Z495⟩,⟨(R u93 Z1489 93),Z5212,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2362 109),Z6394,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3339,(R Z7740 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z776,(R Z4694 u56 56),Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5502,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),Z6748,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4011,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1152 24),(R Z4909 u76 76),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u103 Z2011 103),Z5960,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2869,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u103 Z341 103),Z4171,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1370,Z5061,Z1370,Z1370⟩,⟨(R u43 Z2198 43),Z6244,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u124 Z3096 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z550,Z4442,Z550,Z550⟩,⟨(R u29 Z1505 29),(R Z5243 u56 56),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2456 u64 64),Z6444,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3451,(R Z7802 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R Z932 u84 84),(R Z4746 u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1788 u39 39),(R Z5538 u56 56),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2586 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3816,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u24 (R u20 Z995 20) 24),Z4783,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1833,Z5607,Z1833,Z1833⟩,⟨(R u124 Z2668 124),Z6848,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4068 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R Z4955 u76 76),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u103 Z2062 103),Z6012,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u62 Z2963 62),(R (R Z7305 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z383,Z4212,Z383,Z383⟩,⟨Z1411,Z5117,Z1411,Z1411⟩,⟨(R u124 Z2282 124),(R (R Z6318 u16 16) u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3229,Z7497,Z3229,Z3229⟩⟩,⟨⟨(R Z590 u16 16),Z4514,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1566 29),Z5306,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2491 49),(R Z6568 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),Z4828,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1858,(R Z5668 u56 56),Z1858,Z1858⟩,⟨Z2773,(R (R Z6935 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z281,(R Z4102 u76 76),Z281,Z281⟩,⟨(R u93 Z1299 93),(R Z4981 u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 (R u43 Z2084 43) 45),Z6080,(R u45 (R u43 Z2084 43) 45),(R u45 (R u43 Z2084 43) 45)⟩,⟨Z3017,(R (R Z7405 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z459,Z4322,Z459,Z459⟩,⟨(R u124 Z1452 124),(R Z5153 u56 56),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6350,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨(R u124 Z3307 124),Z7612,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4575 u56 56),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5457,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z6656,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3982,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1138,(R Z4864 u56 56),Z1138,Z1138⟩,⟨(R u102 Z1966 102),Z5769,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2822,Z7085,Z2822,Z2822⟩⟩,⟨⟨Z308,Z4138,Z308,Z308⟩,⟨Z1348,(R Z5014 u76 76),Z1348,Z1348⟩,⟨Z2175,Z6192,Z2175,Z2175⟩,⟨(R u124 Z3084 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z505,Z4380,Z505,Z505⟩,⟨(R u93 Z1493 93),Z5221,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),Z6406,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3373,Z7748,Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4717 u56 56),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1733 u38 38),Z5516,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2551 113),Z6756,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4029,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1164,(R Z4916 u76 76),Z1164,Z1164⟩,⟨(R u103 Z2023 103),(R (R Z5972 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2877,Z7240,Z2877,Z2877⟩⟩,⟨⟨(R u103 Z345 103),(R Z4175 u56 56),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1383,Z5068,Z1383,Z1383⟩,⟨(R u43 Z2210 43),Z6270,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 Z3100 124),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R (R Z561 u76 76) u107 107),(R Z4454 u56 56),(R (R Z561 u76 76) u107 107),(R (R Z561 u76 76) u107 107)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5251,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6494,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3458⟩,⟨⟨(R u20 Z941 20),Z4754,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1815 u107 107),(R Z5547 u56 56),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2602 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z999 20),Z4803,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1837,Z5633,Z1837,Z1837⟩,⟨(R u49 Z2693 49),Z6856,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4075 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 (R u20 Z1213 20) 24),(R (R Z4962 u56 56) u76 76),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨(R u103 Z2066 103),Z6024,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u124 Z2975 124),(R Z7319 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4234,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u20 Z1415 20),Z5127,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2298 45),(R (R Z6324 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3237 u61 61),Z7527,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4535,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1580 93),Z5420,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2500 49),Z6588,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),Z4837,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1862,Z5701,Z1862,Z1862⟩,⟨Z2787,Z6949,Z2787,Z2787⟩⟩,⟨⟨Z285,(R (R Z4106 u56 56) u76 76),Z285,Z285⟩,⟨Z1317,(R Z4990 u76 76),Z1317,Z1317⟩,⟨(R Z2133 u107 107),(R (R Z6112 u16 16) u80 80),(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨(R u124 Z3026 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z471,Z4332,Z471,Z471⟩,⟨(R u29 Z1473 29),Z5177,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2333 45),Z6364,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3317,(R Z7704 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z746 u16 16),Z4654,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1655 u80 80),Z5466,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),(R Z6672 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3994,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1143 u88 88),Z4888,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u102 Z1970 102),Z5782,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u103 Z2829 103),Z7177,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z330 103),Z4144,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1353,(R Z5037 u76 76),Z1353,Z1353⟩,⟨Z2183,Z6208,Z2183,Z2183⟩,⟨(R u124 Z3088 124),(R (R Z7446 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4404,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1497 93),Z5225,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2398 45),Z6420,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3384,(R Z7775 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4734 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u102 Z1749 102),Z5522,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2556 113),Z6772,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3719⟩⟩,⟨⟨⟨Z141,(R Z4034 u56 56),Z141,Z141⟩,⟨Z1191,(R Z4923 u76 76),Z1191,Z1191⟩,⟨(R u103 (R Z2027 u101 101) 103),Z5980,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z2887,Z7249,Z2887,Z2887⟩⟩,⟨⟨Z354,Z4194,Z354,Z354⟩,⟨Z1391,Z5097,Z1391,Z1391⟩,⟨(R u43 Z2243 43),Z6288,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3104 124),(R (R Z7472 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z567,Z4470,Z567,Z567⟩,⟨(R u93 Z1529 93),Z5258,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2469,Z6510,Z2469,Z2469⟩,Z3465⟩,⟨⟨Z980,Z4761,Z980,Z980⟩,⟨Z1821,(R Z5577 u56 56),Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R Z6805 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1003 20),Z4813,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1847,Z5646,Z1847,Z1847⟩,⟨Z2734,(R Z6868 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z247,(R Z4079 u76 76),Z247,Z247⟩,⟨(R u29 Z1255 29),(R Z4968 u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u102 Z2070 102),(R (R Z6042 u16 16) u80 80),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u124 Z2987 124),(R Z7376 u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4239 u56 56),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u20 Z1421 20),Z5137,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2314 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3261,(R Z7551 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z671,(R Z4540 u56 56),Z671,Z671⟩,⟨(R u93 Z1590 93),Z5432,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),Z6630,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1099 24),Z4848,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1866,(R Z5713 u56 56),Z1866,Z1866⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7053 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4119 u76 76),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1327,(R Z4997 u76 76),Z1327,Z1327⟩,⟨Z2152,Z6146,Z2152,Z2152⟩,⟨(R u124 Z3034 124),(R (R Z7416 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z478,Z4352,Z478,Z478⟩,⟨(R u93 Z1485 93),Z5208,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),Z6378,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3326,(R Z7731 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R Z771 u80 80),(R Z4660 u56 56),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5489,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R (R Z6716 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4004,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1147 u88 88),(R Z4904 u76 76),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u102 (R Z1974 u101 101) 102),(R Z5849 u56 56),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u103 Z2833 103),(R (R Z7194 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z334,Z4152,Z334,Z334⟩,⟨Z1357,(R Z5050 u76 76),Z1357,Z1357⟩,⟨Z2187,(R (R Z6234 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u124 Z3092 124),(R (R Z7453 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z518,Z4422,Z518,Z518⟩,⟨(R u29 Z1501 29),Z5234,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6428,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3432,(R Z7790 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z926,(R Z4739 u76 76),Z926,Z926⟩,⟨(R u102 Z1755 102),Z5531,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2576 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4050 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1195 u88 88),(R Z4927 u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),Z5992,(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,⟨(R Z2891 u88 88),Z7280,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z360,Z4202,Z360,Z360⟩,⟨Z1400,Z5104,Z1400,Z1400⟩,⟨(R u43 Z2249 43),(R (R Z6300 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u62 Z3175 62),(R (R Z7481 u16 16) u80 80),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z575,Z4486,Z575,Z575⟩,⟨(R Z1552 u126 126),Z5267,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2478,Z6534,Z2478,Z2478⟩,Z3506⟩,⟨⟨(R Z985 u84 84),Z4770,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1825,Z5591,Z1825,Z1825⟩,⟨(R u113 Z2616 113),(R Z6817 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3810,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z992 20),Z4777,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1830,Z5601,Z1830,Z1830⟩,⟨(R u124 Z2659 124),Z6841,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4062 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z4952 u76 76),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u103 (R u102 Z2059 102) 103),Z6004,(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u113 Z2934 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4208,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1408,Z5114,Z1408,Z1408⟩,⟨Z2260,(R (R Z6313 u16 16) u80 80),Z2260,Z2260⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7491,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4500 u56 56),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1557 29),(R Z5294 u56 56),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2486 u80 80),Z6552,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R Z4822 u56 56),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1853,(R Z5659 u56 56),Z1853,Z1853⟩,⟨Z2764,(R (R Z6886 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z275,(R Z4093 u76 76),Z275,Z275⟩,⟨(R u93 Z1287 93),(R Z4978 u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2075,Z6074,Z2075,Z2075⟩,⟨(R u43 Z3011 43),(R (R Z7402 u16 16) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u65 Z446 65),Z4314,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1440,Z5147,Z1440,Z1440⟩,⟨(R u109 Z2321 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3298,(R Z7587 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R Z718 u80 80),Z4564,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1595 93),Z5447,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2513 113),Z6648,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3976 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z4858,Z1114,Z1114⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z5743 u56 56),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u103 Z2819 103),(R (R Z7080 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z294,Z4130,Z294,Z294⟩,⟨Z1341,(R Z5007 u76 76),Z1341,Z1341⟩,⟨Z2164,Z6160,Z2164,Z2164⟩,⟨(R u124 Z3080 124),(R (R Z7436 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z502,Z4374,Z502,Z502⟩,⟨(R u93 Z1490 93),Z5215,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R Z6397 u64 64),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3352,Z7741,Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4695 u56 56),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5505 u56 56),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4012,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1154 24),(R Z4910 u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u103 Z2013 103),Z5964,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2871,Z7212,Z2871,Z2871⟩⟩,⟨⟨(R u103 Z342 103),Z4172,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1376,Z5062,Z1376,Z1376⟩,⟨(R u43 Z2199 43),Z6252,(R u43 Z2199 43),(R u43 Z2199 43)⟩,⟨(R u124 Z3097 124),(R (R Z7461 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z555,Z4450,Z555,Z555⟩,⟨(R u29 Z1506 29),Z5246,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2457 u16 16),(R Z6445 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3452,(R Z7807 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4747 u56 56) u76 76),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 Z1797 103),Z5541,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2587 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u20 Z996 20) 24),Z4799,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1834,Z5612,Z1834,Z1834⟩,⟨(R u124 Z2671 124),Z6849,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z194,(R Z4070 u76 76),Z194,Z194⟩,⟨(R u24 (R u20 Z1207 20) 24),(R Z4956 u76 76),(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨(R u103 Z2063 103),Z6016,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u62 Z2964 62),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z386,Z4216,Z386,Z386⟩,⟨Z1412,Z5122,Z1412,Z1412⟩,⟨(R u124 Z2285 124),(R (R Z6320 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7498,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4516,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5309 u56 56),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2493 49),Z6578,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),Z4831,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1859,(R Z5689 u56 56),Z1859,Z1859⟩,⟨(R u102 Z2776 102),(R (R Z6938 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4103 u76 76),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1304,(R Z4984 u76 76),Z1304,Z1304⟩,⟨(R u109 Z2115 109),Z6082,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u43 Z3018 43),(R (R Z7406 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z460,Z4326,Z460,Z460⟩,⟨(R (R Z1460 u76 76) u84 84),Z5156,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2329,Z6358,Z2329,Z2329⟩,⟨(R u124 Z3308 124),(R Z7617 u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z722,(R Z4576 u56 56),Z722,Z722⟩,⟨Z1645,Z5459,Z1645,Z1645⟩,⟨(R u113 Z2517 113),Z6660,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3983,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1139,Z4867,Z1139,Z1139⟩,⟨(R u102 Z1967 102),(R Z5770 u56 56),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u103 Z2823 103),Z7086,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4140,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1350,(R Z5016 u76 76),Z1350,Z1350⟩,⟨Z2177,Z6198,Z2177,Z2177⟩,⟨(R u124 Z3085 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4384,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1494 93),Z5222,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z6408,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3375,(R Z7753 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4718 u56 56),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1735 u38 38),(R Z5517 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2552 113),Z6758,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4030,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1167,(R (R Z4917 u56 56) u76 76),Z1167,Z1167⟩,⟨(R u103 (R Z2024 u101 101) 103),Z5974,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2878,Z7245,Z2878,Z2878⟩⟩,⟨⟨(R u103 Z346 103),(R Z4176 u56 56),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1384,(R Z5069 u56 56),Z1384,Z1384⟩,⟨(R u43 Z2211 43),Z6272,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u124 Z3101 124),(R (R Z7468 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4456 u56 56),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5253,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6496,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3460⟩,⟨⟨(R u20 Z944 20),Z4755,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨Z1818,Z5550,Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z6795,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z4808,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1838,(R Z5634 u56 56),Z1838,Z1838⟩,⟨(R u113 Z2708 113),Z6857,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4076 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1215 24),(R Z4965 u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u102 Z2067 102),(R Z6026 u64 64),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u124 Z2976 124),(R Z7331 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z402 u88 88),Z4235,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1416,Z5131,Z1416,Z1416⟩,⟨(R u45 Z2302 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3258,Z7529,Z3258,Z3258⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4536,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1581 93),Z5426,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),Z6592,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),Z4839,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1863,(R Z5704 u56 56),Z1863,Z1863⟩,⟨Z2802,Z6953,Z2802,Z2802⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4107 u56 56) u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1321,(R Z4991 u76 76),Z1321,Z1321⟩,⟨Z2136,Z6118,Z2136,Z2136⟩,⟨(R u124 Z3029 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z472,Z4343,Z472,Z472⟩,⟨(R u29 Z1475 29),(R Z5183 u56 56),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6366,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3318,(R Z7711 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R Z747 u16 16),Z4655,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5468,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2522,Z6680,Z2522,Z2522⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3998,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1144 u88 88),(R Z4894 u56 56),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u102 (R Z1971 u101 101) 102),(R Z5785 u56 56),(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u103 Z2830 103),Z7181,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z331,Z4146,Z331,Z331⟩,⟨Z1354,(R (R Z5038 u56 56) u76 76),Z1354,Z1354⟩,⟨Z2184,Z6212,Z2184,Z2184⟩,⟨(R u124 Z3089 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z510,(R Z4406 u56 56),Z510,Z510⟩,⟨(R u93 Z1498 93),Z5228,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6422,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3385,Z7776,Z3385,Z3385⟩⟩,⟨⟨Z883,(R Z4736 u76 76),Z883,Z883⟩,⟨(R u102 Z1750 102),Z5525,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2557 113),(R Z6778 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4036 u56 56),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1192,(R Z4924 u76 76),Z1192,Z1192⟩,⟨(R u103 (R Z2029 u101 101) 103),Z5986,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R Z2888 u88 88),Z7251,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u24 Z356 24),Z4196,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1394,(R Z5098 u56 56),Z1394,Z1394⟩,⟨(R u43 Z2244 43),(R (R Z6294 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z568,Z4471,Z568,Z568⟩,⟨(R u93 Z1531 93),Z5261,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2472,Z6512,Z2472,Z2472⟩,Z3467⟩,⟨⟨Z981,Z4763,Z981,Z981⟩,⟨Z1822,Z5580,Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z6811,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3852,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1004 20),Z4815,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1848,(R Z5649 u56 56),Z1848,Z1848⟩,⟨(R u62 Z2743 62),(R Z6873 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z249,(R Z4080 u76 76),Z249,Z249⟩,⟨(R u29 Z1267 29),(R Z4969 u76 76),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u102 Z2071 102),(R (R Z6044 u16 16) u80 80),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u124 Z2988 124),(R Z7382 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4240 u56 56),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1424 20),Z5138,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2316 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3263,Z7553,Z3263,Z3263⟩⟩,⟨⟨(R Z694 u16 16),Z4550,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1591 93),Z5438,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),Z6632,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,Z4849,Z1105,Z1105⟩,⟨Z1867,Z5716,Z1867,Z1867⟩,⟨Z2815,(R (R Z7068 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z290,(R Z4120 u76 76),Z290,Z290⟩,⟨Z1328,(R (R Z4998 u56 56) u76 76),Z1328,Z1328⟩,⟨Z2156,Z6148,Z2156,Z2156⟩,⟨Z3038,(R (R Z7417 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z483,(R Z4354 u56 56),Z483,Z483⟩,⟨(R u93 Z1486 93),Z5209,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6380,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3331,Z7733,Z3331,Z3331⟩⟩,⟨⟨(R Z772 u80 80),Z4670,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5490 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2527 49),Z6720,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,(R Z4906 u76 76),Z1148,Z1148⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z5865 u56 56),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2835,(R (R Z7195 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨(R u103 Z335 103),Z4162,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1358,(R (R Z5053 u56 56) u76 76),Z1358,Z1358⟩,⟨Z2188,(R (R Z6236 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u124 Z3093 124),(R (R Z7454 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u43 Z519 43),Z4426,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u29 Z1502 29),Z5235,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6430,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3433,(R Z7793 u64 64),Z3433,Z3433⟩⟩,⟨⟨Z927,(R Z4740 u76 76),Z927,Z927⟩,⟨(R u102 Z1756 102),Z5532,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2577 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3739⟩⟩,⟨⟨⟨Z163,(R Z4051 u76 76),Z163,Z163⟩,⟨(R Z1196 u88 88),(R Z4930 u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2055 u39 39) u56 56),Z5994,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R Z2892 u88 88),(R Z7291 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u24 Z363 24),Z4203,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1402,Z5105,Z1402,Z1402⟩,⟨(R u43 Z2251 43),(R (R Z6306 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u62 Z3176 62),(R (R Z7484 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z579,Z4487,Z579,Z579⟩,⟨Z1553,Z5270,Z1553,Z1553⟩,⟨Z2482,Z6536,Z2482,Z2482⟩,Z3559⟩,⟨⟨(R Z986 u84 84),Z4771,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1826,Z5593,Z1826,Z1826⟩,⟨(R u113 Z2617 113),Z6831,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u20 Z993 20),Z4779,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1831,Z5603,Z1831,Z1831⟩,⟨(R u124 Z2662 124),Z6842,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4065 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u24 Z1203 24),(R Z4953 u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 (R u102 Z2060 102) 103),Z6006,(R u103 (R u102 Z2060 102) 103),(R u103 (R u102 Z2060 102) 103)⟩,⟨Z2942,(R (R Z7300 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z375 u16 16),Z4210,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1409,Z5115,Z1409,Z1409⟩,⟨Z2279,(R (R Z6314 u16 16) u80 80),Z2279,Z2279⟩,⟨Z3211,Z7494,Z3211,Z3211⟩⟩,⟨⟨(R Z587 u16 16),Z4510,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1564 29),Z5297,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2487 u80 80),Z6560,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1009 20),Z4825,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1854,Z5662,Z1854,Z1854⟩,⟨(R u102 Z2770 102),(R (R Z6902 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z276,(R Z4094 u76 76),Z276,Z276⟩,⟨(R u93 Z1292 93),(R Z4979 u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2076,Z6076,Z2076,Z2076⟩,⟨(R u43 Z3015 43),(R (R Z7403 u16 16) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u65 Z447 65),Z4316,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1443 124),Z5150,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2323 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3299,(R Z7596 u64 64),Z3299,Z3299⟩⟩,⟨⟨(R Z719 u80 80),Z4571,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1604,Z5449,Z1604,Z1604⟩,⟨(R u113 Z2514 113),(R Z6650 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3978,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1127,Z4861,Z1127,Z1127⟩,⟨(R u102 Z1962 102),Z5746,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2820,Z7082,Z2820,Z2820⟩⟩,⟨⟨Z300,Z4132,Z300,Z300⟩,⟨Z1344,(R (R Z5008 u56 56) u76 76),Z1344,Z1344⟩,⟨Z2166,(R Z6168 u64 64),Z2166,Z2166⟩,⟨(R u124 Z3081 124),(R (R Z7437 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z503,Z4376,Z503,Z503⟩,⟨(R u93 Z1491 93),Z5217,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2382,(R Z6398 u64 64),Z2382,Z2382⟩,⟨Z3359,Z7742,Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4696 u56 56),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5509,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),Z6754,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4022,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1155 24),(R Z4911 u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u103 Z2021 103),Z5968,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2872,(R Z7214 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z343,(R Z4173 u56 56),Z343,Z343⟩,⟨Z1380,Z5063,Z1380,Z1380⟩,⟨(R u43 Z2205 43),Z6266,(R u43 Z2205 43),(R u43 Z2205 43)⟩,⟨(R u124 Z3098 124),(R (R Z7462 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z559 u76 76),Z4451,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5247,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6446 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3454,(R Z7831 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z934,(R Z4750 u76 76),Z934,Z934⟩,⟨(R u103 Z1798 103),Z5544,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2589 49),(R (R Z6790 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z997 20),Z4800,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1835,(R Z5613 u56 56),Z1835,Z1835⟩,⟨(R Z2677 u84 84),Z6850,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4071 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1209 24),(R Z4959 u76 76),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 Z2064 103),Z6020,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u62 Z2965 62),Z7310,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z392,Z4226,Z392,Z392⟩,⟨Z1413,(R Z5123 u56 56),Z1413,Z1413⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z6321 u16 16) u80 80),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7500 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4526,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1568 29),Z5418,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2496 49),Z6580,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3878,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),Z4833,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,Z5692,Z1860,Z1860⟩,⟨(R u102 Z2779 102),(R (R Z6941 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4104 u76 76),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1307,(R Z4986 u76 76),Z1307,Z1307⟩,⟨(R u109 Z2116 109),Z6084,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u43 Z3019 43),(R (R Z7407 u16 16) u80 80),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z465,Z4328,Z465,Z465⟩,⟨(R u29 Z1468 29),Z5173,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),Z6360,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3309 124),(R Z7622 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z724,Z4586,Z724,Z724⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5460 u56 56),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z6664,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,Z4884,Z1140,Z1140⟩,⟨(R u102 Z1968 102),Z5773,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u103 Z2827 103),Z7089,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z328,Z4142,Z328,Z328⟩,⟨Z1351,(R (R Z5017 u56 56) u76 76),Z1351,Z1351⟩,⟨Z2180,Z6200,Z2180,Z2180⟩,⟨(R u124 Z3086 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4402,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1495 93),Z5223,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6414,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3378,Z7769,Z3378,Z3378⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4720 u56 56),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1736,Z5520,Z1736,Z1736⟩,⟨(R u113 Z2554 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4031,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1187,(R Z4920 u76 76),Z1187,Z1187⟩,⟨(R u103 (R Z2025 u101 101) 103),Z5976,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2880,(R Z7247 u64 64),Z2880,Z2880⟩⟩,⟨⟨Z347,Z4186,Z347,Z347⟩,⟨Z1385,Z5072,Z1385,Z1385⟩,⟨(R u43 Z2212 43),Z6276,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3102 124),(R (R Z7470 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R Z563 u76 76) u107 107),Z4466,(R (R Z563 u76 76) u107 107),(R (R Z563 u76 76) u107 107)⟩,⟨(R u93 Z1527 93),(R Z5254 u56 56),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2466,Z6500,Z2466,Z2466⟩,Z3462⟩,⟨⟨Z962,Z4756,Z962,Z962⟩,⟨Z1819,(R Z5568 u56 56),Z1819,Z1819⟩,⟨(R u113 Z2604 113),Z6799,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R Z4809 u56 56),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1843,Z5637,Z1843,Z1843⟩,⟨(R u113 Z2720 113),(R Z6862 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4077 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R Z4966 u76 76),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨(R u102 Z2068 102),(R Z6028 u64 64),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z2982,Z7346,Z2982,Z2982⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4237 u56 56),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u20 Z1418 20),Z5133,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6328 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3259,(R Z7530 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4538 u56 56),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1582 93),(R Z5427 u56 56),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2506 113),Z6593,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1091,Z4844,Z1091,Z1091⟩,⟨Z1864,Z5710,Z1864,Z1864⟩,⟨Z2805,Z6984,Z2805,Z2805⟩⟩,⟨⟨Z287,(R (R Z4108 u56 56) u76 76),Z287,Z287⟩,⟨Z1322,(R Z4992 u76 76),Z1322,Z1322⟩,⟨Z2150,Z6126,Z2150,Z2150⟩,⟨(R u124 Z3030 124),(R (R Z7412 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z475,Z4350,Z475,Z475⟩,⟨(R (R u29 Z1483 29) u61 61),Z5186,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2336 45),Z6368,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3321,(R Z7717 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R Z748 u16 16),Z4656,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5469 u56 56),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),(R Z6700 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3999,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1145 u88 88),Z4897,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u102 (R Z1972 u101 101) 102),(R Z5843 u56 56),(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2831,(R (R Z7188 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z332,Z4148,Z332,Z332⟩,⟨Z1355,(R Z5041 u76 76),Z1355,Z1355⟩,⟨Z2185,Z6216,Z2185,Z2185⟩,⟨(R u124 Z3090 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z511 u76 76),Z4418,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1499 93),Z5230,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),Z6424,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3395,(R Z7781 u64 64),Z3395,Z3395⟩⟩,⟨⟨(R u20 Z894 20),(R Z4737 u76 76),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u102 Z1751 102),Z5527,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2558 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3724⟩⟩,⟨⟨⟨Z159,Z4046,Z159,Z159⟩,⟨Z1193,(R Z4925 u76 76),Z1193,Z1193⟩,⟨Z2030,Z5988,Z2030,Z2030⟩,⟨(R Z2889 u88 88),Z7257,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z357,Z4198,Z357,Z357⟩,⟨Z1395,Z5102,Z1395,Z1395⟩,⟨(R u43 Z2246 43),(R (R Z6296 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7477 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z569,Z4472,Z569,Z569⟩,⟨(R u93 Z1532 93),Z5263,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2473,Z6528,Z2473,Z2473⟩,Z3495⟩,⟨⟨(R Z983 u84 84),(R Z4764 u56 56),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1823,(R Z5583 u56 56),Z1823,Z1823⟩,⟨(R u113 Z2614 113),Z6812,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1005 20),Z4816,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1849,Z5653,Z1849,Z1849⟩,⟨(R u62 Z2752 62),(R Z6877 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z255,(R Z4082 u76 76),Z255,Z255⟩,⟨Z1278,(R Z4972 u76 76),Z1278,Z1278⟩,⟨(R u102 Z2072 102),Z6046,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2992,(R (R Z7398 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z414 1),Z4250,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1425,Z5141,Z1425,Z1425⟩,⟨(R u109 Z2317 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3295 124),Z7555,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4551,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1592 93),(R Z5439 u56 56),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2510 113),Z6636,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3958 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1107 24),Z4852,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1868,Z5733,Z1868,Z1868⟩,⟨(R u103 Z2816 103),(R (R Z7071 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u102 Z291 102),Z4122,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1330,(R Z5001 u76 76),Z1330,Z1330⟩,⟨Z2157,Z6152,Z2157,Z2157⟩,⟨Z3043,(R (R Z7418 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨Z491,(R Z4356 u56 56),Z491,Z491⟩,⟨(R u93 Z1487 93),Z5210,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),Z6382,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3333,Z7734,Z3333,Z3333⟩⟩,⟨⟨(R Z773 u80 80),Z4672,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5493,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),(R Z6730 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4009,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1149 24),(R Z4907 u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2009 103),Z5930,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2867,(R (R Z7199 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u103 Z336 103),Z4164,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1359,Z5059,Z1359,Z1359⟩,⟨(R u43 Z2192 43),Z6238,(R u43 Z2192 43),(R u43 Z2192 43)⟩,⟨(R u124 Z3094 124),(R (R Z7455 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u43 Z522 43),Z4427,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u29 Z1503 29),Z5236,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2424 109),Z6434,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3434,(R Z7795 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R Z930 u84 84),(R Z4741 u76 76),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1762,Z5535,Z1762,Z1762⟩,⟨(R u49 Z2578 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3741⟩⟩,⟨⟨⟨Z174,(R Z4052 u76 76),Z174,Z174⟩,⟨(R Z1197 u88 88),(R Z4932 u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2056 u38 38) u56 56),Z5996,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨Z2893,(R (R Z7293 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u24 Z365 24),Z4204,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1403,Z5108,Z1403,Z1403⟩,⟨Z2253,(R (R Z6309 u16 16) u80 80),Z2253,Z2253⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7486 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z580,Z4494,Z580,Z580⟩,⟨(R u29 Z1554 29),Z5272,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2483 u80 80),Z6544,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3563⟩,⟨⟨Z988,Z4772,Z988,Z988⟩,⟨Z1827,(R Z5594 u56 56),Z1827,Z1827⟩,⟨Z2626,(R Z6838 u64 64),Z2626,Z2626⟩,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3814,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 (R u20 Z994 20) 24),(R Z4780 u56 56),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1832,(R Z5604 u56 56),Z1832,Z1832⟩,⟨(R u124 Z2665 124),(R Z6847 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4066 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u24 Z1204 24),(R Z4954 u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u103 Z2061 103),Z6008,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2946,(R (R Z7301 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z380,Z4211,Z380,Z380⟩,⟨Z1410,Z5116,Z1410,Z1410⟩,⟨(R u124 Z2280 124),(R (R Z6316 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3228,Z7495,Z3228,Z3228⟩⟩,⟨⟨(R Z588 u16 16),Z4511,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1565 29),(R Z5303 u56 56),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),Z6561,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1042,Z4827,Z1042,Z1042⟩,⟨Z1856,Z5667,Z1856,Z1856⟩,⟨(R u102 Z2772 102),(R (R Z6932 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4095 u76 76),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u93 Z1293 93),(R Z4980 u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨(R u43 Z3016 43),(R (R Z7404 u16 16) u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z455,Z4318,Z455,Z455⟩,⟨(R u124 Z1446 124),Z5152,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2324 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3300,(R Z7611 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R Z720 u80 80),Z4572,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1606,(R Z5450 u56 56),Z1606,Z1606⟩,⟨(R u113 Z2515 113),(R Z6652 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3980,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,Z4863,Z1128,Z1128⟩,⟨(R u102 Z1963 102),(R Z5749 u56 56),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u103 Z2821 103),Z7084,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z302,Z4136,Z302,Z302⟩,⟨Z1347,(R Z5011 u76 76),Z1347,Z1347⟩,⟨Z2171,(R (R Z6173 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u124 Z3083 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z504,Z4378,Z504,Z504⟩,⟨(R u93 Z1492 93),(R Z5218 u56 56),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6400 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3372,(R Z7747 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4707,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,Z5510,Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z6755,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1158 24),(R Z4914 u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2022 103),(R (R Z5970 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2874,Z7224,Z2874,Z2874⟩⟩,⟨⟨(R u103 Z344 103),(R Z4174 u56 56),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1381,Z5066,Z1381,Z1381⟩,⟨(R u43 Z2209 43),Z6268,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R u124 Z3099 124),(R (R Z7466 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R Z560 u76 76) u107 107),Z4452,(R (R Z560 u76 76) u107 107),(R (R Z560 u76 76) u107 107)⟩,⟨(R u29 Z1508 29),Z5248,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6448 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3456⟩,⟨⟨Z936,Z4751,Z936,Z936⟩,⟨(R u103 Z1810 103),Z5546,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2591 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3821,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z998 20),Z4802,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1836,Z5616,Z1836,Z1836⟩,⟨(R u49 Z2682 49),(R Z6855 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4074 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z4961 u76 76),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R u103 Z2065 103),Z6022,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2970 u60 60),Z7314,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4227,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1414,Z5126,Z1414,Z1414⟩,⟨(R u45 Z2297 45),(R (R Z6322 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7521 u64 64),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4534,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1569 29),Z5419,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2497 49),Z6584,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3879,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1077 93),(R Z4834 u56 56),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1861,(R Z5698 u56 56),Z1861,Z1861⟩,⟨(R Z2782 u126 126),(R (R Z6944 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z284,(R (R Z4105 u56 56) u76 76),Z284,Z284⟩,⟨Z1310,(R (R Z4987 u56 56) u76 76),Z1310,Z1310⟩,⟨(R u109 Z2128 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3021 u60 60),(R (R Z7408 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z470,Z4331,Z470,Z470⟩,⟨(R u29 Z1471 29),(R Z5174 u56 56),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6362,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R Z3314 u126 126),(R Z7696 u64 64),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R Z745 u16 16),Z4588,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1654 u88 88),Z5463,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2519 113),Z6668,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3644⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,⟨(R Z1142 u88 88),(R Z4885 u56 56),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u102 Z1969 102),(R Z5779 u56 56),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2828,(R (R Z7173 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z329,Z4143,Z329,Z329⟩,⟨Z1352,(R Z5020 u76 76),Z1352,Z1352⟩,⟨Z2182,Z6206,Z2182,Z2182⟩,⟨(R u124 Z3087 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z508 u76 76),Z4403,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1496 93),Z5224,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6416,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3382,Z7770,Z3382,Z3382⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4733 u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1737 u38 38),Z5521,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2555 113),Z6768,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4032,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1190,(R Z4922 u76 76),Z1190,Z1190⟩,⟨(R u103 (R Z2026 u101 101) 103),Z5978,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2883,Z7248,Z2883,Z2883⟩⟩,⟨⟨Z353,Z4188,Z353,Z353⟩,⟨Z1388,Z5092,Z1388,Z1388⟩,⟨Z2242,Z6284,Z2242,Z2242⟩,⟨(R u124 Z3103 124),(R (R Z7471 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z564 u107 107),Z4467,(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u93 Z1528 93),Z5257,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2467,Z6508,Z2467,Z2467⟩,Z3463⟩,⟨⟨Z979,Z4757,Z979,Z979⟩,⟨Z1820,Z5571,Z1820,Z1820⟩,⟨(R u113 Z2605 113),Z6803,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R u20 Z1002 20) 24),Z4812,(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1846,(R Z5643 u56 56),Z1846,Z1846⟩,⟨(R Z2731 u101 101),Z6863,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R Z244 u101 101),(R Z4078 u76 76),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1254,(R Z4967 u76 76),Z1254,Z1254⟩,⟨(R u102 Z2069 102),Z6030,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u124 Z2986 124),(R Z7352 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4238 u56 56),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1419,(R Z5134 u56 56),Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3260,(R Z7538 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4539 u56 56),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1583 93),Z5430,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2507 113),(R Z6600 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R Z4845 u56 56),Z1095,Z1095⟩,⟨Z1865,Z5712,Z1865,Z1865⟩,⟨(R Z2809 u56 56),(R Z7008 u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4118 u76 76),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1323,(R Z4995 u76 76),Z1323,Z1323⟩,⟨Z2151,Z6134,Z2151,Z2151⟩,⟨(R u124 Z3032 124),(R (R Z7415 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z476,Z4351,Z476,Z476⟩,⟨(R u93 Z1484 93),(R Z5189 u56 56),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6374,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3323,(R Z7722 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z767,(R Z4659 u56 56),Z767,Z767⟩,⟨(R (R Z1658 u80 80) u88 88),Z5472,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),(R Z6708 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4002,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1146,(R Z4900 u56 56),Z1146,Z1146⟩,⟨(R u102 (R Z1973 u101 101) 102),Z5846,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u103 Z2832 103),(R (R Z7191 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z333 103),Z4150,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1356,(R (R Z5047 u56 56) u76 76),Z1356,Z1356⟩,⟨Z2186,(R Z6232 u64 64),Z2186,Z2186⟩,⟨(R u124 Z3091 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z512,Z4420,Z512,Z512⟩,⟨Z1500,(R Z5231 u56 56),Z1500,Z1500⟩,⟨(R u109 Z2412 109),Z6426,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3417,(R Z7786 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z908,(R Z4738 u76 76),Z908,Z908⟩,⟨Z1752,(R Z5528 u56 56),Z1752,Z1752⟩,⟨Z2575,(R (R Z6780 u16 16) u80 80),Z2575,Z2575⟩,Z3733⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4048,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1194,(R Z4926 u76 76),Z1194,Z1194⟩,⟨Z2048,Z5990,Z2048,Z2048⟩,⟨(R Z2890 u88 88),Z7266,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u24 Z359 24),Z4200,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1396,Z5103,Z1396,Z1396⟩,⟨(R u43 Z2247 43),(R (R Z6298 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z573,Z4476,Z573,Z573⟩,⟨(R u93 Z1534 93),(R Z5264 u56 56),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2475,(R Z6532 u64 64),Z2475,Z2475⟩,Z3501⟩,⟨⟨(R Z984 u84 84),Z4767,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1824,Z5587,Z1824,Z1824⟩,⟨(R u113 Z2615 113),Z6815,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),Z4819,(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1850,Z5656,Z1850,Z1850⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z6880 u64 64),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨Z261,(R Z4083 u76 76),Z261,Z261⟩,⟨(R u93 Z1281 93),(R Z4974 u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2073,Z6050,Z2073,Z2073⟩,⟨(R Z2997 u126 126),(R (R Z7400 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4251,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1427 20),Z5143,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 Z2318 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3296 124),(R Z7556 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z696,Z4552,Z696,Z696⟩,⟨(R u93 Z1593 93),Z5442,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),Z6644,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3974 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1108 24),Z4854,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1869,(R Z5734 u56 56),Z1869,Z1869⟩,⟨Z2817,(R (R Z7073 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨(R u102 Z292 102),Z4123,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1333,(R Z5002 u76 76),Z1333,Z1333⟩,⟨Z2158,Z6154,Z2158,Z2158⟩,⟨(R Z3051 u107 107),(R (R Z7421 u16 16) u80 80),(R Z3051 u107 107),(R Z3051 u107 107)⟩⟩,⟨⟨Z492,Z4366,Z492,Z492⟩,⟨(R u93 Z1488 93),Z5211,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6384,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3337,Z7735,Z3337,Z3337⟩⟩,⟨⟨(R Z774 u80 80),(R Z4693 u56 56),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5499 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4010,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1151 24),(R Z4908 u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u103 Z2010 103),Z5956,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2868,(R (R Z7200 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z340,Z4170,Z340,Z340⟩,⟨Z1360,Z5060,Z1360,Z1360⟩,⟨(R u43 Z2197 43),Z6242,(R u43 Z2197 43),(R u43 Z2197 43)⟩,⟨(R u124 Z3095 124),(R (R Z7459 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u43 Z531 43),Z4430,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5242,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2435,Z6440,Z2435,Z2435⟩,⟨Z3439,Z7797,Z3439,Z3439⟩⟩,⟨⟨(R Z931 u84 84),(R Z4744 u76 76),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1765,Z5537,Z1765,Z1765⟩,⟨(R u49 Z2579 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4055 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1198 u88 88),(R (R Z4933 u56 56) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6000,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R u49 Z2895 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z366,Z4206,Z366,Z366⟩,⟨Z1406,Z5110,Z1406,Z1406⟩,⟨Z2255,(R (R Z6310 u16 16) u80 80),Z2255,Z2255⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z581,Z4495,Z581,Z581⟩,⟨(R u29 Z1555 29),(R Z5273 u56 56),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2484 u80 80),Z6546,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3564⟩,⟨⟨(R u24 (R u20 Z990 20) 24),Z4773,(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1828,Z5597,Z1828,Z1828⟩,⟨Z2628,Z6839,Z2628,Z2628⟩,Z3795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30912 ok30912)
