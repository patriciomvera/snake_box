import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s40803 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326257) (lf 134153572876356) (lf 57349)) (node (lf 119309428007049) (lf 6346436645261274316816) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056381) (lf 1062926485121359884) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 8707502788712033533960) (lf 1728715) (lf 1728715))) (node (node (lf 1122313) (lf 3309929) (lf 972878680487821360) (lf 1122313)) (node (lf 10847144907794660253730) (lf 6346391615862070296604) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1026937276495052932) (lf 16845553686) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 7674737322161552801800) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 89620398800920) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307651620) (lf 7527082322370501181480) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8117504253868195217548) (lf 828753601303609382) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906709713) (lf 9003056020057410568204) (lf 15906709713) (lf 15906709713))) (node (node (lf 117108257235091) (lf 918829986595848227) (lf 117108257235091) (lf 117108257235091)) (node (lf 93089501971846011145191444) (lf 123159664312392) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9002984002601856041108) (lf 1098986071620747332) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3449251) (lf 101165136543766) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 3260741) (lf 135254426697816) (lf 1335435)) (node (lf 1279038238836817932) (lf 864786795630805008) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4094009373) (lf 85221681004558) (lf 4094009373) (lf 4094009373)) (node (lf 123160269340830) (lf 7305586267904576503816) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 84122371432581) (lf 3277175) (lf 1071975465952673840) (lf 84122371432581)) (node (lf 22542605918217) (lf 1008900885000323100) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453641) (lf 1044920335768289302) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 9076842994153359736840) (lf 15638257831) (lf 15638257831))) (node (node (lf 783713206245908618) (lf 85766739353628) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1433647) (lf 7527055302971760164908) (lf 1433647) (lf 1433647)) (node (lf 1504262753647902734) (lf 1098969578946330662) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 13724904574675183108148) (lf 7969732108252646506510) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822230218758660702340) (lf 112163273834572) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 747682759421771784) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104419557713788950) (lf 1130538759688732742) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3490065) (lf 7305793441184017317910) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 1044925280483147812) (lf 9463472261)) (node (lf 999886538786652302) (lf 7896125277042280857616) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575583) (lf 1071941932995690510) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 134149546344456) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 3473791) (lf 9076689904751377694788) (lf 1155085)) (node (lf 57727649128457) (lf 6346436652957855711262) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 16845930564) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 9395634188) (lf 15638257833) (lf 15638257833))) (node (node (lf 82209907429028706310520840) (lf 774711505823563816) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 1071961176664260774) (lf 864790096179003438) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916691) (lf 138004547862576) (lf 14295916691) (lf 14295916691)) (node (lf 16577781975) (lf 90169885884436) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171532435) (lf 954875276826345539) (lf 118208171532435) (lf 118208171532435)) (node (lf 1107989973884518550) (lf 1062934733338279944) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076770979996205891734) (lf 1071975468972752984) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3359007) (lf 114360215797796) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3211609) (lf 972868784883105830) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 7527046284777389129752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 891797948303196180) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 936823494652854280) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720901) (lf 107212047974416) (lf 8560262136579375169606) (lf 86321394720901)) (node (lf 1044936279962468488) (lf 918839887703670814) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12249124497688531386380) (lf 16510050422) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906726093) (lf 7969741114352389636108) (lf 15906726093) (lf 15906726093))) (node (node (lf 10134659219) (lf 878297596391964716) (lf 10134659219) (lf 10134659219)) (node (lf 1482931) (lf 7822338320538517733428) (lf 1482931) (lf 1482931)) (node (lf 12544308436063486509076) (lf 1130533261190987832) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 134155989614776) (lf 7674728321559367811092) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 48932092846101) (lf 7895891089861657165840) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115288703145) (lf 738675560435449868) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101272277) (lf 1099009161364930670) (lf 15101272277) (lf 15101272277)) (node (lf 3309863) (lf 14496235568) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155655) (lf 3522869) (lf 127556637229126) (lf 155655)) (node (lf 7969822186296669536392) (lf 756683907067609104) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 2056383) (lf 1130534357749841932) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 6789068426640514777096) (lf 1663131) (lf 1663131))) (node (node (lf 40133852274697) (lf 3195245) (lf 972885277557686320) (lf 40133852274697)) (node (lf 11745435815) (lf 6420223628153316507676) (lf 11745435815) (lf 11745435815)) (node (lf 98531217821732469624815622) (lf 85222217875478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 8781541966586139164680) (lf 7986815079) (lf 7986815079))) (node (node (lf 3154370575) (lf 918841536568459288) (lf 3154370575) (lf 3154370575)) (node (lf 90673421238059478307602444) (lf 918839888374759464) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898083468) (lf 891803996086911014) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15973843152) (lf 90169483231246) (lf 15973843152) (lf 15973843152))) (node (node (lf 86321931657349) (lf 963865983540813870) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025331) (lf 2056219) (lf 134702591025331) (lf 134702591025331)) (node (lf 48934106587207) (lf 936857584546742342) (lf 48934106587207) (lf 48934106587207)) (node (lf 3178761) (lf 118757322850326) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 135255500439656) (lf 7158066364012550996100)) (node (lf 846763051944411276) (lf 7895990169053459496976) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 882790748645785614) (lf 12953559213) (lf 12953559213)) (node (lf 1013431976714764496) (lf 8707538817509052563464) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 6198790635083801870468) (lf 3219847) (lf 7305793459875714990136) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 864790094971043868) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933703852101) (lf 1130534358420930582) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 6051171644292049518604) (lf 16577781959) (lf 16577781959))) (node (node (lf 9346855575561) (lf 954852741669879836) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026184060943) (lf 1008905284120641580) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436416017) (lf 138001057775664) (lf 5436416017) (lf 5436416017)) (node (lf 16443547829) (lf 7305793436785970806798) (lf 16443547829) (lf 16443547829))) (node (node (lf 17044108140563) (lf 117660629778499) (lf 17044108140563) (lf 17044108140563)) (node (lf 12416606375) (lf 828747552714588168) (lf 12416606375) (lf 12416606375)) (node (lf 122610110881943) (lf 1130531063778312272) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162391) (lf 7674737329858134196246) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 8560172045895129923620) (lf 10000375941)) (node (lf 303139) (lf 7895909108658213191704) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 698140415546802196) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 6789140484234552836104) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 734172510832263184) (lf 8781587035567761784900) (lf 42333143965709)) (node (lf 128104447402149) (lf 774706002158518302) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772246155) (lf 16846028880) (lf 15772246155) (lf 15772246155)) (node (lf 1908905) (lf 114358605185036) (lf 1908905) (lf 1908905))) (node (node (lf 79724190736521) (lf 105564391890984) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781505959233624260750) (lf 954868685796442158) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 138005084799024) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577798361) (lf 107762072190996) (lf 16577798361) (lf 16577798361))) (node (node (lf 14429708439) (lf 963886874261880899) (lf 14429708439) (lf 14429708439)) (node (lf 171527639466008) (lf 1098963530357309448) (lf 171527639466008) (lf 171527639466008)) (node (lf 48934106603593) (lf 1062977065811017832) (lf 48934106603593) (lf 48934106603593)) (node (lf 3490079) (lf 135250937036836) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3440987) (lf 7969876236634862157862) (lf 4765048839)) (node (lf 125905692598437) (lf 864790094702608408) (lf 125905692598437) (lf 125905692598437)) (node (lf 55531042086981) (lf 972862741596012564) (lf 55531042086981) (lf 55531042086981)) (node (lf 7852564549) (lf 7231952413996934955016) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479126669) (lf 954842291477438480) (lf 8560262142076933308496) (lf 112710479126669)) (node (lf 11611234443) (lf 6420241649148895789096) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 828752501791981604) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 1044912086343614476) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 107215270019116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1990835) (lf 112163071557704) (lf 1990835) (lf 1990835)) (node (lf 117112149942421) (lf 891820488761327684) (lf 117112149942421) (lf 117112149942421)) (node (lf 208914994790460) (lf 7969885233938512265236) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10330573028832560988180) (lf 6641530507245635469328) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416622745) (lf 137998104920076) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905638552) (lf 5460866824533992112136) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3457325) (lf 107764488110136) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 135253218738246) (lf 1204357)) (node (lf 237595) (lf 1008898685171728400) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 698139315632504846) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 7969660047360073564168) (lf 15101304989) (lf 15101304989))) (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 972886377069330480) (lf 79791760533807327459983364)) (node (lf 15503532199) (lf 7527028272577902870556) (lf 15503532199) (lf 15503532199)) (node (lf 1035945575395639430) (lf 882790749182656534) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 8560226073697495678984) (lf 7449927751) (lf 7449927751))) (node (node (lf 87420906365063) (lf 711654507528044572) (lf 87420906365063) (lf 87420906365063)) (node (lf 130303739076749) (lf 918826688061177896) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747471) (lf 972868789379727398) (lf 7449747471) (lf 7449747471)) (node (lf 7986913395) (lf 114358739402766) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108257235077) (lf 98960878886964) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702591025317) (lf 698136016694919176) (lf 134702591025317) (lf 134702591025317)) (node (lf 48934106488855) (lf 1044943975603830854) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293449) (lf 7305649325995941199894) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3375433) (lf 747687701318516772) (lf 2483101701)) (node (lf 8117414155484147122316) (lf 105562780532752) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12684992669) (lf 936833944174329870) (lf 12684992669) (lf 12684992669)) (node (lf 123709823844560) (lf 101164197019656) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 756688309946753158) (lf 3441021) (lf 7674737348549831868472) (lf 756688309946753158)) (node (lf 31339370061861) (lf 105563585839132) (lf 31339370061861) (lf 31339370061861)) (node (lf 48933166948361) (lf 11007123492) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 8707502790911056789516) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898505) (lf 878296495940796446) (lf 44531361898505) (lf 44531361898505)) (node (lf 91277957943850287122169870) (lf 963875884916981804) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709085556881) (lf 138001997414448) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023543) (lf 8560181040999756775438) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 15033983168) (lf 10268893331) (lf 10268893331)) (node (lf 16577405079) (lf 891797947497889800) (lf 16577405079) (lf 16577405079)) (node (lf 118211661586583) (lf 1130534362313244752) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490073) (lf 8707800033984021921814) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221666949) (lf 3391829) (lf 8560262117887677497380) (lf 13221666949)) (node (lf 1368227) (lf 6641584554839210524696) (lf 1368227) (lf 1368227)) (node (lf 12953567416) (lf 738675560972320788) (lf 12953567416) (lf 12953567416)) (node (lf 1990891) (lf 747672308155727880) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017446539126980612) (lf 774698305241579536) (lf 8707836088069808390212) (lf 81000834017446539126980612)) (node (lf 101716168319113) (lf 864786796570329118) (lf 101716168319113) (lf 101716168319113)) (node (lf 42336231399437) (lf 16846225512) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 135249326424076) (lf 15906726091) (lf 15906726091))) (node (node (lf 79724123619464) (lf 918841537642201128) (lf 79724123619464) (lf 79724123619464)) (node (lf 26941055115281) (lf 123156979843118) (lf 26941055115281) (lf 26941055115281)) (node (lf 64327403610181) (lf 1130511270958104632) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443580601) (lf 127553281785876) (lf 16443580601) (lf 16443580601))) (node (node (lf 13745439023113) (lf 5756068777307456864272) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 698136016963354636) (lf 12416622745) (lf 12416622745)) (node (lf 12691760790363645214744) (lf 1099005862830047336) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227941) (lf 114360350015526) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 8707800042780114944038) (lf 13355786375)) (node (lf 125906229502117) (lf 918839887301017624) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 1062934734143586324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 8560117987306438590472) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552835717) (lf 711652308504789016) (lf 8707908156658962727000) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 7527046293573482151976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301381) (lf 972867689868099620) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 8560172032700990390284) (lf 7449927727) (lf 7449927727))) (node (node (lf 46731190509587) (lf 918828892922937388) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864371) (lf 954875284074168396) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311307415701) (lf 972885282054144068) (lf 119311307415701) (lf 119311307415701)) (node (lf 3187075) (lf 8560226080294565445652) (lf 3187075) (lf 3187075))) (node (node (lf 101715094462613) (lf 6198817656675055681552) (lf 101715094462613) (lf 101715094462613)) (node (lf 499763) (lf 1130511268005314572) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 7969624018563054534664) (lf 1810643) (lf 1810643)) (node (lf 3408175) (lf 127555697705016) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 135253889826896) (lf 1204359)) (node (lf 1269907) (lf 774698305577123856) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 16845488142) (lf 1548349) (lf 1548349)) (node (lf 1008927826794610844) (lf 82472499068936) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 79791760605869320014209028) (lf 3277173) (lf 972891874627551280) (lf 79791760605869320014209028)) (node (lf 8486285992611741450374) (lf 6641602571436743295004) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259987013) (lf 936833944711200790) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 9076734907762302648328) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911367) (lf 878297595318222876) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062944631225090188) (lf 7822338313941447966760) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1504262754050588742) (lf 1062940781927301158) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16577880275) (lf 130851414065166) (lf 16577880275) (lf 16577880275))) (node (node (lf 117110136348821) (lf 12886237256) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702859460757) (lf 698140414741495816) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426781003799) (lf 1071965573368102982) (lf 65426781003799) (lf 65426781003799)) (node (lf 3293453) (lf 972859988790083606) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 8707610890496253411364) (lf 4630618117)) (node (lf 1288063580369010702) (lf 123158188392464) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 516143) (lf 1044920335231418382) (lf 516143) (lf 516143)) (node (lf 942183) (lf 118756383326216) (lf 942183) (lf 942183))) (node (node (lf 13624254603) (lf 3359103) (lf 7969885260326791331908) (lf 13624254603)) (node (lf 57728185999397) (lf 918820090991411228) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 2056240) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282128667113555558440) (lf 7231799293808627335180) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44533509398541) (lf 86866250981406) (lf 44533509398541) (lf 44533509398541)) (node (lf 131403384971431) (lf 963864884029227052) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 138003205521456) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 82473304375316) (lf 16577781975) (lf 16577781975))) (node (node (lf 118208171548823) (lf 116553870278723) (lf 118208171548823) (lf 118208171548823)) (node (lf 1107989974287270054) (lf 972862740790706184) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804116066455) (lf 1130538760359821392) (lf 135804116066455) (lf 135804116066455)) (node (lf 3440925) (lf 91270471270436) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543577607) (lf 3359063) (lf 8707908128071660404772) (lf 1543577607)) (node (lf 29140078370853) (lf 7822176175558769311768) (lf 29140078370853) (lf 29140078370853)) (node (lf 614467) (lf 828747553519894548) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 9002758780282980319240) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112709673787531) (lf 105564056190992) (lf 8707800060372300988486) (lf 112709673787531)) (node (lf 828755251310133384) (lf 1008901984646184990) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162573) (lf 16846274670) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 8560027917512914272268) (lf 1941613) (lf 1941613))) (node (node (lf 114358941237384) (lf 123158389915688) (lf 114358941237384) (lf 114358941237384)) (node (lf 1369121227842846736) (lf 963875885453852724) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 12544308436063486623812) (lf 1130517868027969592) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 135256306679992) (lf 6789140490831622602772) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 48929945346057) (lf 6641512492847125954576) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581241) (lf 698140415009931276) (lf 1581241) (lf 1581241)) (node (lf 119311441764505) (lf 1071986464089030764) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162407) (lf 12348489776) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 8707908129171172032550) (lf 11208417415)) (node (lf 8412526037914533249156) (lf 954846689523990552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747289221) (lf 1098963531162615828) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 8560172030501967134728) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046280383705464964) (lf 810731500307120152) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 59926672416805) (lf 7527055300772736909352) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629957) (lf 1098968479434702884) (lf 130306960629957) (lf 130306960629957)) (node (lf 131407344877742) (lf 8707754992490189996044) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801187861) (lf 105564794544174) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 123159530963028) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 1062957274601717828) (lf 134704470204565) (lf 134704470204565)) (node (lf 3285391) (lf 8560262109091584475156) (lf 3285391) (lf 3285391))) (node (node (lf 119309428007063) (lf 711647910793822224) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564861) (lf 972862741059141644) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 7305550239107557474312) (lf 1827027) (lf 1827027)) (node (lf 3178801) (lf 118760409858116) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3162419) (lf 135253084520516) (lf 155653)) (node (lf 828746454143238280) (lf 6420223621556246741008) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 1062934733606715404) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 9002650693891923230728) (lf 2056403) (lf 2056403))) (node (node (lf 40133852209159) (lf 3342697) (lf 1044936275599491120) (lf 40133852209159)) (node (lf 88859811084653856798556166) (lf 864778000342958108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 738675561106538518) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 7969885227341442498568) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25840603766799) (lf 83567716098072) (lf 25840603766799) (lf 25840603766799)) (node (lf 90673421184014633310388236) (lf 7822230227550390878248) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707800064226900869260) (lf 1130504672680280102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130857723298000) (lf 81373390077966) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 99516339626131) (lf 918829992434565166) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025196665124454420) (lf 1008923978502946900) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 1130537660042870852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3482023) (lf 107762206408726) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3293509) (lf 129757942218856) (lf 1597579)) (node (lf 1279055281468424212) (lf 783705504831881232) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 499757) (lf 137998239137806) (lf 499757) (lf 499757)) (node (lf 123710025179345) (lf 7674521149379438624776) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 92918464454789) (lf 3342711) (lf 1062977062656868400) (lf 92918464454789)) (node (lf 57727112241189) (lf 864786796436111388) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745223) (lf 1130531059885998102) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 8781713103371979554824) (lf 16577847527) (lf 16577847527))) (node (node (lf 783713206245908614) (lf 107212853280796) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 26941189349415) (lf 864790096044785708) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712209) (lf 1130537658029604902) (lf 1712209) (lf 1712209)) (node (lf 16443662549) (lf 7969741115451901263886) (lf 16443662549) (lf 16443662549))) (node (node (lf 7822230220957683957892) (lf 116561118781524) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002839869819446395028) (lf 1130494775062216712) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 972891879123910736) (lf 119311441748167) (lf 119311441748167)) (node (lf 3522833) (lf 7674728322658879438870) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3539277) (lf 1071946878650023972) (lf 10000343173)) (node (lf 999903581552459926) (lf 7896161305839299887120) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564847) (lf 1130534357884059662) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 135249057988616) (lf 1990885) (lf 1990885))) (node (node (lf 24740957888523) (lf 3506559) (lf 7969930296323065118788) (lf 24740957888523)) (node (lf 57728185999369) (lf 864783498035396638) (lf 57728185999369) (lf 57728185999369)) (node (lf 630859) (lf 13288824902) (lf 630859) (lf 630859)) (node (lf 1908965) (lf 101164465455116) (lf 1908965) (lf 1908965))) (node (node (lf 10035389090457605750796) (lf 878296496611885096) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1071952929991475342) (lf 7527082325669036064814) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309215443) (lf 130852286480432) (lf 16309215443) (lf 16309215443)) (node (lf 16577896681) (lf 91269397528596) (lf 16577896681) (lf 16577896681))) (node (node (lf 14429642899) (lf 954875284275494988) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 1130533257969762312) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 1130534362850115672) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3408159) (lf 127554355527716) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3277145) (lf 1044926379994775590) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 7895981166252251250712) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 1130512368053829652) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 972852292208689160) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743109) (lf 918813493921603600) (lf 8707836089169320017990) (lf 95117487743109)) (node (lf 1044936279962452104) (lf 954868684722700318) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12249124496039062568972) (lf 16846340214) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906726061) (lf 8707610877302113878028) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 810742501865848876) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 1008918478797242420) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 1071957876786708536) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056435) (lf 7969876226739257507860) (lf 2056435) (lf 2056435))) (node (node (lf 48932092846089) (lf 5829873768000938803216) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115288703129) (lf 747682759690207244) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622493337) (lf 1130537662861443182) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326247) (lf 15570108464) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178809) (lf 129755660517446) (lf 77978150488493595035746308)) (node (lf 972878684850667656) (lf 7527028265980833103888) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1466539) (lf 1098963530625744908) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 7231790284410349322248) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 40134926016521) (lf 3244397) (lf 1044942872669356080) (lf 40134926016521)) (node (lf 96218610196615) (lf 6641584557038233780252) (lf 96218610196615) (lf 96218610196615)) (node (lf 126458200121538) (lf 137998776008726) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047274567) (lf 9002902895471056437256) (lf 7047274567) (lf 7047274567))) (node (node (lf 81604190059559036492267526) (lf 954852741401444376) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 95119232770189) (lf 954868685393788968) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436432455) (lf 1130512369261789222) (lf 5436432455) (lf 5436432455)) (node (lf 15973810384) (lf 9529851918) (lf 15973810384) (lf 15973810384))) (node (node (lf 99516339658901) (lf 105565197197364) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 138005084799003) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254355) (lf 1130517868967493702) (lf 65426915254355) (lf 65426915254355)) (node (lf 3211529) (lf 127553416003606) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3260743) (lf 135255768875116) (lf 1089541)) (node (lf 990878240020267148) (lf 864790094165737488) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559197) (lf 1130511268139532302) (lf 12953559197) (lf 12953559197)) (node (lf 123709958095064) (lf 90169080578056) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 684626317392527492) (lf 3375485) (lf 7674728341350577111096) (lf 684626317392527492)) (node (lf 31338833174537) (lf 7527082315773431414812) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874309) (lf 1098963531296833558) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 7231763265011608305676) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854093) (lf 954848888547205148) (lf 26939175854093) (lf 26939175854093)) (node (lf 61026049777679) (lf 105564659580972) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388905489) (lf 107762541953072) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443416757) (lf 7969876223440722624526) (lf 16443416757) (lf 16443416757))) (node (node (lf 47830836387863) (lf 117660831973462) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819308711) (lf 1130504670667014152) (lf 12819308711) (lf 12819308711)) (node (lf 135804250415303) (lf 1062963871671484496) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277079) (lf 7969885235038023893014) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3539279) (lf 7969885242734605287460) (lf 11074117765)) (node (lf 319523) (lf 1008892088638734360) (lf 319523) (lf 319523)) (node (lf 106115624304824) (lf 1130485979774369812) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 7305649318299359805448) (lf 1990887) (lf 1990887))) (node (node (lf 42334217707533) (lf 702640711203520528) (lf 9002947964452679057476) (lf 42334217707533)) (node (lf 101716168335497) (lf 7527046288075924013086) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053954476615417994) (lf 14496784472) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449976939) (lf 118756651761676) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059469) (lf 107215269986344) (lf 114908697059469) (lf 114908697059469)) (node (lf 26941189365801) (lf 963875885051199534) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 135250333057072) (lf 1744981) (lf 1744981)) (node (lf 16577798329) (lf 108861583835156) (lf 16577798329) (lf 16577798329))) (node (node (lf 14429642887) (lf 963886881576763476) (lf 14429642887) (lf 14429642887)) (node (lf 1405154423310975000) (lf 1130537656016338952) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 48934106603545) (lf 1130533264412213352) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522847) (lf 11140464678) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3473755) (lf 8560172046994641551398) (lf 9597689991)) (node (lf 99517145063557) (lf 7896017195049270280216) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412128261) (lf 1130522263658627092) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564517) (lf 7305739390291907379208) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552868493) (lf 963849490866397200) (lf 8707836094666878156880) (lf 112711552868493)) (node (lf 15772000427) (lf 6641602578033813061672) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871749) (lf 882795697320525860) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 8560117989505461846028) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 94568939323436) (lf 1220629) (lf 1220629)) (node (lf 16308920467) (lf 116561118134344) (lf 16308920467) (lf 16308920467)) (node (lf 121510599237829) (lf 1130512371275055172) (lf 121510599237829) (lf 121510599237829)) (node (lf 974959) (lf 8560181044298291658772) (lf 974959) (lf 974959))) (node (node (lf 10330573028832560988168) (lf 702640711539064848) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953526441) (lf 828747552983023628) (lf 12953526441) (lf 12953526441)) (node (lf 680011) (lf 76974940848136) (lf 680011) (lf 680011)) (node (lf 3506477) (lf 108863999754296) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 127557308317776) (lf 1335429)) (node (lf 253979) (lf 6420241635954756255760) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 698140415144149006) (lf 2056363) (lf 2056363)) (node (lf 14832804045) (lf 8559955857719852957704) (lf 14832804045) (lf 14832804045))) (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 1044943972181000240) (lf 79791760605864921497911300)) (node (lf 127004935774343) (lf 7822176177757792567324) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035945575395639430) (lf 1130511268676403222) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 8707800026287440527368) (lf 7449927719) (lf 7449927719))) (node (node (lf 96216999387271) (lf 774704902311346204) (lf 96216999387271) (lf 96216999387271)) (node (lf 130304812884109) (lf 954855485617012776) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449698375) (lf 1130522264866586662) (lf 7449698375) (lf 7449698375)) (node (lf 7852679219) (lf 118756785979406) (lf 7852679219) (lf 7852679219))) (node (node (lf 117110136316053) (lf 918833290969448500) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025301) (lf 1130481580922486792) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254295) (lf 1130531063107223622) (lf 65426915254295) (lf 65426915254295)) (node (lf 3326217) (lf 7969732112650693017622) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3408201) (lf 6789149506826970382372) (lf 4630585349)) (node (lf 1302559) (lf 918839886764146704) (lf 1302559) (lf 1302559)) (node (lf 864795044384964764) (lf 1130517865209397262) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 843877) (lf 107761266884616) (lf 843877) (lf 843877))) (node (node (lf 756688309946753156) (lf 3473789) (lf 7969930289725995352120) (lf 756688309946753156)) (node (lf 26940786647049) (lf 954868684588482588) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 11141341222) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 81373255860236) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44533509398543) (lf 810734798842003486) (lf 44533509398543) (lf 44533509398543)) (node (lf 91277957943850287122137102) (lf 123158188621868) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027432081) (lf 114359611818032) (lf 14027432081) (lf 14027432081)) (node (lf 1684411689229664342) (lf 8560262105793049591822) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 118207768879251) (lf 112155286896675) (lf 118207768879251) (lf 118207768879251)) (node (lf 12013854871) (lf 1130512367248523272) (lf 12013854871) (lf 12013854871)) (node (lf 135804116164759) (lf 1098992668690514000) (lf 135804116164759) (lf 135804116164759)) (node (lf 3522841) (lf 8560262110191096102934) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221798021) (lf 3424597) (lf 8707836070477622345764) (lf 13221798021)) (node (lf 1400995) (lf 864783497632743448) (lf 1400995) (lf 1400995)) (node (lf 12953551032) (lf 747682760227078164) (lf 12953551032) (lf 12953551032)) (node (lf 1925315) (lf 6789149491433807593480) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017453136398098436) (lf 878296495001272336) (lf 8707908145663846449220) (lf 81000834017453136398098436)) (node (lf 128105521160357) (lf 783713201413275678) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551710733) (lf 15838961772) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 6125057699778824273932) (lf 16040943819) (lf 16040943819))) (node (node (lf 936828446616682632) (lf 954855490918711336) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1369121227842879528) (lf 105565196451892) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 48933972254741) (lf 891813891691561016) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443449529) (lf 129752305074196) (lf 16443449529) (lf 16443449529))) (node (node (lf 31337759301653) (lf 6198790635077291409424) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515701) (lf 1130481581190922252) (lf 1515701) (lf 1515701)) (node (lf 1549287205720621080) (lf 1130537662458789992) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3260709) (lf 127554489745446) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 8560262118987189125158) (lf 10134610055)) (node (lf 6641602578041397330052) (lf 954868684320047128) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 1130533258775068692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 7305793433487435923464) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552966797) (lf 756694357796782104) (lf 8781713147352444665944) (lf 112711552966797)) (node (lf 1417261) (lf 7895981175048344272936) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1044925283906158628) (lf 130306155323589) (lf 130306155323589)) (node (lf 909359) (lf 8707745985290935238668) (lf 909359) (lf 909359))) (node (node (lf 29139004497941) (lf 918841537910636588) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 963882483328925772) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771093) (lf 1130522266879852612) (lf 134704738771093) (lf 134704738771093)) (node (lf 3195139) (lf 8707800032884510294036) (lf 3195139) (lf 3195139))) (node (node (lf 119307280507029) (lf 6346391609265000529936) (lf 119307280507029) (lf 119307280507029)) (node (lf 499755) (lf 891797947766325260) (lf 499755) (lf 499755)) (node (lf 1810635) (lf 8559919828922833928200) (lf 1810635) (lf 1810635)) (node (lf 3457327) (lf 135252279214136) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 127557845188696) (lf 1335431)) (node (lf 1269899) (lf 7527046280379342618640) (lf 1269899) (lf 1269899)) (node (lf 4094074925) (lf 738675560569667598) (lf 4094074925) (lf 4094074925)) (node (lf 15101321431) (lf 6051207670890045292552) (lf 15101321431) (lf 15101321431))) (node (node (lf 84122371432583) (lf 3309941) (lf 1044949469739221040) (lf 84122371432583)) (node (lf 1384489) (lf 864785696924467228) (lf 1384489) (lf 1384489)) (node (lf 40136939708425) (lf 1130517865746268182) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 8560262102494514708488) (lf 16040927463) (lf 16040927463))) (node (node (lf 6420178585566483398790) (lf 810737553593761820) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1062952877763674252) (lf 1008922876038512680) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1504246260973486094) (lf 1130533259983028262) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 9224480056519836713138) (lf 135249460641806) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6641530511650192507012) (lf 12885491779) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134702322458773) (lf 10402988040) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 1130534361642156102) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244303) (lf 7305739397988488773654) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 828752495148138532) (lf 2483200005)) (node (lf 10551816850382935736334) (lf 918813493921644560) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 516127) (lf 1130531059349127182) (lf 516127) (lf 516127)) (node (lf 942115) (lf 127552476479496) (lf 942115) (lf 942115))) (node (node (lf 11476787339) (lf 3383707) (lf 8560181070686570725444) (lf 11476787339)) (node (lf 57727112224777) (lf 7822338307344378200092) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 12349300792) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621353597059530792) (lf 7969669056758351577100) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 44533509398537) (lf 918821190502998046) (lf 44533509398537) (lf 44533509398537)) (node (lf 131404458746023) (lf 7822338316140471222316) (lf 131404458746023) (lf 131404458746023)) (node (lf 5839167571) (lf 127553751547952) (lf 5839167571) (lf 5839167571)) (node (lf 2023655) (lf 6789077440436839301140) (lf 2023655) (lf 2023655))) (node (node (lf 10268893319) (lf 116561319460936) (lf 10268893319) (lf 10268893319)) (node (lf 1107989974287270038) (lf 1130522262853320712) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9076798002144061571270) (lf 1044953871208480856) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3473693) (lf 11006246948) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3408215) (lf 828753594659766310) (lf 2617319431)) (node (lf 88253503491431971867082756) (lf 7895963151853741735960) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 680003) (lf 1130504671472320532) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 828737101985349640) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049483) (lf 105562780491792) (lf 8781587036667273412678) (lf 95118293049483)) (node (lf 1044936279962468516) (lf 864790095105261598) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551661581) (lf 16375832692) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742797) (lf 8707601870102859120652) (lf 7315742797) (lf 7315742797))) (node (node (lf 114358941221000) (lf 783720896249823267) (lf 114358941221000) (lf 114358941221000)) (node (lf 1369121227708629008) (lf 123158188687412) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12544182333624451366932) (lf 1130522266074546232) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 135256306548920) (lf 7674674278363839266836) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 48932092846103) (lf 864774701002719248) (lf 48932092846103) (lf 48932092846103)) (node (lf 12416524441) (lf 1130485979237498892) (lf 12416524441) (lf 12416524441)) (node (lf 15101272279) (lf 1130534364192292972) (lf 15101272279) (lf 15101272279)) (node (lf 3211559) (lf 13153894448) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 882806686598234160) (lf 13355901063)) (node (lf 8412526040113556504708) (lf 7896125281440327368728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026937276964839618) (lf 1130537656821645332) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676901) (lf 8707745983091911983112) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980976582794) (lf 105564056256536) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 59926672416781) (lf 7895990182247599030312) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793800333) (lf 1107975678689460260) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040960233) (lf 8560262104693537964044) (lf 16040960233) (lf 16040960233))) (node (node (lf 83418980840614172431630340) (lf 107215270035502) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 123159665180758) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406084) (lf 1130533261996294212) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293443) (lf 8707836061681529323540) (lf 3293443) (lf 3293443))) (node (node (lf 101715094446217) (lf 7526983229984559317008) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548467) (lf 1130522263121756172) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 7674485120582419595272) (lf 1827019) (lf 1827019)) (node (lf 3211569) (lf 127556503011396) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3424565) (lf 114362497499206) (lf 286725)) (node (lf 972861642219094152) (lf 6641584550441164013584) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564843) (lf 1130533258238197772) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 5534689829625983565832) (lf 1728667) (lf 1728667))) (node (node (lf 40133852209157) (lf 3457387) (lf 891820483057057840) (lf 40133852209157)) (node (lf 10847144904496058220550) (lf 7526983236581629083676) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630279) (lf 747682760361295894) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 8560181037701221892104) (lf 1892455) (lf 1892455))) (node (node (lf 2080514063) (lf 107212584845336) (lf 2080514063) (lf 2080514063)) (node (lf 90673421238059478307651596) (lf 1008905283852206120) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132620) (lf 882796796832153638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15973843176) (lf 6789068429939049660430) (lf 15973843176) (lf 15973843176))) (node (node (lf 117108525670547) (lf 918829986596020270) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568025198314593222676) (lf 137997836312584) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834291348) (lf 1107993270875504708) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3514795) (lf 108861718052886) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3342661) (lf 130857453863016) (lf 1335443)) (node (lf 1279055281468424204) (lf 7527055287578597376016) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 499741) (lf 828747553117241358) (lf 499741) (lf 499741)) (node (lf 123709890961617) (lf 7969669054559328321544) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 92919001325701) (lf 3449251) (lf 1071984262045827120) (lf 92919001325701)) (node (lf 31339370061863) (lf 7527055294175667142684) (lf 31339370061863) (lf 31339370061863)) (node (lf 48933166964745) (lf 1130533258909286422) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 9003074032256896827400) (lf 16040911047) (lf 16040911047))) (node (node (lf 783713206178758790) (lf 918820090991370268) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941189316623) (lf 7527082324569524437036) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448841) (lf 1107976778201088038) (lf 5436448841) (lf 5436448841)) (node (lf 16443662517) (lf 882783596853985294) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822230220957885309060) (lf 116561118134339) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857884217955877012) (lf 85221278351368) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 1130522267685158992) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195157) (lf 8560172038198548529174) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 8560118002699601379364) (lf 11074084997)) (node (lf 999903581552459918) (lf 1008923973939544080) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564831) (lf 1107970730014720014) (lf 1564831) (lf 1564831)) (node (lf 1876163) (lf 6125057697579801018376) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932939) (lf 734170311808974864) (lf 8560226106682844512324) (lf 42333143932939)) (node (lf 101716168335525) (lf 756691603649003550) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772262603) (lf 16845946950) (lf 15772262603) (lf 15772262603)) (node (lf 15638241449) (lf 107761535320076) (lf 15638241449) (lf 15638241449))) (node (node (lf 10035389090457605750792) (lf 783718705078321192) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1071961176664260750) (lf 105564793798702) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134419) (lf 138004682096688) (lf 14430134419) (lf 14430134419)) (node (lf 16577896665) (lf 9932505108) (lf 16577896665) (lf 16577896665))) (node (node (lf 10671546503) (lf 963882476215304259) (lf 10671546503) (lf 10671546503)) (node (lf 31339638497305) (lf 1071941932593037320) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798001593970114710) (lf 1130537661385048152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3440927) (lf 129753378816036) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617434119) (lf 3359067) (lf 1098969576328527910) (lf 2617434119)) (node (lf 99517413531813) (lf 864786796167675928) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 936833944576983060) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1044909887320358920) (lf 7315693637) (lf 7315693637))) (node (node (lf 112709673787525) (lf 918841536031588368) (lf 8707908146763358076998) (lf 112709673787525)) (node (lf 3154485291) (lf 963875883977457694) (lf 3154485291) (lf 3154485291)) (node (lf 12249124497688531337228) (lf 747687708499165220) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 130307900154029) (lf 891789696731316236) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14161191059) (lf 810742495423397932) (lf 14161191059) (lf 14161191059)) (node (lf 16308936883) (lf 7896161325630509187124) (lf 16308936883) (lf 16308936883)) (node (lf 119311307530389) (lf 1130534360702631992) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056427) (lf 8560172037099036901396) (lf 2056427) (lf 2056427))) (node (node (lf 10330428896601853558792) (lf 6346382602065745772560) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526453) (lf 1130494775330652172) (lf 12953526453) (lf 12953526453)) (node (lf 14564368537) (lf 1108016360619688046) (lf 14564368537) (lf 14564368537)) (node (lf 3375405) (lf 15838576688) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 130855172161606) (lf 1106053)) (node (lf 972878684850651272) (lf 7822176171160722800656) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466523) (lf 1130537656284774412) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 7305577260705321746440) (lf 15101305045) (lf 15101305045))) (node (node (lf 40134926082057) (lf 3309933) (lf 1098986069003108400) (lf 40134926082057)) (node (lf 127005338443943) (lf 864783497901178908) (lf 127005338443943) (lf 127005338443943)) (node (lf 117661100425350) (lf 828747553654112278) (lf 117661100425350) (lf 117661100425350)) (node (lf 7047274535) (lf 9076689871766028861448) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365067) (lf 954846689523949592) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915460010125) (lf 963875884648546344) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747527) (lf 936839992360697894) (lf 7449747527) (lf 7449747527)) (node (lf 15839592656) (lf 107761669537806) (lf 15839592656) (lf 15839592656))) (node (node (lf 117108525703317) (lf 105565196410932) (lf 117108525703317) (lf 117108525703317)) (node (lf 103916265447589) (lf 698134917183275016) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106587159) (lf 972886381565771846) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227913) (lf 129752439291926) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3293511) (lf 135255903092846) (lf 872488965)) (node (lf 990895282651873428) (lf 7822230214356251344912) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058221) (lf 891797947900542990) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095056) (lf 91268592222216) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 756683911430455428) (lf 3391869) (lf 7969876246530466807864) (lf 756683911430455428)) (node (lf 57728185999399) (lf 7896017197248293535772) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 1130537656955863062) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 7305550241306580729868) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898509) (lf 963856087936163868) (lf 44531361898509) (lf 44531361898509)) (node (lf 91276186993368266130636814) (lf 918839888643194924) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1513254010118275088) (lf 138001863180336) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 134705544077493) (lf 8560172033800502018062) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10256777027746147745798) (lf 15033958563) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416508055) (lf 882790748243132424) (lf 12416508055) (lf 12416508055)) (node (lf 119311441649815) (lf 1130533262801600592) (lf 119311441649815) (lf 119311441649815)) (node (lf 3408153) (lf 8560181045397803286550) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 8560181053094384680996) (lf 13221601413)) (node (lf 417827) (lf 864778000074522648) (lf 417827) (lf 417827)) (node (lf 106115624304824) (lf 10403086356) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 8560027915313891016712) (lf 1892547) (lf 1892547))) (node (node (lf 42334217805837) (lf 711647910458277904) (lf 9076734940747651481668) (lf 42334217805837)) (node (lf 128105521160359) (lf 7822194193255813709854) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 16846094424) (lf 1679437) (lf 1679437)) (node (lf 13355938164705535279146) (lf 127552744914956) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 114908697059465) (lf 92369916067880) (lf 114908697059465) (lf 114908697059465)) (node (lf 26941189365777) (lf 123158188638254) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135158341) (lf 138005219033136) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577667257) (lf 114359142055956) (lf 16577667257) (lf 16577667257))) (node (node (lf 7895918115861830975622) (lf 123159530987604) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 1107970729612066824) (lf 12953526453) (lf 12953526453)) (node (lf 48934106505241) (lf 1071984265065775208) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178789) (lf 101166210285606) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134560903) (lf 3539291) (lf 7674737338654227218470) (lf 10134560903)) (node (lf 125906229469349) (lf 1008905282778464280) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943860034904130) (lf 1044920335634071572) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6778560549) (lf 7674674271766769500168) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049477) (lf 734172511369134104) (lf 8707908152260916215888) (lf 95118293049477)) (node (lf 11745452171) (lf 864785697729773608) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 891802896575283236) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 7305793435686459179020) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 15944596496403) (lf 107213927022636) (lf 15944596496403) (lf 15944596496403)) (node (lf 1482805) (lf 117660629778504) (lf 1482805) (lf 1482805)) (node (lf 121510599237781) (lf 936856485035114564) (lf 121510599237781) (lf 121510599237781)) (node (lf 210014640652350) (lf 8781541973183208931348) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10330573028832560971784) (lf 7822122127965194256400) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953526425) (lf 1130504670935449612) (lf 12953526425) (lf 12953526425)) (node (lf 190221015138330) (lf 7231754255613330292744) (lf 190221015138330) (lf 190221015138330)) (node (lf 3522861) (lf 114361557975096) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 129756331606096) (lf 1597573)) (node (lf 1286299) (lf 6641602564839673528336) (lf 1286299) (lf 1286299)) (node (lf 2056347) (lf 1130485979371716622) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 8707529810309797806088) (lf 14832803997) (lf 14832803997))) (node (node (lf 79791760605869319544422404) (lf 3178869) (lf 1062958370958917680) (lf 79791760605869319544422404)) (node (lf 11745419399) (lf 1008898685977034780) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453701) (lf 891797948437413910) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 8781587002582412951560) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938927759) (lf 878296495806578716) (lf 96217938927759) (lf 96217938927759)) (node (lf 846771849111306380) (lf 963862685005971496) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5033746447) (lf 1044926383417786406) (lf 5033746447) (lf 5033746447)) (node (lf 16577896691) (lf 127552879132686) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626117) (lf 954862087988478004) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 698139315229851656) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003847) (lf 1062958374113345606) (lf 65426781003847) (lf 65426781003847)) (node (lf 3195149) (lf 9076536757075279380502) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 7969741127546529169444) (lf 1409392645)) (node (lf 1288046537603203086) (lf 954868683783176208) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1564735) (lf 972862741193359374) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 108860778528776) (lf 827427) (lf 827427))) (node (node (lf 1006739467) (lf 3506557) (lf 8560226100085774745656) (lf 1006739467)) (node (lf 57727649128485) (lf 963875883843239964) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333810761) (lf 16845684774) (lf 57730333810761) (lf 57730333810761)) (node (lf 1621353597059760168) (lf 7305577262904345001996) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 26939175837705) (lf 105563720015902) (lf 26939175837705) (lf 26939175837705)) (node (lf 91277957943849737030778894) (lf 918828887084433452) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101206673) (lf 138002668585008) (lf 15101206673) (lf 15101206673)) (node (lf 16577880279) (lf 8707836058382994440206) (lf 16577880279) (lf 16577880279))) (node (node (lf 87421443301511) (lf 112163272884296) (lf 87421443301511) (lf 87421443301511)) (node (lf 16577257623) (lf 936833943771676680) (lf 16577257623) (lf 16577257623)) (node (lf 135804653068487) (lf 1130537660848177232) (lf 135804653068487) (lf 135804653068487)) (node (lf 3375389) (lf 8707836062781040951318) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3473749) (lf 8781623046772594769956) (lf 1105927)) (node (lf 1466531) (lf 756688305114120216) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 1130494775867523092) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 8560036922513145774088) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720907) (lf 783705504496336912) (lf 7969930297422576746566) (lf 86321394720907)) (node (lf 128104447385737) (lf 7822203200455068467230) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162629) (lf 16846258284) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 7305649320498383061004) (lf 16040943787) (lf 16040943787))) (node (node (lf 936828446616682632) (lf 963877533915988008) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11215841098488869093392) (lf 918839889180065844) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 64327403610133) (lf 1130512370469748792) (lf 64327403610133) (lf 64327403610133)) (node (lf 15638143161) (lf 134150351650836) (lf 15638143161) (lf 15638143161))) (node (node (lf 48929945346069) (lf 6346364587667236257808) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526441) (lf 698139315498287116) (lf 12953526441) (lf 12953526441)) (node (lf 123709622509781) (lf 1108013062084804712) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309861) (lf 130853024677926) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 8707836071577133973542) (lf 11208351879)) (node (lf 8412526040113757855906) (lf 963875883574804504) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943859833552900) (lf 1071941933398343700) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 7674728314962298044424) (lf 15638241445) (lf 15638241445))) (node (node (lf 6346382602072256233604) (lf 774708756306296856) (lf 9003074076237361938520) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 864786797241417768) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1062939682415673380) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943791) (lf 7969885229540465754124) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190542357) (lf 954857689941966892) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412517) (lf 123158994092108) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 1044942876092203076) (lf 134705007206597) (lf 134705007206597)) (node (lf 3219847) (lf 8781587009179482718228) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462601) (lf 6420178585559972954128) (lf 101715094462601) (lf 101715094462601)) (node (lf 417835) (lf 1130512367516958732) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 78074452492296) (lf 2056413) (lf 2056413)) (node (lf 3506479) (lf 108864805060676) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 129756868477016) (lf 1597575)) (node (lf 1286173) (lf 7822194185559232315408) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 747682759824424974) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 6789077433839769534472) (lf 15101321375) (lf 15101321375))) (node (node (lf 92918464454791) (lf 3162487) (lf 1044953867785797680) (lf 92918464454791)) (node (lf 26940786663461) (lf 774704902646890524) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852103) (lf 972862741730230294) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577798375) (lf 8707836055084459556872) (lf 16577798375) (lf 16577798375))) (node (node (lf 711647915559436422) (lf 105563585798172) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8707709974640019669132) (lf 6641611587432091074604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1504262754050588686) (lf 1071947981182058534) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 2007157) (lf 738668407435853838) (lf 2007157) (lf 2007157))) (node (node (lf 7822122132367603810436) (lf 13087801416) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 6936804533563976614036) (lf 16845438984) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419557713788998) (lf 1098987171132375110) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3408145) (lf 7674674279463350894614) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3440973) (lf 891802890870849572) (lf 4630683653)) (node (lf 105014031999119) (lf 954842291477479440) (lf 105014031999119) (lf 105014031999119)) (node (lf 1581247) (lf 1062934733740933134) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 129751499767816) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624270987) (lf 3408255) (lf 8707755023276515573828) (lf 13624270987)) (node (lf 31339370061833) (lf 7896161312436369653788) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135164195684672269221896) (lf 16845832248) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621353596925313064) (lf 90169349013516) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 10035244958226898321416) (lf 954849988058832926) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 131403384938639) (lf 7896125292435443646508) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 138004279394352) (lf 14430150867) (lf 14430150867)) (node (lf 2023639) (lf 7674521155976508391444) (lf 2023639) (lf 2023639))) (node (node (lf 14429659287) (lf 117653516124227) (lf 14429659287) (lf 14429659287)) (node (lf 1107986675349635222) (lf 1044920334828765192) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8191327264458147414166) (lf 1130531064315183192) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3490077) (lf 101166076067876) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 882796790993518630) (lf 4764803079)) (node (lf 88255274414894044227608610) (lf 1008898685708599320) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1614019) (lf 882790749048438804) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 882780298319101960) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479093899) (lf 107215269789712) (lf 9002947965552190685254) (lf 112710479093899)) (node (lf 1044928033423917192) (lf 1008905283181117470) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124497688531386436) (lf 16846323828) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315497005) (lf 7231871351402665394188) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 783720904101576748) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 918833285130944564) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 1044936279022436408) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1108019664322756792) (lf 7969822183543728963604) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 31337759285257) (lf 684626313029550096) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515689) (lf 10403020812) (lf 1515689) (lf 1515689)) (node (lf 123709622509721) (lf 1099008061853302892) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227943) (lf 13288128560) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3228009) (lf 891813885987192880) (lf 13356032135)) (node (lf 1368103) (lf 7896161310237346398232) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 1130538756333289492) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16443547845) (lf 9002893888271801679880) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980775231620) (lf 105563317362712) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59926403915789) (lf 864790095776350248) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 91269867372582) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960209) (lf 8707836057283482812428) (lf 16040960209) (lf 16040960209))) (node (node (lf 86321931657363) (lf 95668450951214) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864341) (lf 954875276826345544) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 1071964473856475204) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3318163) (lf 9002983966861419020308) (lf 3318163) (lf 3318163))) (node (node (lf 119307280490633) (lf 7822131135164449013776) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548459) (lf 1044920335097200652) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 7969633025762309292040) (lf 2056415) (lf 2056415)) (node (lf 3244337) (lf 129755526299716) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 90119) (lf 3506485) (lf 118760544075846) (lf 90119)) (node (lf 972878684850667668) (lf 864783497095872528) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564827) (lf 1071941932861472780) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 81372987424776) (lf 2056395) (lf 2056395))) (node (node (lf 22541666230281) (lf 3178861) (lf 936856480001851440) (lf 22541666230281)) (node (lf 10847144907794593103878) (lf 1008893188418813980) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5839069255) (lf 1130494776001740822) (lf 5839069255) (lf 5839069255)) (node (lf 7449944167) (lf 8707754990291166740488) (lf 7449944167) (lf 7449944167))) (node (node (lf 3154255887) (lf 918817891968114712) (lf 3154255887) (lf 3154255887)) (node (lf 90673421238057828838834188) (lf 105564391145512) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 1130511269750145062) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130857723298000) (lf 7674521152677973508110) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 117110136283283) (lf 918841538044854318) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740197) (lf 137998641618964) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 1130538759554515012) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 114359276273686) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3162439) (lf 134155988795496) (lf 1597587)) (node (lf 103914386137229) (lf 7822203192758487072784) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559221) (lf 1130504671069667342) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976714764496) (lf 8559964864919107715080) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 92919001391241) (lf 3187075) (lf 1099005860212703280) (lf 92919001391241)) (node (lf 26940786663433) (lf 1008901984511967260) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259986953) (lf 1071941933532561430) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 78074720927756) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187857) (lf 918841536836894748) (lf 1187857) (lf 1187857)) (node (lf 61026184060967) (lf 7822230229749414133804) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436448785) (lf 101165472088112) (lf 5436448785) (lf 5436448785)) (node (lf 16443547861) (lf 972855590743572494) (lf 16443547861) (lf 16443547861))) (node (node (lf 1237015) (lf 116561320345684) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 137997836484616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 1044949473161969744) (lf 122610110881991) (lf 122610110881991)) (node (lf 3277077) (lf 8707745990788493377558) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 7969876235535350530084) (lf 13221568645)) (node (lf 8191210140077751713934) (lf 864776900562878488) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 1130538755930636302) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 738665108900970504) (lf 1876131) (lf 1876131))) (node (node (lf 24740957921293) (lf 684626312694005776) (lf 8707800059272789360708) (lf 24740957921293)) (node (lf 92919941079177) (lf 864785697058684958) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980235) (lf 13959913552) (lf 13758980235) (lf 13758980235)) (node (lf 15638241449) (lf 108861046964236) (lf 15638241449) (lf 15638241449))) (node (node (lf 10035389090457605734408) (lf 810740302842593320) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1071961176664227982) (lf 918839888777412654) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309182611) (lf 134150821412912) (lf 16309182611) (lf 16309182611)) (node (lf 16577896633) (lf 101165002326036) (lf 16577896633) (lf 16577896633))) (node (node (lf 118208171532423) (lf 963882483530252364) (lf 118208171532423) (lf 118208171532423)) (node (lf 1405154423310975000) (lf 1130534357481406472) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1777753) (lf 1130538760896692312) (lf 1777753) (lf 1777753)) (node (lf 3473695) (lf 134151425392676) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764917767) (lf 3391835) (lf 8560118003799113007142) (lf 4764917767)) (node (lf 95119098552453) (lf 7895990173451506008088) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412161093) (lf 1130517865612050452) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 1098953083654111240) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293082253) (lf 954852740864573456) (lf 9076843028238220197958) (lf 95118293082253)) (node (lf 11745468587) (lf 123158188507166) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 90170355744804) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 972854491231944716) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161207443) (lf 105564660326444) (lf 14161207443) (lf 14161207443)) (node (lf 1466515) (lf 1008922876843819060) (lf 1466515) (lf 1466515)) (node (lf 134704470319301) (lf 1130537659237564472) (lf 134704470319301) (lf 134704470319301)) (node (lf 958573) (lf 7674737328758622568468) (lf 958573) (lf 958573))) (node (node (lf 10330573011789929414664) (lf 6420169578360718196752) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416622761) (lf 85221546786828) (lf 12416622761) (lf 12416622761)) (node (lf 15101272217) (lf 1130538762373087342) (lf 15101272217) (lf 15101272217)) (node (lf 3391789) (lf 16509747248) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 134153707094086) (lf 1138821)) (node (lf 1269787) (lf 7895963147455695224848) (lf 1269787) (lf 1269787)) (node (lf 2056371) (lf 1107970729880502284) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 7674512142180183867400) (lf 15101305037) (lf 15101305037))) (node (node (lf 79790579942186610048679940) (lf 3342701) (lf 936857579513495600) (lf 79790579942186610048679940)) (node (lf 11342766215) (lf 756690504137375772) (lf 11342766215) (lf 11342766215)) (node (lf 126457193447558) (lf 1130504671606538262) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986864231) (lf 7969930263337716285448) (lf 7986864231) (lf 7986864231))) (node (node (lf 96216999387275) (lf 963853888912908312) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304812884133) (lf 123158188589096) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436399631) (lf 1130517866820010022) (lf 5436399631) (lf 5436399631)) (node (lf 1990771) (lf 108861181181966) (lf 1990771) (lf 1990771))) (node (node (lf 99516071190661) (lf 98966985834548) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 1130480481410842632) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254343) (lf 1130522267014070342) (lf 65426915254343) (lf 65426915254343)) (node (lf 3260681) (lf 135249997512726) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 135256305746036) (lf 1409359877)) (node (lf 990895282651873420) (lf 7896017190651223769104) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058205) (lf 1130512367651176462) (lf 12685058205) (lf 12685058205)) (node (lf 123709958062288) (lf 9127198728) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 756688309476966532) (lf 3416479) (lf 8560172056890246201400) (lf 756688309476966532)) (node (lf 57727112241161) (lf 1008905283046899740) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745221) (lf 1130538756467507222) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 7969633027961332547596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175854089) (lf 774708756708950046) (lf 26939175854089) (lf 26939175854089)) (node (lf 91277957943850287122169894) (lf 954868685662224428) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206733) (lf 108862053597232) (lf 15101206733) (lf 15101206733)) (node (lf 1103514964915290292) (lf 7969885230639977381902) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 87421443301523) (lf 15033958467) (lf 87421443301523) (lf 87421443301523)) (node (lf 16577405095) (lf 1130511267736879112) (lf 16577405095) (lf 16577405095)) (node (lf 135804116164807) (lf 1071971070926241872) (lf 135804116164807) (lf 135804116164807)) (node (lf 3424537) (lf 8560226081394077073430) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074183301) (lf 3375445) (lf 9076689887159191650340) (lf 11074183301)) (node (lf 1351843) (lf 7895918115857467949080) (lf 1351843) (lf 1351843)) (node (lf 12953567420) (lf 16845537300) (lf 12953567420) (lf 12953567420)) (node (lf 1892515) (lf 8707601867903835865096) (lf 1892515) (lf 1892515))) (node (node (lf 80999653353768227677749252) (lf 774708755769425936) (lf 8560262135479863541828) (lf 80999653353768227677749252)) (node (lf 128104447402121) (lf 7895981169550786134046) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710789) (lf 15570526312) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 129751768203276) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697043081) (lf 107213658587176) (lf 114908697043081) (lf 114908697043081)) (node (lf 26941189333009) (lf 918829986596061230) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135158293) (lf 882806692436803640) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443580633) (lf 118757188632596) (lf 16443580633) (lf 16443580633))) (node (node (lf 1253401) (lf 123159665205334) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 1130538755527983112) (lf 12416622761) (lf 12416622761)) (node (lf 48933972287513) (lf 1130534363923857512) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195173) (lf 108862791794726) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208302727) (lf 3318163) (lf 7969930279830390702118) (lf 11208302727)) (node (lf 99517413499013) (lf 105563317403672) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 1130531059751780372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906709733) (lf 7969822176946659196936) (lf 15906709733) (lf 15906709733))) (node (node (lf 112710479093893) (lf 702645109250031640) (lf 9076843033735778336848) (lf 112710479093893)) (node (lf 15772016811) (lf 774711499716657192) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871693) (lf 1130512369127571492) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 7969876222341210996748) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465171) (lf 918828887084204067) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638579237) (lf 15033958472) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771141) (lf 1130517868833275972) (lf 134704738771141) (lf 134704738771141)) (node (lf 3162371) (lf 9002902902068126203924) (lf 3162371) (lf 3162371))) (node (node (lf 84122774184073) (lf 7895909104260166680592) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416524441) (lf 882790748511567884) (lf 12416524441) (lf 12416524441)) (node (lf 1827037) (lf 7305541231908302716936) (lf 1827037) (lf 1827037)) (node (lf 3359023) (lf 118759604551736) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 130855843250256) (lf 1138823)) (node (lf 1302683) (lf 864785696119160848) (lf 1302683) (lf 1302683)) (node (lf 9224227824150015983770) (lf 10403037198) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 8781316786604770230280) (lf 14832738461) (lf 14832738461))) (node (node (lf 79791760605869320014209030) (lf 3195253) (lf 1098987168514752560) (lf 79791760605869320014209030)) (node (lf 15503581351) (lf 6420241642551826022428) (lf 15503581351) (lf 15503581351)) (node (lf 48933166964805) (lf 1130512368188047382) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 9002947931467330224136) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911371) (lf 783715955829489692) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062952877763674276) (lf 123156577189928) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449665551) (lf 1130531060959739942) (lf 7449665551) (lf 7449665551)) (node (lf 16443662547) (lf 129751902421006) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670533) (lf 963869282075697204) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702859460773) (lf 1130484879457419272) (lf 134702859460773) (lf 134702859460773)) (node (lf 47834326425623) (lf 1130533262130511942) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244301) (lf 936831191234248726) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 8560036937906308562980) (lf 2483134469)) (node (lf 1288063580369010710) (lf 963875883037933584) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4228243487) (lf 1130522263255973902) (lf 4228243487) (lf 4228243487)) (node (lf 876647) (lf 114358336749576) (lf 876647) (lf 876647))) (node (node (lf 9597722763) (lf 3539325) (lf 7674737355146901635140) (lf 9597722763)) (node (lf 31338833158153) (lf 123158188490780) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852041) (lf 1269808) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282128667113555558440) (lf 82472767504396) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44531361882121) (lf 107215269904414) (lf 44531361882121) (lf 44531361882121)) (node (lf 96218744414351) (lf 954857684640268332) (lf 96218744414351) (lf 96218744414351)) (node (lf 123159329734800) (lf 118757658394672) (lf 123159329734800) (lf 123159329734800)) (node (lf 2023667) (lf 8707908115977032499214) (lf 2023667) (lf 2023667))) (node (node (lf 10671562903) (lf 116559171977288) (lf 10671562903) (lf 10671562903)) (node (lf 855785096216887446) (lf 1130517864806744072) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 122609976533143) (lf 1107999867945271376) (lf 122609976533143) (lf 122609976533143)) (node (lf 3391773) (lf 8707908120375079010326) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3539285) (lf 9076770951952484466724) (lf 1006706695)) (node (lf 1351717) (lf 7527028270378879615000) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 137998641790996) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 8707610875103090622472) (lf 1990819) (lf 1990819))) (node (node (lf 95117487743115) (lf 810737552788455440) (lf 8560226107782356140102) (lf 95117487743115)) (node (lf 128105521160329) (lf 7895990176750040891422) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535388872717) (lf 15973179502) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 7674584201973245181964) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114358941237388) (lf 123156577935400) (lf 114358941237388) (lf 114358941237388)) (node (lf 1369121227842879504) (lf 954868686199095348) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 64327135043605) (lf 936849887965347896) (lf 64327135043605) (lf 64327135043605)) (node (lf 135256306680024) (lf 135249863294996) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 31337759301641) (lf 6420151563962208682000) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526425) (lf 1130484879725854732) (lf 12953526425) (lf 12953526425)) (node (lf 14564384981) (lf 1130538761970434152) (lf 14564384981) (lf 14564384981)) (node (lf 3326245) (lf 135251071254566) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 8781623047872106397734) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 123158188458008) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377247941) (lf 1130534358286712852) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 7969876220142187741192) (lf 16443613413) (lf 16443613413))) (node (node (lf 7526974222789667537028) (lf 810737553325326360) (lf 9003074085033454960744) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 783718698971414568) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1071946881670430756) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 8560181039900245147660) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801155093) (lf 963877534184423468) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412501) (lf 963886881375436884) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330671253) (lf 1130531062973005892) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260675) (lf 9002947938064399990804) (lf 3260675) (lf 3260675))) (node (node (lf 119307280507017) (lf 864777999537651728) (lf 119307280507017) (lf 119307280507017)) (node (lf 11584834534455200006170) (lf 936833944040112140) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810587) (lf 7231763262812585050120) (lf 1810587) (lf 1810587)) (node (lf 3522863) (lf 114362363281476) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 130856380121176) (lf 1204363)) (node (lf 10478020865789331144716) (lf 7895981161854204739600) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 499765) (lf 1130494775464869902) (lf 499765) (lf 499765)) (node (lf 14967038111) (lf 7231799291609604079624) (lf 14967038111) (lf 14967038111))) (node (node (lf 92919001325703) (lf 3252619) (lf 1062968266563715120) (lf 92919001325703)) (node (lf 31338833174565) (lf 7527046286976412385308) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874311) (lf 1130522263792844822) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 8707908112678497615880) (lf 15638257863) (lf 15638257863))) (node (node (lf 783705509597364358) (lf 107215269888028) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1062952877763625100) (lf 864786797509853228) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1504262754050555918) (lf 1130534359494672422) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7852433461) (lf 7305649321597894688782) (lf 7852433461) (lf 7852433461))) (node (node (lf 7822230220957885309074) (lf 112163071557699) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424759972) (lf 738675560167014408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12617969311018801217558) (lf 1130537660177088582) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3457297) (lf 7969822184643240591382) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 972867685371478052) (lf 4630814725)) (node (lf 855771350710796430) (lf 963849490866438160) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575599) (lf 1130533258372415502) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 130851011411976) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 9002902928456405270596) (lf 7453250302387237781643)) (node (lf 57728186064937) (lf 1008922875233206300) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485861384) (lf 13154607172) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908967) (lf 91268860657676) (lf 1908967) (lf 1908967))) (node (node (lf 10035389073414974177288) (lf 963857187447791646) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 855780147877691534) (lf 7896161321232462676012) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309199059) (lf 129752774836272) (lf 16309199059) (lf 16309199059)) (node (lf 16577880279) (lf 7969669061156398088212) (lf 16577880279) (lf 16577880279))) (node (node (lf 10671546515) (lf 954875282128011340) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974287171734) (lf 1130531058946473992) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9076798002144061571222) (lf 1130533263338471512) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3522845) (lf 108862657576996) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543626759) (lf 3473751) (lf 891803990382477350) (lf 1543626759)) (node (lf 88255274378863047984037892) (lf 864785696656031768) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 1130511268542185492) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 891787497708060680) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552835723) (lf 79169669586960) (lf 9076734941847163109446) (lf 112711552835723)) (node (lf 8560118005452542083208) (lf 105563720056862) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12248998395249496195084) (lf 16509747227) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13429720636300764741676) (lf 7305658327697637818380) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1543675923) (lf 783720897659125804) (lf 1543675923) (lf 1543675923)) (node (lf 11289920812058490978322) (lf 963869282075738164) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 12544308434414017740820) (lf 1130531062167699512) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 135255501242552) (lf 7305793440084505690132) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 48929945329673) (lf 7822104113566684741648) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515673) (lf 16845471756) (lf 1515673) (lf 1515673)) (node (lf 14564384921) (lf 1130537662727225452) (lf 14564384921) (lf 14564384921)) (node (lf 3260711) (lf 13959299120) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7305658333200028598407) (lf 3260777) (lf 936849882931986480) (lf 7305658333200028598407)) (node (lf 10846892702916925472774) (lf 1008922874964770840) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1026932878448541828) (lf 10403102742) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547813) (lf 9076680864566774104072) (lf 16443547813) (lf 16443547813))) (node (node (lf 7527046286980976582788) (lf 107215269855256) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 90671650296583557193433100) (lf 810740296735686696) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898132676) (lf 137999849750566) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040927441) (lf 8707908114877520871436) (lf 16040927441) (lf 16040927441))) (node (node (lf 99516071190675) (lf 107214061240366) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987297813) (lf 963886874261880904) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 1130534361507938372) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3350935) (lf 8707908119275567382548) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007061) (lf 7895918111459421437968) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548443) (lf 1130531059214909452) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 8559928836122088685576) (lf 1826971) (lf 1826971)) (node (lf 3309873) (lf 130855037943876) (lf 3309873) (lf 3309873)))))))
set_option maxRecDepth 524288 in
private def p40803 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144240526d84961a6414251e18496075c8f08096a4d70c94141526986420492933c04901fd499622b86950b1e1222931c0510411498643c86b69107220c3f1525f86fa46bc91b525d801a007433e856f0901496e2b8819ca4b321bc3f05257905a494692886b2a4ab17ec27f52538cba1ae22d4c6510df116962d485a50c1549464378880a49f0c9c14151c588aa19a42a884728b87117c8e245c18b8217e42e1524d80fa4582925c53d0b7d492638a867d0cb1491e2a98472a48b19f42b791c6a22b117488a4883902e220c35a4ed7806200b476b52438d2a166c2445241a4320174440923f812a48f64378790a47707dc248c06d015d0efe354807109210ef61de8403077d48e6020814923fd46ce12491b2a46f092c919479b84960ab414291cf0d75042e08587dd113e1e6a91ac00d039948ce34680650509122e22f848aa463092c0af81d3050a06b4917c7df0f5722443d5522d85ae02c21d3c077091d0e8e1d383fb074548ae306861b0c5148a60c686150afd489e2d5848aa44b48947a381df1fdd48960ee81e31e9d488e7038e4106fe38aa910c24f009609ca90fc1610335487600f80dd2235486e45987e991261fa23f6c8190fd9486634586b8a42f0b9419852158d0209ea909c5690c15484605b80f4848b0ffc1fc861d0489483e22183b6a41b05840e6520b907622bc4235209902e220a12fc249006e0bf412f520782c206823ebc6b904920bf401b87d6a40b18fc32086f90e0d480e05b811ea40302dc08d51ff816e03e28fdc18523f547f622e860d0c1e120a318c3eb016518be31885ef0c5d47ee30a90fc845f085411751f9816e03da8fbc21b042a03da29fc53f0e35225e4548896a3eb02dc08e51f384a60ba401451f1887e11228f7c01b0cb147b622b8069091147ae3e98899912222628f4c361082d479e1ff841106294796028819ca3c709443538658a3c30a148efc1230f1147760b385a50a91476e0358156a3b3024c3e7c7cf23af22a43c551d590fa1ff644f87fca3a71adc8e8c283239f048c43c51cd914e1fe2413c827114e1e228e5c019003e04728e4c8b110a7229442951c788ba47160238480a38719643b187190c1511c622a8470a3831f348dfc8a7104d46f68de91bf1fa60a747e151bf856a0aa47dc51bd9f763f8c1518fcaa377092412f51b980da02aa38bc7630e2d46de22a8661095611c28dac7970fa11c5e38b860aa3670de4331803b04c146c633084af0d7146be1e387d9114e202a05dc2e70176046a8d6d1ad027204ac78851ad9d4e04cc76440ff82c2067207dc0fb001e03fa88bc445222d114e1098437021208e2121c217048506962d087810f89067e0cf80110349114612780450cfe0e4416882788167114c1fc8450816302cc00680b0a357014423e51a98a8a009c00c85bf0b7a1aa4247477580161dd43b951a78da6132a249c07b09251ebe45287ae8927117c2dc86a909254696339847aa343017409a91a11fb9468e331825ea303117c8c051a1826a016c02a91611f95467e2d584908aeb159c2ba860aa33b1a1c35d519b86d2105a8ccc6130a09465e1b083b8a32b01440d04863a30a20323bcc77910c61742407c891101d123622f848ca327117412780530051464629e860aa2ef45dc2e8518f8cf213e423d489ba3161ae2404c2e706290026004800110111e9645487a48efb1df444d518d98863104305518ba30a21ea8c4c68100a611fa8c3c86f104520260bd88090ba1461645487ce891b16b424651838d3e45c28c0c5ad092145fe2a98a78a2fb058c20b517b82c245e6027839b03411f5e441825f0eff1dfc3eb40bf843602fa8bbc87f22eb2244431517388be12328b8c45f091d45be352916d8d5a0d028b0c45f22c145ae89e8c20a2d3099c014516787fa0d128b2c51b22c71e0c3e351618d5a123a880c6112201457e218822ca2bb065c0c28028a2b706040c88028a2b30b9c1a2422d8c2a08b28abc45f0925455622f86ad0925453e10a914ea2a7207c3cbc89f0f2d453610a914c908b22ec422515182f620843d3c8910f4d222e44f888aa287183c2804809a2861e923c3c78710112166454881c909322ec42c47838f0621223f3c8af0fcd1e063c0885ca29f185c8a6c42b045d452e411886f0fa94526214912ea28f17448a2c81d228722a443051038c2e440a8a0c6b9227f2074454887aa27b085c10d811ca2770b9c1a051398f7a22d289bc42908910f8e1f19106a26b0f042058348a26703bc117513184a6095420b512f85ce0c6a896c06b015a003c08e47b78f061e7c0a147a1915e1eda3c2c7850f4144ae132842d062944a608c8244a24f1184231860aa1ff108c87f51258a761682891c36122430b9c216841684470844111511f885e062c87e511d821227e288dc22f045610bc0d0511987b6082a88bc217036e090a88ac67d090121ce3e68123914e1f62090c121002e048a3fbc7870fed1dc63b888730c79444e1ed9111813e06ec105510f866223043f9c8930fe51fbe45d87eea21b0584014510b842e0912884c53d0afd22b645788ac8f8322ec3e047c990e21f2245cc8bb11710f861f09107884e1122882c42d062d440e10a80f3220310c411747bd8f0a1ef287fc211018e08940a1879d8f6e22bc3ce422d842a063411650fd842a08b287dc4c509fd43e636b84110c15) (ReplayFast.packedGroup 6 0x185c11553198bf618a2827c5910b26413a966d2cd1e114c5e1ef83bc8d7b21e435dc6bd0c661aea98ac61d04814c4e0af8035016a1dd2966d30f259a3f02988c57922294c3e0389172a61b01c48f0530b898e02fa677cced19de182a89ac44322694c2626b8470a60f01040ab53058e9e160a981d13f25dd473e8e792eea6034bbc330803d10f6216423952fd80c20c943468282a5df198435b52e98d4a455a973c4d7236d4b863b087150ebd4b362878fbe87330e642bd52918cbe1af2947c67908fd49fe06a8028a4d7187488552598c2208aa924d24920820a9481b5249855a0afc81852478d4e0a62921c6612431490632e86b480171e9c00551e18d3e455a8e9c1d525211c5e8938716a3a301ac8b851a3894e4902899c2ab23c1446e10a911aa2531a348e950f98cba4bba45dc68d23a122be34692e891531a3497348a7842e4b82452c06924b122863b290f8913f117497e489389464b0a448c0572599221602d926a90ef0194947487188ba4922437c06924fd21b622b924290d709248d14239842608e2434c61722650976124825c84c70924131425b8492096a130c24904c108961088224843f084410f422184220882236c45508d911be22a846e88eb115423a423b842608ea11bc213046d08d61098234850f092c143427f849609fa244c45709110a0e12582828503092c1404841888e44a240cc4af248d1f2e40c87ca8f7f20643df47b390321eca3d1c8190f45205e43888408f6321c43d84801902e20023c9c8170f251dee437877a905b21bc416479990de1e62366c8930d9920fe449883e906f224c41b479f91261e7a41ac8a5106920164528804900722bc4014777915e1dda41dc8af1075204e45d881290cf2244450484d913e21323cac8a90f290d7e453835e8edf229c3b746cd910a1b3231ec8770c7917b643685ec90cb21a42f6481590d617b2409c8650bd9200e43385ec87ef20541fb477790260fda1afc80306bd002e3bb800a8edf1dbc005477b8ef6002a94bc215252d4bfe352848aa4571754915522d840248b2936c06924d90efe22f83bea4f7129493d43a788be0e9a90ac24f242914fe3b1853e84bf199c12f51dd88c647728d3c461234d46ce15c91b2a35711748d55137887e44da246c07b0919463e22e918ea34b11748d2518180f64602880c215220105a610c81688e371d8c38d42f184a60bc214cc2510531132e23084ca84530854114422b842a08aa118c215046109ee127827a84f3093c13c4275849e09d213bc24f04ed11f622e847c8907117424146d78eca1b5a2a4c4630a9109ce12782728483085c1204247842e091a11fc217047d11fe22e847e88f7117423d518988ba462297ec4f508fd4bee205840507714aee29e85baa4bf06bc0145233821a00a2917c4af24bd451630a81a0850b1a3412592e505090c7e3308823248d0c6618c83fd063d22768e291450ba51dce032824b257648bc919463b90f621e445488a70ee62274005863b0e65491e01e9246a5f3066c00f80f4a3a70aa48e952f780e24bd63529170a5e7117c2d583be89f719e427d51238886448a978c36d03411f8e40b87e2a5df0afc35b52d7855a4b5a976c5f10b754bae263850487530ea420b51d18552092c8ce832723a14ba615486baa3a7092c19391d2a4a3011c91d4823a4a2208a92fc03d236244fc923485d855a497a2d0c5ed10ba1682973c2ad24e64b968e786b8a5c7003c08f52e1888a08fa90ec61724394b7e38887331142224443f86b4a44f1aa49134851915e214296ec36d02f5491e22a8661248d4b4622b92d08f371a343cd52db80f6455238bc7170c16059c2a4521380fa45522bbc577242511ce22a8472a5b3092c14252d784961a3414252d58252024a969c02f03be0252968c5910911493e125924ea59f17b442ec85d114a21a2966c68d24d54b2e03b9156a5931984963c6870d6d4b1609a8092a587197c90c52c1a27e4862904c79324121ada95fd2090f254af640e8094a577057c0ea81aca54f07ec95352b9a3be023a2d7c5b50b5d1e463c8835510de1ffa943c07b250d15962b2860aa463019491852b78c2615fa95ac69f091f117c038848e87930af41e4488991522222959c0470ce6471c2f280aea56319a42ab8720a55f0bec33284db25194ab63ec8354a55704941908354a39b092c8e652a983fa4a9e02180aea54b19cc937c57124dd204645d881107ed4a8e3638658a543057c0ea8553007a05ea935c24b054e49aa92cc59108ae0aac34c925924d94a7e0fe929d808602aa451c73311461f8a94dc73d077916160f780ae8b0316042f88584a5331cf42e0448188ba120292cd25909114a5e30a822aa52b102c19f51cd85060d643ecd1cd0fb14a4e1fe833ea52300f42a9815f08e606b440d87a9914e1ea2947c6350c660a1227dc45d09f54a3636586dea5170e4c0cf528982be06b2943c69f23014a162a0860aa50719343278028a5030c8408f527f88ae490c9369259a4b220b293ec45f0cde13ee02684fd08fd13b627d84ed0c1516be2d7860aa33f117c34e919ea4f7017493248a3902e228a43ac8a910ea18f23bec77d104549c6453889c8133092c02d9270812f025c0008098a4f311540198472a4df117493752778f421f0a8ebc2ef082d20768eb881ca4eb00cc8e25273849649c634b8284a4df)) (q (ReplayFast.packedGroup 6 0x15faa6bc611220243f402480db02fa00a2a6ac67d08fd532e21894caa9a715040b454d18542418aa67c29502260cfa3c3c8570f0e0e12a66c7bf10ad532e3089478a993039c114831b062a0624a63c67b04f153160c583a0a98709941cf54c188525272a5fc53d0b7952f60738228a97714d431754b98c3617743155319a6321412a5bc193074152d61f680b2a967055c0ad831500d652161689484a9631bac075831aa95f042411d5163a2c61472a56c61d222d52ae21e83d9089952462239490a9531aa424554a782121bcc28e884710961e0c40187cb118208ec2cc876ca94b05cc11154a3a4ee088aa50c19921f9527e30d85db0c55527621f844ea9370dd4183548b8c36522aa4cd48709bd525e20d80cd292b05e410f54938bc2523aa48c11524d5523e306862aa91b521c10f548b8baa18aaa44c11506891fde3fb884a83cb51dc0f25487907e1eeaa42c045015d520e354848ea903205c45a547f8cfe09d2a3ec4cb0c1551ee459883f09c151e6073822ea8ef1e843d6547580a24a3aa39c43d220f0f348835471809e09caa37c3d9016551b6144833ea8d71e0c28d54698cea09d28a6c6112299519e13a82730c7e003414c54658c2208baa31c07b22e50f5e21e83d6a8c31e7c3e3482780b6129434c8095104e1222a2fc66d276551760f7920ca28f07842a9803d228e11caa2dc67528b3011413b545785624ecaa2ad30d037a02ba431d3d106f6218aa29c057025e023aa28c1dd27621f3c04b536b82c207cc024936aa6c74d8c3c4510d80e64432a27c13b012d513634c8282a8974ecc09a91d8a89348f404b51798ae645e2a23c031026a4764a0551a1812a468404b43f786621fcc1fb54458d1a4d92a21c093247a220490c544181662c1aa1fc07725e94af695e91c4a87b056c50553218cea014c99053398aae4ce2a1dc033234550e63c18814a86f1a0444f505780ea415aa1ac68d0d7150ce2158448a8631a3402b942f8f1250b609192d8a85720443f28304a85300bc258938ca84f012c13b542589721aeaa11c37904b54fe634093f8a84348f4049541f856619ac1bf808f283b1f3c13053e1809e4f82978c66d25e1506e30f910aa833012c0aa541782b203eaa0ac68100a64e1aa09c04f0cfe0e6c13c541190b61672a07c04d08f950362db9156a817198c9d954098d02014c2415407a67a024aa02c68b094e00c4a01c66327ed0bc61788416a80300cc04a533da47a4cf29ffc6630d0e226c9d95209a4124b56016805725a94ff60b0838f03414fee2d69154a7f3014c24053f7a412024a9fac5a70b46182a3d3c7a704c14fce91e888123394fc633093e6a7df15c48d553ed8cda11c48dd84cd05e647fa9f5c673113d4fa60299388a6230144988489f809a227a9f3c47308e24f9629d93e389c220fc40a538985924e22927c693249d4f86169867527bf0e3c13c53dd80fa460a9edc69311094f461bd93d0a7b301ec8c153d7899a4f563368470a7a71a7c1d353cb8d2600b409493caa7a319ac13053098cda4c229e7c4c50dad4f361b083ba90c7218c1e347a78f4e05ea9e5c32b2793024c9e3d1df05054f1603c9388a7871ab414c53c1904e02429dfc06f015d4ef697180aaa777127c35b53b983ee46e29dbc4d7162145068a08470a76b01ac0a480b725014ece01b82f723754ec601e837904c14ebe02282d524754eb603292d8a75716b498753a98aba4e9e4298864a74b19fc13c53a3a3161aea9d0c36108860eea8eac35523aa1aea9cfc63f22e14e76216912e836706cc0b4539b836247ca9ccc2a9064a2bda9cbc06d03ea02ba9cac2d5008a01bc9c453938cea09da9c8c03f0cda4e341bc938f904a1dfc130538d8aa611ca8e6c061064a1a348e6538b913621aa9c4c6a10cea4e1e14c8279224609da9c2c68104f14e0e0d4876e93f328fc4ee81ab13f14e06214844926ff101418d537d8d0209da9bdd2d10b221de63bc882aa6f301b40fa80a8a6ef01141395375a3664dce331889aa6e3461443d86b48f4f1e9c3e9536f808e02b29b6c3c307794dae2b981a0a6d3062c217861721f94d9e01f86630d6e21ec42c918508e246ec26682f324714d9633186b8a5e300fc23982610a964bc28e7c68d239d4b4e34682af0505142602d82af25a5140e28185f30a114d8e091926ca5031a64034812325020a0a9b0c6eb0e0d48ce0b092332419415e19e92469f2b3e542c89056a6bf00a40df811aa6074c0c973535d888a0eea2b6c87b10b2149c8db45658ada15929a4c66126914b4603392d087af0f5c224535b82c246529acc36107394d5e3558298a6ab0bbc32c504f8b261cca7c8d04f1f214d4e220844ea2a7199405a803905f603448a984708d7b0aa435e535189aa46da9a7c65d24ad4d361fe822ea6971974359534990464b9a96bc06525ad4d1e43d86b2a39f473c97e46bd8d7a4bf29a2c859268721ec35d53418c1e13fa99fc6cf10e14cf644086ba8d7b048c35e4187830e05a299dc65f0d714b9e01c92e6a67319a4239533794aa2c540d58ac4a66b19848945333864a0a0a998c2cf015d4cbe1fc83c0a65b011c995c67308fd4ca62fd862ca09b1a3434c904ca64f048c13f5325885643f282bc59b20ad3e567c9858f1f294c8e167806f01594c862f28480a63f0944014931d86ce05a2924d249208a40cc154903aa637) (q (ReplayFast.packedGroup 6 0x477c0494c7189a20ffc208831b2b02182410c85f7043631c4283959112e25654ac989610536562caccc277049e1914014559387fe104418d958109a231c42fb86090a0e56444b895950432101c10d95932b32093c0148645128609ec1f08968ab33086410d95990052565c4a155999282565e37f82dc92e3086410d897112e600a2acad59509b213545f7559597ee136c6b655938432086c4b09595005225ccac9896cab2b25c44b595938a4a331aac8c4110432101c10d8217067e55ec4988029125e56444b84931842e25cc4989591821230a426d8bd0ab17562c14e82b31741562e67282a7173d561eac382b505523392ac3ccf3053a3452638c3ff08220c6c10d821908ba00a4323919309a2560430484070bee11fc282958b2b2225046388be30dfe0b744b095632b0e2f42ac8c2b5053a1bfc68a558b843608648c98cb0ab0f0c94abd4c718436086422e80291282191c23f84cd042e24bc8c984070cce097c3e89185111621ec37f82dd12c2558cabd81090dbe30e461ec6370d6925860a6913c89a30ffc208831b2b02182410c85f70436300c68c84d10052093c323864f19ea0a7461e8d7922e2365423f850512c21f6c8c2940b2b0d30f668c824f19ea0a74601864f28be1f34091896122e236524b0c21b042e1a64034896089a30ffc208831b2b02346460186ef0436085c22e845f1af2365401c869900d2134467a82f70cda0a748dd8c3d0f99134668c845f1b2a01a434c845d1af200e4322821b042e09dc13d829b09a2372416a8bc1026a126c0498789187b048c4b0d333050649a461e44d18536346422f8d9500d21a6422e8d79007210441078215080e12643308c712b16461c416847308e24b9c24484d10a76200c423851d02020c9419f8919019a2582ac5c0690d32086c10b87e111024bf414193bb187a0c846d58ddd829a046a638c45d1af2117c6ca84990d620a6c68c806900722f041708135071e0e440498c711bba1e2c42c9338ab03182410c85f704360944014845d08be19142839581180635e46ca80392b1633d413b829b058e0b245e08dc9026a12ccac7c05d0d16563633093f6ab1711746bc82f712e6135c6d592652b0f1bfc6e4558388ba35e433682f70072117c6ca8943059e2f0424d9582a4cb117c6ca845d24ca35e2ac0c5f70c121174283845f2afe0be433389732b022fbc5f9803f2b0e2ff434584992b130ad49c555878bee182422e850705f225ccac08bef09aa1bfc5fb558188ba00dc26d84d91ada5604ac2c6ff1ae9560e02e944aab030be422f845d1ad2199c34582b526e221aaabfc64508be1174abf82fb12e6136c6758d6904ee0b1c1648bad1aea129c4b6557f843208545f78bf317c2199413b829b058a0b1c1648beb171a2ff401984b300ba1a2c35b887b1102216491e8473012a152c0e781dd033a2f52ab7c3ff08220c6c6018be7180e55bcabecc07180619741ff841106362f9c10c840704362f8c1a083272af60be45f0824f232600a45f7845f17e601a424c9128aaf7086410d896112ba00a2ab7c65d0432086c128802908ba2fbcabb956f2af30be45f0557784a2086410d957705360b045c680450052191413b5577843608648c98bef0d0e0944ab9802908be19145f982770932145c16386b717a22e34440803300ba48f40499575824e44f2ab9c21b0432464c5f7802b008a013c5c68bd509664c0435b85571102302c91e867f2ae207745f582c504e955c610d8217012e514c093811d17a155be22f8bf324cb12644b647798b1e1de493254158d5a01f4a0a4275872209d2ab6c0cd044955ae14483db05c155a637b91708dcf1b843738658aacf187c39e81c90b7d55963b286d30c15558e1298251067d558630a80bd016e182c200822eaabf07040e38028aabb0e6c1a3555b85da0d12aacc45d08c213faaabc351010e051aaaac4450c3e07241215553888a06dc11f55518c3e06e412043f38c3e06e41214309888a071411f430386120fcc181552d8bb254b2aa7c421018e0892862d0c51d22126c86b554d892a12b4735554b8b8e1572aa4c28f0779551e31f86490dda1c1aaa2c5fb0a0a140402894e0aa871c7c3b491c92a751b4636884caaa8302740ac553f8bb652eaa9ec61b0bb618a2a9dc53b0b961572a3dd47b2a1154e62f0862ea073393c82c82af207154de328872e868f19fc13d4343868e10141a15535831a4a5aa99c71f16d5546e217951aaa6314ec409552f85120ef2a96c18d0af954ae97d8340aa53184488f43318de60cc2a93c0e90455549641f87c6a21f1bcc887876caa4710fc1a05521808602b2a8fc43f07da50caa8ec5f10b7d53f6a7e88b0aa37062c11455198cf609da3fbc3310fee1472a4bc421292e1c7c3df88b72a11544ea898330aa2f0f9422655158cf609d2a89c7c90fe9544621383d6a9171834a45550f85120d028a7c0e9229d54362e3862eaa171bcc3b655098dba1da2a83c67f0eb9541605383ef2a071b24171550189861382a7fc5e70c5553f6429855ca9f70a5490754f98dd253de3718658a9eb02840ad54f38bc252eaa78c43101ce08a40be81890136029c8f994c8a9d7038ca7554ef88ca15eaa76c5e7297553ae06b8028a9d30d841d054e78bf61412a72c53502b5538e28094e18cf21202a6fc28f076d53763008504a9b7130c26e54d98326) (ReplayFast.packedGroup 6 0xac6d58ddd171a011c0228bef2af22f843328355237649968c287fa9bbb0bec1aa87fb11124614957825f1bb337640298047173d37665d6804519d536ae30485f7180e2f1417d80470a0e35f426d8af10146286a4b8c411080e1a3c1a08345064213440158dab2af225c433391bb0fa21ff41aa8411080e55d41a24dab8822101c3478341068a13441ff831b0c1208642fb821b042e464c2838dab1b93049c08e4dab809e086c10c9193064200ac6d58dd91bba372417d83550ff61ffc444923d255e023c62e81d103ba467e64883ad1a9d37265f7849b1b91377610d82192326024c3c5878d10b21ff41aa82fb17de2f54332942926722fe460595770e9e2ff26ecc321180e35f417d84db15e20b246e684b323a936ae10d8219232601746e48dab1a3236626e4cd1917e536ae17d83550ff622249578d691a331ab41d34971805618242ff85f70c0a55e45f08cf7026a25c41aa87fb0ffe222491e92af19d6014462888d3011e017468c48d383ba074467483ad19051a3e469868f196134661d38cee92e31a1435686a119da33cc02e865d094e4fda4b2d2bf01251bc65cf829b2b160b0414c86a119e51a3e4b888d30d1e0a6cac582b3056a0a643508bbc8d1f1a3c4698cd72af2097c3e887fd19ea086c10b8125182d1a3e4b883ff08220c6c26888d319ae55e42fb85ff0c121814450802b17c22e3433382b323761f340918d190d1e2f8c02d924e8d1f1b2c5f0866700560acc8dd918510f61f5491e87cd0f52092400980151b562ff435082cd17d61bc45f784550d1e1dc438792a28d1f1a3c3488c0f17e6467c9e98bf917a2078ca2946f197d62f841248013002a0ffc20680510ce62f541ce865906f21c3c4b28b1d0de21dc26d5c6870d6e12cc25384bb17de2fcc5fc805127f645545ea8bd90b0e365602c8d7983a24a2268cc3ff08220c6c10d82172b3e2ba24b8c97117b92f0610d82171bb925c62fb860909a2011c28383ff08220c6c4698cd70d9655e410d821712e22f04333825f0fa2222c3fe92af0dbe565467a8ddd185133d6194812b06a92f06023821b042e33ac26d8b2115e20ca4051811b183525c60238971178233aa4b8c29b008e0ad414e897109b635d448a8d049807136c578492f824a4632469c8d319ad2456350829891a717dc304821b0432464c28384d1009e011401583ff08220c6c48a892f17de2e345ea866511a62f8c14c86850d422ff4160957291a70a9c469492f85f624bc5e0c4db12e31bcc590492f85f62eb44978d0505321ab43508d691aea129c1608aee925f0c9c1538ae8922b013c022821b0432464c015829b04d6245417d892f175a317409a89711a0a0c9c349805b06aa1f6414149718536086c10c9193058a0b246a78d7503ba1a1c4b890f9257e46824b8c407081a129c25d8d691ae245543569181126316ac1dd492f85f6085426d8665255e2c8454f8b25111a0c9c8c3847108ea05e46298b95059212cc63649158536013c022821b0432464c0158bef171a2f5433288d317c60b245fe86872ae5234e10d8217064e1a4c02d82830fb61f8442c923d28522fe40928bd10a2e514c5f981d1091a2f62268c3ff08220c6c3048219080e17dc10d84d111a6093c12b919318e25664014850708be245449782fb2afe301c5f78bf317c655f41a0832717fa0b545c6849b12fd24be22f85f70c12141c2088215080e300c6ec8d791b2a24bc1a08d19064e261c0668918925f1a4401c829b058e0b245e08dc9026a126c02e958c922b334c1ff8411063617dc304821b0432234c8c98507049e00a4acc825709a2101cabf83411261234e26883ff08220c6c10c8407043624bcac0957912e256841a2834104a200a44698915180e55bc5fe876b0ece303c3a18c0a922b117426d8cbe91a755e410a891508ba300c67a8d790192135c46992651b5637240a6958305662f02ad0d5790432086cabd95a11262376467a83271a320944014864d24ca0a646e4829b2b0524c6abd821b042e049410c821b2b3a0944014845d12615686abd821b042e301cacfc329024a2f42abcd59f2af2300aac0c92f09a20ffc208831b0c12086420385f70436141c22e802904a20d0469f959d2af6567cac08c02ab3f0bdc17d8cf4ab3b567419483251a39567630485ff0bee181460e8327231934fe10d8217024924be26883ff08220c6c3048219080e17dc10d82171a7e2f9c6a18ce72b3a0bf4283845d005209441a08cfd2af60cac0928c2089a30ffc208831b0c1208642fb821b042e134469f8be72b32339c17e959d0a0a141c22e802904a2193c4978cfd2b3e0a6c8b8825f1a5e1f3434c806902460a0c190812502123082acfc25119fa250415186ff1a75567667382fd0432086c4b884db1a561174014864708fd56665f38d3f07fe104418d8609043217dc10d824f232631c401485071a56117c26d8d2f136a126424d8d3b05aa2e92ac9cd05064a30a2ac0cbe317a22f8419282f92af531c610c821b2b31134626883ff08220c6cac08609043217dc10d8c7105f20bec5f0824f232600a42838bef08be19145f982770536564caca8bf72b3712544da559385f6117c5f9821b04320be45f0919317de17dc304850717c610442039593067e2f4419286dd130d564e034869912c22e34019849b2793086c10b8125227a0c8409393c8ab23)))) (q (q (ReplayFast.packedGroup 6 0x1c040624a619a5e14346994a1b9a66143c61048018f9e023a26cc4d904bd03160628cb68faf04e426b8a1a8d1f032459a40c5818a334a268c05903a2023a062c4d107fe104418d868f018a2c9c60186050bee011c021857d0c12141c40082fb0fae136c59d8a6118d2377497a8c6094c3154c66547d78c0a17dc02380430afa0bec6ec8d710fae35b4aca8139166a2cec50d85cf014229823ebd2f51ad2561433382b50d16128c3eb5153816a04ac0684ddd8c1217dc23284970a0e2cd2601c0c517352c9e1ff84110636134434780c5173620040238cbf0bee182402385070086011417d84db164e300a6e4c6a72ad20a62601c4db0bee182428383ff081a4bd459a8c61093231b43a783a518052c9e97a8b35164e2c966618499199d28065008a9f8146286c09c8cc694032c9c02380450086280410a8a9f15e2561c82b8dc914c205cc0ba8b250e562cea6e4c0a1235a286a593c047008a010c3a78a01842a2a7c1ff85f7081a18141d28583164a05e459d4801805618242fb8b8d008e0114021850717de55e45f0880117fa280437f95950e9e2f545f785f70c0a2fe42be8553167528065ea8be117de0ffc2fb840d0c0a302c1d28583164d200633282b510d6461443d92f517e6126490c40c5818a2f720b6c05d0436085c092833d17c60a9c34c93c8818b1a3c268802b07fe104418d8135018a200402e816d0ede30e469f8321067a3454153869905064f243ed849b230a35d412f805319e51dbe02e865d0582129ca21416d80ba115c09a82fb005602d45008dc91aea014c0288cf318da0924159825f0f9a1f443ea876f0f2e48f4067816d011d372609a849b111d280632e82c1094e1a2c904480180564bd409a82fb1b220b04400878b0fb61fec1aa8321140201446308d3f185a4bf4a298d0903a2077464a8c79875a354a500c6090bee141c6b484db09662cd2400c65d0c1208642ff85f70c0a086c42c918504be33bc8c98d6909b612cc238470f9aea3414160805b0d1a4f2226cc7d5247a4682062c13505f61a3c268802b07fe104418d8609042a17dc206870f04ae092433382b327661f343ea923d140231e428284d908ae0174a25808f093612846b68db300a20e94632837f15322c94062816d0edd136630485f70a0a2804159866727661f5491e87d10f2e1f34124813505f6020401583ff08220c6c400808f09b20554a1f87671b39136601582151436279446884d92b2a0314028876f02da3192400c00700ae034426c880098f31bfc3474a018566199c9d987d10f2e04d417d802b14020344003944b0dfe04d417d808107fe104418d86090bee141450d8155287e1d3c59ecb3d1b1212dc6c64b3d894212946d14a018056280402884d9099a0acc33393b30faa48f48d2856f0dfe31946d181df2342514c2528801986250fc6c4470f8d1e04d417d84d100560ffc208831b0c1208642fb821b0e1e200414d8b3d2326013c13582d30a0e300c63c84db1a9e341462e81dd00b6023c3c4812324e61d0c6c24c79842a2a7c59285f70c0a31e40bc8b3b1b571d3c2be4c7998ba1d3c59a84b118d1300e2fb86090a0e0854302858314022c9454f8b3b0e3e05e463c4b3d81020b643a8876719f125c640e809290031c3c17d80810d1e0ffc208831b0c1217dc400958b0dfe14147e084d915e1200617d868f09a20ffc208831b0c1208642fb86050436464c02786750a0e20044b882750b062cf41538d0518a6348426d855716752cf65788a018dfe56524b8c2fb1a02353c1538c0290030bec1ff840707860af42258aec8e1f04d417d80810d1e0ffc208831b0e1e0af4400905714021bfc0aa48018d1e0b24400896f8436085c443c33d02492006347813505f6020437f88008e1f1c3c16482cd19d11c3e347869b05f613441ff841106360a6444386f50e1d223e26d9152910f0ffc208831b0bfe181467483ad075e320c67d875519e216fc2c981d907be298a400c3ff08220c6c30485f70a0a05547e084d914351c3e00a83ff081a013c33a946923c61c3c39283a08e1f103430283af25111a3e2688013002a0ffc208831b0c1217fc20385f7081a1814450868f068225c414d8dab05660b0415e88870e1e33dc6e688011ac5221e206860517c22ff45f588018cea1a841d792a28e1f17dc30484d10bfe18144508411080e1a3c1a08971053636ac15982c1057a377428383450056004c00a83ff063604d43878ccf1002136c9e98d6890030bec2ff8605143620046a78d69075a0ebc8aa87550b7d200617d92af111e20046e4470f8e1e35d433292af09b6126c3b8c88d230e11c2387c69108ae0bec36586a1167a33a46a786750cca4abc26d8659110e25bc3878770967b1a842068605075a0ebc59e867525471964944c2750e352cf62ff84850c0a17146758c8319f6136c2cd8b3c9bbb004c00a840d0c0a014c679928919d136ae4b88411080e1a3c1a085f70bfe182430288a109a2004c00a840d1b5637742328dd9056a0ac45de8ba925131a8433983af0cb21d4438d4ddd9b562e3417d8411080e1a3c1a28cd70436085c5d692af111e200408e8dc98642049c1ab4dab8822101c347834519ae36ac0a687072306331c2868cc29b57086c10b8411080e1a3c08e8344964f155c1bf8b2692e31044203868f068a0c8426883ff0636086c10b89711b92) (q (ReplayFast.packedGroup 6 0x257c614495ba2da0b041ff840d0cf24c14279805108f615bc1d2895b18a230444afc2f72816499467a495b8822101c8b68345026a00b416086b1042a256c17b8c1b016a015c1948965019a2d0c4af81732ae125964b28a8892bf03340b78981130a1dd24adc135005a0b045d08795230a32ac60d80b500ae0ca4067895b12be2c740b78774974304d4016878b0ff6134467a835518264fecace4b99858218242ff85f70c0a33bc6cc866328161a1c9b84b958c7632dc5c68bc5173e1a1c33182b526e2502a31dc1f1196e104410c84070436464cac78b8d178a2eb43438499095e2ec45dc916d17220d1431d829b05524f0c5d0463b84360864127845f0052013c5ca80b523262eb401c866108aa489c2469173179a2e642c3805f02be18ec35a5595819a284aac7c21b0432464c25d84b3094e35c46be8d6908be489c3b58d84a2db1044203821b042e04948b683a6aae31e2c04753458a2e30a26bccc751af2329a6f2c05700b230d48c08c1296fb4bd46b44965a2c20b72387d573192107c665b8b9b058207c4062821b042e25945a89571005a2df43878de50d160174a028fc10a1a143c67b8c1b2792049419e8ce49bcb0b0435886090bfe17dc3028cef288e4ffc02d805700b236646848c2d192a415c1d682e2910f35a4a028cea8e1f00b45a882c10d62182410c85f70436085c8c985011bca35a46b6850d0a1e35f461488870e1d37960168de52b1e36226f2c24f005a086410a821b25ce135c9818825136a2c4455c868b0f2600a413591a1009e2d740b98c6096fb2e6c0628cb703e22594ab8802d0582182410c82150bee181410d845f1bca368c9a28cf1049e464c0148d710a02013c97384d70afa31a44128ab916fa05d43c991a0a68b0b04a2393ff00b6015c6e08d1112de30d26f2c0c5196e07c45cd89652ae22d44aca8cb112ca031465b8b9b03e255c4acc8b512b2a117c16082190436093c8c98029009e37946be8c5d233a00b443d888110b248f48d084d1039e55ccad04de588be00b41608de510f6220442c923d2b464b9c8d084d1039e55cc64c4de5a5924bbc3428689268a3792acccb5105824cf4acc55a38432086c12791930052013c63292e718b9568610c821b190632648c992e71921566601691a125aa024c0e7805b00b255cc642896f1825565601682c105ee502ca2387d10faa015c02c87fd247a0d548d08321039e55cc69f8c12aae32d441608bf92b2a56645f080312ae248f444082c10d7555c6ab88093039e0164acf55998582565422f82190436093c33d919300522fbc015804f17aa5664ab884d1039e567eab98bd8ab331e2c91e885911024ce496492ef1816301c344868d0d9e303c5f1871523c5565610c821b17e65614345805d23262fbc9f9c0332b192d4609d813517ed25965cd8cb716a2259409a8bdc92cb031437e8cb7058218242ff85f70c0a2594ac293f319de4ffc6cc53f3805a0b0402e940501264fcc67b558597c22fcca02c05d2809259606286fd196e0b0410c821b232656145f78c0717e600cc964805d12c9561610d821923260b04aca8d7d1b321a2cac25595843608648c982c10d0e32fcac2c02d25de220491e9583812601746614b51996e2e6c16081f11996031437e8cb716a244f465b8411080e10341a295811412288cace86ad22aa46042d583bb07aa28c2ac0c12f026a2f425a8c2170822101c10d853522e21ab41a081252b3a2d42abfc15b227955e65d88bc50a1a2ed29d1c06922514d162d5915699570ad4a0541f1996e086410d81f119562e345d69193173e0ad4a05918510f6086c10c9193173e0ad435d4cab996e0b046558bef0d7604d401682c1110248f48d0809303c6076402d8d4f19220eb46824cab996e0b0410c82150436464c6558be10cc600c435d887b1102461491e82612ae20db40e781d903be2f645ea928b80a2487a655ccab026a086c10c919305824cf401691a10126078c0ec805b19d2320c1d68ce499570b049d1940a9793025c8d0813b17ed07c60f88cb68727017424441f197920b0499e8bc9058255e49a282c10066198440c8473238a152c65d81f1026a468404981cf0726016c10a8d212516314a1c9ccab03e308545ea8c0b0726067c0e781f1012a01645ec4cab842a46840e781d92afe0eb40cf8393195555fe1d68c48aafb086410a804f03392f26abc8661171a2ea401c957d05360ad41548b9f174255fc40c91c5172a504c5e4557f875e2f343448822aafb55f4344868d179a0ebc5d0557d8072198410c82150d7248bc43d8b9510b2461423991c528be152c5e48b9f0726013c0d155798cc2086410a82bf2afa1ae4917887b110221648c2923d2af22e345ca803928be11cc8e28b9f0a962f24027839b034555f615f93430d1a1a2c15f8219043621648c288190d76220491e9579171a2ec45d08b9528be09445cf804f08be00a2abcc03303c64684ab855778d9e478aabac2a319cd4f0643681d1278155ce10c82170b5a0732ab7c6610cc634ac0298ce6a8871a2435c53058cf24a8e279847ea50712ac9814d4780ba0adc94149cb9a6e117c697845d1a5617fc2fb86050ea21d2c6a3857b1a9616ec2a8858f13954a26155928383c60252904c21904364a0a8d6cc210a2e350a6eec5171841286e50d8d2e9bb317dc302930516f9300e32486ec964f) (ReplayFast.packedGroup 6 0x95c18a8aef166a11741ff841104ae0c5465b938316a2086410d83570052056c467435787fe104412b8315196e0acc016938316a251d410a805108f2286454e8b3702aa0d5c630817502f2025c3e7825a86af0acc016821b042e0174a2580930c661e2c8c2825b024a4f240bc828918a505c665b938303e251d43ba80c50c1217fc2fb860502e233bc2868b5c82e3030c0168cb727062d4406281f128ea1dd430482190bee086c8c9850102e20d5c14d82c91a12016c049878b0f121e540919153249e24ba1abcb11005a0a9c15e8d091aa61a8414c83ad27c20c8464a835718c105c69c1821b0432464c061802d196e2d440f894750eea01740b88829105e21643ca879322a6034c049809105360a9c15e81cf0a1a18d4237854b02ea55f44d946359afa18d461449b39572314c82b8c1082e3017430493830bee086c10c91930a02030c0168cb716a207c4a3a8775018a05c415e80930a1a1e2c3c687950ffa454c4d9892f859224ba4d9c609270617dc2808cb70436085c50592ab02a918d682b8d0482e300b40b8863513661434287892f8df6182420885ff080e17dc302821b042e0d0449749b3805a1a8414c83ad06421bec2868ab906ae329a378c50d1af918d602e802d0c6a0a9c68089b30f160244578881f0f2e1bc2578c1cf043608648c98d4f042e11c423786330a960e4cabe858718b207340e88c8c93671e54378d153184a415c2868d628c6b086c10c91931a9e093c10a809315e22a444a8878b00522164027826f08de31640bc8b0082e3017414d82c905a63404287869927923092061c02d196e4e0c06281f128ea1dd433782f305ee1bc43c5878910b246fc0b886350df626cc14d82d31aa6017406149b3843608648c98c71009e26cc2868d531ad2318413a93391b3926ce6be8ab91ac64ce413a8de08c6b18242ff85f70c0a33bc674805d0c6a0eb41d78c8310da33ea31ac05d2b1618d20b8c6f10f12048c3c58cb705ee00b49c180c503e251d43ba82bd136605c428680c316bb1bec67b463599ca143c34c93c91835030e286845710b20bcc0168609043208542ff85f70c0a086c8c985010df635f423886330c6a19a46f0850f12be463463a93c91a3a0b24061417190b20bdc1798609043208542fb821b19da464c2808d690df611542388d990c6a19a49278d9d1a12257c1648c6101872a440618170936732dc15e938316a207c4a3a87750c1208642fb821b00ba016c6848ced23260b24280943c8de332dc17b82f327062d440f894750eea1bc402e805b00b234246768c95059231c41d6804f1aa6318415e81dd012d1bc665b82f7005a4e0c5a881f128ea1dd40498091054e0af43788d0919da354c1d693e1192a074463046f1996e0af415382f70432086c286850f1366464c6728cf70de20cf460d49b3996e0bdc0f8938328ea1dd406286090bee140437d89b3157333dc6b193e118e926ce0ef816b042a2ae40ba86fb1bb237023bac609043208542fb821b17fa2ef46d38d91005a2d44250845700ba568c5ae82f719e6093c8c985011aea2ae44d989b5018600a40278c6d02e21e2c0498091054e0af40e88d151dae35720b8c8590eea05c42374b5d97fa2ef46d38d9116a2568c02e84a1005a182410c82150bee086cad28cf3049e464c2808d7515722cd44da8029009e09bc6368b5d02e605e4048881d08dd5696ad1805d094200b410d821705661434049944b1b9a1e2c319879522a630e49e48125067a3452ad1c05d094200b410c821b042e135c6ba919319e60acc17b80930f1a1ff428792ab18710d5e02c81d101221e343fe8356a8eb07c48c18cce930b12b4a3a898498d331a40f18c58ab4319bc20686050d9e19643a8874b0e35567e37d8c06ab33024c8ef924eab1f1bec062558180a23192ab8cc6503ba355a95cc05b2572493aaaecdaf095a35f2a3ad14b2611502e6868d0519ca135c17b8b34a7f70544501538383e22c9c66741ff84320854027838f03fe066a8dac2bd1ab93b5e1d68ca097733474684851718392eb61a08d3e974300b40198bee972b32fc24d8cc2971b19b4a254b7d85660af46744b43a36a034258ecb1d094a126c6b84b1d9ad212c46c64a89806200b45f049858566517a4afc04f2ab918ee8df8587072507c6062863b0dfa07c2124d2f5049212cc2538b7c84932ec424c8bac83e3031431d86cf03e232dc208821907fe086c4c0867923260c541248b8d173e2ed417b8037056a502c24f87d117621e5ca1f8b9122a61334376424987fe104410d821903e226048c983150c7632dc10b84bb058212e42538b511b462fdc76b8fc11b12092417b940b287e4ba43e687d502aa30c42d6923d11a227cc05a805719324e0ca29463b83e2086410d863b12be464c4c0c981096612e46b64981976a12ac5d6495f8c7607c465b821b042e257c5c68bc5173e2ed417b82b5281604e43e887fd19ea0d545c8832102b6046a4afc219043612ec16084b30972129c5a88d6d1b462fdc76b8daf1f82362422e82f728161f443ea87fd247a0d541938d0d04a24fec0148c9900a2256e2688c648c7707c465b80c508220ffc31d8315172a12ec25984a712b62fe45f08bef17e600c433c84f328ea11ec8b68bd50ade56045e88c0b00ae507c0e781d12b3d256e5cc8cd722da0b044c0895b19e2257c61a498199d6))) (q (ReplayFast.packedGroup 6 0xc54505845f0052010c05180a5073a1ffc3eb84ab04b631744f289d502e628523ebcd7519e60bdc3eb4a0b941635d46798d9109ae00e417b866d23761254578d14b08e1282e30485ff0bee18144728a0b25ce4c0c412868b0efe32ac6774a0b9ad233ac3458a01a6e632aa31ac0c301a609444b58a0115e218d4472c49f095635a231acaf101a6233c37780c304a225ac13e88e51ad2143c31a48e5843608640698251141600a465b88cf20ae2f7409c86090bee030c4b5850109ae055c4724a0b95e232dc50080c501a6030c128896b119e1bec82b8bdd08220ffc022831514164b9c412877f1956306c2878cec95e3034c6e488ce9417011412d8b5d15dd280606280d30c1217dc061825112d6140446786fb20ae32dc5ee841104320ffc10d8d7509ae282c22f8029008a010c18a8cf318da0bdc5008b35095236ea505cc390a1e3642467c0c301a609444b58cb7043208545058af905360b2c1638b8d119e2f845fe8c0717de2fac01f866309564b2443d8859230a11cc13091b30a960db45ea80430345233e65b80c301a609444b58a0b15f20a6c1638b8d22c2233c578816c919f182465b80c301a617dc128896b0a02282c57c83ff08220b1c18a829b171a45844674b8d97ee35b46d78da71f82517c343866126e12be666380c301a6094410c821b15f20114014845f13652be665b80c301a6282c57c825112d610441ff831522c218242fb8501119d2d766ba82b519d5233e46786f109ae2cd424a84ab1b211bc63788d6895f30bcc5a88af915d52d460228c70966f2ff417b8cf295f32be48b0816c95f312144678af185ee143467b4aeb97ee0bdc7e0425b84b62fba55cc73d0775282e208840701a61a8406182cf05320d148e889b3998e330c4c2c50d19ad25760bb9542900305d4626435799620ac465d40d381a61dd40698357287e330a0b6c6090bfe17dc3028bf305ee33ba069c35702da331c0618cb7018a2004069959d0df61e4401b82f7125e32ac3e887d50f2e461c4ae92e72b25257633c804708fe13348a98c2d008e1fea497cc39064a34523c8cce5064a306a069ccb71002101c208833f06ae0ffc0b6831501a6193c4ae82f722e233b2069ccc7196e200409c840708220cfc1ab83ff02da0c540618219043625ac49780d300521e44ac3896305ee33ac2558cf292c7284c0518ae88f2318242ff85f70c0a1e448c1896292d7086410d845d008e00a2497ccc7196e200409c840708220cfc1ab83ff02da0c540618609043208542fb821b0a02034c014896b125d258e4b18d0892d7561c30485ff0bee18148c1940b12c70a74677492f8ffe028c57b4801880e104419f835702da331c0618cb717e62f8c5e88be1053a04cc19287910ff748248b847918c1217dc02385010f2228942928a228f23028c57b852515f10d5e1ab8cc70a1e305a237c50f18350d5e1ab83ff082205b418a8cc7018632dc06286090bee11bc3ba958f0f2214043fd849f092a35d23fdd587027208543fd87ff01464edc65f47ff947627ac0668a188ff7086410d87fb00511e4610c821b008e00a43c887fb92d60bdc658479187fe103424f849d29c233cc6dd856f0ae20bdc6e88c6d074a0dfc4b147758822101c5d6446f890a2f8c5f0846f17fa1bec467446f853a1a64034821b042e127ca228879024649a4141435787fe17fc20385f7089e18b44d8425b85ee33aa0f8c68b093e4c0a0b6ccc7043608648c986090bee140412780c3008a00a40698bdd0436086412780450052464c65f84d72b35034e22f8cc281871044203821b042e4e0ca3a80c31b12034c6d7816d0682049428b8c3082db4e0c0618bb528ea362402e8985196e2d445fb81f10eea104410c83ff043609440b6825b062a3f0417b846f059a355c3c88357005211746b6849b17190d5e02e835700a2126c6b647919aae3194ab88801284511be7e082f71b1205b412882190bfe181410d8943005211bc1d683af0b8a32646db859b15e511be7e082f71b1201741ff840d1aae0d5c59e874f1b660e7c1bd8aea86af0bdc049944b0f1619b48c28d6d2846560212dccb7270607c4a3a87750d42034c208840705920a64abf834482db017410c821b05660af47e08d5723264f841d683af1ada319464c8db709364f02061c92f130a030c65b81f1270651d43ba80c50a4a096c1ab84d717e605b4467425b818624bc4c28525196e4e0c5a881f128ea1dd40628609082208642ff84070bee181410d821708ba464c37d88cf0f2233bc6cc82b305ee11bc28887fb0ffe30b43ca9185247a049412d809317920d040038251019e00a40b9805118c11e4630485ff0bee181410d821700ba14342878cf7231a0acc17b812501260c843c848cf919e2fca4c2c21904362a248c98ba08187030c497d4751762034c2868bc481a732dc06281f1270651d437d87748187031465b81f1270651d43ba8609043217fc2fb860504362d4406184a1095a2cf45f98d69254a464c6308cef05660bdc069846f0df63662237c21b042e33d41aa92691859034e01687fb0ffe1e548c2923d01a2034c12d800702e6023a061ccb7270607c4a3a8775018611bc5f948cf8a1a301a0b6c50f02da2f42237c0c502e31434acf40c3996e07c49c194750eea03140168171130a030c1abcd690df61bc2061c0c3196e05c415983ff0822) (q (ReplayFast.packedGroup 6 0x369a5bec82706ae260c14d89cb1532030c03a8d2f1842145c2878d43164b1bf469949cb939634ec15d8ce693970b041598cf286af0d5c5cd48a5914a0b0c1608d26914b46d469d48278df60d5c5cd8827114a350c15e8d62914b0d5c14d89cb15322e6c41380c3114a01f45be80750a2e2c925becd2f057a354a592cc25057a3082413c74b16fa0d5c14d89cb15322e6c061807900f601cc4528827164a2e0428b8d2f054e34225c0cc21054e30725becb7d081a101c35083c096fb272c14d8a99018600349c9866f04f20074127840d0c0a2e041c88b7c9703101c20683ba914b2e044528cfc97030a9c1558d2696fb1c6ca7b4a9980962a624e5c35713962e945cf835705622ea43a58bcd0df61dac5e249cb86ae47642ff86051396339c5be83ad19061d543a585bf19e233ec2c98cf10bfe17dc3808fc10c4e12dc5c049cb856e0acc69383af1396350c3b58d4a93971a8412895a10eaa272a8ecd58b19fa339c1508ba4976b2b045da498780a2261a0a9c04902a51df63be92b0997725046774b5183de02a254cc67b062209da2e2ca111532145c6d74357997632cc03785c5053632dc0618b5106ad32ee2e28cbb054a32da2e2c3df0b89474627b91f6a2c344f4653c149018517162e2916100d601bc038806d190a32246098c950552329a8b0c29b01863b5e02080ae96a30c445a84ca79942209c28b8ca68b8b17146ecc00d0082030a4f8c06b22c117166ec89f1053602bc0d385ff0c0a01ac03780711dae209c3a585c5259a458414e8d0d153230728b0cd331532308276bd5871a7655d467e4dd993e20a6c33d827706220a6c6ec4de1818601ac0388a1a9bb310441ff94b3016127c66ec814f018601bc38089f09bb30a6c05847a78cd60dfc3d34dc98eaa0e826e0cdb325a936de153832503ae514c6d9d1df04fd357602684f523ed355e20883ff042a086c07b80fb00960c5a69fc14f008202b2680c2190436094403e802899d319b401f8c9da3b246ea646c2c303ae025a638c2a1012531661c7857e97c317742454bc9854212e434694029783143c6614bb180ee34fa5d6c00d02492e3632e82af0d6d2d764c0958d1ad92c9e6998daf249e3432592cd43054e347257cc15b02412bc669d84a71a5d2bae25984bb1ae12b1657b810915892b0654c8a10953f01f49e14a998a2228562878d98942318242ff85f70c0a30c48c6850d1859282e2e681ab193927c665b8ccf055232ca4c3c219042a496a4c1c98319fa0b0468a4983854e0abc69d497f81a628442ff85f70c59258e10b89f10c1210442ff84070bee18141a28a0302123084618918d2b3a143403e8c2c92c356145fe4945a4ca0d5248bc1091581229615e8d00904f006c00e869b2b411f6619392ad249d002e005817a87c31294452437983b2164441340d3818632dc5ee812b026a305c0358b9a818b01a414240c3818a1f6437580c50186034c31a83790432101c10d8917049e19ec02282d504f600a422f83e113ca267248bc0c50186034c31a8cbf196e030c06980c50c6a0de414d87d917ba133401c8cb105ee517c3e8879722a6245a48cc03f0cda2bc4a2f491792c2305a3ecc0d3018a0ffc20880c30fb2011418a86fd0c6a0de414d8cb7080e2f7466b8919068a0d048b682cf13ca245a48cc04519620bdc5e08c1702560ca44b14917999e2f7465893ff19ad233e48b88cf093212bc6c649179ad235d42518d70919f233c6c847d9818a034c3808bdd0436086448b802908be031406180d30c6a0de465b83ff080e1f6437e891905960b1c225896904b605b417b8cf3093226724a0ccf70a2e306a48cc411042a101c1a08bc12b3a2464abd80cd130d1f665ee821b0432245c014845f018a030c069863506f20a6c65b841107fe101c1798315058e25043ec8d690dfa0d046be8bc12689250637e845f1b22104420383411b9a2f0428b8c388fb3117c20884070dfa0d045e0959d12fe12646848c2d1b324bf43ec8cf4922f031406180d30c6a32dc20883ff042a101c1278251062a1bf4380834117825674abd897d122e260c12d80cd17fa301c24c84af0ed62fcc5fc92f3181d18d633c804725450de631a837901a6030c65b841107fe282c1278251062a561c4a0825b142a0bdc4b0825117c6101cab18bd1064a251250ac64f049e45c454c894c941728541ff84110186282c02283150c6a0de465b8a9f17ba32fc17b8cab0fa21ff45778b2525ea45b466b8cf5182d2a7e0228cb0942b030c50580450c6a32dc15a8cb0941718d465b821b043200a4505864501860ad415f8a15015d2a6624c8cec942b32c465d83d104f1282e22f8379129e27965928cbe919f125c6dd4635999e0de659380d3818a233c31a80d30df6369a069c0c301a609444b586351ada32dc062821904360de44f2867b008a09e4014845f1b1212644a782bf07a6355a4f2c63517ee32dc06988cf06f2415c618812b0d4e0a641908fc113ab0ad465587d10ffa0d621bcc0c301a609444b586351ada19845fb86090bee140465b841104320ffc10d829b05960b1c6ab831515d63f04a2b918510f60de4014845f1b121f5e24c924286f33f046ab83ff042a103402180a318ca0e7454f83791532032450a46358c1217dc06180d304a225ac2808cb7082208641ff8215081a086c5ee81390c6a0a6c16782cb058e) (ReplayFast.packedGroup 6 0x1740608357041e00cc964887b10f221648df85138912144c9f8486f86ae334c10a8d991b1213dc8e88d5d01f600ac0258d6905e633b4964918b10d5096e0ff8357042a096c12889cb13063664343886f2592198443d888110b248f42398093012e152c02c81cf192a0eb46a981dd24ce3182437c35719a6086410d8d6908ba0134014886f00aa500a4c1c0c106ae334c10782150436017434580930f161e2491e8859230a46fc440848915de2e645e68d7d130613f44358bd185e603f25e6c68b0cc24eec57c847097331a2c0608357041e01340258d7d19ee19849ea93bb15f3130c9f34aef86ae334c28b850d25925014577804d0096221a577ca8f042a086c4b080f701fa052c574c3111f812a3e27b84fd1ad9272e128835719a6086410a821b005600cc018898310de145c4b0807500521174443831101fa13dc2868d6c90df182410a85ff0bee181410d8cef10de35a24c1c215043635f44378cf692c3085410d8c2910de306a48bc02b122d0a4e0a5913c84b707fc20884070682096c6978d430a2e0a4c6104917806600c46958ce710df13f4378c31101f90a4e10b8a610296048212dc25b03fe335c02d835719a6085410d924f22521f643f0866105e648f4049802b01fa13dc27e86f11ad9096e0ff835719a6085410d8d091a3a50146728311009603f427b850d1a1907fe1ab8cd30186034c006805503fe096c03a829310de245c5f18d091a3a00b428680931a1a48f4440930518d9245e1ab80c304b601d41498cd303fe21bc48b807300aa034c3468961005a2f9c5f98bd9179a301c9d191330cbe2fac3a38c0a92c3030c02a83570d1a034ca178092922f030c02a80d31a762ff468a8dcd005a5662437c0c3001a245c43789831b2121be2538b988527334c36780c304b601cc03a81ff00aa003406983570dfa21bc4b0829315f20c84574835701a6030c02a81ff04b601d4039829313962ff45f18bcd0d164b4c38a8123181621e499d49cb818601540698357005a024c3c481230186096c03a8055199e4b4c65949618186096c03a81ff00360074069808106ae334c10a86e70cb219ec374891705ba25845478aef019a2c42437ccd30dfa0d5c351886f1b222fcc6848c951b1200b425c89ca90df0d5c6698bcd005a2f444c18d15194221bc6ea4bd1894e501a5e6cbfd17b22f8c60784a710dd2be612d8cd30dfa020410b8af8852736445f98d89005a12e4a03425b83fe096c1498d91185a0d5c5f98cd317324b5491e888106ae1aea5cfd11d14120a2c5114b99897236242598b7d1ad10a4e1498cd3173200b45e885170a1e301c37e8bf69733030c253805501a60d5ca034b81899a2bc6330847095131a64442429398722e04669425b83fe030c02a80d306ae334c20884071512245c049878b230a0a4c12d846f852a0cfa149cd911a5e05b44358cec84b7096c0698357052611bca02894088df0d5c66986fd280a11bc7e042938186020416e829300f2034c02a83571512334c0ff891701261e248df878b230a006c69d8cf317fa30e4650945f2896145c4368d750cd637346ea933f1ba1245e061800d15e2245c574c4a713072f342508da6922f36445f984b91b121bf45cc425ba3ce07fc061800d01020d5c669821704b6260c59b8b9f179a05b4616891715d12f36253849b260a35d25cfc35701a607fc4c186090bfe02042fb860527f632ec59b91e701860154069821712c2511c17b891718712cde8d68d2e930702044c1497f8dfa334a12dc35712fd07fe061808106ae01f403b81ff05ba25fc04080c300fa07fc16e840700ee104419f8055001a0d5c66986fd260a096c68a8ce519fa2f8c59b8d0484b7030c02a825b1a86373467b8c071afa2cde259944684b72a248f380c300aa034c5cf87e1247a024c5e6832b15d22f1412d84b3166d2f1669d84b31a552e7e349924f0506258e1958c2083ff030c03b807d00f60154069808106ae334c4b182e1173e1bf45be81ff1a8634ac67e8c211a762f9c25993ca83ff0d5c0ff8bc5188230e460e933518512f165e28789247a048c4408c6d11224f6c6e64c6d9a2a34749648d0483ff0d5c6698b7d17422f3463684b315d6341464881ff112231743f0923d09a131b65d08ca11a2a24bc6ba84b118d92f3661c84b318512e7e04080c300fa258c170807700f6015400680d3173e2f346418c39097230c2641c08106ae334c64184b9130212ec64c8bf71a1a53846d1802d064a15c49938c650f121342641cbfd194234544978da7005a12dc636d3271b761e240ff84d118d92f3603b807d00aa0d5c5e68bfd187234544978dc0984b30c46868bc5064a36ca5e6c07700f601f402a8357179a30746098bd1005a272e4e58092979b01f41ab8bc50f12048c97e8cb2978b4b545ee4b9f818601dc03e807b06ae33f46108d3b17ce322469984b925aa272e3c48123246d258e061807701a602041ab8b9f1a762f140aa89cb12c52f165f380c300ee308403e8cfd00aa02041ab8cd3178a4f2c4e58d42978b12cc5be8d2a973f030c2038077082201f419f80d301020d5c4e5959d27f52df627991889397030c03b898386ae334c37e897f82aa25fa413cd0d064a30c21abccd30536209c1ab898313962a64061807d0536209c1ab89cb1532030c4c1807516fa0b0461c8d911703145c2878dcd0dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x49c1798311012633a467387911305224669988911a190a4e3bf86bd19a60a4c4b1c6fd1a1a016c4b183570d1a25fc9e48891986204bcac8889092c72c9466942938efe198423286bd04b6117c0ff808106ae10442038341052633f46998d4300b62d7402582dd22da258c57b4b5d99a613dc1ab8219042a086c8e8802901fa049c12782f319d2339a149c8d32b3a0a4c02b898315df04bc04949838f1248f4091888125a631b2149cc1d0526245e02d912891a70204080913d0526049c0a586871a1a016c5ae477f8d7a096c22f81ff00fa34040248917024e32dc097877f227a30423bfc96f024e117c680804b0d5a01f43308357025e0a4c3bf868710f622049809185247a154c4698095227a37924b7c07d25e925860978c30922f07fc12d845f1a02012c02486610d7a0d5c6698aef122e319496486fd18e9245e1ab825b08be34040ff804900961984577807d0d7a02046698215122e1e2c3c48859230a1ea45cc881912c225bc4bf8fc110d60bcca0b496180fa117c680804b00920204208840712c20d1454f82e3075a1ab46f2807d259235e42c3915492c304043bf491788be3404024804b0cc22bbc356807d0126025c02b81df1bca25bc3bfd2c9052718242ff85f70c0a46341498dae8d7b096c0ff83570d7a1dfc006804d0092012c48b8961130625bc53086610d762bbe006887b110221648c2923d08e6024c04b8059039e234c62483ad2ae631a2469caef11a529866758c5d0cc635f434386b710f622048c2923d236613448cf4983801a01344b0804b0092117c1ab8cd314c233ac62e8c290cc6015c049878b247a461444082610d6e0dfc34486871b0236144c18d7c94c300344b0804b0092148c22f808106ae334c10a8bc9236e13340ac80fb05e62f343c5923d230a220443592c925de3144344933914c12f360498057182d2f2641288590f2621ec04992ef00ae01643448c13076a3112577c17704c1298667b8cfb19f2260e36787150cee478a4b0c217024e04ec09891f51841245e3bf800d122e049c09d813122d5245e0ff877f0092003435e825b06ae245c049809700b601640e78c53190a55cc0ef8d10922f07fc3bf804b0092013400986bd04b60d5c91e8881122e258402d8bc892c348f4440878b10b2117c1ab8cd31a0a31b462986cf0d4a4ce49778d210d1219dc69287150cb1245e6758ce5110f1984a1a477f8d7a096c22f81ff06ae334c10c821b1a021dfc26684fd122e221c53080930f161e2442c8123130646dc6758d05049e2244014807712c1298610c821b00aa016c014824f19c9221e0ff86bd0efe245c12d845f1a020d5c5308886922f334c10a821b024e04ec07a89172296260a530ccd309fa13341ab878b247a216444091b7288a34123bfc25b08be340435e81ff06ae085410d80fd23ee0bcc093877f10d61f5491e8887812621be02d8cb28eff47dc0938cd30436085407e831108be34041ab8ce719ca016c34680930f1248f4091888111224b4c977877e8d7b096c22f81ff01020d5c6698215043600ac0198031005e21bc680813b0a2613f407e82f30622339435e91d50eff25841908bb08a2733ac62e867b15320c4413d838f05c1096e0ff8cd304b6144c3bf802b006600c444389cb89fa32fa443c215043603f418884fb19d51dfe1ab8cd3042a086c44389cb14c2049c07b91d101ea2e641798311104a1dfc7e04a619396221c1ab8cd314c20174049878b10b22bbc5ccc4cd15e22a3a577c35700ba024c3c5918519a6085410d80fd05e60c4443586fd1f8129861ab8cd3042a086c6c484f723a2052c07e8c2d05e60c4402b8ced01261f3c43549cb910e0d5c09d89cb0f16560a4e5c13b01820d5c6698609042a17fc2fb8605043621648c28a61197e46dc26680fd05e60c4443589cb19dd298627d8cd2910f334c1ab800d009a01240258aef110e13340728a6110b22bc46b48a8f19d604eca024aef80960124006835705e6038c530918510d632c2530ca610432085c3c588290126025409781cf19861a2c2448587227a073460881d11825298610d821700ba016c02b8d09185a0cf408d48878096012402680c106ae085407d8127110e1e2c049805d00b601646b48c6119da342464a866128a231e2443c357110e21641ab8661139631846769451267220646a98d9d0ea636324e5c357041e017434580930f1248f48df8881179a1222289c35719a6085410d8d2f00ba144c43780930f1648f442c91851102245c4c180fd2ade48624c1c4cd09ee13f469991b71a55245e1ab8cd305e60c444358ce690df085410d89168a27017466982150436049c289802b006603dc27e8d2a8a27049c1ab8cd3042a086c28980f723a203d426684fd1a660bcc1888d2b236e339c412877f8efe21aa289c1270d1603041ab820f042a0134025956f1a56339c28980fb05e621ac3e687d5237e461c24484710986149c9f84513809a34ac345835719a613dc699856d25dd096e0ff8cd304b6049c4378d2f1a8601744c1802b0a25260e6a191d114c1144e34580c106ae334c1078215009a012c6958ce70a1a34cc27b80fb05e621ac3e687d5237e461c289486f824e334c30485ff0bee1814097813b10de260c8c68daf23a2003489e49838d160d5c669821513062a3c8fb80fb0056013402582f319d6198c9c549838d16) (q (ReplayFast.packedGroup 6 0x1044035833f00da01546ec8cd3042a086c10b895b158a250404e80d3026613ec07a80f7110a35b417984cd1f821984437495b88ae0d5c6698499093e35b46868c990cf2471c27d824b25fa15c45fb87db262631924a0cac5013a4474511470f80d6286a0b8cdd9112205c46698411080e18d435e870f018601bc035833f12b6250465b495b80d6305a4a0c06f13ca32cc9cc8325013a288a448c171199d221610a821b062203d2437c03f1121209e99c837f271d1ea64138d328eff05bc5cd477581a610441ff8a1314060b5418a46bd829e4742304c03f0cda46ea2e2cd2f1a8601ac6ee41718d7e334c37d870102de05c406186090b8a083c02095788c131dd459b87750822101c1a080c304320ffc10d95792b3a0104227897912f600a22e2d579018610442038149059e0d1414c417199a61bec380816f06ae00340b8820f0b8a01bc03a8bb48b8b17144f88ba48b8b104420383412af201acace83ff080e02742278af4841f085410d80f503ff1bac07b417199a61bec20386090e0205bc20885f701a62e6c035806f067e05c46f085012b3a476c5118a250efe14946d741718036003400e840d0c0a4914947886f0dcd05be669840d0c0a05bc0ff8171041e1ea42e282510d421c0435e845d251e5384373856f10df1d2438d45c599a605bc37d8cd303fe05c410785c50f532c749828b3c8b8b334c0ff8171041e17142088407068232dc0b7808106ae25fc35e84fb254a030c06980550efe0554039886f0fc248f43d4802d005e2f52437d24f164e128468447a98f52128463084d119291ea64ad8c988eff085c0908ac11422145c6c4470f824e474406945c59b32126c2508d7d260a36ba107c1ff02de17fc302845f0d3e340410780c300f6122c2e285bf080e10343a583b68b8b101c20685ab0781083e0b793d319a605bc37d817119a613ec4bf955d198e12b42888c2882e3334c0b7870102e2330c1078cb703fe05bc1ab8cd308be340493e877f0b8a44f4093886f197e117c680821b043200a4127870f042a00cc049878b0f1a21643fe93c9176218cc1908471099a03f417983548e1f1c3c68245c588be07fc68085c500b6015c60e45c588be07fc6808cb7043608643bf8029049e083c0b78cd324fa0d5c37d85c48e1f085410d8ce50e1e2214674477f841e05bc669927d08be07fc6808cb706ae085410d805500f601dc4b086fb2b3a171454c831105a603f4266877f0066024c3c5878910b2048c2388b270c660a0c60e85111a391dfe6488d051afa353c34991328b8b25843bf85c51ada2c9c01995908eff085410d8cf71afa00c4674809305e61e2c07e885927ad171610a821b0b8a0bcc07e84cd0e1e493c3f0923d012614440198c288e1f3394682803112e24f522e2c7d919ca33a4682420f82e232dc0ff83570186083c2e246f1881a101c1db45c580aa00746c48d0100ee3092107c0c3003a034c65b81ff19a605bc0408411080e083c6808077067e055451186fb2b39083e061805501a605c465b816f06ae334c5f9802d01261e2409186fb00aa36649278d0900ea2b020b8c1ff02de334c107802d0b8a1bc40b88bf68de3083c0188cb119a607fc1078033042a086c18889cb01f917160188033042a086c9828ba119d613dc378420f80ba07fc1ab8cd3042a086c4b1877f041e4c1427b91d1029603f409382f30622250467487a8841f1dfc4b18485196e07fc0b783570e1e171466988d304a2030410c821b042e01d48fa8029024e11744c2805d06ae024c3c491bf0f1621641078daf1ada3f0434893d50cda2be424448d385922a62387c05d0822101c10b83410e1e048409380930f12048c469470f890a2844560870f1a19258609d896092cb00748f7496380ba0d5c06980930f12048c0618cb702de020466986fb12fe258c24280d30186085c0aa8965173e28424bfccd30e0205ba4b2c48517725674a26496380ea234e66b924f19652246238914b237522162668bd08f534d146be479184b6077491f87d483ff334c0b781ff0efe1c044d9477f82de1bec669470f80b609f409780930f12048c9278a15164d1af635e849b095a362235ecd69094235b2289c1df22fd096e33693b0849309244ec817513d109260bc817713a107fe006918302df02041ab8cd30822085420381ff04b613ec5e28ccf094e12e4259898115d62a3c6b48513001a00ac024804b049231746758d7d22da0d143318c2900ae04bc19489650d7a023c95c878b0f1234148c287a90d5a455413091810b0e05bc0d68c908d7b073c0e8870e8a27117c1ab8cd3042a086c68091d101fa34140a582f306221a346148ceb110a00c4439886a8527093c025802884b7333c0ff808119a6085410d825b08be1af4149802b006600c40178d01151e144c07e889115d10a4e35e825b03fe334c149877f0f22258c669845f1a02013437e8d6c8f2307fc12d86bd05261dfc22f83570f2234040268049009634ac5308127025e44f4614479183fe096c35e82930efe0d5c669821904361e448c988911f8236bc6998d0d0cc6245a3c8cd0511a6016c6958c29025e1e4404948918cf2227a3c8cd2b2b3a260a3bfccd3151e0d5c006805500fa01dc8fb8891024e4c140498d05286230a2149c6bd04b607fc1ab8cd3042a086c232877f0526003402a8077112213dc37e91d101fa) (ReplayFast.packedGroup 6 0x31e26d1c72b03260e8a6cec7310dde1db26ccc72904da0e8a6c8c6eb0631363693b88e49b0b031c7604d81a4ee32ca6bec26b073935e6026857c9aeb0a241dc4d6d8d921c2a6b4c5f10c02141a6b1c6c90e09354e2f794e69a9f22d43de88e49a971d9417584169a8f10b41388d438e520e7a69dc1b524bd34de03580ac9a6710b420b839d04de47ca3dbc7b70f8d34be29490fe9a5714a4243851a9a4f1b2413282da9a4b4da45ba4d2184320d8c8904cf3823233ca68ed4811961345616d806f05c534460818437047134363f487ba9a1309bc8fc4d05a40200348ff4d0180f20a6267ec183032a00a2658c6dd196133ee29d896299f31f042294cf788160ff42088cd699e7045c0144cf182fe00a21b2c3650e351df63be8b2699df0e7c1d0804f04ed33b6394875899d710b4890913106ca1962674c453086e544a40bc34d05ca108c36e80cb18da1fac40b8ca699cf060c0144ce5a0263f041518fd0999f43f4667822e99af44c49aa8416999f012407c4ccb845e43f402491fe998f02ec900912a99870d9420b4cbf820608e263acc75074932ee20b913105d61962659c10504710e1e1c38416941718545054cb18196329e293950098db1b746364ca185d64f3a64cc43101e60c6a64ac445082d324617586d699131f2c4b14aeb885e2baa642c60109fd320e0c9858098f319646288297077131d6205831c98a31cdc6284c6d81960c12634c26d05b5319640b87ea98c305aca744c5d86c24d72629cc390e09314639d8658989310bc87e4c45885a09c4620c2e7062d30e637a86f70cb130d639e875e98630acca254c2d936653c2614c03b283d221624c88848f5312ec3d445138962144a612c2a72571308602d8db6971b1a345c64c1d842a558260dc05b2511304e2528d4689b300dc26c4c11856a511a607c2a92399302e34593ba980f0b249e24bf78956473a5f9c05b22652fae007921c833318540cc4be78cbe510a1abc66b06ad257620f895c97c714f4a964bd982265502268c02f09a1223e095888e97ab10bca624bd1883a52925e6c02d23412f2621694c28a1312ec2844bc58076508a5e0c2bb28092ee601b9308976b00f49c6435f80c24cca126c24d06bd21760e9885c97631084ab64ba1884a08925cfc0711a7d2e6601f93d496bb01a4a264b3d80f655ca13ac67f04e92cde2589274964f00f499c4b258d4a503258ec06d28b92bee211950895f310c4a3c4aeb8c2a5282574c2a925f92b1622f922690db019c4364ac1888249aa434c21510d1210610b884089f319ec27c4a8f88be3402530c05326f928fe16a945a9437014c90a4a1588820fca509c61d0bc618aa508d18909f60c52505d0fd045e02dc8ae49f982ea27d6212822293e30a2490749e982d6087a4f2c7370e761b9a4ecc60f0a5e189a0ccc19913af1cac2bf49d18862535a4e5c28b05b60b6437d806b068526ce073951a851b0a3437b913a930b03a4a9a48cf8d92233a4c1cbfb17f2182a0d2c1a5046d260620283f9062d25fe11c94610289002e05a8035001525f60d5823692f3110ca364963898617b24b0c72b29b1256e0db8445076d250655880c916d124be30b822e91cb032411248cf81ce10c413283e722560b8c205809d01460e740c191f289f3012c188827a89d713ac27c860a912319dcabb4885806619848d1868b0cc24864019887b10f221648df84730b960e4a437c4450485209e02d92d28f53198441192748eeb21648c292f08d7b01bc16792b28c0b00fc33684728b8b14cc99142938432086c149435786fe0982107c00d22e105c6972828282df1984257912882db05bc5cd816d02e201ac653417182e2334c10786bd00e217146698171041e1af403883571b1a30d46b886350a1e368a1abccd302e205b410786bd00de0274036807106ae18d43ba43578bfe18140b885bd080e104419f8357104e36243d48c990b222bea413ccd3093a12d46168d910df614446cc46bd9bb2030c90486bd09f645c43fdc7fb1b1a36242548d688ff71fec6b8849d1ad91fee24b84951b451dd665f85c59996125c661420f82da37640b8835719a6086410d820f01861af460b8cc70b8a00a422f8bc08b8b32dc60b840704a2558c4be83251965083e20885ff080e181410b807100de01b404e809b067e16f457b93370ff632220b6c17106ae334c20885ff080e181410780c301a601c4037806b00da0cfc2de816d0b8a209c69d8d2f191234dc3ba8591147d209e1ab8171041e030c069840700de1044035833f0b8a05b403885ff0c0a01b42de8cd3042e24bc3ba87fb1412027c4fc47fb990a0c946094775919e18d43d4849f096a36322e2c0710bfe181403685bd042e288c5018a2913ea027c50589d682db083c06180710bfe18140b8806d0b7a101c037841100d60cfc069835719a61bec2e2959d02da0b5450145c580e217120b6c0c300e201ac203806f08220cfc069959d0eea288c514848702d9083e6698dd9041d1dfe336803f104d05c63bf817100e237643fd470f815602b410082da82e305bc5cd81710e1e330c663850f22c2305a387c1711bb222441ab8cd308220ffc203840d042e01bc035833f0e1e21bc6848d89185a4bf419281330fba25043fe88e506aa19e492291c709f60bcc0b6857104ee09ec16883a090df01ac60b8357112205c4387840700de))) (q (ReplayFast.packedGroup 6 0x6728dcc3a1009e0e7a6c2c345068201d48fa4bd5802e003407c4ba58046005407a4869887608da3fbc43b047102ee1e980ba834b184c28386010b0502ee3fb8361034a111c10b80bb085e475c6c28ba5242a490c53b8869243a2c3c14491b9077102ee3fb9243034a361455b954f0f7620fc6588b75135a26c45d28361088e02ec5ea8289077246e44f282ef0dea4f3a6c2d24301762cca5d2c36124861fdc0d280bb222e554c0db85ef020227c4599911f24122c3c5d28ab690d326c44d6886916e935f6892804507392f5653b8d7d161d06961e98bd51b0a06928dcc9ad13621b246348c509b0b1fdc144836113e2049c36482db05c209ac8dc41a5a8e61fdc22183610176361457387f706c2110c217821523ae2bac05d843b08860d8453b89ad136247ac5bc839f19de19d467687610e621cf42e381a516f536165738b3314ee10ec55b954f0f6a1f044be823716f62ae60d38ab89afb021c90481271c5e35f46c28ab697ab51cc57389ad13621fdc221836124b62adc10a842f17aa475c8f5525b887602ec5998d819b02553a921c7f7084e47c291fcbcb0ece2f0a913c2ed01ba4c2a90ec0cb1962149c42187a32aad486e2e68b7aa41348245995215838a53ea904c351161d347668e8afaa3df094c1288340a24b0e746928276974b031c5d29124a3d70d84394872518f1475e3b291d6a3cf148c38351db838a06fc0144cc38ec6330a3fbc3d30fed46463099190a24338ec71682a31c553746006811e9afb36cc020801701e9339e21781951af90cb611d832d034e09f41db41a58a7606ac0d24beb8f8a07a63d781e890d32bac21782150c2e4da44348beb19ce31226e0c4451b8136ee6929427073934961ce867f07412a1e34686b48fef34948ed8a87087202ec0598aa7024e2ccc1728107221e1fdc3988b750eb24da436491211ba134968ed80bb01662a9c599871d1a4a0b946dd47f78872041c379852709861fda6ddc3310fea1e148908dbb16dd37662228dd8992b0d8464a51db81662d32553caa71699349654380bb169a2ccc55382e5235a34925dec5cb177947661cf867b19dd474606586dd060534be461876c9a1b0b948d64cbf80860672553c34d16650c166868304950f2a1c6978ab6950f109c5434aa1839245b2543cde51a5e2a9c21c80bb15420b941a68a87197e1f1c3f983309a5f02ec0598d2ea243448453b51cfa85a1f32697cb4d16660d345b781071a5d473617283318872041c19851b789aa2e628dac7b90f5e079a8d6c42315f6486c63651a18d921c328cfc44107c5418e15c9062a2c31efc8b0519386c245b4899d133077539567298e45057239528c6c6030bea15f2820ce031c623f341578ff09a2b036c68a8028a06351dc0f64ceb99d64104a688e64828704040a14ceb99d60abc15d9030a2d7222c43e513d82ea088a89bc06b00de0cfa723c1bb29f5353e587834f169933ae72382a31ca109be216826f2239336e00a802703392f266ab87588443187c0e3824681a7032411040bb81a6110c05d44358bf6036c05f4333884a239209ed16b0f8902ee06980bb075610b40698403027a09941ce84052256012418b8bc90e3a02eca398b4d135a26c46a78ab70306036c014807500de0b8c37d81070de63c6209ec0bb04fa51cc5a680d3086a2c3c1a7844515ce0ccc65f40bb87a651cc069842d1a4e2d3421a8127161e0d3c7ec8fcb055611147178ae7020632fc4bf8f0b0f8e01ac3cf80bb26de04f4375913d1fb52ea635f875e8893150c39a872506c9034e5d49137135a26c42248295052e31140694bbd8a7606925d4d137089244ec4d689b1188a33ac61c816d0e4a1d9c66d4ba581162dba069c0d30ec61d9432c48a5914a2ef45d282bf1751462e2ef85c0a2ff1264740513787ca44dc224516d86c20eda8b5c7af03d511261e98448a2c322dc3b441ff83fe0c528aac42d032a03b41144ddd815236cc02182289b6701040544d33998e2eac15f8bbe998f2e9c69482c31a7902ee05d9201063532de2058314889332dc2168d33051e11245a689ad1362049c6d98ae7198e040c60b8ddc9b6710b422489ad1362085c6ee4cb79a6610b42248b4d1362049c587834f197232dc1b084171b660eec355829900ea0c24785810315cd36ce7ec836100f20a643508fe305720b0c7dd8e2f04de4e6c6d94d33885a11245a68d271a65452e02080aa9a6710b422489b1024e2c3c1a78cb91fb232dc7e582ab06c20edc717806d1b6606c4699513d89ae2dd2899c6ab00ea0a62898c06b015a003c08d512597421e7409e433386661f1a701ce03055a0aac71d4e039fa60b0c71641e5884a0794111438b8716105a700ce030ece38026d9c42d00da36cc0544d4f884a1b6437587691a9e2dd26d9c26f1b650cce3f98332a24302245b7511d80820c526abc7310ed9034e09391231a42086c0b680d300521b640788d569a6710b420b8d33031e47ca87fc8510f593f4614b83409bcb11042244de180de4d5a675cc450dea1bdc61c876319d537761b08bc9085a351c3928d4b0cb2314414883b89bb30714a6f4dd5888e4482622c6e9188937460588e2e9b9b172c89243338de60cca6e0c73d03920eea6ddc1070a520512199c1070665369e1b08d4722461d8c6d34db7820a25fa6d9c043073936be8f587209b4f0d8489184430eca) (q (ReplayFast.packedGroup 6 0x11ca131c03b0cd6098a3e7c2f905661f3a430c39124bd20369bd85910c721744390889710c1161603680430b09202e1e3880b101a048c43b480d901a202c44b81232b7116d62da94a8ab8b18e439055c386be454c3cb87dca35f46bc93655c181d2140aadfc06b01554b1601682a7258931c60188c70ab7b07642c885d0ab77016c1538092a3db1a648f6477189b600e43b892aeab731c8431c93acab6f18342bd95218bf2189aa52d4a52a4156d6309857aab6701bc14c489d8aa222728fac01923e9528e21294a2ab631834ad852558c1e495431355b18af656be2fc862aa21318342ea9108ab5b179c31755ab93ea49dc11b55a997a249dc4be55a78d3e122aad2c10922c5561603a8914a607561425984a72109349e1f38d26982700c46094bf785522fda6f2c3db2605284e2158de48a8f1834509435780760d5a1b5c36b0a8d2c9603d8b2487ff10440b686d907fe0c6aad1c0311f814fb601f93eca94f10eca5354c9886253229b6c1a726d948ce0399232a6bf01cc9af51d388aa474a9c6c2192719568639e85baab3f0e7c988839cab3b1084112559b837a4a62accc3f90775564e2ef91569b470fa46d15591802e003407e41b382fe06caac7c16b0405563603d9156ab17005c00680f4a8a31ab432c5045a8a241146fa81351d4d561e026847eab0b422c24d909298eb31d423e556daaca39dcab68e9aab0701ec12055819cca397424c8e5eaaff18fc8ab557d88060fe41cf557b819651eaabcc05b0f3555d600f801101f155be0b2819c9a13093cab74ceb885a0c5c684831a870f33ac1c38d3d174e34ce1578cfe998f34cc663454180ea555a0c3c541030d55ce7178fe3055e3f2a64ac217192934ce69982bd0582357a92dd25b062955c667e90fcaacb5594867849b21c155be1298316aadb12647415565894e12cc85c55618cf61bb2aaed3f90a0506ce2a281b2aaaf4d5c9e65543a31211ec8d5867d074519c63388675073d5506339848098eb014c63a552d87d20832a8dc61709fd0b6612782d895030324540551388fe004c32c436381ca00a20c3c363030d542633d945883670d8c0d94c038c7e300a396c72d073d046e007800d023532ee2168cba85b3094416c50d5a1aa43a42538e8eaa0319e423d4cf1808633c40575045825e04ac6f5503780e201140564a858196031c5424e55808a34da1c3c38d070d39367269045206e0a8c15d8e54a08b393416182ad1ca940de72482af206539367269037053e0adc72a5037a0ce0a847384e4da08a40dc1558e4c98eb10b4026805118e953ee3258548a9ef01cc03a916ca9e30a7c7dd54e7869a2d2a7eac329064a3f52a61cac715a20d344fb54b7a9ce52dca618aeca9cf2c7c57a83511441537e4fb8ad1069e2b0a497c0e9125d536684f8ee705fa40faa6bc0b7008203e2a68cac3158e0d444fb54c585522d72a61c34b069a281aa3dc6dd084651eaa5bc34f0696285aa59c61515f151de1ef80a70d8251daa52c019001a068a933c72324cd528653095152442140a8adc5e522b60832a4ac0c3082d2fae0d58beb12f952060dd8295077951e60c68230a8ef0a441704be38c2a2f8a3c8c0330f211f3e04a87cf237551d630a822ea8db0f7414492fb12f1517603981cca8b719ec13d4d9987ce3662a2bc0ed031208a2a28cec11c5e04a47854dd1801e3742a26c00f001a0472a25c0450151511e00f801902354f9e08393e6a88b1074a4a544384b22c3aa1ec6770e5d505e30b8189282d4c0e0d89302a8631caca5b542f8082080aa13c42929552afe0b98abea497187c92541a5a8fe54549108a1b28e20692a11c0190341507e39e81cca83709647dd541781de08aa9ebc36727ad2286ab288a0a81b01348ff540b8e6a150c2dd54058e6a1ce4a7c540397aa452a9ffc5d70e5d355e4608d56a3871aa48e143f786ba0fda9fdc1772a750cbe3b68731065d4fc6172841b0eed4d4e215935299331bac64c53e78de64df29edc41f0ed116a632585a8a7af0f744f84375801e007c0d043018fce1ddc1ba83009b1b3634659495b85120f6c4ad53d584d20c629e5c26905b54f261f793c58d920b829e1c01f0032047a9e0c7b527771f0497853b186d20ee29cdc6fd06314e6614484432275151e2a3871aa71f15f42bf872708fd4e363b1836b082d4e2e3d09288957f05dc55f43838706095c18b426784ce0294171516ba2d61b7a9c2c24f04a20b6a9c1c5df18690cbe1fa835d065d4df626185270a394dce13380f106314da602080f6a6bb0d9c1dd535588824d16214844ea67f0f741dc533982f23aca403c2db100e0b8299bc5e5040d4cd634f8658a6670fec1dd5327888a506a1b9c37305fd4c269848978a6271bbc36c8704a613102c4f841e983d21ee2198c7f106614be602492f8a6070d9c4f84807808a0d1a197c3b904fa0cba1b7c3f506de0bfa3d8c1ed0f62201a899d553036e44cc4ad52fd8e3a1d62978c43b19654b9618a92ad8cf64ab296ac2e7225e4b4e18b92b980964ace33a8278a5630da429fc7230a7d4ab60228278a5571cf40de929b153e462a951c67506314a3e3938760a51310740bc8222a4fb014c9c25275808600640cd52698022006405452678e4e19628b0c42522c22e82932c31b062e497e02593a4a4b7008400980f6a487013c07f521d809601241ce51f5801a) (ReplayFast.packedGroup 6 0x2ffc44f8da902761f62771c89b0d4a373c179805b1a7a04d43ec4ee18eca1d8c22f93349dbf0a6c35a4edd8eca181c20a85fd0bea361c6b5845f23853b6e016802f17ad026644180989dab00b409b80929da709fc9e24ec589b611c275fcd0f1a0e2df468d48a980b622a275ccd8f1ae6370c352889a9d6b12cca004eb1894e12cc6b54eaf8cc250ea443cd5b0946355213fc27f05a20b1c28ac40f08120eda13fceaf058e0b4413f888705361452755c49919891456204840f0a2a0ee2754cea9093e12ac6b54ea99b1612646b745158a2a28ec39d889a947728ec24c84a31ae528ee6c784af1ad5145602293b90a2a34c4685873b024e226c6b584ab1b1605346078c2e8a2b145424c849f0e76226c683874524da28ec4414b5d913e0c6a51dc65d0cbe047c6da86351bbd1fe61aa87f90ffa048c43e8b5d0d6a197c691488785aa334213fc2d51d52221c13f8d92910f3aa416a829b1476048c163926d1a2d09fe16a82c71d5234f414d8a3b0246345c13f8ca3110e373c34983270501221e2498eaa84ff1d9403293ad249e1a1413f88871b9d3aa616882c70812103c1db82c71d523abc28a4ea9853628ec0918ea925b20b1c65a4eaf881e102416382d109260ee2754cea909260b1c662806919693ab668780691b153aae16893ab08be0b543b28763049e1a94a8386589d53103c20482c705a20ee2600c6a50df12ff60f7920694770b5414d88790d76334244dc7650ec6093c22e86810cb1221e19086f88ba7174c68188871aa1174e22f87650ec6093c2e986590d0a1a94977919d1afd21ce6ed92c91af5174e33d867f0ba61a349488d228ba743e499d8dde8a2b1a2c3468d0a86a7364c6bb849b177d047e330865f1b05034e34c829d06be21cc30440638dfe018c29a852f17f9018e06985350a5e03ec6f585350a5e03ec76086ff0dfa4bdc1a9806300d628ec08f889b1df23b8c77982a90cc214542e9489b8cba03ec08f806b1476226c75f85d380d603ec154868d0d6e21ec43c887f10b2203c8ba85d318023bb477a8bb51d6a010c0fd80aa980346fc34682a900d64a0400780ab03ea3b2c9688eb68ba70aa403580fb01663b1c940800f0156073c7658ec30ba60f2c5958b69292e2ac244dc65d01f6047c291889b05523b1c28ac06b0d161adc43c9281001e145244dc06b01f6226c76980450a2b179c055411f80d628ec28a811f1dbe126476e411f97823b1c34682a90cba1264441811e97df0be48dd411f8d1a0aa403594c50642047c00793b9275a3ae25e0cbc10932128c7774bc19dda12bc77a4a3ba312011c23f847d26de2f04055867d0c1a0b6c0fd95af0afd145677c849909463bcc5e08efc80c70d4c97b85350a5e03ec76086ff0dfa018c51d8bef008e11fc28a865b1df23b8c3458c008a2b4bdc5f791890cba1454769904d18030aa454e4bef9d8e126476245158cba4bdc15a85151dbe1a3454e45158d1612642518ec50a2a3b8454ec88315d128ee756849909463aac7578515808e178423e40638a6a14bc07d852300c60ad4331889b0d1a145435b8eb110f60be48c28a9c9137198c15a8ee31dbe0be4345889b1539018e29780631dc63ac476d85152312198477940638cba018c76f8ead0a2b018428a40639d4e19740318ebf0a2b0aa4192817086a74bdc29a852f01f63b0437f86fd14762fec75483531d7a1a2c07d8523056a198c35b887b10f221fc42c9185237e45d454e82f918023ac403184890a2a2fbc01f847327ca2e625f7c06f17de3bcc77e804708fa02ac2a581cf0ba52a7659a8a9d04ba46ec30484c3083a00eca4684de86a72fec77c8ead1daa0be415a86bb143221f408387fd06a53aa60378ee90b8e128c2578ea91dd93ba60378ec709322fbc7778ea9808e11fc9b7867d05961d825fdc06f008a0b1c0564bef97de011c7624bef80de02ac2f1847d1d892f0602380ab0bc611f251dc06f067a0484a5693bc93d7495c96840d38a6a14bc07d8ec1178214d429780fb0dfe1bf429186ef17de01745fd8ea905821a2c4f5812f1d9e034c75f49eb8d160b0402e808101f6286451d89eb1412130c21082dd23124fcc26f8ef310861dbc3df802f043d034e32e8b8d02e221e41a691bf01a647b2754c52f0a6a1bfc5fec0fb1d992fee2538ecc97df14d429780fb0dfe3aa476386a525ea122c00b800d0c36469c5f78bff17fa2fe477d84b11dd23bc25fcc62527e92fbe25984bb17f218942ea847d17e22fbc9fa4bf98c363bbc5fd8bf91dd311f423f85771db319f48844ea98a6a14bc07d85231d52286451d89eb09861b7427088430f7e2ec2754c12f1d8e50fc7534bc18a6a14bc07d924d1d8e14bc29a80fb1d8214bc29a86fd0dfe03ec76c8ecd094e1a2c29186ef178204bc7548ecf0cba1adc43c91bf0726034c1a68ea7067a02cc5a24ea99d9e04bc253868b0dde197435b8879237e0e4c0698ea9058a415c75340d3966a2a74261937d0422211c3d0883b1006034c26f853b26013aa617c834d1d520cf482b83d516892f062538bc11412286451d8ee9058a1b7476d4ee9894e02cc5184ed9853656e477f8ee905660af476c8eeb04ea1d9c78055b985823b028f8c3e523e14dee2c786950e6505c634681709f73448415d82af1f71054e02181529a5f10e422986f30f9234ba92fc61d0882090a43bc0330cca)))) (q (q (ReplayFast.packedGroup 6 0x196433a82711a7a0f8ca5b47e3808a026413f8413080202bc3f1845d0c8a09dc13c8c8d1a7e0c6c6788a3b0e0236f46c984971aed33c60578401081e3abc3a78cd11d5611746604c8d8802103c6468ea91d5e1d3c6c989619aee12546d447e384fe011405680af0826181c200840f0fc633c468789611d7e49f2687c607082609fc02280ad0fc633c400f80af01321004207824f191a4aa41008d0f29d636ec1394d0f84fe011405780990c0e104c05687e319e2323410092a924763aa409387650ec61004204840f049e02fc0878b5d2aae35f469282f30cb2343c66084951989343e6d48d351ab2343c756869b054a1f646d84cf19a7e053405f47e384fe0114057840f0c06093c01487e312c234fc5ae8cf1036205a24b0c27f008a02bc04c85f50c06323493e896127f132366468edf1b1e12546d24edf8952125c6c54c8d9ad635bc24e8d7296bb09fc209840104e609e433d831a8fc748ec954816881331f8c660809916ba09fc81b84130802323275fd2451d5d323653094b1231102663f18b8b013235dc444cb8b049e1a0436d8d1704fe298469e82a71dc502663f184b90976323404c82c1055e2224652d24d1a0d222612786810d971b6c67f409988be09fc3b28607082a17f42fa824f01322984340927d113646249fc82f30db6470c1b686850d4a13342a586cb1112370c6f3856f1bc61c443908895024648dc2468ca89113226c34286b500b64624266827f14c20bcc43d88791112048c946848525222df46df9237091a3292365cebf1a3e1b2c8b59240813335cc04c8d831dbe341c03e921325ea161c2d58d7f1b0e1a1c96f4edf8d1a016c35a8edda85a21e204cc45f090a1d943b1824f0cfe1b6c32c8edd1a0e1a1404c4c8d8fc6117c3b28607082a17f420485f5081e093c32d86db238632346b9811f0ea60ee2646c27f24fa4fe4395928096bb1f8c5c5827f177e2ebc93e93f916ba197c3958bca96bb093c3f18baf0d021b6c5d185fd08be17d43b28607082a470c5e7827f14c22e2c5df8413080232345db8b7d16b932369fc854b11361a1413f927d06da12d45dd856f17961c44390889710f61ad41548ba68fc7117c3b28607082a17f420485f5081e093c3f186db2386323403d83c0991b3234259824f0fc61b6c25784ab1dbe1d9422f85fd0bea181c20a91c317761024207848d07813b7e12787630eca117c32c86a50d0a1b6c13f84130c0e103c3018045206e02bc13b82f31dbe48ec954820102d200a4a7580bf029a4c3c69a8d0f1936319c6ac8587055248c276fc1271b4a370c0a68c371a72344c769c2a91d6b01843ec4eafa55208041d047e3991a12bc259863d8cfe19ec31f866108aa102420783a7273e015403d807d00e22e8c5dd8bc317962e4c3468ef3178e1b2c195863d179e1d341db463d84961c4431e87e3050d06ce22f827f0826181c200824f173e02bc05f831b005206cc1394c8d97163342005c24b06da02bc0e784550826181c2078603029a053c61d8bff017e01840148cf102ba05a4637800b2476154c6de4b8b849e19d477049319262484a5c4c05903ae3ad2284d13f164d09fe284924d04fe33125c3c03326a11b6e3b2876308be51421cdcd6120561aec440923d191a0ed4652427f84fe0e6c5ce44f98de62d2a002c6db000a21d21cdc39b0a120b24668439b8a120e6c148889a8737129c02e8509058a0a6c5c4839b1a5235446b38ed304d609943eb803310f6220442c923d15e2024c2668127026a04bc5f691ff184d0e6e5c484a70d160a6c27c8033110a0e6c5c58eaf03ba3b7a1cdc66100660a6c769839b2346221401984a70d1607745c38edf8fae21ec43c8859237e4ef457883930a76157426193a69da719fc3b1872f0a963ae63eb882fa27e4ef227ccb891b0613e40e781e303ba075c6b98c5f192615cc8bd44f99712360c69684a70d16017414d84f91d720e4a27cc82f105a1e4c4408095179a43e40178bf11af6317c1cd84f89d732e246c18509094e017414d8eb919260ed46c3927b1ae63b4c5f886bb110248f404a802f18be0e6c9b54ed3894e4cf45e64eb98b2221b46b987451b0d2e26660829b0a120b1475c84a70d16017401993bd15e215349618879110246fc91e83931d6a32f428482c50592075c5c484c30e3a21943c08dcd0e621d6275cc65f094e4b02543c04f27f9142665a827f0a122e72457c499164d14267748f01024621e428484a71df11426780812310f21f8491e87db10b23ba43468ed305363b7c95f8a8708ca4cd428488af1b4a3ae425c919ca66b1ad4a129280a57f4afc543d335023e2a1a99ac763072219fc397854b277a4cd469653bd8cc212cc93c53359ae622be25d88aea57f2a1c32e86bb09762df46df4edf9e02048c43c87e1247a3ba43468ed305361d4c76f86b500b6197432f92811a92377c25c92c509f6303276fced30ea63c0409188791dd21a3408f8edea52334d4574924f1b62362ca1f8c329dd7014c20984011dd54a0632e865f1bbe2df46da4c018eca30022bcc6610ec60e4433f872f0a9611cc89f94348a131a043b183910e5e15e42b78c570a1234e2826c6b7257e56ea780c29b1dd21a3402d92d89df30a6c35d8ee89de71d9420984090d4a50fc19f86f89dd750dc982831a9dd33b4c1698cd09dc70bcc44d868100b634f43528dcf1dc6) (q (ReplayFast.packedGroup 6 0x11b45d7431f84e207e42e381fb04fe1d8c663831f0cfe504c2d0c391231a1cba18fc27103f207ec3458cc70cc2026413f831f0cf6258469282c10f52352218fc1fb063e2f2c1608d48863f1d9c5e182c11a8107ee138827f03f6504c2288cd10b420c7c62d82bf18ad168613881fb08a21684668431f813209c40fc8cd10d160c7a004c1e10b1e00243bc41fb84e207ec668451580da011413f84010bea07bca2580ff029e08ba0fdc1f90b8e180c2fa857b01321a2c08f85151b061a549688cad03f60eb469182a91a9107ee28a81fa8d2b02644148859176a31ec34a81fb83f6359a34ac27f12c20e3c34a867b110e51c228ac11f0d1607e404c89eb0a2a20ac57f8d03057e33fa57fc2ad055234a2415c82b190e0aa4645482b808a09fc9cb47479a0e0aa4696451583f2047c34585c70c0617d42bd80990e8e1454968882b10ce2bfc2a88d870e224dea57fc5910bfa12142e386030b7602645bf45158bfa12140fc85c70c0617d42bd811f0e8e16ec04c8aff075a32bc28a8c9295ff07e42e3811f0e8e09c43ae47478d1607e404c83af076a1d1c9688c8f057e322a3a3c68b0132495a2d0cbfd1aa1113643d8879110221648df923d0b4107e664681f9013209fc2008409089a32f43a38b06950f21149f345a18d1600cc93c8b89072611c429d84c30b4129e602e802f115f077404a4747857e32e20fdc2bf1a9107e60fc8ce30e9a07e41388dbd1b8e1a2c3a38dc51ae636f404c88af03f631ac5dd809904fe17d43019413071e15ec6e28ccd147b2c4c38f8afe83f735cc04c827f0bea180c02284510af637144578c6b254e0e3c0fd9422915f198451e4695808a0e3c0fd863ba4d20682236c2c11a5907e661b88af19821d4c1388c8103f211b42a58a8719ba155c627446d94f219841388c8103f209fc61987530d2a115c04c85f50c0611b44b085830c7634965e58b97147b208c593463ba4f228f431d881a88db198404c867b075a00145e58ddf1a4649e489f8b8c800b198438886b310f621649de847308da00145e14a7984e232040fc827f18661d4c34a80990bea180c6e98bbf1a4a206c8df83930b0e34d451e858312c219ec3b38dca947b2c4c53c85e9010e14d451e4d358a96155c5438c6e9a4b19a404c8b2724f231bc2a58a869903334404c86950cc21acc43c91bf10da3202457c69504e202646de8d730cc222bc64f925710d922be6b982711b7a30dc4578bbb0132333434a92ef10f2048c93683ad1a2533361608d38986f30dc6664cf18ee22ffa61bcc37191b09c46684c37986e198462c869504e202643598879237e21b4663827f1866320262cc09904fe1004204844a986f09c404c827f080210246bb8d5117fa112e2258b0697fb0afc69648af808a35cc3308695013217d430184510af63714359887b10f221648df88af10da31ac64f838f17f930ce022923a92c3013c9ef48e19bc6504c63b427184e2258413f867501321d943b1824f16ba1afc33a809904fe1d943b184010812093c32c8c3711c24ae4043890507d2112c4ce4b5d929e30ca4b0c6ff19b22584204809904fe09c40a58c370d42104c37f8341197232d41938b5c986f19d413f876508261d8c200824f0cb21c0400a831b04ed2d76ac28af7054e32d24b0c6ff19b2145c60c42718e0225841388bc292c319d413f87650ec6011451f8887015a1afc4b24887882610044b04271975e1994138923e8a2b15442c78b7e84e32ebc04c827f28261d3c5cb8bbb0ea21d0c5d58bcf0b1e451a04cc51516ba09fc93e93f904e2026444392a5198a2e742528ccc96bb09c404c8a3b998a2e7424d8cc089ff09fc30385f50a022a6427f4887880217d420786030e5637242bf45158a2a33423f1ceb1176612645d74515813209c466284a7173909c604c827f0826100402287e304e24acc139927d04f219ec28a8d931d5228ec44380b112c3053c18d488780de01b4204840f040231646aa451584fe09c493e804525661f8c036806f0132221c5ae814f0162330424c84971b7a080428a48879d522582138c7e300d60264138801d0eca1d8c12788871d5230dc6c58c2f1b2619d46788658986f1f8c04c8271110e3aa400e87650ec6093c4b0867518671afc32c48878fc601bc138827f14c24624692888700d601b464680b10812103c619849d186e08041db4c8d910e09fc3f1827114c2226c8c48d2501621194204806f00da103c28785171b621a6c6688c591919221e13f80990fc609c4530889b23123494058806b1b1630bc4438d9319e31a6c6784d2588261004a584cf18a22366a138c09904fe104c20082710162053c6628cf10932330453086350635343e13f8eeb14c133c604c87e300d601bc036801d08121d943b1840f049e343c6788c3a9a1f33143b28763049e334433a86590d36145c66c427188121f8c036806f003a02643b28763081e093c13888871b2633c633a86590d3a0f02443c7e300da02640378409081e31646aa8201110d31661e183b684e31f8c0e7836d00de09c42518499191a0f0c6788401081e344c68381fd18b133c615691ae991b10042078887040207f46a88c59a48a0e82443c0990bea180c51d888727f2114462c42718fc601b4037827119a21a74204840f07810f8e20783b684e3102420987e300d601bc19f809b003a09fc3b28763049e) (ReplayFast.packedGroup 6 0x372c54c867b17fe1b6c32c8d3d0072345c34286a51b9e0c9c28a8bbf008a01c481b800b04f11456153813500b64f1cadd446d88da14269268ef288db11b49268cb9055232d2236c46d0a11144e04c827f2a3207c40158b808a13026413f84130812093c6bd8d7f1a5a19ec36d8d07078f0d041e3446d88be026413f87650c0e10542fe85f5049e11b4284887325922a6433d8c090db6470c01c8d1f0ba6379c2bc8be71bc514263308099258e3512236c45f0eca181c20a85fd0bea093c2368d451a8219ec8e1876b1a9911b643c812310f6216404c827f049e11b46ed8a990cf6302436d80391a3e48dc654848d1b8620648e288e088db493420984090682026413f8cb5078f0c9c57b42858ea616820f8c7652ac103163308b270efa216431c9346801314540f88009018a13fc04c827f0eca1d8c1278285078e19d434d89650cb200549c982790df6104c200831b08da13544da446d802a17d46a0851320ae346c1538bc3029236cc88f91f8878f07c413f850909aa135c1e38dcb15322ffa1e3c28503e2142426b827f0a5a11b454c83c688db0a140f8850909ae11b2284c28504fe142434a8a9917fe143c2968bd28d2b1424142800904fe1a5469e8bff0a1e30ec82b8d17054e2efc0a48e548d2b0a14284846d801214b4287868b013230fc2368c23057e309c1d783ad188e30549a7886c8a5b002413f90570a5a012c3a38cff05821a545d147478096002413f82af05522e9c34ac06b029202b2296cbe905522f92284c1f10a1e00e4142809904fe142469e81390a5a30ec82b8d168a5b07c40048099054e0a945df8d5f08a21ea4238881f109a14b2236cc3b18460aa460f428583e2031427f809904fe1d94127850d050a376c54c867b0dda302426b846d1b9e1426345934888db1d8c4da86bf29f10a1628681f10012026433284d5050a2f1c02e803308e2209442c879310f611b46a2813b057a0a9c0488d651a3e4f841d68c7703a232a2236cdcf0d164d2a142c6d90a1a031427f8707008a09fc2098401147e4acc2878c43063607e6035804504fe17d40a491f9223e512a0f8c0c51ade0a146bb81f91af61bec0f841f9818a35bc0f881f90db20a146bb867504fe1d9420987630802093c34d8659002a09dc18d827f050a35dc33a824f0ec61d9434d8659002a09e413b90571a0e259400480c509fe104c2fa8d2d054e2ebc0a4944b223e33aa0fcc0c503f235ba142c0c51ade002413f850d0a1e35fc61590570e8d00260048cc083f3143c61541f18a1a35fa004c0c509fe026413f81f10ef20a1433a81f10cca07e401e816b018a026413f846d0012152c8c684730ea6206c4128d59237e1e4c2848bb7008a48ec3a48c9b10da36e2284c05d115d00263b1872f0e9e1d0c3a8836d1b4a36e46ac8553001111b63b38db4850b07c436c80c50e1907c60fc80c5013209fc2008409049e07c46d6867b03f636a434593010aa6155c6d28db50ea6112a0fdc7650ec62d720f8c1f902d6026413f824f03f64634142867f03e211b42a98b1288db1d943b18b5d1b7907c613f86070bfa17d4301868b245e07c418fcdbf1532260a142c1f902d607ec8c6809904fe2c4c2a985571b8907ee0fc80c509fe026413f8285063e11b40fd882b0aae2c4a0fdc16b04fe10042fa80c109ae08c458c8a910aae05e40ba8dd31602295c1f481fa88db07e418f809903e21f5c284882a863f1d4c62c428584fe02642f08b1683f3031427f809904fe14549db851504fe07e4a0986030bea0c7c2bd80c509fe02643bc827f282620ac23687a90a960a1434a8bc31d72372a34ac09904fe2a645c7869517fd20ae13f8ddf153230323d4c6610cd2374a236c54b04fe504c3d4882f08da20ac54c86691bbd20be9f08409081e4ebc3a483ba9057026413f846d15322f0c6a0805d006649e409d89708f53026413f877989aa2c4234ac82f25850c7e18f8515818a3322234c0391d890c7e0fc831f09aa135c28a84688adb14346ed451584fe19d404c87650ec6093c2368a990a1a376c34d894f0cb111b660286fb08d71434604446989ae135413f8099162611a4235828508da2ffc5c7805d0fae22042b6942088db09fc236428584fe02642c2846d17fe2f6c03382850a1a0f1c5f290571811144e2878c3e88db2a6466a43c78a1e2f4a18fc0c509fe026413f8b1084e314ec9d3953a83f709fc4a887650ec61024207824f0cea1964350869d077107e606284ff013209fc6338b1104fe135426b811f98e62a645eb40c5813209fc0fc81fb191a1a2c08f9413198219848d8922f10f246fc9688c4b04e231f41da80c518a909c62e384850bfa180c398858f0b762c5208fcc8d0d1607ec0fc85c7013209fc2fa86030af6047c18f8d830d7221e443f91bf101e4b4464982710aaa317c28a8baf147a0e4c1b6838f0b960f1c6a842718b8e180c2fa857b04e10c7e64681fb03f222142e386030bea15ec3458099063e15442a98bcb18f614548d88cad10f246fc968431f83f2171c30185f50af607ec138c09904fe2c4a0fdc1f90b8e09c404c827f0ec607ec18f8d77177e0174236867f28264634637872f0a26077c2a9839104121de46af8dd705560ed468b446d84e20c7c6bb81fb177e07e404c8dd30aa22cdc40d8821237e45d493d95bd1bae328c1da8d17054e34f218fc1fb063e))) (q (ReplayFast.packedGroup 6 0x258401c4171800a226c35186ef08ae002c342827f24fa0db453082f30d0202645e18b85174e2e8c5e78a9904960aa40348b8f0f3604e45d5839112c22f2c5cb871117ce197c3fc887b0646225c43a87210a9e142c3668814823f14345e3400b8db2002a01ccbff17ca55e45f6400b800a226c35f81fa8013258495b40078102104c20a8409198e0b041c3400580164934003800b1716002400280990072197408f8d2d1a0e016c0b89129064230046bf411f800a001c04c800900162e2c01c8b8710b221ec5c68cb4807335dc69e8d170066199426a813b007211c2003c00b171600240028099023e35ec6e580330cc2001c68d8d41019f0abc346813b2099001e08f824f0ec61d94005845f000e376c35286590cfe377c0048d7b00662e2c6e58005013209fc82b80cf1a8230fc09d805701261e2c91e885911022cdc5f38dbf20561d341cd4007823e002c5c58006823f07e40058b8b08be0024002852309fe026413f8763049e2a6433d81f129f21b6c352811f09ae2ffc6048be917ca198448b411f849e002c33d86db1716002404c8d77023e34b4683805b117509d6193851483f3001429184ff013209fc58880cf819e002c5c58009049e34f46a082af0cf61b2a067c00b1716117c00480050a4613fc3b1824f05820a9c6e58d1703e21ab4a7c4009800a148c27f8009013209fc2098401049e033c33a8b8b1ad62ecc0228a3f25660a146cb831b09aa0c7c6cd81f904e90c7e3b287630d3626d432c428580122e2c6b58675000a148c27f809904fe1d943b1824f15321bec5fa8d9b09ae26d432c869d0ed63682067c0cf001509d62888c2e819f001413f824f04ea0d240678bc3175e2a6433d831f171e1b6c5d38687050a2e8a067c0cf023e335418fc45f000a09fc3b28763049e2a6433d86db0cb21a143528c091a8a347c142c2a92505047e22f87650ec6093c6bd8d7f0cf61a9432c40cf800a148c27f809904fe093c0678d7b153219ec0f88bf10db634b41798d07055204e419391d4819f1a1c002809904fe198414286b310f62164973831f1032033c4159413023d0c7e13f86070bfa17d4301831e819f026434380050cc21acc43d885925ce01c4022845f0a4613fc13f824f238a00040678a990cf61b6c5f4816f17c9033e20085f5180a033c2888c3e850b011413f8409081e0a121a4c27508be001429184ff013209fc3b284130ec610241278dcb1aee2a6433d8bff0db6196469e84d71a2e1a946e78341064e2d3a142c07125e602bc91d8201077509d600286d903f7148c38641b3840202ba067c149016e47e4054802902fa43f2003c6ef23ce0016004809904fe332400386d9000a033c0d98d931aee2efc3328cb9173e33c414241b397162ecc51f86ff110e06cc6cd40cf800a33240038009019e364c13a80091aaa19d404c827f049e07ec00482bd1a61033e0028349171634f40678dcf013209fc2098409249a0f1c68b4349971634f4153924d1a2d033e0028b8b1992001c22f87650ec6093c35286590cfe1d9c6e94005801200140678d6b0a1235fa067c005019e0d221c7c06d16a10d260048cc5050a14245e34285a5ee3362067ccc9000e0024067828504eb09d43b38d9e850b002404c827f080210246aa82c30895033e0028cc9000e197404c80cf04ea0a146f1865d0692347c34682af00b63b745c64349875e379c34487110d6621e493887330b0e484a0b8c2af02e10a163b286a50df20c849268285058234ca142c099196a05c602d8170819f001466480070cba033c28480990812103c6b28285230224c41db42858d5a1aa468f88a91bcd033e04080050d62332404c8cc7050a1a34344834910b21aec440923d019e356c6898dc717120ed464f43498d620204663809926850a163588081198e001c04c828510b221ec92942858d62020466380070cba026435b8881247a033c2848dc2819f02640198b3710320a1460d80cf19b900160028cb8819f09fc127867f2826033a142c27f1aa2356c6b388192826316a13ac27f0ec619fca09828483670114377809904fe104c2fe840917f634dc0568d0b185e0d24036832b1446091c0828ad2800b332400386d904fe002c002804500e240dc0a68887036655fc13b40059992002c34380070cba02640028baf05821adc43c8123194a03161938826800b33240058687000e197436c809904fe1dc40628275171e21845e5882308aa1a1c04c827f164e2e5c4b0863d0aa247140028001179e44a41d78ba284eb026432e87710db209fc16092c910f6216443b854b04ea218466e8099164e313c04c827f071e28f213ac09904fe104c200831b04ea30345938bd7071e51c2062c6b1198e0312236c321064e2a7c5d140c584fe0264062800a819f1b6c62a40c58826102437786f3249a0d0457b400b80123312003c009013209fc0058d6b1b2e19ec69887011b26001c5d9804504f20db406782bf1aaa11441c78d9f018a318a067c27f15322fd43808d931a621bf46cd8007176654241798099259221f43fe8cf5185e053472a400784fe2a645fa87011b2634c404c82c1026a001c96486fd1b3500e640e95ba800f198413f8a9917ea00e404c887b110221643ca923d0a2611cc5e6809305e6152c0e7800700b2033c64b821d02ea490c631400b813209fc3b28763049e117c5c5846d1aee) (q (ReplayFast.packedGroup 6 0x1fe62ff862a8efb007400a91f701851b362618527294d18f6a378463133918e6261957a8b7b0ad414e90728a5b186c2de446388c618e4a5a846d803a005431880ae88c726c4236863d08da1df436684a3092e14b431c845f003a005422e8463004616f429a80ad015623740dc8937023a04143648f2c8efb186c31ec487135511b6296877d0e0211b43be852d0c7a02ca236c6390efa11b43fd8a3f1056117c4b487f90d92252c1588fbe8ff3425481e82fd1dc911b631c877d0a5a11b43fc831888db14b43be863d0c8a18e422f801d002a001416a8279015a34fc37f939d029a030c9c0846d12f63f747ea8f0e905714b43be863d08be3faa3fdc52d0efa18e43fcc01d0d9234fa3bec45d08be3fd436684af0ff114b6366877d08be1fec366849d0a59208e1f780aa8ff711747fa463d8c720b5c31c801d254e00549cb80ad0d9a117c22e87510e9614d42c085c10c791fe622f90088fb318743e7c6110c551ea63338bee8efb117c24b84a920091b3636686c90ef91e6e17c86088ef3111c1f947479342119c4d347338bde43f2366c7790c8a00543998279003a18e4057877d07d21d1c13b8005015a1b343cd8d3f029a1bfc061846d0f520a947f747a9a0ee145c791479b8d9a005400e8639015e073c39987470c8a09e432683e90f361254002845f08ba1fec8599387054a41ba3cdc645002a09e4326836d000a007422e8d71215a4e1c83482a5235d1df622e8ff90ef2126480d477988be401a3a3c45f08ba1d1c3be90908e8f005400e8639015a117c22e90910e8e053437f8f270a2e4282399c45f200e117439987790efb427424c90888ef31ccc22e877d0e8e005400e8639015a117469f87010a660c6477390890ef2427a3bec733003a18e43be8d3f0e0253623bec45d0e8f426424a90888e67005400e8639015a1ccc3a387010f361ea23a3c45d203612647fc4733803a18e422e877d0e6634fc18c87cf12861d1c80d47cf88be11743e7849917820bec86847cfa0a20be4878477d8efa1bfc3cd8015003a18e405687a9a97625623cdc015003a18e4057845d0f5212541ef879a8f533f0415883df21651df631c801d0e1234fc18c877c8f37411c15890ac8efb005400e8639015a05343be90550a2e3c823bec77d05f20bdc77e477d802a007431c80af08be121cacd89768ef3136c4b9474789320ad482347338e66430c24c90e88e67127c24a90ce8d9b005400e8639015e117c243959b12a91b2eab284a5097612c485d46bb892e128c73c463d939e17244e6463988ba18e431e84a50d67125c7194695895e3a1231ec6390c7a117c22e84b11fe918f622f8e348c73117c22e86079ff2401c24d8e388c07111c88545d38a1a40b22d0c60f2ab115e610a89228adb12cc8bf454f8a9e0cca2aac42723e1154e22382428a9f0324a4c452d88ba3fda289c7b910a6156a284cbdf224d13fe3df896288eb155c23a444d8966198422644738cce1f3a236d39507571c0418c43a987560ea2235c17702e62a4a234cb03151605d4528444b80de4a9a094c129011d0f1e02b81310972024a1c3c059070d0e6e02e803119390e1e01881d7056e025216cc2d912910d262ab8b2706fa4542191c42b29390c7e30e862a850b4c0cac0427f89ae246213ac66508d107ee0fd8f850b2640420fdc5910b1e3e3a0fcc1f91e9215447aa41f98aaa154c80041f18a1e3c6a08fc2b5023d002e333800a82e30f7c10341378bca160208fc099057241fa04cd0b50562426a01cc699094204ec5f9400b85f20ac48dd400780a600145479414800b00140038cc8800b343c0024007800e001413f927d14c246249fc80390826100404c819300150266200840f0e560e8201cc00527f24624003827f0d02298420984010c0611444b092b70402002ea5880b0800f002c002868104fe00e408f896102e2001c444800511361a1404c827f1b2e364c6318a990d361a840178bf51a62366c13a8d0a800f05c413f80050d02047c4b0927d072200e444d86850132001c6cf8c630cbe00bc09b8d310582033c35a8d0b110248f426883ad192d001e12780050d021b6c65a8005113609fc93e8171049e1a0436d86b1000e04dc08f839100161a1404c805b03f2024c91e8881266905c613f80050072002c53082f311361a0404c824f17862ecc54c8b8b0db61a945c78ba7177e2e8c5e38139055211b48ea411f80720014340845d0eca181c20a85fd081217d4207824f02e22ecc36d811e82e300e4002889b02e21ab46624171826e00e413f800514c20bcc44d81711112364c6988d551a161a6c15e805b0fb2366a0b8c039013205c46aa95791a1505c6002868108ba1d9430384150bfa10242fa840f049e047e8e183b88073001444d868108ba1d943b180390d42478c13f800514c2148c9b091888073001444d8039001609fc53081710d36047c6e541718016001413f8a610a1a376c08fc6eb231100e601c811f0d620014005827f24fa026402e8007267a04dc049802d08d62a642b64137801609fc09d81371a822a645f440398d62002c002827f24fa02640b8805d000e07c468d8cff153204ec01c940683e309fc002927d0d62001c02e800b03f232e404c813b03e256ea0fcc6b1000a1a0404c827f005e00e454c8c730f3625846b041f181324cf201cc0050d02026413f802d1db6) (ReplayFast.packedGroup 6 0x15c5774bcb80ee45ca5e3cae923be514a094c057005a04a25e0d0191e3604c47214bbf8c364aea5ddc60f0a6218b25dbc1b103760d8a1a3c04b061a0e5c1a34bb3829647fa5d7c4a1289d005600a910c97570054a894ba7802a55c25d2c01519752e8e00a915a972f005467e4b95802a499a5c6c01523b52e2e00a8d3a970f0054a024b85802a47aa5c0c0151a292d7600a8cf296a3005466b4b4f802a33da58cc0151b4d282e00a8a0a93cb00544f24b17802a55da448c0151121233e00a88ce93a300544e84b13802a53e2588c01518f12c0e00a8c38960300546294aff802a314257bc0152abd1b9e00a86e695a700548ae4a93802a53aa548c01518592a3e00a9232951700549af4a57802a4c7a51ec01523e528ee00a91e28cb3005432c4029802a00a24f5c4ad236d26ee8b88649099513ae8b891730c9216dc2d884eb08fe540400784cb0ae926ae8c1800d2655269e0a68d369343197cae2933a933b0f4c8cb4973809e4e223fdc0450ff51ace4b986b31c6925ce25884a51fe925a69f1847092cb15c40f9935a929f15c48ca4937808e11f248fd35707751dd60b081ef00861dd2482c06f059e4aa240ecbb9103a3b5247fc05b18e123760558043046122ee16581b2905f01bc31f829890031a2c9b2439b89420e6a3f1c33d0df11df6332803f05f256223a3c5e90ea6160a329c14f2295193609589d48c8b14f42ea857a8c7b005418d8317016e45a2237c01508860b9c1b091231a42086c1ff921d005253dc23745a188160ff41ce430384b20c0a1b1c01501b20d8a2bcc01501c249fa234cf811c6207447a34153802a054c01480d50335118e23584688527005433d95768187005414980c286a7004491a411f96f22dec2e58a76804f55cc0138e3b054e3f4a013c2c1055238b2011c3d1274100564f58014803b0454aa940159176009c00e8015004617d42fe80ab023e1682011c63d004e007400a802308c6183430786250c22176c2d080ab105e14944b240238c7a009c00e80230c46187408e835288c7009c89382150fc6237408f877d137615e4400890488c30324759445f822a111c8ac445d888e5222013c8bb0c9a187410b85a108c6178423086530c8a009c00a845d11fe117c30894cb2236449c4b480e913421d1c37686dd1af5117e23185e108c2269c30e82170bb6117c3be891f02ea24dc3a3860f224e253c631493788c2117c22e894f1ebd19362d084630bc2176c2308027003a073447f89ab134e24dc0d5864d0efa25cc48f464d88c223fc2d084630bb626ac49b81ab004e00740e685e10ca6191400a845d0c22532c88d896901d226843a386ed0dba3e9a2d0c46113390d4e2d083530c991e4615b8790879b10f41e649b581ce0c52230c46111750f361e693cc92b310ec4be492787d6540a426c08706a225fa3f1c01d002a02aa3b8d2490ee20ac415a829d20cd1dc651e829f20c519363f190170a2e3c422d0c3530fc614342878f1887af10ac1eb45098cca1dc2210c41308411186230863d0c4a1932236c49f097239ca230c63d0b42188c29a84610046005429780f7124e148c2f3846d0a12047c42647e386a6117c8028f0f0a2240322d0c3530b4218f208fc45f08ba28ec08f91268efb18f401380150bce17840ce4461842a1184893863d0c4619361a985a193861c2a230c42b0812113a1a9c6530c9a11843f188bb08c218442d0862d1176118430882150b42449c4f58353133916862d088bb0c3627ac013801d0c3a073431e862308c2117c22e85e1133a24dc47f894f03563e847d484ab0e8e25647d645a19176186c4d543539176117c00e801508ba1bfc29a80ab06a5118645d863d0bce51bc3be88bb0a5e16843758a5708ba11843078501174a26d422e84610c1e14040608ba10f6a1f0431e893711fe10ec4be85db1355295ea37891e91bb178431e477d91ba295c45d863d0a6a1894311877d224e1024200844e94af2374329864d14ae530437c4a5791ba194c32286ed0c7a1c344e1c7550165237645d80150046268448f89c301ee237406485090a5626724e3d2cf1b99270e4d089c30a4a26724e1c8bb0a6a18f422f845d0bb617844e149b59176194c32694910df1249e00e80c3224e10042098005062920be66d845f124e271c4da882f090e3d2a528d03320760a9c7244a3da0b60a8c84149eb9176179c31e45098c7a3b24312862317ba14224e7c115264d273605393c893871d1c4a790b68e8f1d1c4ce49b1885652aa3f1c3230df1180e08a86028843001418b411f88be117408f43538fc60d4a112c42105f608924c1c0050826100418b497b83ba3cfa4bbc3dd2a5d25ce0ba8f3892e30d848924919886224624b6c4a71ce9259622f845d200a3fdc24d8e3692b3118422e86ff0df6546a4aad13d02ea40c24a8c4870a31047e5ca8b9a8133047c04c494f9356121c4ce494b8e3e3dda4a1c74b0e1924c6002938692471cac2f28c829233039c8974917a51253342ae4909811a07b2470c71f1ea922eea3789b0915f0b940848ce891531c7c7e3489b8db2141a44bc4671fed22260fc8f4e90c3109c430488787a60e8a43ec61701d208c2439c42710e521de30b952690eb126c71d487386c20f341d0486d887a0eda430c4412a2d213649189b5019a25b2417c9c302ea2422415d37d108a1ed23fdc2d504f1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb9c19f829514762e9c4bc831307fe105c214842129222c3a210c4432ac60b9c19f8295174e28ec18983ff082e10a45fa9159084225e45618afd151a2ae452994ed161d2ae621d81732b5256ac55c8b0c977f0c645d5d27d0a050c4e22191590dea0b9cab1833f052a2e9c51d8a930432105c189842901822fd44bc8b0f0a6a52443868ac3151a2e8436187b515fe1f0462383ba9477110c173833f22b21d8c3b289830dd228ea04cc0991f812e9e22183fb06ce0da45498bfc884310b421041bd97d249340de4b899eba07447374b858a6657024c9c3d3132526ce4d994c892e700144b94b81842e375223ac03d08e91aee25286ba969f0b0c5c4456d895615b25a1c05b25892c663439240962300149f44aa1800a301a4dfc005271126de02d8be6837b0f7c0de438f80860e3a4dac5d5177d1916306864488970b2c225426386fe098a48dc40512351fee00293948ceb19d43fd46db84a21b6a372c6e51941268e0768b80932b110c588499388862e124c7c213294d262e13e936c92eb540463a43f1885e2e9a1b7c3f106dd259e2118c6c92a70f4c58c494d8872443a4a3c037186124a61f49430924f0f7c9c1491b88262d3a485c3690e3524061738c9885b303ac6c840a99202004c00d82d9053602a4476490184a2004c00d824f07860b6414d82a505620af40548e4485b3004c00d80ab05b123de21889b491eb00dc5a191ba91e701949279237204923b6128824f14a20a741598e5291cf107447248e192920d444b348d78a9251f2464c56323b9231637e834291530f7c95547f9888a2a82313d51d0c4d195e2fb87f8874b0e943a9839c8cab14c4633464f937e3b3c17dc2fb1d7a0be4760464787ba30fa235c61b0b7d10ae0d3859e84ab045419f41ffa06a0aa4828411d9cb60a8482d40f58a66056a012c53b122d0086473811d0026009401080f50c224c94a7981a081eb239c010863103fe04743238013004a195c127819b04aa1cbc07a88f711ea242c45488f284ab191c009860d0bc2524c31785f90a62068e23f857c81eb0094009819b0c8e195c39780f51202191c009801b011a02bc240898e81eb191c32b872f12a6251c23588e0804307fc473811d0c8e004c00d80250cae193c215819b0346178439780ab120212044c7802101122322010c013004203d4012819b11ee23144768c392672242a0d1c025023a004c473864f0856066c0ff86550c8e195c12a861d184e524c315860f23fa1bb40d188f711da242c0bc88d68347068c4ca892902e6235a12ac8e7023a0f6412a464fa956239a303c4371b1907fe473811d0c9e191c128801300360094127842903fe1844a6590fd2206527c0d085e122ae18bc055847f1a12249c3038701237a25320ffc8e7023a004c012819b123610a40098253049e00840ff8d089237239c214811d0caa193c32382510026094c00d8657049e18c4059831501d652ec29a8bab015e17842ed875518b624048ab8953128e23cc0bb8c5291cf047448d88d929e623ec4c586470026009432b872f0342310c4d148d79ea63d5438f89930dba25d2464c8d71192239c0b988e09237191c009811d1236178424080250342195c3978127003602ac480898f011223ea4c7c24f1c66381c9118e410aae2652480c013004a068432386570e5e24044c789b7188705dc470491b824e004c00d80ab0caa193c32386570c5e14bc62b8bab0c0e2662359c6c905b9181e359860691133ffc7fa886d8a2e3c320d1c91b111104761ef8c590bce18bc621886d024e004c00d802103460c7c297811d015a03dc82241a38bce310c43681270026006c0d180ad041931664368127003600842f38611063e04743178c5918860944009824f0a5e02b462d8701208a03e42188d0898cf183c98c4c5b9f7244847e982a11f85316662194b51291310e1f78c3e90db53b4a5a88d88347004c012860d0c22068a12ac2510036009412a843d1886094412a886c98af193c00d917098ab18342f08626923705d40bb891a98a7314c62a8f67095a3d7a62ac49b09423d82629ce0d1c1612547074c5183f6401c810859b1f11312e7ca8f912095311e0d38868837b06f494d4c3f8d924e1261dcc3b187d310ea0f83b8937f0bec7e282f71fc90bee17e82fb1f75264e4c9871f137d22a612c88a8987f09441278fbd1f9a0a747ec4c3b84a2093ca788fca987323b406388f497eb110c1738345042a10c420b836706d22fd406d80ed005130de61b8e231f3a077479e4c37986e383c0eb8f5a986f074c0e88e6c962f0d1458b833e98671aec7394c2f868a47bc5ae442186c211bc3b18005084222441cf4c2d802e003407b4c2b8e7a51b2491c9232312368a600c017001a30021d0c36107a20e82613d4930e5d308e30e8bba983f111c935482b9056239260ac529090e147a606ccf90f6930262238115047d30162238014980318745c5811104811b3610986cc97ff06ac7cc430186024f6a5f6d53b17da25f25fac2e717e92ff6173915917eb0cfc8978293062915fe2bf928b0af52fce30e8840802b1874935801504852fc6308949e97df5694229491782f2245a5dec1ab17792fb642987c497d31cf40de918a97cf0a9c92740d185f603425f2c0b7009200525eed10b17b70fe41174bd78c920f4c1b0864b0c7e2c425e9c061249d2f3e36786ec95df) (ReplayFast.packedGroup 6 0x3f5c7ab81df005e1294153805b26c60252192c5c700a60b54057867527f20fa4395875a85af3d5c0b78fd71fce0b5c80c93eb27a63b44808832520420d5472182cf008e269a1aac2f700760acc09a81df00ba30a4047902f0f1646145e287511fe50c9601d832485af3d5c0b78fd71fce00ec16b9021064b1af472182b30d7a390c3a78755205e3fcc12b886285af3d5c0b78fd705ae3f9c1928e43059e4dba192c5c701020acc09d84b703be28244ee82cd04190b5e16b90211fce0c9472182cf256a415c2e99010864b049c291803b01020acc25b81df02b6025c27d878b205646143d442d7824e148c7f386bd1c86056c15984fb27ba40ac808866705f20e6a12fc2d71fe5095e0f181dd20424a947ab416f819e3f9a099c1ef1ead034e2ec8bca819f034c80880cf1c864ad481481331e3650fc816832702de049c0a489d51da105be0b79003019e390c069901102663c6ca1f902d04be406495a9029008e01c412b827d0e1e311c25a90208267033c72180d3202205bc80192b52052097c80c829d064a2ba432681330fba3b443fe84fb06aa09fe17c902a84bf033c72180d320224ad4814868d0cc60a7412f8a9d1e35097e0678e4301a640440b79003256a011c038825704fa269c0a6882305b505be0678e4302de3c6c13f9019029a097a13fc16f1e36034c808827f287e40b213fc16f1e36033c721829d0d2613dc13f8ed1008205249b38c57205113de0699011019e390c03884ab1445097e0b78f1b007e033c72180d320220a749e992f7205240b412f886b0f9a4614091887b11e64b247c784af2756408212fc2f305f20bdc8158ed109ee535a0b7c0d32022033c721807104ae09f4030825f1da201044db812725ee40b48c190290e1e05bc81049b7819e390c01f80d3202201c44db901917ee288e8c19028936f033c721825f1da20184192810108ca034c8088071053a09f497b8653029e40b41a1924f14461f6c8c287a90c1240ac17984f7144a03ec2338a2717c64c3a12fc061019e390c0699011053a517c3e68123249e04e697b902c819f033c8148139200600c40699011104e04bc12f40cf8272400c336803100b61a34259877d2252033c815902d0c671bf480c413980b6034c808829d027240a4319924f15d240b4a1f8f1a8c6700c43ed918519561ea4141ced109f640aa09cc03100b60a7409c89b71e360c94577878b0f12461409187a9050640ac31984fb27663b424dbc0d311ff4f4c808413981a6404409c8827a7a63c6a09cc827204212dc09c9018904f034c808869f006246047c78c2110371d547f9425f864a0a7412f87a92056206c81486fb0e0240b480c84ad136d206e14e868d0966209c091881a85af1d54810425f80b61f343ea8123247a493c5748aef205a40a425686ff203104e6069901127a63c6c14e92b527d6411476882f71d6a31d2069cc730272034c72180310942126c2529019200640849f592a51da23d5c09a87551c863fcc0ee86ff184a40b2069c13918e61a64034829d04be400c01f8495092e406481080d3245a3fcc16b87db0f4f46149e8835f8e9e40ba16bc28306be4eb41908f1b1f1e01ac97193b884bf04e4639869900d20a7412f80d3203212748109245254a40bc7ab91cf06ad097e63986730272011c240854b053a097c80c849d20424ee49169245254a3e3c7f9902f1eae00ec0af81d30f4d097e6398069053a097a09ccc7300d20a7447f8e430272406416b900304bf18d49f5902b1da2097c63b87cc85af31cc47f8e43027240640698485053a31646368ff305ae07d405848ff91fe31e480c48ff806231cc14e850d027640b447f878b230a31c263cc03118e60a7463c87cd0f5231ee380902a98f301a463bc123249e31d637f902c98e740a463990290d320a7412b827d094e127c24c84a31c864064801902101a631d4023870f195601ac3e68f1b02460d7a63ad02904ae09f47688c73094e12642518e4320064084069804109ea1c3c6168bd5281e1854218857121f931ce34c8069053a50b440dc66324c1108609193b515d23c6a09cc699053a143c78d81392052198c605842110f24ed47684139853a143c78d806b02723b4402093b502921f3440d93ed200613ec9b7902b05ae199c3d482f91fe600ec12e8f5706f60d6e988902e82730a74286902d02720bdc63987d10ffa0d6a639c03718e31ea437d902a81a71a6414e814f029a3b4478d82f7006e0d7cae180d30fb613348019185265a21ac8144c6d98da3d5c3bf9391205e1d3c8104c6d8d3201a43ba87db25b1315e14e92b518b201b49dc80ad0156408416b81ef18ae3fca62cc29d18b20b5c916902118d717040fd8b1498b309f41de4c57a7223d5a623c07104ae09f495a9029015a02ac331912905b607d40328f8e98873c6c03a8c3f8a1a30e68c19010936f23fc8ef89b68d0f1a1c128813b097214349fb86b7202201644408f8f247a2f9404b8f5703be4b6c2d6902097a70a6c16383111fce3f5c91c8bd31e3530c69688f8e984f3d5c3ba887a903b20743c88ed117ca3d5a603c1df03b23d5c5f28f8e97fb1cdc1b483ba97eb05e42ae4be78d864a3a5edc00d22e52ae6297862e8483090411f85ef17b513c623f848109e2139c2b1860a947700cc25892bc940301149df400988a20b440044421856a2802189c4432ac6)) (q (ReplayFast.packedGroup 6 0x23c003805100de00dc7e4868127f20b1c13c8193015d00de0d99021011e00d40178007262240bc32f8283000e4c44817837b27a2097401b8ed109f609fc7f34283a30a21ec44980d08367001c988902f006a00bc32f80510ae246ac9fc94e11fce13347e4902b05f20dec12e87d1230a222c43d8c3d0dbd023e7eb8007011e15c49fc809782de3f22047c03507861ac400393110eb900d60178007262240bc32f8ff3011e3f2412793f9006a152c2b882d1058a40847f38e431fae12ec02d9435225221e443f8881205a048c8ba923d15d22d0c78d8ed1287e2f9460381fb0ba1023e7f9802f000e4c44817865f00a2023c04b816f1fae0b2c7f38e43006206cc2b891ab29c2133481587a905f21f448c2888b10f61b7c31b86b68367023c1658e4300623f9c04b9021075a3e3c02c81d9182211cc1414097811e00e41658e43094e0342047c16f1fae023c7218007262240bc02883df012e15c4a70817b8ece40aa04bc02f2042095c25d81d914a9023e003844b007305bc7eb402f800e0a6c0178ff3006a3f2415d82a31c86112c7eb40358d022582017c29b000e014416182b9055a390c7e48fd714021a049fc819304f1001e0038fe6801349347eb4007812e4044017808f1f92014c0038f1b007240a47ab8009248a40bc0bd9019093e00d20bdc9a7029a0b4416393b91fe63f5c42e8f8e806b00e4814808f1f92014c01780071e3601ac00480d3248a40bc32f809720221a2c01a86b681a70a6c15f81b2806b023c7e48681005e00248e3854b000e3c6c03580531eae21ec43c87a501a609e405780ad24a20db40e781491f1e3b440af803502f5034e091802f011e3f2404b901105360b1c9368fd6801300e4017808f1f921a049fc918901a600243af40d3811e3f249fc854b012e404401c90292042128c0038f1b005e01ac34080530ace40bc32f875d05a24e5c13c80af1f1e0db40e7880c812f00bc0478fc90d02001c78d803920523d5c6708ce3287e170c247902d23121ab47eb82a9012e40640699021096a4c3c810854b0b0e14f40048ff303c245dc8ce40d38d02123c3568fd70b861a14035805301a62f2c05785870b5a0b447c792311fe5025e34085c3231201ac02989a7029a139c16880ab261e034c10385b70a7a15d495b402f811e3f240038f1b007240a47ab8ce119c6390c017809705ae404416984b909764fe48c49019204215ac27393f517950b4e7eb8e4320520c941d382d30d4a40b2192ce431fae016c81482c106490b5e72180971fae016c01c902905823d5c01784a705ae0c9680c813b280d0b5e01c90291eae00bc0478fc916fa40ac3b7813505ad0b4e346805b00a60c9c89485150cba3b4481584fd06222eca04bc03920523d5c017808f1f92025c81582d320221dbc09d813520320b5ea1b8ed085a7001c68c8f1a812f00e481482c1011e3f2404b923d11022df4a129018812f00e4814808f1f923d5c04b8b7d2031025e16084b90276134404b8f8f03ba0eb47f9408f800e3c6c01c90291eae00ec0678663056a3f5c0478e4305ae40ac33c82d310f64614655886b1da20bcc02684fd17662f3c80c868720590b4e7219029056a0c941699010864b033c68c8fd685af390c0678fd720520ad401d87a9230a21ec1698d1920210b4e2538800811f033c7eb9029056a023c8c2887b1a320b4c808408f856a32ac43587a91da20bcc81584fd2471001e0038fc9019e3f5c01c9029056a3d5c01d808f20561ea48c2887b007240a406882d38cc61a2c35a408f800e3f240678fd7007240a47ab803b011e0ca481686a706420ad4331867909f63b4409580b519560bdc47a87d5099a48f423f800d008e0a6472182e309a2095e1d68f8e830f1ea417c8944811f033c7eb864d1da2023c068d24d2021023e34582b50cc613ec81593710f51001e01c90291eae1a040478035005e3b4472180071fae2ba40918879030e4044287889f2031001e340805319c2001a047c68100a633840478e4301a2001e163806f000e095c49840d1811e390c340803920523f5c57487db02461e5443c81872022143c80c86352312227c81584cd1da204ac05a80d0830f00e48148fd705521a34340805319c2338c2e1848f00e21a948c4902d030e0ef435a8b190cbe40ac275902e830f01c4168939704ee09e481b8187147a0e34a58408f8d02014c01c90291eae3384671812f0582023c0ee81d103be3fcc7c79021075a3f5c57487e1247a0f1cadd9019094e13c480885a728c5095e80886a700a9023e1608bc71fae04bc8c4924d20221dbc287902b09e6406201ccf5700723c6c7f3808f20224ad4721802f025e4f747eb80cf054e3f24029918327f201ec2a58f8f03a2057c61084d11fe61e2c16987a525ba4aca047c0391e36023c0349018811f00e40f840698dfe015628b902c80733d5c034807300d601dc03a8f8f1c8640447eb8fe7005e0154153837920424974817881b005e0a9c1be8039011e4062034cf5719c20b5c7e48b111fae460c808832500d240849fc856f205e3f9c1aa829b05aa0b4c7218ff3005e095c1be808f20320e6c5d7408f84ae4fac7688135011e0e6e3c7880f07950d5616b8fc9064a40847f38ce116223f5c02993210eaa02bc7f980b31c860a9412b8a52836706cc7f94325a30640447f382d71f920c947218ce11622) (q (ReplayFast.packedGroup 6 0xcc1668ff3001631ea01bc007200600bc1678e4300660b347f98fe705923f2401b878b0f1a21648c287fd001640ac37d902d058a00bc7f382c91f920a6c1678e432032023c068832906b100de0039003005e0b3c72180331fce0a6c57788268063001c801802f059e390c01982cd1fe63f9c1648fc90536077401b87d5247a514c78d88ff093629e2017cfe700ae3f24018805f1c86001c801802f1eae04bc1598f1b27a6404424d805d0f221dfc14c8ff280af00c402f8e4319c23f9c09a812f1da23c6c0258075137d00de15b825a806300dc02f8e43000e400c0178f57007a3f9c0348f1b00ae00c4412879328a6024415e84b104bd00c67f3803118f6017c72180691e36015c01b802f1eae001c8018ce10cca50a4810874f205e11d45938c2909b6126c7e48ed12022012c03e89be80d300dc02f8e43000e400c0178f57007a4f4c808849b00ba02443c5878f10b2203c01b805f1c860b041e48ff280634064018901900be023c0348ff31c863f9c15e8007200612b4141408fa032390c09d8fe680d3017c72183ad1f1e01640039003095a00dc0178f57007a02443c58859164e0a6201bc05f1c8600bc7ab81dd03a200da02fc007200600bc7ab803d19c21fec7e4805f1da201a478d808f1fce3c6c7689019025a001c80184d7016a19b417b915302ae23d43cb82b1103e3fcc5dc922d09524082047c007200600f4380902b09b60bf47f39153011e1e64808888d25ee4abc816408f85fa001c80184db007a223c8a984970f3240843ea874f04c640ba034c05f1da2001c8018ce10ff63f24336806f005e3d5c82b8fe7205a30fc80c93d30e02404481584db0a124abc24b888d2042461c3a78475205d017e03780411a7e017c0a4932280bf3c6c020806f2032023c61c8f8f00be001c8018ce10ff63f24336806f005e3d5c242849502a6408445d8069015d054e0fd91d280d333843fd8fc9005e3d5c7f9820700d20d7a047c041000e400c67087fb1f9201bc0178f57075a3fcca2a9011092a3b5c0fb8fe720420ac49c84069800e400c24a877f05623f9a017c251000e3384671802f0b0e01a40478e43120a01bc021930d2042245422181fb02c207bc1c78b1d076600a4547910b05da17e42f785fb082e02fc1138153073203fa047c0692032001c8018ce1010200cc256808f1f1e01640bd8fc927c225cca098ff300ea40bc0eb8bc10cd202443c5885908e2135426b902b11a63b420bdc08f1f1e01a480c817b03663fca0bdc007200612b41c3878b10b227ac81586fb205a1444068c007200627ac81586fb188640b2047c02f0b0e1a8403c808f22ae4042047cce100f225cc7e483ad1fe6095c003900300d24064256825100ba20740688f1a80ab015478d406980d240843a7902f0e0205ea034c2ad1c86001c801802f0b0e484c808849b0e0240ac1288ce103f60eb403c8ff312e601a412b81e31f923c6c26c808e855b00bc2c38905261a40842c281fa805f00bc156800720060eb47c782c1104245d43aa8751204240bc25881d90aa21742162c00720061c047f3902b05661e6a160c00720061d543a89021166e40ba156c44b1c850a663a8902e8367001c80184ad007e0eb47c787550ea2408481781d91139034680c81310202001c80184ad01020a0a017c00720063fcc0178e430366034480c8bc1095a095c141c159141103460d98f1b00d301a406841b3805e390c7f980072006338403a905712e63f9c81682571f9200c480c93d30e024044815849b00ba1a443cd91c1091100c682b902d0a1a0342017c58500de245422193a10776010c128806f06ce00a448a8ce10ff63f244829021000e400c991810f174e034424284970b822c545af82591671001e670800700a200c472181b3202200bc81492a5265a4084988902f05063f5c35087fb0b8a112c03782cf05323f2480c8ff3015e16140118be906f612740fd8b5e85073f9c003802f205200c472182830b0a3e3c0678fc927c2262c7f94283805e40a40188e4304ff0b5404b41b38062390c95a802f205100c6017902903663e3c01893d9202100c6003802f205200c47e493e11fe6338402881b31f1e2a847eb82ab254a40840f1824f094a09fc78d8be51da24d8c5e6427f80623f24017902919c2001c02881b31f1e2a847eb92a5204212949f08ff30556078c7f38a89025e51243f041b3800e00bc81492a5204200c47e493e11fe6078c04081a7041606cc80885c103f60f847eb82c914b6095e15e8fe68367001c0179029254a00c47e493e10102069c10590211fe6078c339805123064f749959311090200647eb902f0a960aac405836d1436440c0cd4031805e40a4018901127ba00e2018c257000e00bc81492a52042129402e803103663e3c0ec80950f161e248c291bf25a21a448168c711fcd06ce0b78fd7000e00bc81492a520420eb47f981b306b50976028932a84af0acc7f341b38cd600c4609837b056e50720c9cf8f17ca3c6a047cbe51da100de12b8ff2806b0b047f3402f800e0144988902f0cbe00bc01a808f006e390c0c98fc900624f448c2887b036653848158b19205a09fc90c825c84ff129c12ec96f202106ce0c98fc9006a001c988902f005e00dc721803127a2461443d87d311320dec2a58571134212ec8104193800e4c4401a83c30d624fe42b8875c806f) (ReplayFast.packedGroup 6 0x4c569409180262a4a047c01313a101a60098a8a80cf004c438406580261962014c01300510186032927280bf183c31485fb130a03a4a71865480bb09648254037898634aa018c5ef0485008637988ae802751bc4d68251006e093c02f805d004223ec00989990062023415282b11c89008602e805f135a53b401b829b04a6093c46c88e101520084a949105085a1bac92d405d80ba017e4d683d30041006e29a8158802700dc14d8013003602bca7680ac80bb30ec01bc64712ae252401b80b280b740e402d907905423a7a02dc2bb0546395a02bc42f125d01568a28228807f186c2ed89d8807b050c60f4039a3ba182a01bc3e5004100d630e852f0c5900c6128824f14a223b408e402f84d23102011c70b0d9e1c32005c119022e00a45c693d680131b24003c2e1008a0b6a000cfe70012002c8148007200600042598e430932404403884af00624082004c00b2052001c80180010932404401786611106002c8148007200600042598e43093240440048fc91fce011401b92f700e212bc81080350b5a3e3c4798fd70d5a2fec16383a7153e02bc011831326ed00d60059029000e400c00084b31c8612649879010801300dc7f98001000e400c00590290932404401784af204212cc721803503ee07f47c78f5723661f3409193ad001100d600080072006002c81484ab2032126480884b31c8601c43298ed11fce002c8148007200600042598e430932404497b902d0cc200d201bc00b2052001c80180010966390c25590190932404497b902d00e212bc81086610402194c7f38ed1290a3f2401ad3b3019e0bdc3e88fd70ffa1ab467a83a71e3500ce39982428003002c81480011c8600d401c8fe7110248f443c8123006e404400390030002390c019800b20522bbc78d943f074e40b435680c51fad00de01b8007200600047218033001640a466f805d0d1622143eb902110f621e44408859237e48f49de8af10726024c261853b10261d4c41c902f0ece329c09a8fe6806f3fcc00390030002390c005902919be00e44408037202248f45a78f8f091a1d7a01cc0072006002c814866124321ae40179010806f2214226402f801640a43468008800300e40008fd700de00f49548f57006e00bc808800b2052001c80187d710f62164593902f0ea6510201ecfe7006e002c814802f20221a2c0008fd7000e400c16382cb1f923fcc01e87d726ea309a01ec2c71f923e3c033800b20521a2c00390030efa00fc3308cdf0fae21ec43c8859230a46fc5cc86051956182424484cd098614ec76882f3247207c44b44039806e002c814802f20221a2c0008fd7000e400c8108039058e0b2c7e48ff327221f5c7ab887b10f21dd48df8c308073408401b800b205200bc808868b000e400c6358585245e3d5a01bc00b205200dc7e482b51fcd00de14d802f00023f5c037800b2052001c0228fe7057e034c7f9902108a24e5c22581fb0b0207e42e08b7e80630ad406980451f9100be0048001801640a400082a91fcd0006017902b001640a400390030cc23f9c0009011274640b4319800b20521a3400390030cc2302c43c928308423b42000c16f1f923f9c022800b20521a340039003006e3c6c0008031134e3b449419018806f001c801800b20521984030912902710006038816f1f9200bc8158fe7008a002c814868d000e400c330943f205a44a4964800100ca21ec43c91411f1e216409184cd17a63b4494193ab203240840a68bb5026602aa017c16f1f920114127800b20521a3400390030cc21adc43d887910b2048c13a8ed1005e404401882d11fce3fcc57492d71e363e3c0a48be527723d5c40c90208063002c8148007200640dc5cf814920323f9c5fb8f1a805f001c801800b20521a3433086b710f6216413a8ed110f210847f3400b80163f5c04b803720421d540188e43006e40849d78f8f00723d5c0af8007200600f40178ff303a60d241af40398062390c01b9021275e002c01c403780163f5c0188e43256a404434c867506da00bc0039003006e01b47c792d110521e949508f5700734f841de40378062390c33a8045005e00dc0058fd7015e52d41f48fe71fe60a94583402f806e00c47218007200600bc8108497256a404201bc0311c86002c13f8fd6805f00c4721802f1f92011401b901100e21a7cac980ae806f00c4721802f1f9201140039003092a406437f89a700a900c60058fd7007200c47f980072006002c7eb803700ae3d5c0ef805b14760a6202bc0311fe6002c7eb93e1012d00e61538fe6806f097c018c00b1fae016c00390030066337c155802f1f9200dc01887db0fc2216491e882d1836025481081cf03ba075c7ab8f8f02c24a1c8bc9011205e47b4334847124f2130c2a689c6806f001c801803300163f5c24d84b12022408494393d3006e3e3a018c031202200e49ec8f8e807300c4808800b1fae001c801803327a600de7f38c211e3500c60058fd7055649b2017c0390017001c801802f05360b3c16482cd1c863f247f38ff30066002c24d84b12022408494393d31f1e3c6c0eb94530f4e1e2a005c0311eae001c801802f05923f2433682cf1c8600cc1668ff31fce0a6c1288037202201744a38ed100be1e2c8c2800b00ae40ac80c86fb0ba5017e003900300662bbc1c3819280af001c801802f05923f247f382cf1c86)))) (q (q (ReplayFast.packedGroup 6 0x4c940b5914f064a0d8c0b8845508b6084c1e3884f0ab617241a488de86ab0c941938171070e24949a9847112760d544834387864a0c9c0b8845508b60e1c10983e5107220f44248853085218449a99325127205ac2e4855a88530c9c0b8845b08ae248448885c90856497a1f2c363064e115422c84dd09be1b74060914d12264d54488438786c60c9c22a8459078e20e426e84df0db21b74060914d122610a49bf9344864b0c941c3892d064a0c9c9a9893f04261844992816b229a03041b1817108aa116c22c8865102a214c41f855b09be171c55c89c4870f0d8c193832508ae116410882f9108e146c28c81010dde1bcc4c4843f22ce52721b1c523064a0d8c4de846f064a26f431785c70c220f9449043638a460d8c237838688e30f5c193446f8c5a187431785c7064e56b41f289b106b324441ac88ee87cb0c9c108835b06f610f41ec94ab0e62069c99943878a460c9c19285290a4a23ac4e2914f125a0e1c23743638a4618bc2e38362879b0c9c0b888ef02f20f3447c43638c22183c1b18523064e05c4192845508b6116443288530ab60f940d3925f08e224b448895ad035623ba238c17108b6115422c886510a6156438e855b02d60c9c0ba81792b5a21cc47c446fab5a243a1f2c171064a0dec49695ad02ea243a1b1c2110a4a2492193c32711fa0d8ca56893486c70c9c47e83e504260c944d481711336172422a845b08ae1164401837b078e20cc1b143e5864e23f44cd852908dd0d8e0d3884f097a156c04083df2b1d0c9e19289a9064e2474108817102ea11544cd85c908b6156c1b1884e878f116c1b1c45910250c9e0b883251352266c2e4845508b60f1c193836310b50c9e19289a902e2266c2e4845b08ae0c9c2cf8935034e187443743c78c2205c40b58177189226321adc45b08ae0f1a0b8c17106b6269448e8325135217844cd845908e224d410994bb11b604141f28d2a88e317843ec435b82e20d6c30e9353292624aa1adc17106b626c4488435b86b656b44d8852302e2115c22c84710a36041426a447184260f9617c884686b705c41ad89b12a7224aa1adc52308760d6c29a821307ca237c46385cd03560dea1f2c171064a24b44e493530bc224fc317843b0a460d6ca5d88ea82e30f94a5a817087cb05c4108832508e227244dc890d07ca0d6449e925f034e0dea1acc43b06b225f2238c5e129261874a5d8211064a115422d845708b211c449f893911e2233404485cd100620cc29484bc88e30c9422d84590876200c3e192f111d625f4463417184220c944cd89a5135205c449a861d0a8e23f42e6837b034e21ba0b8c211064a26a422c845b02e2267c2f687bf10061f0c21d897d11fa0ccc23741718bc20e6449a843b064a26a4108845b08b2109440185ed0f861efc4be88fd10d2088c0d3816b02e111bea7688da8733178430e89d8870f084422d84590bda1efc5e89473132d0c962ed83248693116c22b8459020a0d22192c3250c360e1c192861b0c56266c308891d2976236c2958474870f27644cf43258c361f3c192839908e211bc22d84592976232c46682110876204c3da8387176253044684471942a522c317848908e2135629a88ca891314d4463447188aa116c29a88df11d227e40ba85cf0a250e66237845508b211c450a948b0a9e049c22a8457124224ac47780890b9e0e62238c47508e2244223ac45508b2153a237c61b0c56183c30889250422522c4e0845b08b252ec47182f90bda1f0c3df92f113f211ba239c4c500c911c621d835a88df24ec50a890686f7116c22b837a80bf505c02f44518c2214d407488772a8a2eea226c04d2229112e4228518873720dc1cd4421891645cc31f800d08fd0fc623f864480f701ec8b843e587ca173c2e689c887cb24342e4890e870f0e1c46a43e18d520e9a129c4312202036c87e80ed04a50f2e23e847b001a4e7a1ccce391ff20e64803435b820a0d6a1e4c52520090f1e17c94108737115422b808909790e66023839380e202aa1c6cbdb08f90e1e084835a86ff1844218910104be43f21bec3611b810dee17c885b0b3d0de63d0833286c721442ad40358c1e00d21afc61d0c2218b21adc45708b2459411c43558426116c22c85cb10060d521acc7c50f020c9a1aac85b064d0d26a358814864f116c22b81ab0b3d0c96291862e83db021c1e281ec863f09a436282e283ff16f40ff431386c20f3c6738dd900510bf617383fb06ce0c5c897804b00510be622c845b10050b5e26182390f861f1c41d879f0f06137c09f849b0a350b4eabe916c859b07ec9a680be859705f40fd42c98c3a0b160b7824285831bac8a442ad809e4aca155c431045d0aa608a83428543179c18f4299829e010403591f9011e194a141c37f04e909fe388904e84eb36bc1304263829236ca009c2c71401002e009800a84bf004c5f2425b8026300212bc013176d094e0098c04802b004c00a425180262f5a127c01308dd089e009863c83f7004c2bc41f980260d8a0f8c0131dc107be00983f08367004c5d1419380262e5a0bdc013172905be0098b8c82bf004c5c5415380262e1a0a1c013132504ee00989a28273004c5ae41338026254a097c013141504b600989e4823b004c58940d380262652068c0131605033e0098b00818b004c57f40a9802625aa04bc01315ed025600986e68127) (q (ReplayFast.packedGroup 6 0x2db408282d6850b179c30e80330a8e18bc4ec8ab516ee148c5b68b730986119c2a741af844a00840a38581035e52b41f785e70d921d7c3988b4b1a5e2b920d7cb0d069e2d2a019c44705ce10c42db8033069204e40af8435221500ce0d7817d006501ce54387b48043051ca5a81470b020084112839b16e61744572843b0ba62dcc2f386112a5218ac5ac862f0bf2148c08284c300e62cc4065947b0e3a1c7c9148b7680e72db4a948b590c222dcc2f385b722be023c155847d16ee1c7c2338f25211a01cc14c8bcb04161d4414245d3956a10946c645d196e6179c30e84472216040426185270fb2151c55a8b77084a03245b6846709be210c3d187bf0282511410f808116b205aca9644f988ce137a010c581028e08942e88ab5084a2d2c2f384f9020e20ac5b9860f13b214bc1508ae51a2200843e18b310f421bac5d080c11aa517462c081470c22089415081210aaa3c2a0c8c191040d17161a485f902fa4c722e1c6c5085655aa2dbc43128ad0fb61f68a128b032deca5a81468aab04140838ad686ff149c082837e8a1302c4726443f8ec6466a129c61104a505c60b8877a8647549465842c185d205ba0a3c509044a051c53a8581087e0c8c01a8a49149e4bc43e187a11742553c06082c114c510fe2c0814714ea14241128a7b06462924212843f0aaa29ac2db8a4f0b8310ec6c645b78c3a524c9a285b68b03051c53a850914ce08942e08035149e040c4d88a490fee1f0c3d0954f0b0117061128a671362292453d85bd149e11049a2881714c516f621286068b6f298ca4b8a7c8b03509c5314147a8de051a27bc70d0db204b427b451582e605d45b242f58e3e4f6a0a3c2f50a12089455a851516e614bc31785c70bc22ddc5b689f902ea02243da87bb0f721f043cf87af03ce16040d3884516da2ad4112861d0b6e2cc40638529027e051c08094e7088e091a2dbc52f0c1e18bc5b685e116ee089437585290b6e2d2c2b3870d16b2067c3a7894a8b6f041c379813f0a3a030426085048b4f1e7409f4515844a2ad419987b50f8214542c0d2f115c9145619987bb107e1e7c3df80c9042214545a5858119622cc22c0c44705ce149c261896309be14e45b684650112119c09f8b770af3040430685e1067e0d142bd86a70dea05ea2b5c34d05ca259a2b3c447042e1bac21682e7188a4e74661898301e203446908c2e8a2b041c19980c90a4e1eec3cf8515027d14660ba95aa85eb26c417a45018fee518409f437f8f6e1fda17ac37f0a122b942b38519044a10ec65987c911861f1c3c1879f0f8604144808b31084614bc109861116da0224294897f109a04fc17a8b0d01820bdc3bb8fc106ba1b246b6870d0dde1bdc3b6851d012a1cc4260853f27f2140228cc5090ace14bc1bf8ae502422d2c21b822502062db404485291bf625fc05894e716621bac28c82d585aa1c322b3c22506fe2b942848b730876159c0828527098632cc3e187c710761e0c9be851b0dde1dac38587091ada2db436c80b10112137474c84970e923a3a2b3c43b16e618442918b6d020a0b5c06080cb05562cc22a8d40f235649621bfc5090c22089430e93530aa2111c5f98c1f0486045c1bf81ef16622d641af85230a5e524c5b98b770196130c38f947a8aa314249a9822516960d7c2978b73102e2cc427ec43109f914660798d908a2b02245b645118512201a287c147065204fa284d46f16f513f6308946521fa01242754195885e51943088c49032a13ae22282c9016e49aa21ec447036e0f7c5fe829707760fae08e82fc87ab10f41ea9432844b28dc1129427143d089651b84eb13de0fac4ff843b044a28a42aa843f296a28bc4f0817317a256ac3da81a70f8222e43fb83d9295604041fd83fd077636741a243eb948a187401a949310c229045219497145d089627589ef084628dc37984531a5e22bc3e1873106961e844568a0f044a0fac36484f7a5fa1da2275c9b1146d136626184d588a604243799162897b184415044898bc2276223ac2652a0911c63ac86c312160192237c17b0eb21b0c958806488b71ce439a806488b30bb40b7417182e251bc4d7445786aa442a22ac43101ce08c2215c0a51bca027c014442983760f9204bc61f012e091a1f2c0dd01de00a21e6c67d08f50be643b80e90c2e505c0be82f8878f0f7c1064387886252f211ac1a704690dee29e85d72acd0d8e29384de84830d54120435b8ab2472457d42f9845e0fe41aa823f17ba06d417c815e86b3554c1aac111021a00a21a4c447027208fa166c111088a185411f910b037e17ec0fd82cd064904460888308864f1b74271432581264a5a17cc5fb059905c6193817108aa116c192834904220f1c42782f906aa17241bd855b0ab2069c0b581790e3a497c439893286ab0c9c0b8893924be069c1bd85cb295a240a17cc32502e20d2410882f90f860f1c3da8327087625f41aa8903251254444c84355869210ec192817104220be43e1897d078e213c418821d06c60c9c22a845b08ae172425e837b06b6156c04081a70e6205ac1e683ed04050d26192817106aa0d2449085c9070e08cc1ac839b8a5e56b21c3c921064e116448884291582308c42f810111961e0c695434986aa183c1928363064e05c422a845b26a64c948a7816b069224e446685c908e2156c478839b10a90d2619383550c1e) (ReplayFast.packedGroup 6 0x93c534844322b21a44080873706d208e429f87c3271629ca26ac44305120f7406293b082a70304010912f0c36176c0a985ba860b0c1453843c98d861ba43864305906200f4532830513b60f24526861d0986149c9f388470f4220ec1998a470c220aaca4980c114de13e453943c993b6130c29384d4860b14d41e48a4d0c3a0c121e4ca6509861bcc5f7852514dd0dfe38f8916860b524c537854d14e6149444b403d90620c1453883c914be276c01e835114a632c441c87c125e2002c526403d8792276c52f80cb1962149c1bf8843149a1e8c01e485987fa0bb466744e3a89a56fa1e4ca71292214d452f8a4d04261b741e48a47176203343dd87bf22c220fc27143c98a6a1844a9e8a6f105a29d424383c8905b20b4245454daa02469438644e38e3a130c271896308ca153453985e12b6d1fde2178c49030613fe0fd822e860b0c145388a6514be205c4ed430594e220c452f83052976176c29a835f0c3a31545398a4714ea14ec10884ff17610c165328a5f08461b741728a4d042610dc42c8a4717620334182879d0f6a45841a58a690f8222e438e8a530fee1b241f3832917912166308949f14ea29bc26188338a4a263a418d46f14ed0c76a04831c86770cec9c68090905b2f2c4124829aada1b2c6194827948e29cc0bc8a68904b1a94926834290470e6c88041e9878a07a45e842838cd60a0a410c821155605dc55d482182e605d45b041e982e607a2166c4250dba0b94182412f82220b34086812f064a024c1fd80e103f605bca69481f818a1d6240ec71f27f50e2e36c93da81871114218821701850b062168217088a0f4c1b094e923720e7c6a58d4707160314160481b879e53a228ac515155a05dc55e48198bd21e9a22cc0e7086245541558229022217d40c18a3d19290fd622c8c9485830b0462e438187ea0e02005c3dd05120024005897908b24c221b7c36f27e1203e903935d0341030e17380c3087e1ba408e80d11fa1203637281a081870b9c2228431042a44bc18b898301b6030c20b833f02320bf2405c4452216202c11f4603822a180c604880b8bde044416681bf03f6446c0a880430455200666180d08f4f1d7c1dd83b90d921afc680424f8266105412745b98b7216b43ab426b84d60b8a0c2c197030a1e9a181c35106051ff641f8cb08ff30a2416f47dd888647a23ebc9e3019a27ca3eac2e711ed1f4e221821508620b9c0738919026623dc35e843f04520474027828d04f11f460cb8185830a1f36087811300511ede23394da8f53001406147a788860d0caad82950125093e1e9824e8f4b055c0ac804101f90c165d880cd06091e7621186dd176203343da87bb22c220443f4949a8f370d2ca0d47998ed600023cbc0cb15011ae635c80c901962a5a35cd59513cd0e5651e86b887170e541c547958c2253fa2a3c4430a8d0b2622282c88f2701bc45d426380d6098a188c2e712f10946221825082770c4409d4463839e118a127c42d049d1e460b995aa8f1f0b1c18c478d82ea2d5a3c5c09102ad1e2602181508eff2c7c0658b468efb0b6c17080450155030e17380c28ef714dc38645418ff207242a093268eef1bcc501426f808a010c2d0826e8c6718cc3ac4775a312284418b476f8c2611dc2be43eb8de620aa061c29507d6030c20b43eb86d20a5c1f5466f8cde4a8a2a1c53d0e7e150c05542e985d202fa39fc047008615f22a1c06d00e252fa151c5430e7e242a113ca3d044d07fe0ff903f20c20a8c84e4097803e00449e180968e671ccc2df4739a5a60c6a33fc75f0cfe1d82399d3d90b751cbe0eb8e068e3301d403582e08e1f48947038e3103c238e2373c2e7226e02b4022911c8dcb08648be41a38e4e068a36fcc2d22951b1638580230df119fe33f845a8237511c08d81a08d7b0c6c33d83148d7300a41cd80be8d27034434946b78d920fbc9e546ad8242037a34cc105020e2b42349c6eb0dca1c1435f80648d231c2c38486bf02391a2e2f88c848d0f1ca436187608d0b11ec33e89748c53175c92585d70e7218a2078c47901e2140a340d3f9063119b645486c9124d19a65b58ab125122d4a333c0f126e62efa304c6090cce126443a4667a01212cc71a46099fea3fec2538e3281bf182406f8028849309244f689df02e628b2332d3f929c20c72330c31b0632013c51e465f8da602f426541c38396070c014465d84ca44121bec3d306f919661b083c08c131824014465592020482323c4c50a0d18f66a38ba4871700141c5463ba18a15b44b690b68c6f150c2df46338c7e1cba314c53d02f6116c23b95b48c1328f498546078a9e4b8c0d0460586ce0eda2ecc5430e350e6e06d839a8383187c223910b0486070409c45d380ee00a22e8c41d1b1916061d4843f01a20d022a7c019001a0682178c0430c75058e00f816305e1151e14483db27610dce1b993f0873703b4014428b8e32059c2a441eb87a64e820d7c087078a07aa010c021028e08942c081af296a0a2c1cd8b0d0bce1b241f7829925c21d8439480cf01a21c2c29786ed05de10d6221950e87370d4459842998d920fbc28887608517539c59841af828e52d40d742858516027c9e442678d920fbc13341af8b0206bc0a382250bce0a14572843b25e20a643e18ab50f4210946c68ba116e6030429786eb18cd0a662f39103220218bc5b980c10a46))) (q (ReplayFast.packedGroup 6 0x1a4103437181822d3459982e514720d3457384370206084c20f8b751a0a1b748d6942b0e3e0dc41bb8b79031a3c12447cb4d22061b345ba4559813e24ea267c71f0a762144456880305ea133c27c855889a714ec2e3890d16de134c447493d8e3e214445688030abe133c17a493b851e4f221b9c2e5083e1f9c1b9493988ce1724795436f8fce0dba49ac73d1ae906062f28180924b0fe41214191812a0194361870683030f7c0db8191030108260c6892503621794104839a9267036c497c2e7088610fc06882e7088610fc89d82970f52047418b4209a26e0822496c1b7262d247e48f89fc91f3084c47c481f85221cec1de477d87ba207a38cd3090e321df2495d58b22951b861ef80c50ebd11be370812d175211ba492c61528f124863dc87af03d9247e0838ad48edf01b40e64633891652a432586328e474884a38822a8d971dbc95b87230d950e1620d8259078a0e120a9c21102a524761fd9598922f09cc43a88128f1b209c488878c922745cca318077047d24460b9817715650dfe29d837e921f4c3c8b9807702a1243638f93a886b7119c38f835a8f6f130ca9888390f6d15f62be95348b3b1dac2ce42d981d214cc13d806b02b50b5629980eb0dd60b6446882d502b522be0098318914310b4494468592461a1244cc6eb05b2180c075939c88f3184c23c431da81e0c7242ec4432a55180e46888ae89ab190c26a4581803a180a0bfc01d02fd0a0e221858084eb19ac13a405f8a62017a01dc03b050518a6082803685670ad41598e9087030e0417f459181022262262c1bd004106c60d8885c84130f7c0dd8208837306e410b86130a7a187c31486e1098a22822bec5e5031a1854914857d0e4e561a1a4cf972132164484741818692060410348fd898651ea1acc01d07be0d623cec17b0ec1171688b81b707be17142f78189285e08aa2e2d117036e17121acc44506b11b5eaaa802086b306dc3ce820b226602841b383588743246c36b409b81b2026c08981f929ea00a20c5c18b085e08541b0844311fa0e823cbc797150a2b2a157d0651cce0abc853490781a20d841e9825101a6025432cc91b279d131e14b865881b30bb408784c701b202fa482d1cb28b90b0e83e8e5f0586424a414c7c925e11ca61b087dd000a0e7a365c0d111dd1aee12887290e4a050c48d809501a24f3a34ad56d10521b2c35d86949207128487048ff8be2537247ed1d7028523ee3a783a284d7028c1354801a7260e8a338c67119dd1cbe0e9872e88bf111c10b82e7188a10b4400845e84530114a0c410b82160a1a0c9c193045123e664488ca91ef25ec71248f58bd21d6a04dc15902ae026c0fc48f38bae3c4a478c6c90ec123be384870b11db1afc04a48eb816e00a246cc53311b123a6148899c91c70b8400393b891c33744adf430985b6001ca2d407580ea0c22396c26d0e59237e38e83d30eb1236e39582c081eb07e407a41b5870e2be42db817d0be606d246cc0eb0dd6557416c417f888a0d84aa983d1036e44cc088817e91ab010490848d38e6e4ac2468c53301d61bac5d582d8919b487c3c4c0490f11224ea0b8877125e05f41fd8e47112503f60ac81510a6603f213dc53301d2055a101c20302fa06241ac416380160f742228217014e445c0db95050bfa080c027835904f619040b148cb886e52ba463c53307ba1b248d0812d0eb122f648d8340917708344af8760915f14cca50489d83624d72447c41f0e3e223c29d85c929f90c0620f88ad0601226e36c8d52913317941ef8208912f1304232889a912700a40879226911f1c7c3b442c5888a0b12281c503233211dc239488d87f64cba445d01d1c7a077c7a948859e9e3ce40ec8e0691073a4486a84a31d012206028847e90ff3a7487882af20e921d60078bac8ddb19dca9b86ec90e705848f24871a4362dba435c91f076d1a8e3518064833700340cd431daa020c72434c40508160f6c1db486587be44ca431c82522e1217e087955a90bb0d9c0c094d290b749dc43445bb8a6616ea420c289022a0aa40888c0912f206fc1768029014605440ac804b2b2d16ee2228111047e16ec0ab4813a4424ddc0a8479d814e44622ddc1bf03f1163e26a806488f3140c2828479098e00a22bcd295078114fe364956a872b130ca98417f821a029c0bf82028483130c10881790a7654c440187b5109e22f442394450eda147429084d70b1e156a0c7c2e7031e26ca0dac0e706aa09040da8394831f10c42db80e70452063c0be87cc89f317245b7418f814e05420bfc17f031e00a226fcb33019a2ada235d20b19611066a2294cd17e90c962ea94be838314f42ea860d0c3a210460f81170382024c6bc832487d71afc08e8738860b1b0c06842d7898614944a84239820e10941f5403da8de00f20a9c2e50f3900f6418803d060a29c40a98a4d0472276c1298a470192149c26183330f7620fc26f84650f6a084440985390f3e111c173800b14a629bc233808b14e615e409f415394e208e44ed843b02a61064218846a82a710ec1098a710472276c2618527020a32cc3e187c710061e0c29c851b090a29bc16b803702a511ae6c68a468473524452694cb148e14d41e4843b0426110c1278a69098608e437786f501a203141b4853f14e64a240bc87b52b5622e440981a70eda14e42cc8bfd0e3629d43a9846a8473) (q (ReplayFast.packedGroup 6 0x1f1c55b8783042a10c49f3937d169a1bbc1738443005e36141a2913b062a1af402a944d00b910de2229327012e181a0a3d427086e2dbc0a39103156d051e05d8b5b169a041c53b812717a21ed43e0884507ae2b9caaa81470de6305221bd42714ee093c4808b5b156e05cc5e887b50f721f043d792f115ce5554005887103da2c3a215cb7b0a762d6c38f84f90ab91066a138a3901762d34a13818b156e2d6c1ef84190bbe10a613e8b7a883328e40c58b5b156e107c06485bd15ce06dc9f388470f4227a4103427d8bca09f45bc432d865a1cdc2a343f788860a240db895b261221a41b481172a1e170c06843ed8ce619e438643eb87f632da1ebc45316990efe5a68c0d13e90e2e36486708623110c3a084c6855706ac28c4055801a006402a82aa851b172c4aa40f7822e0b22017c02f2732110c14686f50b1e012e37493d4805f0c4405b804b042a10c41bb802f125d012e188828900960c3435980b702924da2025c311016e4e64173844306ee0c5c017804b01a203dc9c687cc86ef1b64374816d125d0dce6168d3e86e3156c24d81e686df034448d834486b718749358c1d00290d363b1876500c90cd61fc937e8483049c0c5423596f6058c120823484fb14ec38f81790422171c269841884832d3457382d516ea130c4198b6e846b2adc0b18b7b04222d343798ae702120f7c59982e5086e2d6c11a80a72a0a2734364947704fa1b1445d83350a6617943f88b75099e2de211acb4d0de62b9c0848b3305ca10dc58781bb122e0d2c78e9043242e253482b87f50e621f2411a83bc82c72dec5ad8ab72aa600740808b4d0de610e41ac85e516f209045ba83590bca2d6c55b841d04222364219801d169a2ccc17284390de6554c080844502c62c3c432834b07ed0a8638f85c900490a6632483df0dc21cec14b869b10b9026e44e809a845b01dc974407580660084aa8807507e5082627a940e83772ccca218b5a831b2a9c51c418b80661312047cb4d1a5e2b9a034cc9100c9017614b8930806700cc0c58068806701a4a8f80330bce2ae4019805d0c2201a45158b55011e2c8c1508adb045a2d4a047cb550bce161c21882e722be2d5c18e8b53105a082202ec0692a3e023c01987950bf2179c317852f0afa148c30882a100d2161c1ef837103760a64391805d29a22b0c5638ae104b2063202ec05d16e22dac597822d88d618a202ec53b0e3e08b411d85c906b62c24243805c847718e45b4422d84262cb459584c3287218a20ddca33142e27dc51a8a310dba084c3db408f8066179c0348431011e0a140dd420988ce172424390b88377110c1ef81bb0dce082a0d2c737121500ce01983d716b500ce034951f006506366588c6523a104de1f788f0806701a451c85c515ce10ec1ef803311561f044228849020a08ec0d38137031a4cda09bcb790a762dbc24385c90b3a3052019c033166601a451c813716ea082458782590b8a2b9c1ef8587020a0d340c685e5034a2dbc0458487282e08b410683bf06dd0d3651c80690b8a2b9c0828033166604dc5ba8209161e09641ef858716f20bd436c834d16de022c243941706de0dc6245869f0c650dbe7258d371e3d0d3651c8ae7020a2c3c139937728fe51345b7808b1c01082630b83df050a379414486c92ad60f9416d83090856286c91380bd0a0d04de1ef86dd01961ff44598afb05ea1c745bc818d0bca2dbc09b87610a56119436484e5161e210c3f68302806701a41738431088600cc38f820916f100ce218821500d20b9c221843f065a0fac4808b75098600cc57382130b6e457c5bc9531069a22ac1c58316869b531c3bd43318f861f1c456878327b64c4c9be432da7320a2435b80d080d30f5c196952900d22d04a5a832d0c220a841a68331065a01a4a9485e71646205c55c8b54869b0f7c198832d0bce1844a9480690862023c881915f21fa06ec88891ab041644c456d810316ae2d5449c8b5286630cb4a94806914550cb64d8806916b602ec51c4301a62a090c03ac3f9199501a603484bd00ea2d341f6806880eb01a41f68a39088a06dcaa9911707be04042f793c306022ccc1a682e5129a1cc449683bb00ea0fec901822e860310c4881915f055643f45ba8b79073605ac9f3853b0e3e01ac423820b10a2552a034d4b500d2179c3ca862f024217e4297857d0aa20cb41b8869906020cc41b78b488663148c38f8331163e2d1c3bf88fc86631b345968b69069a0cc2180c52f0aa20cb4308843121fa05ac1804371944228c45198a350b92119c0848f2a865b04844fb8adf15c22b8c34c893886030484109832d0d320dc45a48b4506022d1a1b8c36f06e22da42e48f1286e314ec109893d0f8634421b7c6cd16e10cc62e48f26865b28c45198a3506031724261853b12190bfe1a68b2c845b54d4116818d03620f940dd820500de2232034d4b515ce28e45a68213020610dc4478b33069a0b941ef80692a6a2de429d871f235a2dd430b931b045e05ac1fd83f9065a1c7c42883011006225c2af406995ce28e444783df06e201a45bc818d0bca06c4214820680d30374a0b861701822d3451c8103111e2ccc1a683df05ca107c29d871f00d205ac0be83e506621f9c42882ff0aba09642e39111161d01a61728437042643f41fd83f900d20cb63e187f1065901a638f885106e60dbc2ae8f050b8e) (ReplayFast.packedGroup 6 0x8ec3cc87c50f021f1c3c18b6f031629bc0d581050a3e148429185eb2a1a167a02acb53165629bc5188977160e5284058808700a90c8e5b7803f033108ee9788ade83df00fc5b7419990d226c45b4819903de130c5188527168a1bcc40b8bef165613f456f41ef936221a429a8199168a2da4a9f94bb29da17845b6835f007a2dac29d8adf035623e20ccc9b110d20664a488adf042654fca5d94ed0bc22db401e8b6b12b21f2c4214199936221a4518818b007a2da43088527098607bc595843104a60b9c56f877504264bc408287c30f8e1f143e588030f061ebc29c851b0476186c01088430b2e16245b585e1033215ec5a9871d035e0cc43648b06847721a41298adf04261844a4f884329262daa0f7c9b114622da40f7832315bd07be5b4852710d2184430e8bf3183e045c11d81ef16a6524ca99486993622dba432cbbd0041216e01f802088a71bac2294857891200f2424cd8d1461210e5b48cfb16d920ce2e58175236a44f2412c60d0bc21f5c4eb47ff8a6a35b23ebc5f12a41189e30d86268e5f122c32586490e5d1e5e3cb87d713f513e627c87ff1ec212e47b247ff896612b47b847fd8b862aec0638b3a8e5f45cc00b801911ad077e0ef803c88d311a4397846a8feb2c1454a802516351fb60cf85c50fd91fc62fd862a8fdb00f47a387e7961e0f145ad45c58b8a292c536817914fd171655f85c5155d1ede1a9806d07ba02ba357c6bf0e761bdc14b86ae8f672ac41ec80b315610c8e19192f08f2b532c0c5478d88fe3b6423e46cda8de28e2302d28922720bd226fc4df16e9163e2118b32899b2d6c20ec41d156d041e082810715b1106619a833e87930f2406886908543041c5a641a383462ca213ec16f0c0a00a201bc0bb11ce2d6a017ca3901762d6c01b861516f2062c38f861716ea09f45bd9555005e2b9c5998afb277622aa13ec0bb16b618545bc8a770c2e2dd440e884f10ae1f0442287b312b207b45738419161d00de01b8a3901762d6c55b86c904fa2dec4938a7717a21ed43e084cc84fb00dc51c80bb156e10941508b790c262dd447287b50f82211413e8a7712b22b9c20cc00b27ce2d3213ec425147223943df88b701921b241ee80bb16b609f409b92e10e3a1c9c8b08afb0db22ccc067841885432d6c1508ab6806f28e405d8b5b156e00dc5ba861316f24a243da87c1099a1b345bd44cd94724bc42c740378bde133430c8ab7084a28e447287b50f8200dc9788ae6806f2c3c51c80bb16b62adc222803714ee05cc1e280870486069c0f2403786f62dec2228425147223943da8845036e091c080803716dd1b365bc8b5b05430a845b7436389860d8a2c7d55515cd15fe412848e8afb1b3401e456d8ada15fc2be858f1d051dee8b791708e833e140e88f4a8dc3067c2b2948e8d9b067c38746bd869a2d4235bc353015d1ace56e8aaf16c6216c5d8436b8bb20dac0e6469b8886533a2bcc33925f5106e221857883db05dc2e581ec8703106c1c0821e8d1f1b3c60186f88c8b1a7caa343f18c8a0fc2340c78d12222aa2322c64500a2442231dc0cd143918e616e83af05c518ce976862a8c5342ac858849b1cd9142614d8508887310e45a646078d9202c22e8c6bf0d860d322e2c17516cd170e06480cb098d16f65b880c9156516de6a78a388b3b011c931446196da1184558458f8afe127c74d457f8ada15f425a849d1d0915f625c84b7120515b644190d50976129486b455f8ae221ca267ca690e3e29ca236c4cf0c7615b423645479f1a151c71e455d967a0e722a3c1d11ea5141e7c581d11ea113e67058e0f0956384a0f1c1e31f11077e44284f903a2077c7c444f99c72075470c44cf8c76133c25684951d09133e73c84a121750e56084916311950dc62f9932881a70f7406941a18a7a15140d042cb82de4d7401442c1879e0d842228217085a0b046a58d470e4a03144748ba484b70f9c3af418984b6187430882cb03120d545ee4237aa021a020d1c395046e131c0d183710b8e176c2f08acf06fe2b321b8c1a31592131c0b9836d039e52ec31789f30a5e03ec3cb8eb31d96067c2e6948b159d068e1b681cf06e217843069493291652ec31785f90a5e00840d584cf06a615fc90f81a2899f03ec2638f891d6e173434787fe86e3131c1b681cf033e0dc421d84cf297618bc50e852f0ba22cea267c43b02e6176c59f8461835656aa1b8c17325121ed43dc87c110921ebc42984cf1e9e176c27c84610a0e06ac29d83710b3d141e5798631166113e64ac8b38899f171c2e794bb25e22862230c3c512110e5611b83950b8e52ec30e9493099e18741ca836d039e067c2e384c702e6276407d84610b9e2cba267c61d072a171c263817306da073c92f9493034e067c315860f01f618c4058870f078611842e78a1d01120792230cb3508c228621cac4c7099e08dc2ed85e128de08445988b2f006a20745968395109d139629a8a1689a705cc49089f4899f131c0b9836d039e3d3c0cf82370c3a524a11bd46f166504f621d813d046d131ea378a9a898b1cf44da43818f761ee43f48805070112f635c80c7154911ae2348e1903ba3ce20f0c46b11ee078c0f08e0488d738747cf81df1e75114e297870c873b31345cd81d118fd017620780050739015612c8e1a805f509caaa80bb16b62b9c21d814716ea049c97885d1020a))))) (q (q (q (ReplayFast.packedGroup 6 0x17ce2f987f08c4f422c84984972139185e84484a321090a765a48a35069e2c2a0ffc1ff19ca12d4254829c8c13047418c429da0d6422c14e9048897f418482f849720b9015625f8054810b021402a44b189620152259c4b300a912be25780548117022c02a452b8a560152292c52500a912b62568054895712ac02a40838106015225bc4b700a917362e680548b93172402a44a7894e0152252c4a500a9128e25180548943128402a449f893e015224ec49d00a9126e24d80548933126402a4497892e015224ac49500a912ee25d8054897312e402a44b5896a015214cc63f053111768b7845c84ab0d8412a41f583ea1eda13ec44504f912f609384bc8597111416544e589ca2cca1adc19706b517ae22189348ba70b9c42c423787a2209a0c9d40f046d0626217819282fb05f40c440f781ee307a2d9d5531015157e0a488d483e707cc2af44d58ca21352145c5b305150176200805c887b10f449645cf88861ea22d0c61124b2010c88d419b8032066a254c4a900a9106e0e58113052a106a00fc875003e06722cbd3f9064516262e780548b0338ec80981311e2915ee97d899d07720fec39c456d8e6a18da294c3dd1869147630d86328113022402a45198a520152285cc1500a912f625e85c3164113e65738ba124ee0f5a26bc4310635121e191943f0e1511ae584835116590b5e051809d0051081603686b683b70834387803c83ab07540ed846a83bf08140ef41e18022006405741d583c22e240ea81d91c11049616b8054803f007c00c812483b7074c0ed81d71c2111b602a84f923c2314a233c6010a8a0ba40144461800a46249fc84e72321117e33c91c688bb484c965833e87ef121c02a43f585ce1ba41bb8117162d087602a808905e602ec10e81cf024e05cc1fa8e0725f237aa1fac92b1d6649d494e4221888e45bc3bd882d074e08821e8c1cf0d010d8e35d83d30fae1a1c0d2890685af18a4aa68e69094242a2154ca612b3d09561e9959e811b023402a42298fce29da10fc19f02d1068e2b6805482af0fb4240401da8de007208ac60900a90076a48801d08be0454223910b0bde17e44e78c090b0221042dd81a314c22dec55b8b751666137c10f821109861b740ab852328f64f8c38e853b0b062de20d1c01d034608a410fd491022a16ec5ba801d08be163c2c084df156e273c5bd8447181205ac3c4821f02de1ed442f88450dde0b5c02a42298b420e8c22e86f5028500760d18c0929220454223801d0b0221040e281bf0b76233401e87e716b62adc0b98229102606ec7ac4229a2b20b9c048878b0dfa0cfc4578150834721042238115221617bc2fc89cf1812524400e858107a616ec1d688cd007a0aa412a8b2505ce0bb440987a5034605bc46286ff0452053c327422980aa054402687470d29055e223811508be055c1fe845d067e1bd41e98143074608a45309213076a071410b89bf0eba48ec1914157822a111c885815902ae17f402083f486630f6c1fb432388da015211dc69500a908ce05d86cc83df119c02a40bd817a174a0ccc8b102ee20141c2405f885e4d6202ad46f16de06642f081ef0e3a0664a37805f14622dbc02a87b3046612242fc861d256e08ec0b594a2846701543d981ef0e3a51bc5b781990c1a017c518821116d2250419984c30f761efc2f6883f0a7253bc1b141ef83de01543d98425033251bc02f8a3116de1224297861d04761f0c3d088ad17421da4060889a83df51bc02a8b690f661094a378b6f0332017c02a87b32926187456f843b10910666a378b6f03322b7ca5680550f6651bc212823303de2dbc0cc8adf0c3a2dac1088a6f227a1efc4ec8842846751bc0f7819915be01543d98b6b16de08441198a6f006a27e43df8842846751bc2f38b6e83df01543d9946f084a066456f8b6b0466111c1f98a6f227a1efca378b6f0bb601543d9821103de2da44b185392acd08cea3780550f66017c5188b4503de08e45b44199a8de06645b680550f661094a378b6f0876017c518949f0c1e36345b44199887601543d9946f16d606641558a6e833351bc02f8a31046606643e1823a833351bc02a87b300be28c43d0954f16560154a3787a10cd210b41e8805f14622dbc3d985e713ea2e840b5894126b24fe4375852f24a9017ea37805f15be10ec5b780550f6614d4a76819914de2db439e85db0c4e48ac0d3851916d506662c380550f6651bc5b7853529da29bc23095a9055605ac5a9882516d5017ea378b6f00aa1ecc10894ad0c3a5244222955514de442c5a2853516da04043798425297600d462a85c716d22dac2618175108614eca9888150f7e213c3c1821f0ab6135c28e40578e661d7a02ac9b100aa142c5b5405586462b7c5b7819900aa14c430b953d08762db443b816b00ae2d4c38f8bed0662017c537450b96de53cc02a433196de17842f38b6b17da29ba191c199006a2dba02acb6f033200d45b78a3103322b7c11d843b0f92230c02a87310eda1bbc297812d0e110156518823b0f92230c3e18adf08760c8c01082130f321db419885950a1615ec191802115be28c45b7818b14de06ac08281990a5e3c1c090865503d601522bdcb6f1462062c191890515be04142bd81990a5e3c422bdcadf087628c411d87c911861e643b6832300420cc42ca87c30426142e285880286630c8c0108adf1462) (q (ReplayFast.packedGroup 6 0x11ac29781b8827f037caa787b910a604040618127292e207442d846a81ef2bb408080c301be02dc09381950c222bf4aaa8bf301ee1c8c010801112ba1b7417d83e508d504d62ed8221253104060398a53018602dc039803d0a5e0d4452f86eb0ace199c07b40c380e629dc09382332412037c05b87e7161e049c119808716b6030c20e8ab72aaa0a3401040df816e01cc093813501be48241198a7701861f9c5ad8087156e05ccaaa821103ca27d426980210f7e16340a3896316e9037e09a80b7088a01cc10b861d01be094c09f8a7315660324043912316ae08dc1e284d303ca171c0d38247020227645b885270b3904fe30e807310ae02dc06f82e70c3a04d4110813f03920c9209fc127010e00842e6812700e602c42f08e388193111420087630191037e09a8351016e11140398127165e297c04381c1098e04fc59180df0233049c01084450162244c08c41c18382244c01080b1023104fe09384d306f617340104135961e02dc039861d026a2c2c1bd812700421784058882d0b9a02243a34135807a122452c40df83920c44993861f0baa0e9ca5f40c987ea260a05bc1270dae01cc2d385cd0192353c09394b709fa07f430e8445016e091c06f8b090dd6276422987552b0a1d242bd40df84722bd205bcd4f00e6169c0448127296e13f40fe80c9084a069c05b80df16120de43d640df9a9e049ca5b84fd03fa032421280730b4e20cc0f3813502e6236c57e40c99a9e049ca5b84fd03fa01cc2d3861d088a0d3c04380df168e032419987bb0f3e11e40108399026a14ac09f8101048e07142f080b122e617343a34399884a111441981a70732091a23cd3270202149c09f40df9a9e049c42d8127296e353c27e81fd069e109403985a7010e187422280b7048e0e6406f8134873310942e5828d06fe0f0c8c98b4081bf0e646a740b7824e52dc3758d4f0a5e01cc2d381a7038a06fc419813501e211e40b780b701bd169e529834f14c9167655985bd084a169c47244878e0a170c031430591de0c1424345978e3601922acc5890ab1121e243870b07da03422acc1ef1ced14fe73984af1d09147e2578e328a2320241fc915888332314173841889d313a47958f2f09323cca274c4e91e5212bc79844e9892e128c79643bf87ee0082196ce35092e38ca14cc299065a12c425284bb1e52460c796432d9e5612cc24d8f3323063cba14cd3eb113e18fc8b882991e66129c7974299894a12ec79841b183623bec77b84971de106c60d88eef09323bd20d8c4a3095e3bb20bcd4b5006f049c119829916b601cc012818d1a9e0cb40b58241156e05e45bc8b4d024e090455b8ae722260f6c0d8820d014a34443e187a1006e1ab45ba432d80e60a641208ae7077e2ada14cc1270466090455b807315ce0f7c0128299065a482427486c32782049c1198b5b251200dc5bc8b7511a61a4a274c43b25c21d7c08e87310e0a1bbc3b6882911850cb61ef86c9065a144409b443da7824a22215c0d108690096a5a8024876f00cc01040258bce0092198ce7f092a3a3217ed0cd21be126c74c40b9817213a214ed01309663fda113ce8b092a3a5a100c2e105c6027e9098596804b0804012809f044d099e78784a71e29089e1f793c90bbe179418f86c904ce484c240875d1c6638ec24c8e348403049c012809f0a7e06320feca8d069e2a8a012c5e7024e0904012809f0b8e177c2f2802103fa049c1198b790e3e2d6a0fec1270466390404587f4804b171c093871d0bce08cc12085df0bca008455b8b79004a2d6a04fc5e7013d07de800900f0932409a056c041008a0faa04fc09f040207dc09392090b6e0b9c09384430dce44dc5fe83fb015a0edc1dd8041008a1aac304409f824e177c010809f22e60fdc2f38127046609040fe8f4b0bca2adc5bc817916b506e628c83f7200904d6093829c80e752b403941179c7204d476540bd8c1a14f4a5f80bd0c1501cea5a81170872049c0c685b701762d6c1f7824104ce0bf403986eb05421bcc0db84450ab20cc40dc81b10042146406f83f7044e147c1fd87831aae0eea198cab716f205e494487b90cda214c215407384822adc5ba8073006d0bf65a68117a95a045a103d137015a16740208d690e7d045e1ef8331024e08cc1208117036e060410594a5040d04661fb8e34822f554c08b8119066206dc3bc8447296a0f7c904891317fa10f43578749023a1c1417e9057241d1e2670c87878b3638d23aec0810d920b8c9fc875d1ff6126c804475d894e12cc7fa474787ee3a0a274c4e909951cd639a84b70952397239ace610962421a399c61b23210e362ef838c8e2b228c03046bb8a6600f235bc00d09011a963a786708847108c12c83c502ee1c7c3c3881c8d471784a7041d99c623fbc0ec8f808a431f1c3e487cb0f06230c290876c8d2b0d4c90689708d0f29849a08a9922851a067e092cd1c5604c47844381818e0e0233cc08b01122972334c611006652e4010464f8ec21d7c327870a8cab51bc571450f811214ac28746518d4a56321ebc3d715cd13862128423098d0cbe45c87ef065e2042166cb3316ea0b345a640cd819a1b742704595866a4562290c4c312c61654290464f8e2a1a8a202c40525ca0cd231bc6372012406c24b8ffa8c6f18dc25184af1fe918de80384991ff118ce1fb8f0e8c53011c23e860d271d) (ReplayFast.packedGroup 6 0xac471842f7a6a613fc2b491010c2201ac391857b06b616346f58e2b05ee285a2c6c03d011a281a1adc569220213fc180806b1c5e4964a3283f902c20d6c7ed84b109363f842468fdc8af715a427f806b007a4d4c05b80891c5d15a69a984ff0d9a02dc29b85191fbd13fe27f81b5836a062227fc61d0c22519492c8bdd07f2043400a804329c911e60a5835e845b08b423c43018c221874180438f9cd242a425390ae86b746542b4835a80d701ac036838f1b664962035c61d262a090c03583f91bb90b1630a91fb09fd06269a9801d055e04442d987f7021a17bc0c480e105890abe5878b33169a0d2c5ad81bb1f7651a4391947f26ee519c30a82af0e3e2de222cc18b036b10c4a59838715f2039c0da85ef08b2153c1ba8567888a5554162801100860144330815b0e0217a4489823a892f129425184971c5e3f8c9968fda8ab3183c97545518bc21d82242c4851d2914c62989086865b0cb425884a51fe9153683d907d092e420229fc6970e2911e623c90c6890b121486441af835e424229cc5af295114c6730849b211d11e686c849b1d25114671984a11fe908b61168495094239ea116d0bd095a3a1a03bc22d039e01dca7984510aa214d43088af916622dcc5bb81ef0dba149486394db107e22cc57d871d0a3e11e421783d306c247643ff8bd90d1d149e36481fc8a3f2ddc38f8b5880ef53cc22885512976184499280b30c6251cc3aa854f254e01da116d4ed0a3d01de29a861115f205641918077045a19148ab451f81d200f228dc8810aee0df631f837d002e45c2270d01d1c7a12ec25884a520463ff44d5900a89a738cc2558e3a898f384c24f8e0c898b3d347a884b91c0d130626284c1095a12ac73844c5a15639b425990b4898339a425c90ae891312b47fd44879f5e12b47d24485893612b486d44798c221fda237c46f1d3911de3aa88fa88df128487141ed89363ea2074c53110ee03a40f6446ba9524bfca319134844f089c86e8e970936432a229d0ed095a3a7a212c4ab09663a4a20ed1df0251105e20b90cf083a42e220bc417083a12cc2124417882e125c24d8e9a87eb0fd422984a3094e3a72229ce870976438a212c53f1d05107625184a7093239da20bd0bb21c212c474243f59d3e43c425290e4878b0f1474e8e7b095e3a7a1e2c3c521a212ec86943c5896612c4878439987323a1c74e84971cf50e661cc90d1094a42f21ccc4b10936438a113c227217e128473e4227895a089a1c1cec71d9212846f5437d8c8211dc265429d853a38da0c9c54d039e171429a81cf049217140c9882086f338e42518e34832754048d28193090d0d8e71d851f1c710d46a07893702b50d3e39a9089213212b473143338e7a26720fec1fd06663fec24a9008866712ac24f8ff480af17bc2f88056864b3fac7f484991fe10c465bc81ef16e90bee5a68b3306962c3a16cd46f156d0a364e68239a49a068a111c74b0ea21b0c2ec80d0843f0d2c7dd40cd9762521c0664135826a297a0fed0051fee126480941ed8c1e18b41b8862f1aa6450c02886a283cf0b9c22191231019079628c897e838344ac10f82d68373425c3b3909481b3036443b82d9012506be731849b211104fe25284971cb904f63138617093212bc8484135948e031c4ed411987f24a4a080c52716e903de31880b080d3047403440df8242041c785405f801602da012c0b7024e4824a68805f004a037c52f843b0482131c2708d8d007e11aa06fc05f016e049c06f94d0804b017c05b812729a2009406fc35114a610ec1208d8115190096093805f016e534490494b714be009412084c709c2037c2e0846b0a5e4bc43e187a1044605ac3eb86ca81bf02dc09394d12412017c52f8241098e1384012843b004252dc06f8d8d08d5037e597852f06c62c8c064c5c906fd017e05b812729a2084c90480c906a2021c21d80df165e03dc297803f004206ac4be85cb0a760aac3e287cb027a17b426387af07860f1426081e716461a1c0b5805e81ef03241a880df165e02dc09394d1241211ac1098127020a4bc426185270f861f1c40187830a7214ec28d8021090a186c2ed95a081bf02dc09394d1241203241a894b701be11ac08292f10986149c3e387830a3612141fb84c50041037e297812725e21f143d7803f004206ac2f08363164617340d740c9816e049ca68920908762bb406483d315fa037c58581770e3e2fb4010803f1a3a2c2206fd20915da02dc09394d10bc24bc43e1883b19622ae423540c9a41202dc09394d108762bb4a5b80c911a6178497887c3107632c4235852f08de4954477847701a103260938b0b01921cc439e886481932c2c0e78127019200fc2ed8b090ebe469405880890ab103260e78443004225f415587c3151a214440e8afd085e07ac4ce82950d2902de03980df020203dc1a880b7010e049c0648b232aaa00840f690ff103903261be8118816f040407b80870186037c2a580b700e6085c12980c92246067c11b81270162381a07bc1010186037c05b812701ee0b9c1298a8d02ea27e43dc880510a604fc0dc842d15fa207401081c9026906e61738445042e032420b413f884a0b9c222835d07f60d841b48afd0e3e0fd41c140f781be2bb407b8a8d2a9e1ee4429810102ea030c05b8127027e2bf41b0837d04a20f4c01092150b9614ec2ad915703de))) (q (ReplayFast.packedGroup 6 0x14cc47788c72342224499f405385b22ccc53b86cd018e0872027ca7702e60db4599801d00161b3411480c303760e02018c02b14ee0b645e887bb0fd200bc59984df16ea1b74018801d00161b341818b0e806310e40a98b4c805f00ac00888d306f6236c01786cd003a04bc21c82d9042200c401e804f0db21b8c08e86e90d7e2dec5ad8b4d16ea2f443da87bf117222dc9ed871d0de6258c3be876d0b1616640f48b0e809f00ac008802f0d9a00c401e812f05b2007446d837b009e148c5bd8b5b169a2dd41fb8bd10de6130c22587b4809f00ac008802f0d9a00c401e812f05b2236c1bd805d001a038c18c8053009e0114236817316b5017601786cd003a004446d844500ba07140df816f147a02441aa80bf06320c6c0aa84c90cea0fec38386f90c7e1cec353933f04f1017601786cd088a017408680d7048e17ec174405d805e1b342228011006204bc00e88db00560dec8d0805d00be22341e0840b0e721c3202fd21300be1c1c92386a70df21904037847f0645017eac289152656091c0cd85f90bde36ac2c1405da34200bc366801d12860174088935680bb044413e4033aa920b2a018c8db11a614cc30986eb01d6234407892eb0a060f740b7881e805f00ac0178b4d0872051c5ba801111b62d6c20f81270a6e0a849f386f3108e1e0c41588ad11820b643b680150e620f7436491a10eb21b6438e93da805f051c093805f020214dc7ef402b8022234c1bd8445036e0f7c2f283590d9a00840bc80310056002c173845d0d5e04740178b0f00ba081c019405d8d9a040429b8348805700442f2835906f606dc1db82d900421b340bc8b4d05421bcc28c850b108e212c3d087a313ea00ac0a24031806200442f2835906f60edc16c86cd00ba031c599405d82f22e843da87ef169a4734599403183020042015c16b0b210046a3780c9002200ac2e28b7916b61c7c53b800705b20844aaa8b7b04e2257426186d916ea14cc16a91a1003500ae064844528e6001c00e955507a600ac0d383d308720d845bc8b4d023e2dec37980310eda1cc440c40318a7622fc3c083f70b3d00ae06494730056001c00e803106c20044222821722da4f344358bfd24261aac6f0800d23ea017431e80970e86200204bc5e90346075435d4031888a1502015d555079e1114018916d000e0d8400880c924261b2413585e9047e090c1aa85f90bfa05a416080970346157c0158636812f14cc0a69543047500c60df80c9000e0f3c0e486c904d60d54018890f0bd216ecaa186368063001c06483cf03921b240df83611bb2004422281f90062003c0ce8d99090617a4489863680630f3c0b786c904d50046222801526a6001c2d98111021a00443fb8313037e00c2008c01507ba4d4c00385b3021a0444aaa801501921b2400881bf02de0b5c17180f50bd2013c0ed4011a6a6001c0888445048617e42f7801104564c740fd4011a6a6001c2228243002a1b242d995550022028c0a4814d121e07f4015d4e11aa646aa008c01501924d4c3648007012e5554222811b05c20044909880f0c72286ca2d8b85007a17a4015841682374d4c0038445048617bc08885b3002a07ec1aa822f009e24743648638819311140db83f30236032400a83b7014e0f6c101411b82fe467c00340c9a8de058c00340978b66043408880e708622be41c385ef0acd001e1198b5b019208cc0038445005e04e400a83dd0016046c01081c9264e1cf494d8097086e374448e828f11d608c2081c01500162d3436681470205046e5bc80c914ee05dc38f953b109e21143f78007027200540058b4d0d9a4f9c5ba8147023504e65bc82d92aaa008408f837e82372d343668103966606348e640c984661b3412082d916b62de40de80c9004100ce04583f71cbd001e11986cd02722de45ad86cd048229dc0bb8ae700660084017871f000e43f47aa822b07f60fe421883471e8206ec39e83dd077217ac1478b4d2402040c781400782362d34366824106ea2d6c5bc871f14ee00cc010873d000e2c3c17880871c82504c71581bb08620b9c1bb9264800f110c36483dd0512001c407411b8d9a09042a78a7715ce0c84081811b01124a746fa403382be00cc0becb5b16f22b9c53b89590f86214440e415f8d9a04e616c8b5b16f210f4573402b8b1217345c1401b96f22dec5ad8b3308462c3a00ac01b002a00ac881818880eb03141e0406b82ee1c7c2c487b1070900ae00a935300361b3405b802b016219e4717402b85f20904366401b806a005600a801b0f2a1874308807502fa496487e80e101aa057c492401b802a116400a824103121b3200ac015003606d4119401b832a005601e801500360224093806b26a602dc717401b807a4d4c3f38015016e3f6417b8015024e111400d9353016e00f47178087161d006e131804126f208fa00ac2f70272005417b803d0d9a1874308806b003603b40268049060200ac315848d0eaa0452015cfd91c5e07747a2401b8d9a13ac17b4015a6a600542c6802a802b0bdc0738189002a11e4122401585ee039c015808101c2062406a801508f24c5200ac61121fa005411e801a80570bdc015813981ce062407084ea80571b3427e86cd00d6184417b935324422f54aba94b7060238ac60f84470ba604e4a06802b1c660c843bd81151c6a125471b86ff0e020d0471e83ad030e) (q (ReplayFast.packedGroup 6 0x2d3200ec4c30199005600a946f0a6a14cc18885350a660044a378015005606f44168b33003a1c048d28b7b00620fdc85e40318dba2dd2015c02b003b14cc00a946f0a6a00740088127005f148c2728b7506222de457386dd098613741098839107e54c44598b7b05ea2bec39e88df16b500ae299803d002a51bc00885350a46049c35886c9161e02342728b7506222de436e84c309ba162441e883500a90056221802f006600bc00a857f0886234c357836f0c82017c01780150afe1abc22188d306de053c29a802b28de00442998031161e017403f83d31026137c0dd8ebc80bb017426f8ec080ff137c761405d857e137c7664031803a51bc01e82d9024e0a244bc8c2b07ba046420589f10e5a069c58e8b330d6605cc7a18f451ea2303c78140158062017400a86f70dea017e2f283df0f39017637f80158062110c42f802f06860a5400a4031805e00ac22180110a660544ac88863006203f4026811500671bfc1a18345052e102c1fe841111a61b0c35e4031805e14cc015801128de14d40a8959110c6110c42f82ed0dfe25e4018402f8056110ca37805f08160cdc03f805d006600bc1f0933e80bb14d40a5814d002214cc364805c80ff043c089814d0029017e087811302960534015844328de004429a85330ef600cc37f8435002a017601e8b0f011a137c6f54033829a14cc019828900bd00ce0878113029a51bc29a8533002a00c604e803c805f0534a378535004e2c3a015c6150056052c3e8822a805700ac221869b067e0d144bc86f5006200bc29e815101c203540e1809314ad00c630a814f2a6a08ac0cb80ae805f007429a86210c2a08541628151080202e494281fa8057185410a801d0a6614d41fe841305da0bbc265802f029e052c07090fd058a061414a86ff005611ac31085650aee08ea017c3fd28e900ae20d81c30b5e01fa00ac3df0365004e48a800d25660f4c0184011805e004c05080110e020052008c01107be004a008c0a1002600bc00a80a30142004c019802f284e0044299853500ba4e74156802b0419017602e802f01ae0c342e740a38142004c01783191302052c8ac86ff002902860098033005e509c02e80110a6a14cc0a6814f07be02841ff80c30ff6028c9ce93a500561d82051c14f07fe00bc0a680c3000a0b9c00980a100220c3c3ee94c6802700bc02e80a3029a053c00980c3a7361442051d4270a6a14cc01e805d249a0044051809d822a462404e8b0e8147004429a9427014610b411483f90a6600f4017805d249a1c0437f915902960c648c4832d017e023458740bf9c621d5471c40a38a6600bc173805d249a00443ba81150e0244bc96a910501ae173a019c02f05ce01749268533086224643ea818f0eea1c040098114805f14d42999427006600ba04ec08d1c5638ec15a8e2e812f0bac06292fa805f148c017405d8a66017429a8523284e000c017405d802214d4a60809700ba2c3a04bc14d029e106202ec0270e021bfc89d834302960cd200ac5350a66004402e801507be410200ad4b500ba063c00a83c3114a025c099802a802b4934a5a818f002a00ac1ef8096802b52d41f489230d0a005204bc75f076a082a02ed4b5161d00c61b083ff0e021a842e883351a022ff431e402b85b2177c5ba842916b50056188838e802318c401586ff0dfa14cc29a8011014e54144e6847523124934353823b0bbe00540a8833d0fc608d417584d6802b54141348475139a039c186830b046a0344142833a802300ac37f86fd002200549268533006200ac37f83dd05c500560a7878e802300ac37e89830dfe14d42998d2700ba00440a6814f013a028c97b841908ce0ffc025831908fe16a4168801505d61b4c18d82e907f610c431b85d70c3216940e0401588b60052008c02b0dfe004202ec53300561bfc97f805d00bf00c416e405d8a6a14cc291814d029e106401780338a6a000a015c02b0d9200cc0a7804b0a66028c23f82f3029a049c02e8fdd20123b1c8068f0f06523b4c4ea8fcf058e3efa02ec05d093221b47ff405da04a145c78a40539f0a013e7c584991f0500ce01580330d920452019c53307ba0c7c8c4889f07560b8a018d189022900ae926802b07ba4f12017cb4d16ea1364573402b829e012c24786490c964c3ca4192b5249a349c1ee801585b619fc9ff875880230f741704003a8de000a005d14b11b9000e017801111a60dec2a5844516f62ccc2c7800b05b200c41088b5b0e5608cc1e9801d08722d3417280030a661bcc00a8b0f06960cbc45588ef09ee0fdc97f88ed03710056005803116b608cc00e80110a9600bc21c80030e56231a001cb33169a0b9416c82110b1e137c5ba82cd2b3a1b741a587b50f76458440887e90e260c1c33582750e42000c1268894801700440178b33005629dc09780150d9a0f74364800b154e10e45a6803316ea032c686856b0e3a1f943f5875911721e14398850f0ed900ce00a800b087200ac00a800b169a004409780330e62040c3f988c12a1500ce00a86c907ba185446987590ebe1c9c2b78573009e0fec1b3823101de0f9406e81c50065013e00a84451bb20ee41dd8291037e019404a83e50c8d00c61b6802f0b1e0044599802b14ee234c22282d904222f443da88b90062013c21c8b4d05ca20441ae80530de61db4398805d0c062c3c0dd821e80bb) (ReplayFast.packedGroup 6 0x2c3c5ad808d00620344469836916f2088c035809d166500c600386cd00220074384402f800e1b34008801d0e19008e00d801d000e1b34008870d0e1202cca4e83fb0445006e011801b000e1b34127825100220074a37800315ce2dec599843b12b21f0c3d0802f05b20aac5d88ba116f22dd406088d30a0500be00386cd28de004400e800315ce10ec127836107a6002410a8aeb085e2de43948671177a1c1c39885788037001c366946f0012000c5738b7b16b610ec0d5879105b21f4c00d8011143609cc9bb9469001a45cc191401b800e1b34a3787d30012006c0dd8b33000e1b3400e8fc501b200c2011c023003a00bc37a946f02862d6a011c01d005e1bd437b817b28de008c0bb8b78805f001c36680110e11008e1b680090fce000c5738b7b10e210ec5f5401d803a06f400386cd28de2dec0048b0f003a008c0178295052e110c36c816d0022455c1fb80870a4a01fc5ba4087a11e42c415882bd057e3f0474087fb21ad01fe096809a803b008c0178297000e1b34a3784430db205b4008809d1666021c1b080a100fe0254053870b067200743ee40a78d861af400ec42f05b2023c00e4087800e1b34a378023013a2ccc0048b0f005e0a5c36c801116b6545412c80871f82234c04a808e813b001c366946f0012004412783c90fa6234446987ec804700bc00386cd28de1b6400883af07a60eb4011875516b602741e487d311a60b643028b78813b00245878b5b2a2a2ccc12c924d2532312c5bd4087961e29dc5998b5b16f20bd438f819880470f4c0178297000e1b34a37800900221c2c0119057013a484c04388d3023a019414983ed064606ec9664087805e001c36680110e160274004905707a60f7ca3786d9010e1f4c13d801b0079027601780070d9a004438583390012415c01183ad07a60ebc14b946f0db205b404e8757253219dc0bd86db0506021c218827b0dd90276004802f20ae0a5414b80070d9a00443a985d7054655a404a950106464c1c3c9402f800e1b34a37809d005e1b3c37d80c70192106cab480a70bae027401786f70192001c366946f0df61b3c063841b2ad2029c3a982a3012a0044a8081fc814f0f4c00480070d9a004494c81a3255a4e5c02380a68193001c366946f013a00bc36786fb018e1bdc1ef84430022000c41680c90bd2234c03283ed03f903263ab81a30cee07d4032836900e9031e00480070d9a00443a680c507da19ec053c1ff161d00be04e80070d9a0044017874b0e1500be06380070d9a110c1a0840b013a0f7c00883c1005e1c2c22187510546029a017c0070d9a0d0c08983410816000c0e68167005e1d4438d80a6818f001c36680110d7e1c2a04ec09d0e761bdc42e409d8886027c04e80a78d861bec45e409d8886027c04e802e813f1cdc9d8409da8de0024068867b0ee22c3a017c0070d9a00443854009818e1b6436480070d9a027c00183dd00120b64017863115ce29dc5ad8087087656a45bd873d0bae1d7a043c2d916f218145ad402f800e1b3404f80a106c20f74043809d1a8600ba04ec3dd0d92031c04382db0522025408e828900120b640018427014d021e00386cd002209b401783970d92008c3be402f86c2002416c80070d9a031c36c816d013e000ca558a77005e021c4fa87b50f820f5a043c16b02ea021c40d402f8886475c069400987ba031c36c816d0d9200241b0842f005e110c26a828923ae31a4069402f800e1b3400483dd119e10bc06386c900221c2c362868f0522231c43e895f05b5002636483dd000e1b341ea80c70db22d6c04f8a7700122dec4ae8b790c2a234c0088023013a18fc148802f0efa201c2b98454813b1b1408e809c8013001c36683dd018e1b24008873d00121c2c3ac875f0bae16a4a1e40c7800e1b3400891a080131cf41ee85eb051251b41b380090f99030e1fb8faa814f137c27c40a3a8b25424902409f814e027c2ef80a28177039c548815a813f004405386c9139a027ca8240a58d861afc47680d10cb20642051c0110d920a3204fc2390bca027a050c3d30e6e1c9422488d311e902761448308811f14945ba408b8a9a0a7c25f40878e562de202ec04700b900dea6392b30e1900ae24a8e20800f51bc015843b000e2c3c0828087006e022c0f24087824e001c5878831010e023c29b8101016238da047c43b19661f0c3d080bb16b62f4416c8105000e2c3c8818b330a322132003c003024e1b2400388d307ba02743b0875f0e4e1cc439d808f123610aa04ec3dd024e001c364809d1062175c0448021014204840838df5261e18ca050c28911c61c6204ec6c9024e001c2f283ef026e1d7c5f3871d0e56090416c84cd013a1b643b488b50f7a27d40b5820d014a520c31b847f09e600ba04ec127000e17941f78be7024e001c2f286c907de4b8406780370006037a049c08103b2075c0f1407f8eca104c20a840107a6050c394405fa8de28ca02ec04d02b500ce8fa929e805f008c32740158b9a1624112861b29161f3c4f640118a6a005416c946f0a6600442918b33003b00745ba4015a8de14d42998011024e148c5998b750dba00545bc831129b620fc4598afb05ea1c745ad842f00060d841e9838b005d0056a378535002a00ae0018ae6802b2baca378535002200ac5bd85d7002a0abc3648528805751bc29a853316ea130c291898f002a)))) (q (q (ReplayFast.packedGroup 6 0x29e2ea8002814b178c00140a38bba000a050c5db0005027630680028137187400140998a5e000a04bc62f000502563168002812318ac001408f8c4a000a045c6110005021e307800280ff179c001407d80fa42242598e6280fb12ec2578e5c80eb48ac001406b8d3e49341d3834280cf17840014049a976000a01bc63f090100be24f84a71d31007600185fd0bea18ac002c01d005e012400280030bce17840cf85db0a5e174429a8937261e09246378c5f0932318a002c003009200bc00e85e70bc2067c0028413024e14bc01e86df062a313c01b88208093000c02485e70a5e00f40448b9c8093000c017801d0bce17840cf85350492313a01bc5c317bd00be001801d000a103c1d28535005d00c6002840f0eaa1d3c1cf402f8006179c2f091f500064a7c2ed852f0ba24fbc01b401d8006104c2fa822f21fa0074a948aeb0306176c104852f0ba214d4018802f17aa500c01bd173022900c60019529016233045ce84b319a100be1f3813b0cb9008e0118002803b000c2f080030bea43f400886690a9e176c8b980030bea08bc10490fd0092004433492070a9e4a7c00e8114804714bc01e401d8812103c3a487550775006e0018611086243f400194cb0862062c018802f00360b9c10a8023075e0ea414b8005069a00dc2f0801d0ea61d541ba8074806f000c12994cb03164834010921318a1008e0018253005e532c0c58031241a008c2188ddd00360b9c221829700d600dc20783bb069a1b0c3b292130476019c3b0406b8006006ca65818b052e110c129802f0062483421882e70bc200741ba806b081e00141a683bb0d861d1403ac3770d0501ae00194cb0862062c10a81e701da009a01bc6e50736009a018c295003500be00184310c2243f4001801b2996062c017800d00fa01e42a781a10baa14b2017c003104615140b0873d0006186c2ed85be80470a2400d401d80061784218801d00a203cc332401b800610c4308801b21f9007600185e10639006e001801d0006110ca65818b08620854011801b0006008c2f0821508622f9c4998027a202000a011c003299608540c58431004e079c2f080230c2208bcad880db0e4e24ba013c0030046110ca65818b0bfa524c3b2840f07ba0bc42a7920700ea0f0431f86c30e9a1cf48ab823a8047440c10a82e7088610c421f8023023a0b9c21883dd24fa0c5a011c63f08fd007607691008037079c90383e2800f06bc003813f210900261968e39200e126c7fc4007835e04fc2588e5e8007001c36680110012006c0178003003a00c40ad80e301d600f401180272b0a4cac0468e2f1c5a38cc71b82a5095202fa013c0230006009c00386cd0022000c0ad80310036002454f9057064613ec38340318006001c366801102b1007600180070d9a00440ac80070d9a00bc00e808b28de0d8445083e911b22f2c035401d803600244544003805e51bc00d8009000e1b340088031000622a4043400381221cf4004801b005e001c3668011003a1a4403f803128de000c04781a7006e030407384f905b100de4468405078202b401b83ea811f002401780070d9a00c4468946f002200745ba84c300062b9c00d8b4d0d221bbc04783948123002401780070d9a00c4468803d0022007434886ef003651bc21c800315ce2d345bd8b75042606ac08485211195022e017946f0036001c3668011010d01fe0379246803b00c4017801b0012001c366864b2b66007403f88a90e6e0da42ec80110e161d440f0809f077a0fe40e58091080901fe4698031005e51bc00d80070d9a004403f8087817608d203fc03128de000c0be8b7a806300c401780070d9a0f4c137946f06c2351c216807f12524c3c46c806a80ff00bca378009000e1b34057806f00e2025ca58806a806300bc1e9826f0036002445480af092201bc94d402f805e00c400386cd0022002400d946f05f6008c03f808701160f4c54f8099012a56cc353870a812b0b0c24f84a11cc9022e00886bf2b0a56cc0ac408787a60d8494d877106660fe49ac86a5055216141a7407f91520f4c03f929b010e410402284908063008c017946f00360f4c00482fb000e1b34008803100fe021c0519040810f29841e98361147e0d3c352874907f2267203fca61153e01fc1919393001a245203fc82f28b100c6011802f28de006c1e9800905f6001c36680111f7600c415c82b7010e2a7c03f8e650132424cad986a70a1a429203fc01b0012021c00386cd002201fcac28158810f0024a37801b05f63eec0188023053e0adc01783d30ee2394403fc00928de006c17d8fbb005e0f4c1b080030d7e4c34ad9807f0e9e1d0c3d3808707f20952043c02f28de006c1e9800905f6022c587407f87462c741694031805e51bc00d83d300120bec7ec402f804651bc00d8009000e1b340088b4d16662d6c3cd951528d21c32011c00928de2c3a00ec5a9003751bc00d8a770046001c3668011003a00bc38683df08860044052874f034a2ff412b88fe805f008c00386cd00220f7c4498009113200c437a8443005e174436180a5018a1d6c1b4872517fa52042bc843304ae5252011c01b007a0f7c011882d00d7002400386cd00222c3c5bd808f07ee3624847808721620a948364023803606f453b401b8036008c224873d07a600c406886c319d9008e01786c30036008c00487e7039e) (q (ReplayFast.packedGroup 6 0x39b4735849f1ce103be1a9809b01290356008806180c214c205ac451092a12b471a40a58b363a02051c01104010216974870a80eb021c04a406180c212542568e5e80c339742509084807f3d340ee8fec802b018400a803f045a01d48d280872a8201340424075807e01d405184a1094a019c87540a380ea005401f90d9096e019c2374075802a3a1c01f8e93093a11bc030822d00ea0134033954080eb01d4043803f010b354c04a4075802a00fc11680611d0e3a4c24e846f00ce4692030c03f002a01847438e93093e3a7a030c061097212848724061a1da129c86c403f802a00fc0308074805b001404780ad27de01442b884f509ce13c40a48643005a0594051854880eb402c253902280c30054030839900fe018400a8399007e026401e8089011a00444e186c9140d0186030805b8ce6019c02d4061a03a00fc25280152015016e04c847a807f005401f83f500b61d2c81586ff0ed63a8a02dc03f002a0e641fa809904ba076a024c08f015a182c0a888c90c8611ea01fc011002a3a1c05083be806f023c056847d08f6003c32186411192132c0a4402d80a2059488d956e802b334c00a8465005a0f1401b80ad011e00fc5e180990142031c397403f8966408a01bc02d002a1094229402dab4e02bc0168091010e1382016c0a12b4d0056042801500ea016c926803f006e41e401682a7214500b6926907919a60124052848d158a3edc81580610fb61f7c8c287ab016a161c05785a3014e365427693f91efe3bfc82c926f005a196c31f826122e20db42a740b580922b14815924d20f212347db80610fc248f4669816921da03545e585711e6e3dfc09884d08093493483c808719a6012487884b721da139c05a902b01de518c01085931f6d03be34b8cd30b0e02bc30585b11f6e01843ef87ab10ce365413f8f7f262243da01bc03f010a005403a8cd32b4e460c00680372a8100fe042801521a600fcad34085802a01d46698ffd01071084057810b01e2003c0069171137618fc23d857501dd01d66e58d7b0ce607c202dc0151cf63a7c339869f00b6083c23f405b8ce62f0c66995a72306003424080378212139c03a401599a61ac401b8e7b178601640248e9d096a3a4c0418ea52622385400a808709ce02d4926902b1cae02142c380af08c2182c02d85b10ee638a200ac67d079a11fc007800d084226ec00a408380b23a7425a8e931786334c041902b0b6a02d435494a9021645c400680f0816b021c27385388107016474e84b51d2601245e186b119a61c44041808709ce493472b80850b0e02bc230860b00b616c40af8e28810b0084a3185931c51020e5e186b119a6462472783cb0a96493402d803b1c2a1084057810a80b302840b7403789723ff401b805901061084669816901aa15c47b981d1091a3ec2041c0370972334c2d6808302d24052041d3ef0a8d01667fe84bb006e02240418085097243ac02c80af1b7e334c9269075016a222c085c51b235502d60578587097612e48758dbf011a334c04384e70c1616bc2d8902b1f6a14fc0e887111ef64c4487a4059a42641d4346946308422f2c97f8fb509ea3cd48798efd065602d40854037897212ec358805921d600dc909887f242641d4a3194a908422f2c7da902b09ea3cd4030841d1df900de25d84b900b243ac6df8cd3015e118482982bb006e027429e860b09ce0df423f800f001a26ea01bc3cb249a41d41048efd015e161c6df8cd3010e139c30585af0b6240ac7da80610fbe1f843d5923d1b2a04a47bd8f3500a200dc1d340598972334c0b58169014a05bc2c380a70b5616b49fc902b1f623f04ad1924d00b2198c15d907100c21f6c3ef91850f5609846ca81ad06da3dcc0ae894e82df019c06ad17302de122a052c0a3014a03548b9816f8c7e1ada0b5c03d014a0e320b4c08f015a139c0a881490b4645cc245801929f5059e2638e0e805f00bc74684b921bd04fe09f930482c70bf419884ad094243020b0c4a7093e383a061c5cd0185057e388853e8217057c0d4810a82bf092c0b887e1050d054e037933082a302740568563029105360a68f50829f3c3c24c8f14829b3d2c24c8f48829702bc04e853d029104ce1b18133096612ec7fc411987ee04620a4c60b012200162008004828b3e1c0a28f84828f1d3c3618596828b12547c141438aba00f209fc00f0da104ee58e8043088a06fc22b41399c46387c2558e26826704cc1b1407d80fa422c84e84b11cc904de1a981de8267406c2588ffa825f0de425d84a7200d04b6812901f097638fa093c5190a4a017a08fc0af013a150a08ed3110419046e7868f13095e3c5208cd00b01a31d9c807406580ca03441d04015815e15d2001c0150005044e2ac800282231544001407780ee000a074c0e90005043e3518002821b18a400141098e66000a05ec0bd0005041e5f8800282071684001403f807e000a080d143000503f62f9800281eb195c00140f38a3a000a078c78d000503be1f8800281db1b8400140eb86e2000a073c4eb0005038e1af800281c30b240014035806a000a06fcc23000503763ec800280c7018c00140dba4be000a06ccbf90005035e560800281ab2f8400140d3a8ca000a067d26b00050336a4f80028193522c00140c7a926000a062d4ad000502fea6580028177496400140af8c36000a056c6230005) (ReplayFast.packedGroup 6 0x1d3c01b80b314ea294c1fb801503c228fc65f8477099e08dc7b74015824a089c0b180d50ece1dac15e80150df63a2200fc0a10032569c3a4874f002e00dc059807f00ce007c01880e901be0d4c07f8033040a089c0b186c311b209dc3b383a3002a0f4437d876b007100c600f803f00f201fc05083b3006e0064ad380310e9e089c3a480170ece0054476803506d500fe01b80a10032569c00f87490e9e005c0338033007e027c8ee80870d7e23b487d8470807f00dc00c80310e921d3c00b80b300ce100c221803f23ba00643a48017010e00dc35f88ed21f6051a01fc90b0d161baca5b806080671b2400c40318032005c01b80a100fe01b49dc80b122960d4c22282cf0d8e1b04080809f08e500ae2a7929e803f005c01b801f01d6040200fc019003e1d2403f804102a60ef200fc0a10032569c3a78017006e01fc033802b024a089c0eb803301d2010c0cf87670252007c018816d007d00c62008030803f006401b874f002e03a403f8067033e037c3a4810102aa180400f83650609010e092802b03ae074c61b8e0d092a382a01fc01701ca00dc00c80e90e9e089c043807f00ce55bc305876709de0052019c03701420064ad381250056075c3a481630f0e008200cc03700660c8c24681390032028401b80330646484c170807f006e00cc26080a10646484c01f829d1c0614644e9403f814200dc0198323242602cc03f8067014641040af8a53003204e2019c03701424c3c0fe40198982075c2698e36802f006405080172952484c1de4019891a005e00b803f006e051401987490e9e1ac400b803f00fe00f405980a100ce171c00c80e3008606ac32a8ae1123a14ec0f7805310aa20742ad8c6115b5014e41b883f00a627dc295808900a9014e05f80d3158e03042618326808701dc0104019807e006404d886e803301fc01e80b300ce171c02181ab0caa2a0c0ba8018808700cc3a4874f007e01fc01e80b30142019c2e38ab516e62ddc1de891d03de05d44fc87b910a61b242b0851f29d207ac8fa89148067005c01b81fc803306ac32a8a8315c214ec4fc81ef0a25005e01f807f007a00dc04a8115064a005c0a681d300a5005e008807f0162019c94f80330086005c00c806f0a9e02a4081409580220284010807f0e9e1c0436480b1002a0fdc068403f806e028401f80110042025408a874f0e020462054cd2701f1025600880a100fe4ee4058800f06a6085c04a80a9234e1b446b140a9800a023c05680a100ce05a40a4409580fe01d60088606807f01fc01b803f00ea149c0584075807e028403a8b1d013604ea03ac03f012a00dc059807f00ce07f47a693af00ea11dc05d8236812b00fc01b80b300fe019c0fe93af00ea11dc05d82371e9612547a4407580821b2491d403f80fe00f401b807502b6056412f80b5007d01d603a803706461d2437d812702c901d601b83230e9e089c3b3801480bb043c710405b82163eb425c8fa88073385c7ba84a11ed900de05480a100fe019c02e802d006e00e404c803d126e11a201cc005011e02b41a9848108fa190c2738038806f0174002808f015a02a40508067088a090c02d803709ce05aa02ec05d013601d404a8067019d01d603380752349033e07080470136111412180cf27f200bc3fc8dd081c3538423e80e101ce044a04ac05d00ce00d41a8405d80ce01740ab804d809a014405d405d80ce03ac02e874f0e9255048d2804d010e025428285f9121623b202ec05d024603ac03f80b300b2019c0b9804d008e01441c1817101de021c28286eb026905ce03381568247028403f835300ce55049fc80a100fe00bc09193b905bd0176033805d02ad05be23180228153086410b806727f2028403f80a906a61dbc0e6954108fa01e416f8099005d02a603f89870bfe101c2fb840d00ce1bc41dd87490d5605bc0548095073a008a0b7c00d052a1204a70847d0c821be404c8702805700ac7d181ed1c4500ae01584a1095a3e8201dc5570075059e506871f140905960b1876b090905860978e3a82bb041448f40f18aaa0892077c0f101dd048e1a983b5222a1d62078c0f1186e07440ee84a11f35043e713849f1c4503c607780f1186e074c713849f1c4100be050802e81df059c0b08f6b09423dc2017c07f02be00bc077810f007903be033815f02de00bc05d807f02e60f4c077865124a2048c0468167021e064a091c06702be05bc01780bb02ca05cc1ec925101de19441e9846302ba059a017c15f24a203bc3288173076200bc0b2806700fe0f641d6875302de4fe402680e70902241432d863f0c821be4190817718b6281c04485810d02059c34486b510f621e48c2812306ae0a0472c417798b6294a0b9c06700fe057c0b7816524a24fe40b9804d089a1204321863f0c824774a378471076a1424529803f0a32281a0b9c06700fe057c0b792510176043c0b8c03d2a86064c262410f81d6021c01a850506a6043a077c07f01dd00fe01f8e3681df019c0af8703021e463c077416fa7f207cc4b2842f04a905ae30581698e2e0a2c3ac416182ce058425c8f66805f00bc8778ea10942439a0b2c15f24a2019c0ad804d02ad057e24681fc82bb022450341398272121c25984b91f4500ae0158e1e82630a7425c8488825338cc0568e37016a12acad38e3a821712842538fae821338ec24f8e3481e3))) (q (ReplayFast.packedGroup 6 0x1104227840107fa441c04c801126aa035c06d8013001a123400780f70229003e0058441089e100406b80db042e0264024813f0cbe1c12006c0fb0136085c01e809101fa17c404e80ed001e00343fe8589022e398a007c8e1021a088431b400d9be637c45c784a3095e37bc0418dec801751bc000800f0016003400b86ff00d6002200bc0010265005605780010dfe01ac36186bf28160192007c01100260264005803d001e005423e80670192008421085cd025e406a00ac00b000201440098099007a077c3878353076202bc07a80f3012217d4041400f8132004c8d2825d2656019c064813680170034009801109c602c400086c90016003c2bf802518560034009801109c615fc00a8321013200f401085cd0356005c0558653008a0d4c75d8f930c9a3eca00bc06d0185003e009801101621b2404c800e802b004c04c803d002204f4023802b0156008403685cd17fd002e0058014801f24dc023847f0e4e003a00ac013002202c43648001001a138c2bf80990dbe18dc8c486351ac60c6400a400b802200340058ac7002227dc00880990026500c05886c900020034271857f0a462b8426180cb2af606c438e8937001f0f74088400b8116004c05882e7003610c41f382650cba272c005400d802602640088121001e022c0138017005a00bca6194df086200a4005800d00e21b2401286350eea11fc38286d50c7e1be2014c011002e009c01794df005a004c04c803d00520224007821502422e4c00086c91bfa37fc25184af1bf2020c6fb402f805a004c04c803d005202240078011024200040838631004202c4019402d804e004400b802d28de537a016c0290c621a6200bd46f004e004c04c803d0052022400785230d322b84568801727ce10c442587a3005a0502013c029004e003a016c0c101a5009ea37843b0026026401e80890a46041428080c11b6e009c3bf84d905fd00a6008800f005226c44fb402980220264014805e804b000436484e8801f0264008800f00be0094014d46f0022148c26c8a20804b003c008946f13ed003e0088013013200f400780250112000471c86df1d9604ac7f040258b9a162407880c902b9003e00881210026026401e8029004a022460c8c171bea020c1c9930f00e24ad4007811b13760362012c0290022048404c80131832305c0418f0d005a3a9c61686df230600942598f14805b305c04c8c1901063c34008805f09b63c5c3808001023500a6014802d002204840098099007a00bc11285cd00023c4a017cf0f005637d413384a511e64692015c937014e047a014c02f018200b40098099007a00442918089005202c4023847f00961e5c015843b1b6d00be0168011024200bc0098099007a00440188ea7185a08246ae95870c8202e40a8814b05320894019c5cd1bf900c604c801300221b7c753402f802204840098099007a022475386df1be900b60168011024202640098ea71e1e3c3436f849b1be900b60088121005e00440908029005a053c786402f8132004402f8f0d09b6053c3808f1680570264008852300561e5c02f84d90d7100b60098074805702642e184bd28de0bfa014c013013200f40448011024237d2012cb9117260264041917122e6460c6fb86491bfe02e425780d91bf9008e325807b0ad9007e380807c802f2b84563881715a1004e0008005002206f40108005003e0264009932d04ba0f1a009c01f296a1b240158013000a007c37f8701037a00441db809900520dcc0118029037a001400883b701320dcc00f95a70dfe1c0402f80c5225a005a011c073004a44b42ca4013803e1b24002801f01fa1bfc380801100460f7ca5a802b296e19bc18c83350d7e004c04f8068805706f4002801f2b4e02647ee84971fc100a60de801f2b4e0022011c1bd000a007cad38011076e02641b98008803f06f400f83df0ebe1d84a54811d0475007e1ef800501321d8400f804729a9007e0de930f0c6d0066364875f092608ec8c482e2802f0fdc4448ec709b6402a00ac0990f2e018a002c097000302840008005002a1d5400b801f00e2021200bc0150eaa005c000c005002a1d5403380190002016408484a109724022000c005002a1d54033801900fe0004a3793f91f82008c1ee8a5280470acc73082bb2135000603380150eaa001400c800100a2055a00cc45f0e19000600280150eaa131400280150eaa1c3403394e10052003400280150e9a1d540508023003214548b980008053001400a875507ba00ba00cc067009a5382000c00100320744052402380ce4fe400a8753110d007e14e813109a5006602d805c802f07f4002c0a100fe019c056808f000a005c987809922e60034397821b042a08640a191f50051005e00880150eaa01fc00b8019022a261c0164019802a01fc03380b107ce00aa00bc0150e9a000400887530eaa028403f8067002e0064058829b05a2008404c893703ee0534388801f0b36013a00fcfbf00763fd200cc017002a1d3400080110eaa028403f80210f12008c3a084a70a0d005e00880a10042019c00a8755002e045410480bb27f201fc1e983dd075a316c1fb816f1e95005e00a807f07ba02c200ac017013200643a4874f0166028403f95a7003e005401089db07ee146486e90df0ed6436c37d876721b1005600b8067003e01fc46c80190d9203a405095a70e92) (q (ReplayFast.packedGroup 4 0x24c00c8a06800f002c04d8009000e004c04c803d000602240468081042e004406380fd01da15f412481df001e00343a883cd1ef212cc7b1400f811202342c484bb141a1b247a8400d9efa059c3648f790eae129c2498f688007000c003c00101ba002a001c0010132001c001800d261e1084099400d8026026400880030042001c000800b0136003404e8090801b00f42e680150e8d000e00380010006002c04d8099018e00340078015926e18da007c0030002001c0b0800d8016026c06380cd00260044004821701324934011800d001e020c2dc8705038e124ca1e917100ae096c1c88c03071202c400f80b718b604b45c08776801f0024005809b042e02640098011114e154c8d483e111c2374405e85bf2ade077a006c00b013650fcac192f48013100400e40078002002c04d80030132024407e809d234a002400680f30d3a1c0400886ff0016026c36186c9002a001a006c00b27b24f4c4534007802602c4a05800700d252da004c0990002004c01e80110042569c2e686c901621d1a001c00b01320044004800100be11042278401220e4d5407d809b042e004c01e809101fa0274076824901ee38446f485890c76000a004c00b0882113c1fe80990022035c06d80b30026003437f93d9075a548c4708dd126560004004400d8016) (ReplayFast.packedGroup 0 0x50002004404c800b0006001c009803d01120234040886107a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40803 : (runProg 6 (evenMask 217) (s40803,get4 s40803 0) p40803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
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
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h39 h46 h62 h63 h64 h80 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have u32 := (R u64 (R u63 (R u62 Z3268 62) 63) 64)
  have good : Claims4 f s40803 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3551,(R (R Z7450 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z611,Z4784,Z611,Z611⟩,⟨(R u93 Z1488 93),Z6081,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z6743,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z141,Z3799,(R Z7636 u88 88),Z141⟩,⟨(R Z958 u27 27),Z5058,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R Z1762 u100 100),(R (R Z6236 u16 16) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2558 113),Z6848,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,(R Z4082 u100 100),Z300,Z300⟩,⟨Z1117,Z5343,Z1117,Z1117⟩,⟨Z1972,Z6406,Z1972,Z1972⟩,⟨(R u120 Z2878 120),Z7024,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z489,Z4385,Z489,Z489⟩,⟨Z1328,(R (R Z5774 u48 48) u100 100),Z1328,Z1328⟩,⟨Z2186,Z6558,Z2186,Z2186⟩,⟨Z3333,(R (R Z7296 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R (R Z7472 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R (R Z693 u16 16) u46 46),(R Z4815 u32 32),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u29 Z1508 29),(R Z6122 u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6770,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z178,Z3855,(R Z7669 u88 88),Z178⟩,⟨Z992,(R Z5097 u48 48),Z992,Z992⟩,⟨Z1825,Z6270,Z1825,Z1825⟩,⟨(R u113 Z2605 113),Z6872,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4151 u100 100),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1148,Z5422,Z1148,Z1148⟩,⟨(R (R u39 Z2003 39) u47 47),Z6438,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R Z2970 u60 60),Z7088,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z509,(R Z4520 u32 32),Z509,Z509⟩,⟨Z1356,Z5978,Z1356,Z1356⟩,⟨(R Z2212 u47 47),Z6596,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3397,Z7353,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R Z7506 u88 88),(R u65 Z62 65)⟩,⟨(R Z772 u80 80),Z4870,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1582 93),Z6154,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,Z3884,Z7739,Z247⟩,⟨Z1008,Z5193,Z1008,Z1008⟩,⟨Z1871,(R (R Z6312 u16 16) u80 80),Z1871,Z1871⟩,⟨(R u124 Z2663 124),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z376,Z4254,Z376,Z376⟩,⟨(R Z1196 u88 88),(R Z5510 u32 32),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6476 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u91 Z3045 91),(R (R Z7188 u16 16) u80 80),(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨Z551,Z4595,Z551,Z551⟩,⟨(R u91 Z1412 91),Z6010,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2239,Z6638,Z2239,Z2239⟩,⟨Z3460,(R (R Z7403 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3726,(R Z7571 u88 88),(R u1 Z100 1)⟩,⟨Z907,Z4957,Z907,Z907⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6198,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6821 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z284,(R Z4012 u100 100),Z7776,Z284⟩,⟨(R Z1040 u88 88),(R Z5259 u32 32),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1948 u46 46),(R (R Z6342 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2763 120),Z6964,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4316,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5618,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R Z2162 u46 46),Z6516,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7249,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z581,Z4745,Z581,Z581⟩,⟨Z1450,Z6046,Z1450,Z1450⟩,⟨(R u124 Z2280 124),Z6690,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3505,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3570,(R (R Z7455 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z615,(R Z4789 u100 100),Z615,Z615⟩,⟨(R u93 Z1492 93),Z6088,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),Z6753,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z159,Z3811,(R Z7645 u88 88),Z159⟩,⟨(R u91 Z967 91),Z5074,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1789,(R Z6246 u88 88),Z1789,Z1789⟩,⟨(R u49 Z2577 49),Z6852,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u39 Z320 39),Z4088,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1121,(R Z5364 u32 32),Z1121,Z1121⟩,⟨Z1976,Z6414,Z1976,Z1976⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R Z7068 u16 16) u80 80),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z496,Z4399,Z496,Z496⟩,⟨Z1337,(R (R Z5894 u16 16) u80 80),Z1337,Z1337⟩,⟨Z2191,Z6570,Z2191,Z2191⟩,⟨Z3351,(R (R Z7300 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R (R Z7477 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z718 u80 80),Z4820,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1528 93),Z6130,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2483 u80 80),Z6774,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z188,Z3868,Z7688,Z188⟩,⟨Z996,(R Z5116 u32 32),Z996,Z996⟩,⟨Z1829,Z6280,Z1829,Z1829⟩,⟨(R u113 Z2615 113),Z6887,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z354,Z4162,Z354,Z354⟩,⟨Z1158,(R Z5438 u48 48),Z1158,Z1158⟩,⟨(R u39 Z2037 39),(R Z6452 u88 88),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z2987 124),Z7128,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z513,(R Z4531 u32 32),Z513,Z513⟩,⟨(R u91 Z1388 91),Z5986,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2222,Z6608,Z2222,Z2222⟩,⟨Z3422,Z7362,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,Z7525,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4915,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6170,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),Z6795,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z262,Z3978,Z7744,Z262⟩,⟨Z1019,(R Z5212 u100 100),Z1019,Z1019⟩,⟨(R u109 Z1917 109),(R (R Z6320 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z6938 u16 16) u80 80),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z380,(R Z4270 u32 32),Z380,Z380⟩,⟨Z1200,(R Z5535 u32 32),Z1200,Z1200⟩,⟨Z2133,(R Z6484 u88 88),Z2133,Z2133⟩,⟨(R u124 Z3086 124),(R (R Z7192 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u91 Z557 91),Z4651,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R (R Z1438 u27 27) u32 32) u60 60),Z6018,(R (R (R Z1438 u27 27) u32 32) u60 60),(R (R (R Z1438 u27 27) u32 32) u60 60)⟩,⟨Z2244,Z6654,Z2244,Z2244⟩,⟨Z3465,(R (R Z7409 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3737,Z7590,(R u1 Z104 1)⟩,⟨Z922,(R Z4980 u32 32),Z922,Z922⟩,⟨Z1729,Z6206,Z1729,Z1729⟩,⟨(R u49 Z2530 49),Z6829,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z288,Z4023,Z7797,Z288⟩,⟨(R u93 Z1076 93),Z5313,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1954,Z6358,Z1954,Z1954⟩,⟨(R u120 Z2773 120),(R Z6976 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z455,(R Z4328 u32 32),Z455,Z455⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z5708 u32 32) u100 100),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2171,Z6534,Z2171,Z2171⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7258,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z588 u16 16),Z4755,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u124 Z1455 124),(R Z6056 u88 88),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R Z2290 u100 100),Z6714,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3531,(R (R Z7434 u16 16) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R (R Z7459 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R Z4794 u48 48),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),Z6102,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z6757,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z163,Z3823,(R Z7653 u88 88),Z163⟩,⟨(R u91 Z971 91),Z5079,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1815 u100 100),Z6254,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2587 49),Z6857,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z331,Z4123,Z331,Z331⟩,⟨Z1140,(R Z5373 u100 100),Z1140,Z1140⟩,⟨(R u39 Z1987 39),Z6422,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u49 Z2895 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z500,(R Z4431 u100 100),Z500,Z500⟩,⟨Z1348,Z5958,Z1348,Z1348⟩,⟨Z2198,Z6578,Z2198,Z2198⟩,⟨Z3357,Z7311,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3652,(R Z7489 u88 88),(R u1 Z38 1)⟩,⟨Z722,(R (R Z4849 u32 32) u100 100),Z722,Z722⟩,⟨(R u93 Z1534 93),Z6138,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z6782 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R Z192 u100 100),Z3876,Z7697,(R Z192 u100 100)⟩,⟨Z1000,(R (R Z5138 u32 32) u100 100),Z1000,Z1000⟩,⟨Z1833,(R (R Z6294 u16 16) u80 80),Z1833,Z1833⟩,⟨Z2628,Z6896,Z2628,Z2628⟩⟩,⟨⟨Z360,Z4196,Z360,Z360⟩,⟨Z1172,(R Z5458 u32 32),Z1172,Z1172⟩,⟨Z2071,(R Z6460 u88 88),Z2071,Z2071⟩,⟨Z2999,Z7139,Z2999,Z2999⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4536 u32 32) u48 48),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1396 91),Z5994,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨Z2230,Z6616,Z2230,Z2230⟩,⟨Z3437,Z7372,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3708,Z7546,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4939,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6178,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2515 113),(R Z6806 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z270,Z3991,Z7749,Z270⟩,⟨Z1029,(R Z5224 u32 32),Z1029,Z1029⟩,⟨Z1931,(R (R Z6328 u16 16) u80 80),Z1931,Z1931⟩,⟨(R u113 Z2713 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4280,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1213,(R (R Z5546 u48 48) u100 100),Z1213,Z1213⟩,⟨Z2150,Z6496,Z2150,Z2150⟩,⟨(R u124 Z3093 124),(R (R Z7196 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z567,Z4733,Z567,Z567⟩,⟨(R u91 Z1442 91),Z6030,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R Z2266 u60 60),Z6662,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3491,(R (R Z7415 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7607,(R u65 Z118 65)⟩,⟨Z927,(R Z5003 u32 32),Z927,Z927⟩,⟨Z1735,Z6214,Z1735,Z1735⟩,⟨(R u113 Z2550 113),Z6833,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z292,Z4055,Z7818,Z292⟩,⟨Z1091,Z5318,Z1091,Z1091⟩,⟨Z1961,Z6374,Z1961,Z1961⟩,⟨(R u63 Z2805 63),Z6995,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z466,Z4334,Z466,Z466⟩,⟨Z1311,(R Z5718 u32 32),Z1311,Z1311⟩,⟨Z2177,Z6542,Z2177,Z2177⟩,⟨Z3318,Z7266,Z3318,Z3318⟩⟩,⟨⟨Z594,Z4768,Z594,Z594⟩,⟨(R u29 Z1469 29),Z6064,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z6724,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3538,(R (R Z7438 u16 16) u80 80),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R (R Z7466 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4803 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,(R (R Z6112 u16 16) u80 80),Z1500,Z1500⟩,⟨(R Z2381 u126 126),(R (R Z6764 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z167,Z3847,(R Z7660 u88 88),Z167⟩,⟨Z985,Z5089,Z985,Z985⟩,⟨Z1821,Z6262,Z1821,Z1821⟩,⟨(R u49 Z2591 49),Z6861,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z343,Z4136,Z343,Z343⟩,⟨(R Z1144 u88 88),Z5383,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6430,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u113 Z2933 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z504,(R (R Z4514 u32 32) u100 100),Z504,Z504⟩,⟨Z1352,Z5966,Z1352,Z1352⟩,⟨Z2205,Z6586,Z2205,Z2205⟩,⟨Z3378,(R Z7336 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,Z7496,(R u1 Z42 1)⟩,⟨(R (R Z748 u16 16) u47 47),(R (R Z4854 u32 32) u48 48),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6146,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2496 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,Z7734,(R u65 Z227 65)⟩,⟨Z1004,(R Z5148 u100 100),Z1004,Z1004⟩,⟨Z1837,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1837,Z1837⟩,⟨(R Z2652 u60 60),Z6922,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z369,(R Z4215 u100 100),Z369,Z369⟩,⟨Z1187,(R Z5467 u100 100),Z1187,Z1187⟩,⟨Z2083,(R Z6468 u88 88),Z2083,Z2083⟩,⟨(R u124 Z3033 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z545,(R Z4563 u100 100),Z545,Z545⟩,⟨(R u91 Z1408 91),Z6002,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2235,Z6624,Z2235,Z2235⟩,⟨Z3454,(R (R Z7398 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,Z7552,(R u1 Z90 1)⟩,⟨Z894,Z4945,Z894,Z894⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6190,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6815,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z277,(R Z4006 u32 32),Z7771,Z277⟩,⟨(R Z1036 u88 88),(R Z5230 u48 48),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1940,(R (R Z6336 u16 16) u80 80),Z1940,Z1940⟩,⟨Z2734,Z6953,Z2734,Z2734⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4296 u48 48),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R Z1226 u32 32) u56 56),(R Z5602 u32 32),(R (R Z1226 u32 32) u56 56),(R (R Z1226 u32 32) u56 56)⟩,⟨(R Z2157 u46 46),Z6504,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7204,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z574,Z4738,Z574,Z574⟩,⟨(R u124 (R u91 Z1446 91) 124),Z6038,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨Z2272,Z6674,Z2272,Z2272⟩,⟨Z3498,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,Z7618,(R u65 Z128 65)⟩,⟨Z933,(R Z5014 u100 100),Z933,Z933⟩,⟨Z1756,Z6222,Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z6842,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z296,Z4071,Z296,Z296⟩,⟨Z1108,Z5331,Z1108,Z1108⟩,⟨Z1967,Z6390,Z1967,Z1967⟩,⟨(R (R Z2839 u103 103) u127 127),Z7004,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z478,(R Z4378 u32 32),Z478,Z478⟩,⟨Z1321,(R (R Z5733 u32 32) u48 48),Z1321,Z1321⟩,⟨Z2182,Z6550,Z2182,Z2182⟩,⟨Z3324,Z7272,Z3324,Z3324⟩⟩,⟨⟨Z601,(R Z4774 u100 100),Z601,Z601⟩,⟨(R u93 Z1484 93),Z6074,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z6739,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3545,(R (R Z7446 u16 16) u80 80),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3553,(R (R Z7451 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z612 u80 80),Z4785,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),Z6082,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z6745,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z150,Z3800,(R Z7637 u88 88),Z150⟩,⟨Z959,(R Z5062 u32 32),Z959,Z959⟩,⟨Z1763,Z6238,Z1763,Z1763⟩,⟨Z2574,Z6849,Z2574,Z2574⟩⟩,⟨⟨Z308,(R Z4083 u100 100),Z308,Z308⟩,⟨Z1118,Z5345,Z1118,Z1118⟩,⟨Z1973,Z6408,Z1973,Z1973⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z7038 u16 16) u80 80),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z491,Z4386,Z491,Z491⟩,⟨Z1332,(R Z5838 u48 48),Z1332,Z1332⟩,⟨Z2187,Z6560,Z2187,Z2187⟩,⟨Z3335,(R (R Z7297 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R (R Z7474 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R (R Z694 u16 16) u46 46),(R Z4816 u100 100),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z6124 u88 88),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2466,Z6771,Z2466,Z2466⟩⟩,⟨⟨Z179,Z3857,(R Z7673 u88 88),Z179⟩,⟨Z993,(R Z5104 u32 32),Z993,Z993⟩,⟨Z1826,Z6272,Z1826,Z1826⟩,⟨(R u113 Z2612 113),Z6874,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4152 u100 100),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1149,(R Z5432 u32 32),Z1149,Z1149⟩,⟨Z2030,Z6440,Z2030,Z2030⟩,⟨(R u124 Z2975 124),Z7100,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z510,(R Z4526 u32 32),Z510,Z510⟩,⟨Z1357,Z5980,Z1357,Z1357⟩,⟨Z2217,Z6602,Z2217,Z2217⟩,⟨Z3399,Z7354,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,(R Z7508 u88 88),(R u65 Z63 65)⟩,⟨(R Z773 u80 80),Z4883,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6156,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2508 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z255,Z3885,Z7741,Z255⟩,⟨Z1009,(R Z5197 u32 32),Z1009,Z1009⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6314 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z6935 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4256,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1197 u88 88),Z5512,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6478 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3080 124),(R (R Z7189 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u91 Z554 91),Z4596,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1413,Z6012,Z1413,Z1413⟩,⟨Z2240,Z6640,Z2240,Z2240⟩,⟨Z3462,(R (R Z7405 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3729,(R Z7572 u88 88),(R u1 Z101 1)⟩,⟨Z908,Z4960,Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6200,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6822 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z285,Z4015,Z7777,Z285⟩,⟨(R Z1041 u88 88),(R Z5261 u32 32),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1949 u46 46),(R (R Z6344 u16 16) u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2764 120),Z6966,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4318,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),(R Z5620 u48 48),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2164,Z6518,Z2164,Z2164⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7250,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z585,Z4751,Z585,Z585⟩,⟨Z1451,Z6050,Z1451,Z1451⟩,⟨Z2281,Z6692,Z2281,Z2281⟩,⟨Z3506,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3581,(R (R Z7456 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z616 u80 80),Z4790,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1493 93),Z6090,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z6754,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z160,Z3813,(R Z7646 u88 88),Z160⟩,⟨Z968,Z5075,Z968,Z968⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6248 u88 88),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2578 49),Z6853,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z321,Z4094,Z321,Z321⟩,⟨Z1127,(R Z5366 u32 32),Z1127,Z1127⟩,⟨(R u39 Z1978 39),Z6416,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R (R Z7070 u16 16) u80 80) u88 88),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z497,(R Z4426 u32 32),Z497,Z497⟩,⟨Z1341,Z5942,Z1341,Z1341⟩,⟨Z2192,Z6572,Z2192,Z2192⟩,⟨Z3352,(R (R Z7301 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3647,(R (R Z7481 u16 16) u80 80),Z35⟩,⟨(R Z719 u80 80),(R Z4827 u32 32),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),Z6132,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z6779 u16 16) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R Z189 u100 100),Z3873,Z7689,(R Z189 u100 100)⟩,⟨Z997,Z5118,Z997,Z997⟩,⟨Z1830,Z6282,Z1830,Z1830⟩,⟨(R u113 Z2616 113),Z6891,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z356,Z4163,Z356,Z356⟩,⟨Z1167,(R (R Z5454 u32 32) u100 100),Z1167,Z1167⟩,⟨Z2043,(R Z6454 u88 88),Z2043,Z2043⟩,⟨(R u124 Z2988 124),Z7130,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z519,(R Z4532 u32 32),Z519,Z519⟩,⟨(R u91 Z1391 91),Z5988,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2223,Z6610,Z2223,Z2223⟩,⟨Z3427,Z7363,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,Z7532,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4916 u48 48),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6172,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2512 113),Z6797,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z263,Z3979,Z7745,Z263⟩,⟨Z1023,Z5213,Z1023,Z1023⟩,⟨(R Z1920 u103 103),(R (R Z6322 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2682 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z383,(R Z4272 u32 32),Z383,Z383⟩,⟨Z1202,(R Z5536 u32 32),Z1202,Z1202⟩,⟨Z2136,(R Z6486 u88 88),Z2136,Z2136⟩,⟨(R u124 Z3087 124),(R (R Z7193 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u91 Z558 91),Z4652,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R (R Z1439 u32 32) u60 60),Z6020,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨Z2246,Z6656,Z2246,Z2246⟩,⟨Z3467,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3738,Z7591,(R u65 Z115 65)⟩,⟨Z923,Z4985,Z923,Z923⟩,⟨Z1730,Z6208,Z1730,Z1730⟩,⟨(R u49 Z2531 49),Z6830,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z289,Z4027,Z7798,Z289⟩,⟨(R u93 Z1077 93),Z5314,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1956,Z6362,Z1956,Z1956⟩,⟨(R u120 Z2776 120),Z6986,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z459,(R Z4330 u100 100),Z459,Z459⟩,⟨(R u93 Z1299 93),(R (R Z5710 u32 32) u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2173,Z6536,Z2173,Z2173⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7259,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4758 u100 100),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 Z1457 124),Z6058,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2306 45),(R (R Z6716 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3533,(R (R Z7435 u16 16) u80 80),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R (R Z7462 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4799,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),Z6106,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2360 109),Z6758,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z164,Z3830,(R Z7654 u88 88),Z164⟩,⟨Z972,Z5081,Z972,Z972⟩,⟨(R Z1817 u103 103),Z6256,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),Z6858,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z332,Z4131,Z332,Z332⟩,⟨Z1141,(R Z5375 u100 100),Z1141,Z1141⟩,⟨(R u39 Z1989 39),Z6424,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u49 Z2902 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z501,Z4434,Z501,Z501⟩,⟨Z1349,Z5960,Z1349,Z1349⟩,⟨Z2199,Z6580,Z2199,Z2199⟩,⟨Z3359,Z7313,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3653,Z7490,(R u1 Z39 1)⟩,⟨Z724,(R Z4850 u32 32),Z724,Z724⟩,⟨(R Z1552 u126 126),Z6140,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2490 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z193 u100 100),Z3877,Z7705,(R Z193 u100 100)⟩,⟨Z1001,(R Z5141 u32 32),Z1001,Z1001⟩,⟨Z1834,(R (R Z6298 u16 16) u80 80),Z1834,Z1834⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z6902 u16 16) u80 80),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z363,Z4203,Z363,Z363⟩,⟨Z1173,(R (R Z5459 u32 32) u48 48),Z1173,Z1173⟩,⟨(R u120 Z2072 120),(R Z6462 u88 88),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R Z3023 u27 27) u60 60),Z7152,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z542,(R Z4553 u100 100),Z542,Z542⟩,⟨(R u91 Z1400 91),Z5996,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2231,Z6618,Z2231,Z2231⟩,⟨Z3439,Z7377,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,Z7547,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4941 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6182,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2516 113),Z6807,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z273,Z3992,Z7754,Z273⟩,⟨Z1030,(R Z5225 u100 100),Z1030,Z1030⟩,⟨Z1934,(R (R Z6330 u16 16) u80 80),Z1934,Z1934⟩,⟨(R u113 Z2719 113),Z6946,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z401 u80 80),Z4286,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1223 u32 32) u56 56),(R (R Z5598 u32 32) u100 100),(R (R Z1223 u32 32) u56 56),(R (R Z1223 u32 32) u56 56)⟩,⟨Z2151,Z6498,Z2151,Z2151⟩,⟨(R u124 Z3094 124),(R (R Z7197 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z568,Z4735,Z568,Z568⟩,⟨(R u124 (R u91 Z1443 91) 124),Z6032,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R (R Z2268 u48 48) u60 60),Z6664,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3493,(R (R Z7417 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,Z7612,(R u65 Z125 65)⟩,⟨Z930,(R Z5005 u32 32),Z930,Z930⟩,⟨Z1736,Z6216,Z1736,Z1736⟩,⟨(R u113 Z2551 113),Z6839,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z293,Z4058,Z7823,Z293⟩,⟨Z1095,Z5321,Z1095,Z1095⟩,⟨Z1962,Z6378,Z1962,Z1962⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6996,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z471,Z4336,Z471,Z471⟩,⟨Z1315,(R Z5719 u32 32),Z1315,Z1315⟩,⟨Z2178,Z6544,Z2178,Z2178⟩,⟨Z3319,Z7267,Z3319,Z3319⟩⟩,⟨⟨Z595,Z4769,Z595,Z595⟩,⟨(R u29 Z1470 29),Z6066,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2315 109),Z6725,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3540,(R (R Z7442 u16 16) u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R (R Z7468 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4804,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),Z6114,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2409 109),Z6765,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z172,Z3848,(R Z7661 u88 88),Z172⟩,⟨Z989,(R Z5091 u32 32),Z989,Z989⟩,⟨Z1822,Z6264,Z1822,Z1822⟩,⟨(R u113 Z2602 113),Z6863,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z347,Z4138,Z347,Z347⟩,⟨(R Z1145 u88 88),(R Z5398 u48 48),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6432,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2942,(R (R Z7080 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z506,(R (R Z4515 u32 32) u100 100),Z506,Z506⟩,⟨Z1353,(R (R Z5970 u16 16) u80 80),Z1353,Z1353⟩,⟨Z2209,Z6588,Z2209,Z2209⟩,⟨Z3385,Z7344,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R Z7501 u88 88),(R u1 Z43 1)⟩,⟨(R Z750 u47 47),(R Z4859 u100 100),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6148,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2503 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,Z7735,(R u65 Z232 65)⟩,⟨Z1005,Z5158,Z1005,Z1005⟩,⟨Z1838,(R (R Z6306 u16 16) u80 80),Z1838,Z1838⟩,⟨(R (R Z2653 u56 56) u60 60),Z6925,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z372,Z4219,Z372,Z372⟩,⟨Z1192,Z5474,Z1192,Z1192⟩,⟨(R u45 Z2084 45),(R Z6470 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 (R u91 Z3034 91) 124),Z7177,(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4564 u100 100),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1409 91),Z6004,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2236,Z6630,Z2236,Z2236⟩,⟨Z3455,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R Z7567 u88 88),(R u1 Z91 1)⟩,⟨Z904,Z4946,Z904,Z904⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6192,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,(R Z6818 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z281,(R Z4007 u32 32),Z7772,Z281⟩,⟨(R Z1037 u88 88),(R Z5236 u32 32),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1943,(R (R Z6338 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u62 Z2742 62),Z6954,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4313,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R Z1227 u32 32) u56 56),(R (R Z5603 u32 32) u48 48),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨(R Z2158 u46 46),Z6508,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7240,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨Z575,(R Z4740 u32 32),Z575,Z575⟩,⟨(R u91 Z1447 91),Z6040,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u124 Z2274 124),Z6676,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3500,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R Z7633 u88 88),(R u65 Z129 65)⟩,⟨Z934,Z5023,Z934,Z934⟩,⟨(R Z1759 u100 100),Z6224,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2555 113),Z6843,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z297,(R Z4078 u32 32),Z297,Z297⟩,⟨Z1111,Z5334,Z1111,Z1111⟩,⟨Z1968,Z6394,Z1968,Z1968⟩,⟨(R u120 Z2867 120),Z7016,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z483,(R Z4380 u32 32),Z483,Z483⟩,⟨Z1322,(R (R Z5738 u32 32) u48 48),Z1322,Z1322⟩,⟨Z2183,Z6552,Z2183,Z2183⟩,⟨Z3325,Z7273,Z3325,Z3325⟩⟩,⟨⟨Z605,Z4775,Z605,Z605⟩,⟨(R u93 Z1485 93),Z6076,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z6740,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3546,(R (R Z7447 u16 16) u80 80),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R (R Z7453 u16 16) u80 80),(R u1 Z6 1)⟩,⟨(R Z613 u80 80),Z4786,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1490 93),Z6084,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),Z6748,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z156,Z3806,(R Z7643 u88 88),Z156⟩,⟨(R Z960 u27 27),Z5064,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1765,Z6242,Z1765,Z1765⟩,⟨Z2575,Z6850,Z2575,Z2575⟩⟩,⟨⟨(R u39 Z309 39),(R Z4084 u100 100),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1119,(R Z5347 u48 48),Z1119,Z1119⟩,⟨Z1974,Z6410,Z1974,Z1974⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z7042,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z492,Z4387,Z492,Z492⟩,⟨Z1333,Z5874,Z1333,Z1333⟩,⟨Z2188,Z6562,Z2188,Z2188⟩,⟨Z3337,(R (R Z7298 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R (R Z7475 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4817,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6126,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2472,Z6772,Z2472,Z2472⟩⟩,⟨⟨Z181,Z3861,(R Z7674 u88 88),Z181⟩,⟨Z994,Z5106,Z994,Z994⟩,⟨Z1827,Z6276,Z1827,Z1827⟩,⟨(R u113 Z2613 113),Z6875,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4155,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1154,Z5434,Z1154,Z1154⟩,⟨(R u39 Z2031 39),Z6442,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u124 Z2976 124),(R Z7108 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z511,(R Z4527 u32 32),Z511,Z511⟩,⟨Z1358,(R Z5982 u88 88),Z1358,Z1358⟩,⟨Z2219,Z6604,Z2219,Z2219⟩,⟨Z3413,Z7356,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,Z7516,(R u65 Z64 65)⟩,⟨(R Z774 u80 80),(R Z4889 u48 48),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6162,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2509 113),Z6793,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z256,Z3974,Z7742,Z256⟩,⟨Z1017,(R Z5198 u100 100),Z1017,Z1017⟩,⟨(R u109 Z1905 109),(R (R Z6316 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2667 120),(R (R Z6936 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4258,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1198 u88 88),(R (R Z5532 u32 32) u100 100),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6480 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3081 124),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u91 Z555 91),Z4599,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1427,Z6014,Z1427,Z1427⟩,⟨Z2241,Z6644,Z2241,Z2241⟩,⟨Z3463,(R (R Z7406 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,(R Z7575 u88 88),(R u1 Z102 1)⟩,⟨Z920,(R Z4968 u32 32),Z920,Z920⟩,⟨Z1712,Z6202,Z1712,Z1712⟩,⟨(R u49 Z2528 49),(R Z6823 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z286,Z4016,Z7782,Z286⟩,⟨(R u29 Z1044 29),(R Z5262 u32 32),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1950 u46 46),Z6350,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2770,(R Z6973 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z441 65),Z4319,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),Z5632,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2166,Z6520,Z2166,Z2166⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7251,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z586 u16 16),Z4753,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u124 Z1452 124),Z6052,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2284 124),Z6694,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3527,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,(R (R Z7457 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z617 u80 80),Z4792,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1494 93),Z6092,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6755,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z161,Z3816,(R Z7649 u88 88),Z161⟩,⟨Z969,(R Z5077 u32 32),Z969,Z969⟩,⟨(R (R Z1813 u100 100) u103 103),Z6250,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2579 49),Z6854,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z328,Z4095,Z328,Z328⟩,⟨Z1138,(R Z5367 u32 32),Z1138,Z1138⟩,⟨(R u39 Z1983 39),Z6418,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R Z7072 u16 16) u80 80),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z498,(R Z4427 u32 32),Z498,Z498⟩,⟨Z1344,Z5954,Z1344,Z1344⟩,⟨Z2193,Z6574,Z2193,Z2193⟩,⟨Z3353,(R (R Z7302 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R (R Z7484 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z720 u80 80),Z4831,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1531 93),Z6134,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z6780 u16 16) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z190 u100 100),Z3874,Z7690,(R Z190 u100 100)⟩,⟨Z998,Z5121,Z998,Z998⟩,⟨Z1831,Z6284,Z1831,Z1831⟩,⟨(R u113 Z2617 113),Z6892,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z357,Z4167,Z357,Z357⟩,⟨Z1169,(R Z5455 u32 32),Z1169,Z1169⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6456 u88 88),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z2992,Z7131,Z2992,Z2992⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4534 u32 32) u48 48),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u91 Z1394 91),Z5990,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2224,Z6612,Z2224,Z2224⟩,⟨Z3433,Z7364,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,Z7533,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4926 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z6174 u16 16) u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2513 113),Z6800,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z267,Z3983,Z7746,Z267⟩,⟨Z1024,Z5215,Z1024,Z1024⟩,⟨Z1924,(R (R Z6324 u16 16) u80 80),Z1924,Z1924⟩,⟨(R Z2705 u61 61),(R (R Z6940 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z386,(R Z4274 u100 100),Z386,Z386⟩,⟨Z1204,(R (R Z5537 u32 32) u48 48),Z1204,Z1204⟩,⟨Z2144,(R Z6488 u88 88),Z2144,Z2144⟩,⟨(R u124 Z3088 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z560,(R Z4656 u48 48),Z560,Z560⟩,⟨(R u91 Z1440 91),Z6022,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨Z2251,Z6658,Z2251,Z2251⟩,⟨Z3488,(R (R Z7412 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3741,Z7597,(R u65 Z116 65)⟩,⟨Z924,(R Z4986 u48 48),Z924,Z924⟩,⟨Z1733,Z6210,Z1733,Z1733⟩,⟨(R u49 Z2532 49),Z6831,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z290,Z4050,Z7803,Z290⟩,⟨(R u93 Z1082 93),(R Z5316 u32 32),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1957,Z6366,Z1957,Z1957⟩,⟨(R Z2785 u126 126),Z6992,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z460,(R Z4332 u100 100),Z460,Z460⟩,⟨Z1307,(R (R Z5711 u32 32) u100 100),Z1307,Z1307⟩,⟨Z2175,Z6538,Z2175,Z2175⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7261,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R Z591 u16 16),Z4761,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u124 Z1458 124),Z6060,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z6721,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,⟨Z3534,(R (R Z7436 u16 16) u80 80),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R (R Z7463 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4800,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),Z6108,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),Z6759,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z165,Z3842,(R Z7655 u88 88),Z165⟩,⟨(R u91 Z979 91),(R Z5083 u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1819,Z6258,Z1819,Z1819⟩,⟨(R u49 Z2589 49),Z6859,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z334,Z4132,Z334,Z334⟩,⟨(R Z1142 u88 88),(R Z5376 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1990 39),Z6426,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2921 113),(R (R Z7076 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z502,Z4442,Z502,Z502⟩,⟨Z1350,Z5962,Z1350,Z1350⟩,⟨Z2203,Z6582,Z2203,Z2203⟩,⟨Z3373,Z7318,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,Z7494,(R u1 Z40 1)⟩,⟨(R (R Z746 u16 16) u47 47),(R Z4852 u32 32),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1553,Z6142,Z1553,Z1553⟩,⟨(R u49 Z2494 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3878,Z7706,(R u1 Z195 1)⟩,⟨Z1002,(R Z5142 u32 32),Z1002,Z1002⟩,⟨Z1835,(R (R Z6300 u16 16) u80 80),Z1835,Z1835⟩,⟨(R (R Z2650 u56 56) u60 60),Z6908,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z365,(R Z4211 u32 32),Z365,Z365⟩,⟨Z1174,(R Z5464 u100 100),Z1174,Z1174⟩,⟨(R u120 Z2076 120),(R Z6464 u88 88),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 Z3028 124),Z7153,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z543,(R Z4556 u100 100),Z543,Z543⟩,⟨(R u91 Z1406 91),Z5998,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z2232,Z6620,Z2232,Z2232⟩,⟨Z3451,Z7378,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3712,Z7548,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4942 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6184,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),Z6812,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z275,Z3995,Z7769,Z275⟩,⟨Z1031,Z5228,Z1031,Z1031⟩,⟨Z1936,(R (R Z6332 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u113 Z2720 113),Z6950,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4292,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1224 u56 56),(R Z5599 u32 32),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2152,Z6500,Z2152,Z2152⟩,⟨(R u124 Z3098 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z569,Z4736,Z569,Z569⟩,⟨(R u91 Z1444 91),Z6034,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨Z2269,Z6666,Z2269,Z2269⟩,⟨Z3495,(R (R Z7419 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,Z7613,(R u65 Z126 65)⟩,⟨Z931,(R Z5006 u32 32),Z931,Z931⟩,⟨Z1737,Z6218,Z1737,Z1737⟩,⟨(R u113 Z2552 113),Z6840,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z294,Z4062,Z7824,Z294⟩,⟨Z1098,(R Z5329 u32 32),Z1098,Z1098⟩,⟨Z1963,Z6382,Z1963,Z1963⟩,⟨(R u120 Z2817 120),Z7002,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z472,Z4342,Z472,Z472⟩,⟨Z1316,(R (R Z5720 u32 32) u48 48),Z1316,Z1316⟩,⟨Z2179,Z6546,Z2179,Z2179⟩,⟨Z3320,Z7268,Z3320,Z3320⟩⟩,⟨⟨Z599,Z4770,Z599,Z599⟩,⟨(R u29 Z1477 29),Z6068,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3542,(R (R Z7444 u16 16) u80 80),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R (R Z7469 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z671,Z4806,Z671,Z671⟩,⟨(R u29 Z1506 29),Z6118,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),Z6768,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z173,Z3850,(R Z7667 u88 88),Z173⟩,⟨Z990,(R Z5092 u100 100),Z990,Z990⟩,⟨Z1823,Z6266,Z1823,Z1823⟩,⟨(R u113 Z2603 113),Z6864,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4147 u32 32),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1146,Z5418,Z1146,Z1146⟩,⟨(R (R u39 Z2001 39) u47 47),Z6434,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2946,(R Z7083 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z507,(R (R Z4516 u32 32) u100 100),Z507,Z507⟩,⟨Z1354,(R (R Z5972 u16 16) u80 80),Z1354,Z1354⟩,⟨(R Z2210 u47 47),Z6590,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3393,Z7345,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3674,(R Z7503 u88 88),(R u1 Z44 1)⟩,⟨Z767,(R Z4861 u100 100),Z767,Z767⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6150,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2505 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3882,Z7736,(R u65 Z233 65)⟩,⟨Z1006,Z5172,Z1006,Z1006⟩,⟨Z1840,(R (R Z6308 u16 16) u80 80),Z1840,Z1840⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R Z6932 u16 16) u80 80),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z374 u16 16),Z4227,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1193,Z5475,Z1193,Z1193⟩,⟨(R u109 Z2110 109),(R Z6472 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 (R u91 Z3035 91) 124),Z7180,(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4567 u100 100),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1410 91),Z6006,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2237,Z6632,Z2237,Z2237⟩,⟨Z3456,(R (R Z7400 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R Z7568 u88 88),(R u1 Z92 1)⟩,⟨Z905,(R Z4947 u48 48),Z905,Z905⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6194,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6819 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z282,(R Z4008 u32 32),Z7773,Z282⟩,⟨(R Z1038 u88 88),(R Z5242 u48 48),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1945 u46 46),(R (R Z6340 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u62 Z2754 62),Z6961,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z406,Z4314,Z406,Z406⟩,⟨Z1254,(R Z5608 u100 100),Z1254,Z1254⟩,⟨(R Z2159 u46 46),Z6510,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3102 124),Z7241,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z579,(R Z4741 u100 100),Z579,Z579⟩,⟨(R u124 (R u91 Z1448 91) 124),(R (R Z6042 u16 16) u80 80),(R u124 (R u91 Z1448 91) 124),(R u124 (R u91 Z1448 91) 124)⟩,⟨Z2275,Z6678,Z2275,Z2275⟩,⟨Z3501,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,(R Z7634 u88 88),(R u65 Z130 65)⟩,⟨Z936,Z5036,Z936,Z936⟩,⟨(R Z1760 u100 100),Z6228,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2556 113),Z6845,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z298,(R Z4079 u32 32),Z298,Z298⟩,⟨Z1114,(R Z5341 u32 32),Z1114,Z1114⟩,⟨Z1969,(R Z6402 u88 88),Z1969,Z1969⟩,⟨(R u120 Z2869 120),Z7017,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z486,(R Z4382 u100 100),Z486,Z486⟩,⟨Z1323,(R Z5754 u100 100),Z1323,Z1323⟩,⟨Z2184,Z6554,Z2184,Z2184⟩,⟨Z3326,Z7275,Z3326,Z3326⟩⟩,⟨⟨Z606,Z4777,Z606,Z606⟩,⟨(R u93 Z1486 93),Z6078,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z6741,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3547,(R (R Z7448 u16 16) u80 80),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3569,(R (R Z7454 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z614 u80 80),(R Z4788 u32 32),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1491 93),Z6086,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z158,Z3810,(R Z7644 u88 88),Z158⟩,⟨(R Z962 u27 27),(R Z5068 u48 48),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u39 Z1770 39),Z6244,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2576 49),Z6851,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u39 Z310 39),Z4087,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1120,(R (R Z5363 u32 32) u100 100),Z1120,Z1120⟩,⟨Z1975,Z6412,Z1975,Z1975⟩,⟨(R u120 (R Z2889 u88 88) 120),Z7060,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z495,Z4388,Z495,Z495⟩,⟨Z1335,Z5886,Z1335,Z1335⟩,⟨Z2189,Z6564,Z2189,Z2189⟩,⟨Z3339,(R (R Z7299 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R (R Z7476 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z714,Z4819,Z714,Z714⟩,⟨(R u93 Z1527 93),Z6128,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2482 u128 128),Z6773,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z184,Z3866,(R Z7675 u88 88),Z184⟩,⟨Z995,(R Z5110 u48 48),Z995,Z995⟩,⟨Z1828,Z6278,Z1828,Z1828⟩,⟨(R u113 Z2614 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z353,Z4156,Z353,Z353⟩,⟨Z1155,Z5436,Z1155,Z1155⟩,⟨(R u39 Z2034 39),(R Z6450 u88 88),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u124 Z2986 124),(R Z7111 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z512,(R Z4528 u32 32),Z512,Z512⟩,⟨Z1359,(R Z5984 u88 88),Z1359,Z1359⟩,⟨Z2220,Z6606,Z2220,Z2220⟩,⟨Z3417,Z7357,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,Z7524,(R u65 Z65 65)⟩,⟨Z776,(R Z4910 u32 32),Z776,Z776⟩,⟨(R u93 Z1593 93),Z6164,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),(R Z6794 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z261,Z3975,Z7743,Z261⟩,⟨Z1018,(R Z5211 u32 32),Z1018,Z1018⟩,⟨(R u109 Z1906 109),(R (R Z6318 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2669 124),(R (R Z6937 u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z379 u16 16),Z4262,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1199 u88 88),(R Z5533 u32 32),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2128 109),(R Z6482 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3082 124),(R (R Z7191 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z556,Z4600,Z556,Z556⟩,⟨(R (R Z1437 u27 27) u60 60),Z6016,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨Z2242,Z6648,Z2242,Z2242⟩,⟨Z3464,(R (R Z7408 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,Z7582,(R u1 Z103 1)⟩,⟨Z921,Z4973,Z921,Z921⟩,⟨Z1723,Z6204,Z1723,Z1723⟩,⟨(R u49 Z2529 49),(R Z6826 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z287,Z4022,Z7785,Z287⟩,⟨(R u93 Z1070 93),(R (R Z5263 u32 32) u48 48),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1951,(R Z6354 u88 88),Z1951,Z1951⟩,⟨(R u120 Z2772 120),(R Z6975 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4326 u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5633 u48 48),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2170,Z6524,Z2170,Z2170⟩,⟨(R u64 (R u62 Z3169 62) 64),Z7257,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4754,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u124 Z1454 124),(R Z6054 u88 88),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 Z2287 124),Z6696,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3528,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R (R Z7458 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z618,Z4793,Z618,Z618⟩,⟨(R u93 Z1495 93),Z6094,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z6756,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z162,Z3817,(R Z7652 u88 88),Z162⟩,⟨(R u91 Z970 91),(R Z5078 u100 100),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6252,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2586 49),Z6856,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z329,Z4099,Z329,Z329⟩,⟨Z1139,(R (R Z5368 u32 32) u48 48),Z1139,Z1139⟩,⟨(R u39 Z1984 39),Z6420,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2893,(R (R Z7073 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z499,(R Z4430 u100 100),Z499,Z499⟩,⟨Z1347,Z5956,Z1347,Z1347⟩,⟨Z2197,Z6576,Z2197,Z2197⟩,⟨Z3355,(R (R Z7305 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R (R Z7486 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z721 u80 80),Z4832,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1532 93),Z6136,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z191 u100 100),Z3875,Z7691,(R Z191 u100 100)⟩,⟨Z999,(R Z5122 u48 48),Z999,Z999⟩,⟨Z1832,Z6288,Z1832,Z1832⟩,⟨Z2626,Z6894,Z2626,Z2626⟩⟩,⟨⟨Z359,Z4194,Z359,Z359⟩,⟨Z1170,(R Z5457 u32 32),Z1170,Z1170⟩,⟨(R u120 Z2070 120),(R Z6458 u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2997 u126 126),Z7138,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z539,(R (R Z4535 u32 32) u48 48),Z539,Z539⟩,⟨(R u91 Z1395 91),Z5992,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2229,Z6614,Z2229,Z2229⟩,⟨Z3434,Z7371,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3707,Z7537,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4931,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z6176 u16 16) u80 80),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2514 113),Z6801,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z268,Z3990,Z7748,Z268⟩,⟨Z1025,Z5216,Z1025,Z1025⟩,⟨Z1930,(R (R Z6326 u16 16) u80 80),Z1930,Z1930⟩,⟨(R u113 Z2708 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z392,(R Z4276 u100 100),Z392,Z392⟩,⟨Z1207,(R Z5542 u100 100),Z1207,Z1207⟩,⟨Z2146,Z6494,Z2146,Z2146⟩,⟨(R u124 Z3092 124),(R (R Z7195 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z565,(R Z4676 u48 48),Z565,Z565⟩,⟨(R u91 Z1441 91),Z6024,(R u91 Z1441 91),(R u91 Z1441 91)⟩,⟨Z2257,Z6660,Z2257,Z2257⟩,⟨Z3489,(R (R Z7414 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,Z7605,(R u65 Z117 65)⟩,⟨Z926,(R (R Z5002 u32 32) u100 100),Z926,Z926⟩,⟨Z1734,Z6212,Z1734,Z1734⟩,⟨(R u113 Z2549 113),Z6832,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z291,Z4051,Z7806,Z291⟩,⟨(R u93 Z1083 93),(R Z5317 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1960,Z6368,Z1960,Z1960⟩,⟨Z2787,Z6994,Z2787,Z2787⟩⟩,⟨⟨Z465,Z4333,Z465,Z465⟩,⟨Z1309,(R (R (R Z5712 u32 32) u48 48) u100 100),Z1309,Z1309⟩,⟨Z2176,Z6540,Z2176,Z2176⟩,⟨Z3317,Z7262,Z3317,Z3317⟩⟩,⟨⟨Z593,Z4762,Z593,Z593⟩,⟨(R u124 Z1459 124),Z6062,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2313 109),Z6722,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3536,(R (R Z7437 u16 16) u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R (R Z7464 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4802 u32 32),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),Z6760,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z166,Z3843,(R Z7657 u88 88),Z166⟩,⟨(R u91 Z980 91),Z5088,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1820,Z6260,Z1820,Z1820⟩,⟨(R u49 Z2590 49),Z6860,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z340,Z4134,Z340,Z340⟩,⟨(R Z1143 u88 88),(R (R Z5377 u48 48) u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1996 39),Z6428,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2927 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z503,Z4447,Z503,Z503⟩,⟨Z1351,Z5964,Z1351,Z1351⟩,⟨Z2204,Z6584,Z2204,Z2204⟩,⟨Z3375,(R Z7335 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,Z7495,(R u1 Z41 1)⟩,⟨(R (R Z747 u16 16) u47 47),(R Z4853 u32 32),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u29 Z1567 29),Z6144,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2495 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,Z7733,(R u65 Z221 65)⟩,⟨Z1003,(R (R Z5143 u32 32) u48 48),Z1003,Z1003⟩,⟨Z1836,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1836,Z1836⟩,⟨(R Z2651 u56 56),(R (R Z6917 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z366,(R Z4212 u32 32),Z366,Z366⟩,⟨Z1186,(R Z5466 u100 100),Z1186,Z1186⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z6466 u88 88),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u124 (R u91 Z3029 91) 124),Z7158,(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4562 u100 100),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1407 91),Z6000,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2233,Z6622,Z2233,Z2233⟩,⟨Z3452,Z7383,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3715,Z7550,(R u1 Z89 1)⟩,⟨Z883,Z4943,Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6188 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6813,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z276,Z3998,Z7770,Z276⟩,⟨Z1035,Z5229,Z1035,Z1035⟩,⟨Z1937,(R (R Z6334 u16 16) u80 80),Z1937,Z1937⟩,⟨Z2731,Z6951,Z2731,Z2731⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4294 u48 48),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R (R Z1225 u32 32) u56 56),(R Z5601 u32 32),(R (R Z1225 u32 32) u56 56),(R (R Z1225 u32 32) u56 56)⟩,⟨Z2156,Z6502,Z2156,Z2156⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7200 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z573,Z4737,Z573,Z573⟩,⟨(R u91 Z1445 91),Z6036,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u124 Z2271 124),Z6668,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3496,(R (R Z7421 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,Z7614,(R u65 Z127 65)⟩,⟨Z932,(R (R Z5007 u32 32) u48 48),Z932,Z932⟩,⟨Z1755,Z6220,Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z6841,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z295,Z4070,Z7834,Z295⟩,⟨Z1107,(R Z5330 u100 100),Z1107,Z1107⟩,⟨Z1966,Z6386,Z1966,Z1966⟩,⟨(R u120 Z2820 120),Z7003,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z475,Z4348,Z475,Z475⟩,⟨Z1317,(R Z5732 u32 32),Z1317,Z1317⟩,⟨Z2180,Z6548,Z2180,Z2180⟩,⟨Z3323,Z7269,Z3323,Z3323⟩⟩,⟨⟨Z600,(R Z4773 u32 32),Z600,Z600⟩,⟨(R (R u29 Z1483 29) u61 61),Z6070,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2317 109),Z6738,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3543,(R (R Z7445 u16 16) u80 80),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R (R Z7470 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z692 u16 16),Z4807,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6120,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2421 109),Z6769,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z175,Z3854,(R Z7668 u88 88),Z175⟩,⟨Z991,Z5093,Z991,Z991⟩,⟨Z1824,Z6268,Z1824,Z1824⟩,⟨(R u113 Z2604 113),Z6869,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4148 u32 32),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R Z1147 u88 88),(R Z5420 u32 32),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u39 Z2002 39) u47 47),Z6436,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u62 Z2965 62),Z7086,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z508,(R Z4519 u32 32),Z508,Z508⟩,⟨Z1355,Z5974,Z1355,Z1355⟩,⟨(R Z2211 u47 47),Z6592,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3395,Z7346,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R Z7505 u88 88),(R u1 Z45 1)⟩,⟨(R Z771 u80 80),(R Z4862 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1581 93),Z6152,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z244,Z3883,Z7738,Z244⟩,⟨Z1007,(R Z5173 u48 48),Z1007,Z1007⟩,⟨Z1844,(R (R Z6310 u16 16) u80 80),Z1844,Z1844⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z6933 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R Z375 u16 16),Z4231,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1195 u88 88),Z5488,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2115 109),(R Z6474 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u91 Z3041 91),Z7181,(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u91 Z550 91),Z4594,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1411 91),Z6008,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2238,Z6636,Z2238,Z2238⟩,⟨Z3458,(R (R Z7402 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3721,(R Z7569 u88 88),(R u1 Z99 1)⟩,⟨Z906,(R Z4955 u32 32),Z906,Z906⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6196,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6820 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z283,(R Z4011 u100 100),Z7774,Z283⟩,⟨Z1039,(R (R Z5258 u32 32) u100 100),Z1039,Z1039⟩,⟨(R Z1946 u46 46),(R (R Z6341 u16 16) u80 80),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2757 u56 56),Z6962,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4315,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1278 u27 27),(R Z5611 u100 100),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R Z2161 u46 46),Z6512,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7248,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z580,Z4744,Z580,Z580⟩,⟨(R u124 (R u91 Z1449 91) 124),(R (R Z6044 u16 16) u80 80),(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u124 Z2278 124),Z6680,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3503,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z139,Z3797,(R Z7635 u88 88),Z139⟩,⟨(R Z957 u27 27),(R Z5037 u48 48),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R Z1761 u100 100),(R (R Z6234 u16 16) u80 80),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2557 113),Z6846,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z299,(R Z4080 u32 32),Z299,Z299⟩,⟨Z1116,(R Z5342 u100 100),Z1116,Z1116⟩,⟨Z1971,(R Z6404 u88 88),Z1971,Z1971⟩,⟨(R u120 Z2872 120),Z7022,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z488,(R Z4384 u100 100),Z488,Z488⟩,⟨Z1327,(R Z5768 u100 100),Z1327,Z1327⟩,⟨Z2185,Z6556,Z2185,Z2185⟩,⟨Z3328,Z7278,Z3328,Z3328⟩⟩,⟨⟨Z607,Z4778,Z607,Z607⟩,⟨(R u93 Z1487 93),Z6080,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),Z6742,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3550,(R (R Z7449 u16 16) u80 80),Z3550,Z3550⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40803 ok40803)
