import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s41305 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 1044909887320686600) (lf 57349)) (node (lf 8633859947400709554314) (lf 138546787123235) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707800064226900869260) (lf 94564443029548) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523735143) (lf 85221681332238) (lf 8523735143) (lf 8523735143))) (node (node (lf 13356032135) (lf 3252619) (lf 747687701855387684) (lf 13356032135)) (node (lf 93089501971846011145191444) (lf 1144052852273938499) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 47834326425623) (lf 963865984212058158) (lf 47834326425623) (lf 47834326425623)) (node (lf 9298262528114529304756) (lf 1130517866685792292) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 3422740499) (lf 100066833752118) (lf 936856480538820676) (lf 3422740499)) (node (lf 4362575925) (lf 136347495497758) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 1116992771199860790) (lf 1826911) (lf 1826911)) (node (lf 1040507) (lf 1130533261996294212) (lf 1040507) (lf 1040507))) (node (node (lf 1466531) (lf 1116988373153112110) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 112161460944968) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369543845) (lf 1130480481410842632) (lf 15369543845) (lf 15369543845)) (node (lf 3211535) (lf 140753058619496) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3391821) (lf 140746884055052) (lf 1204363)) (node (lf 1062952877763674252) (lf 136352529055816) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 999913480043151502) (lf 9150548925446248644652) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 909393) (lf 137998641856532) (lf 909393) (lf 909393))) (node (node (lf 1138699) (lf 3359103) (lf 9002947946860493013028) (lf 1138699)) (node (lf 65424767508503) (lf 819749693805658142) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348821) (lf 954862082686713908) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204444672243) (lf 1130512369261789222) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 117110136283283) (lf 136350717468792) (lf 9002947965552190685254) (lf 117110136283283)) (node (lf 8523358271) (lf 1144050653250650142) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 1135019264605519936) (lf 843877) (lf 843877)) (node (lf 9445872513900345131196) (lf 1130531063107223622) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125905692565637) (lf 98962489376803) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 117659019247702) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 1130517864806744072) (lf 16577847527) (lf 16577847527)) (node (lf 3473693) (lf 140753864188020) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 1153029266276384782) (lf 4630814725)) (node (lf 855780147877691534) (lf 1144026463994478659) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 7527091332868290822190) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867093) (lf 140754333892628) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112711552835723) (lf 100066497314846) (lf 1153030367398641702) (lf 112711552835723)) (node (lf 1107986125593821334) (lf 963865983540641822) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 778315) (lf 963869282746941492) (lf 778315) (lf 778315)) (node (lf 9372063017957968363734) (lf 140754334040102) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12282159251) (lf 918828892922937388) (lf 140751447720016) (lf 12282159251)) (node (lf 581699) (lf 95668786429998) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1144052852273938496) (lf 1876131) (lf 1876131)) (node (lf 141304359002361) (lf 1130533262801600592) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 100616656707719) (lf 954863182198366262) (lf 100616656707719) (lf 100616656707719)) (node (lf 1679563) (lf 783720899605282860) (lf 1679563) (lf 1679563)) (node (lf 136355080077480) (lf 140747891343368) (lf 136355080077480) (lf 136355080077480)) (node (lf 3227943) (lf 675614716802023432) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 7674584207470803320854) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 1135024762163740739) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330671253) (lf 954858784151896110) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576181) (lf 1130533258909286422) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1433743) (lf 138549404860446) (lf 140750776483896) (lf 1433743)) (node (lf 1548467) (lf 954863182198259742) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 954863182198407222) (lf 1663131) (lf 1663131)) (node (lf 66527500640313) (lf 134150821412920) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 156136825651220) (lf 107214061174830) (lf 9076861061328427384936) (lf 156136825651220)) (node (lf 97926681115943859833552900) (lf 100066832941110) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 963882476886474828) (lf 7852630117) (lf 7852630117)) (node (lf 3416479) (lf 138004682096728) (lf 3416479) (lf 3416479))) (node (node (lf 92919873962120) (lf 13086818368) (lf 92919873962120) (lf 92919873962120)) (node (lf 100344827885064449117683724) (lf 7896026213243641315372) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792233005) (lf 1062934733606715404) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424567) (lf 7305793433487435923464) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 90119) (lf 3293509) (lf 1107960283043397640) (lf 90119)) (node (lf 3020201997) (lf 139646432968739) (lf 3020201997) (lf 3020201997)) (node (lf 14027415751) (lf 7822338316140471222316) (lf 14027415751) (lf 14027415751)) (node (lf 140203773485231) (lf 1062934733740933134) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1188989884648439812) (lf 3424633) (lf 140748494667812) (lf 1188989884648439812)) (node (lf 846776247694688404) (lf 100066832859166) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 103366625961301253300994070) (lf 1116988373153349678) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827109511255) (lf 1062939682415673380) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14161191059) (lf 11274838080) (lf 1153035866970128452) (lf 14161191059)) (node (lf 499765) (lf 112156629106718) (lf 499765) (lf 499765)) (node (lf 8523604055) (lf 9372080996614564446262) (lf 8523604055) (lf 8523604055)) (node (lf 2056435) (lf 1130537660042870852) (lf 2056435) (lf 2056435))) (node (node (lf 10773348927599370608674) (lf 1144009971319816227) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1035945575395639430) (lf 136350717116488) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 738675560167014408) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 1099008061853302892) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3391829) (lf 936825694213242892) (lf 1597587)) (node (lf 3154468903) (lf 139651063988296) (lf 3154468903) (lf 3154468903)) (node (lf 1071978770662473870) (lf 1135001672419639340) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 860241) (lf 1130512368053829652) (lf 860241) (lf 860241))) (node (node (lf 5033287691) (lf 3506559) (lf 140748494929956) (lf 5033287691)) (node (lf 93694038668630720082395158) (lf 954857684640038942) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769431) (lf 1135006070465888308) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204444672215) (lf 137999850078246) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 117110136283269) (lf 139649252048931) (lf 1062958370959065158) (lf 117110136283269)) (node (lf 4228243487) (lf 819749701456150572) (lf 4228243487) (lf 4228243487)) (node (lf 942183) (lf 1117009263874179136) (lf 942183) (lf 942183)) (node (lf 2089087) (lf 1130534361642156102) (lf 2089087) (lf 2089087))) (node (node (lf 8412526037914533249156) (lf 1116991671687995444) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 138549740404832) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1044920334828765192) (lf 16577781927) (lf 16577781927)) (node (lf 3408159) (lf 140753998143606) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 140747018534926) (lf 13221568645)) (node (lf 1071961176664227982) (lf 116554675683395) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158341) (lf 9150404811357684154414) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329300533) (lf 137998776074262) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 112711552835717) (lf 13086752798) (lf 140748629147686) (lf 112711552835717)) (node (lf 66524816023607) (lf 1144009971319816222) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810643) (lf 1144013269855109172) (lf 1810643) (lf 1810643)) (node (lf 9372063017957162926262) (lf 108859906113592) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14429905047) (lf 94568939520044) (lf 9076861048134287851600) (lf 14429905047)) (node (lf 1630403) (lf 963865989043896366) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1135019264605519944) (lf 1892515) (lf 1892515)) (node (lf 17249059064) (lf 1130537660848177232) (lf 17249059064) (lf 17249059064))) (node (node (lf 127005875364007) (lf 100062001020963) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663115) (lf 810742495222071340) (lf 1663115) (lf 1663115)) (node (lf 7449960491) (lf 698139315498287116) (lf 7449960491) (lf 7449960491)) (node (lf 3162411) (lf 7305649318299359805448) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617434119) (lf 3359083) (lf 7674728322658879438870) (lf 2617434119)) (node (lf 12282388627) (lf 136347495694371) (lf 12282388627) (lf 12282388627)) (node (lf 990909030104334484) (lf 1144009971320029230) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104933028021) (lf 1130538756467507222) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1171597) (lf 139646432993310) (lf 17180590136) (lf 1171597)) (node (lf 1564851) (lf 1144014369366392862) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 1135007169977581622) (lf 6510321741) (lf 6510321741)) (node (lf 13872496542763149099064) (lf 17180876856) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1288063580368977934) (lf 107214061240366) (lf 9076870070726705397868) (lf 1288063580368977934)) (node (lf 1026937276964839618) (lf 100066833203254) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7852564517) (lf 1117009263874277460) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 17181139032) (lf 3547567) (lf 3547567))) (node (node (lf 127554691580040) (lf 116553870213155) (lf 127554691580040) (lf 127554691580040)) (node (lf 130305886871749) (lf 9371765739143089799212) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 1130537656284774412) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309881) (lf 9076680864566774104072) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548875) (lf 3227975) (lf 1153052355618258952) (lf 548875)) (node (lf 130303739125925) (lf 112163272884296) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040845521) (lf 9298077842039919706156) (lf 16040845521) (lf 16040845521)) (node (lf 16040911023) (lf 1107970730014720014) (lf 16040911023) (lf 16040911023))) (node (node (lf 145140366778372) (lf 3219847) (lf 1153029267752779812) (lf 145140366778372)) (node (lf 9002857884217955877012) (lf 116559507521566) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 9372062977818008420398) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975260759) (lf 1130537657895387172) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3556941843) (lf 112161460944963) (lf 140750642413636) (lf 3556941843)) (node (lf 1024061) (lf 1144030862041055262) (lf 1024061) (lf 1024061)) (node (lf 17114587351) (lf 6443040832) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050138345532) (lf 140750642700356) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 99517413531813) (lf 98966985769012) (lf 99517413531813) (lf 99517413531813)) (node (lf 40136939708425) (lf 963882481718313036) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 85221278416904) (lf 7449927719) (lf 7449927719)) (node (lf 3162391) (lf 1130538762238869612) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1153051256375050252) (lf 1409359877)) (node (lf 7449468967) (lf 963882483530252364) (lf 7449468967) (lf 7449468967)) (node (lf 6510223437) (lf 9372080991117006307372) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 1044920335634071572) (lf 16443662547) (lf 16443662547))) (node (node (lf 3020005387) (lf 117660831105059) (lf 1107976775717552166) (lf 3020005387)) (node (lf 100617327796375) (lf 1135001672419213342) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769417) (lf 1116991671688036404) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775308983) (lf 1130533259983028262) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47830836371475) (lf 783720904101576748) (lf 9076861042636729712710) (lf 47830836371475)) (node (lf 17114325175) (lf 954857690277511212) (lf 17114325175) (lf 17114325175)) (node (lf 876611) (lf 1117010363385823296) (lf 876611) (lf 876611)) (node (lf 115457101795695841518534718) (lf 140750777180230) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 56628540203047) (lf 1144013269854871604) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745161) (lf 1144052855092527228) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282196222757368004680) (lf 1130533257969762312) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178789) (lf 1152998479547695112) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 140747420925972) (lf 11074183301)) (node (lf 532527) (lf 1135023662652096579) (lf 532527) (lf 532527)) (node (lf 64327403610133) (lf 918829986595995694) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434676557187077582258228) (lf 1130512368188047382) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 25840603750407) (lf 116553870237726) (lf 891820483057057848) (lf 25840603750407)) (node (lf 1405189058732695606) (lf 918833285130780702) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1827027) (lf 918834384642506806) (lf 1827027) (lf 1827027)) (node (lf 66528440393817) (lf 10402594872) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10134659209) (lf 1116987273641484332) (lf 1153056758496673872) (lf 10134659209)) (node (lf 46734412161093) (lf 1144009974139043886) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 1117010363385823304) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 127553751547992) (lf 3195139) (lf 3195139))) (node (node (lf 8486322024707362447522) (lf 1116992771199516707) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928551710733) (lf 7896017206044386557996) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943819) (lf 137998104985612) (lf 16040943819) (lf 16040943819)) (node (lf 3211569) (lf 7305658325498614562824) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134560903) (lf 3506545) (lf 1153030366324899862) (lf 10134560903)) (node (lf 1482805) (lf 138546787385411) (lf 1482805) (lf 1482805)) (node (lf 1098999269653250196) (lf 9150503890549486485550) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664461525) (lf 90170355810340) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1712271) (lf 94569274826796) (lf 140753863868472) (lf 1712271)) (node (lf 1466539) (lf 117653516058654) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 7896161326730020814902) (lf 8389369941) (lf 8389369941)) (node (lf 141303956283625) (lf 936856485035114564) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10551960982613777367054) (lf 954870335063883822) (lf 1153056760375722092) (lf 10551960982613777367054)) (node (lf 8412670172895966150788) (lf 11274879040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 1117010363385905238) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 1130533264412213352) (lf 3227913) (lf 3227913))) (node (node (lf 3154468875) (lf 117653516083264) (lf 3154468875) (lf 3154468875)) (node (lf 114912724033677) (lf 963864884029161516) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598604) (lf 1130485979371716622) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3506491) (lf 8560181037701221892104) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 1153003977374351372) (lf 1335429)) (node (lf 130304812884109) (lf 117660831105096) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040845511) (lf 9150539918246993887276) (lf 16040845511) (lf 16040845511)) (node (lf 7449976913) (lf 738675560972320788) (lf 7449976913) (lf 7449976913))) (node (node (lf 1122437) (lf 3441021) (lf 936838888352776228) (lf 1122437)) (node (lf 31339772796951) (lf 138549740404766) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951382) (lf 9297978767246163886132) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113039213253971786519593014) (lf 137999849816102) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 5704687637) (lf 11275075619) (lf 1153052359644790852) (lf 5704687637)) (node (lf 1564735) (lf 136347495694366) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 954875276826345536) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304224719037) (lf 108862053744710) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125906229469349) (lf 107214463893556) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333745223) (lf 1144026466813460556) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 891797947497889800) (lf 16040927463) (lf 16040927463)) (node (lf 3326231) (lf 1108016360619688046) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483134469) (lf 3277145) (lf 7674584203072756809742) (lf 2483134469)) (node (lf 34637770711055) (lf 112163273048140) (lf 34637770711055) (lf 34637770711055)) (node (lf 5839167571) (lf 810743596881182766) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 1098963531162615828) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5167751181) (lf 95662008287262) (lf 882796792335859750) (lf 5167751181)) (node (lf 135801968320663) (lf 95661806960670) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 918833286473154612) (lf 778333) (lf 778333)) (node (lf 140204310323415) (lf 1130537658029604902) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10256632915856606773254) (lf 94562295316515) (lf 1044949469739286608) (lf 10256632915856606773254)) (node (lf 4362575929) (lf 1135001675372658732) (lf 4362575929) (lf 4362575929)) (node (lf 1892581) (lf 138546787385408) (lf 1892581) (lf 1892581)) (node (lf 9445881521099734106302) (lf 138002668650576) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10847144912192639614982) (lf 100066497462326) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 783720897994670124) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425576) (lf 1098953084124430344) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309861) (lf 666607517547266056) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3309923) (lf 1153035863748902932) (lf 1105927)) (node (lf 3691421747) (lf 117654187327555) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632852) (lf 1116988373153087534) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028083) (lf 137998776336406) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222795) (lf 6442999838) (lf 140750642249784) (lf 11745222795)) (node (lf 1007679) (lf 1135006070465789982) (lf 1007679) (lf 1007679)) (node (lf 1728715) (lf 1116992771199598646) (lf 1728715) (lf 1728715)) (node (lf 66528440164409) (lf 129752774836280) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 1269907) (lf 1144008871808172067) (lf 140753326932056) (lf 1269907)) (node (lf 97926681115943860034904130) (lf 98967321575476) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 1144050653250650184) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 129750627352664) (lf 3285391) (lf 3285391))) (node (node (lf 92919941079177) (lf 1135014320695902262) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132458639373) (lf 819749694476828716) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742797) (lf 936833944040112140) (lf 7315742797) (lf 7315742797)) (node (lf 3391797) (lf 891787497708126216) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 3277173) (lf 9076861016248450646038) (lf 11208351879)) (node (lf 31339638464533) (lf 1135043453861691459) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 954858784957300782) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298276040563618513108) (lf 891802896575283236) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1712265) (lf 98967321215011) (lf 8707755023276515573828) (lf 1712265)) (node (lf 2056363) (lf 139646432968734) (lf 2056363) (lf 2056363)) (node (lf 1024093) (lf 963870382258569270) (lf 1024093) (lf 1024093)) (node (lf 136905708437736) (lf 138001863344196) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 417827) (lf 95663954616366) (lf 417827) (lf 417827)) (node (lf 12027736550504451858498) (lf 11275075648) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676933) (lf 1144050653250650208) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 1130537662458789992) (lf 3178765) (lf 3178765))) (node (node (lf 11611234443) (lf 6442999872) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 1144008871808335916) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413527748780) (lf 882790748645785614) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3408193) (lf 1153030365385375752) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 1062924286098604040) (lf 90117)) (node (lf 1417261) (lf 138549404860480) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 1116987273641525292) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 137998239465486) (lf 8523735087) (lf 8523735087))) (node (node (lf 7305658333200028598407) (lf 3277175) (lf 7674593222366639472676) (lf 7305658333200028598407)) (node (lf 93091568025198314593337380) (lf 94569274638366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003799) (lf 9150548926545760272430) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298276040562678857908) (lf 90170356072484) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5570224147) (lf 100066832965686) (lf 8560226106682844512324) (lf 5570224147)) (node (lf 532541) (lf 138546787188766) (lf 532541) (lf 532541)) (node (lf 6510338135) (lf 1135007169977778230) (lf 6510338135) (lf 6510338135)) (node (lf 1007723) (lf 1071964473856475204) (lf 1007723) (lf 1007723))) (node (node (lf 1351717) (lf 1116999921649516590) (lf 1351717) (lf 1351717)) (node (lf 15503909063) (lf 116559507521608) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 698136016694919176) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 140754334580840) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3457357) (lf 882782498684698636) (lf 1335435)) (node (lf 8707709974640019669132) (lf 138546787188803) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074081079438) (lf 9298122878036193493036) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7315726417) (lf 882790749048438804) (lf 7315726417) (lf 7315726417))) (node (node (lf 1006739467) (lf 3383707) (lf 9076734923155465437220) (lf 1006739467)) (node (lf 30239992635415) (lf 94562295316510) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106603593) (lf 963869282075672628) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775538391) (lf 936839992360697894) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12147925125) (lf 136350717116483) (lf 9076734941847163109446) (lf 12147925125)) (node (lf 4228309039) (lf 1144052852273938462) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 1144026463994478656) (lf 942181) (lf 942181)) (node (lf 9445872513900345000124) (lf 1062958374113345606) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6641602578041397330052) (lf 98962489499700) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 1135024765116842070) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 85221278679048) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 140753863925876) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 1153030365788028942) (lf 9463472261)) (node (lf 1071961176664260774) (lf 1144026468625399884) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 7822239238048180518958) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867061) (lf 738675561106538518) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11610988677) (lf 100060054863902) (lf 936839987864404006) (lf 11610988677)) (node (lf 1107989974220062870) (lf 95663954444318) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1007711) (lf 9298122882434240004148) (lf 1007711) (lf 1007711)) (node (lf 9372063017957968363702) (lf 107762541953080) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14429642899) (lf 918841537910636588) (lf 8707908152260916215888) (lf 14429642899)) (node (lf 614467) (lf 95668786495534) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 954875276826345544) (lf 1925351) (lf 1925351)) (node (lf 141304291885304) (lf 1071971070926241872) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 127005875314855) (lf 954870335600754742) (lf 127005875314855) (lf 127005875314855)) (node (lf 15772262603) (lf 9150368781461153497132) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 140746616168456) (lf 7449976939) (lf 7449976939)) (node (lf 3260711) (lf 8559964864919107715080) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543626759) (lf 3260777) (lf 1153011674626949142) (lf 1543626759)) (node (lf 12282405043) (lf 1135024766928781398) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206549) (lf 963865983540854830) (lf 134705007206549) (lf 134705007206549)) (node (lf 134706483601589) (lf 1071941933532561430) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 11745222795) (lf 138546787147806) (lf 114355115524152) (lf 11745222795)) (node (lf 1548459) (lf 100062001020958) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 963870381587365942) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872496543863466164312) (lf 138005084799032) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 156136825651212) (lf 95662343831587) (lf 1153051262549065832) (lf 156136825651212)) (node (lf 125908377247941) (lf 100066833006646) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 9298122895628379537484) (lf 7315693637) (lf 7315693637)) (node (lf 3449251) (lf 134148673929304) (lf 3449251) (lf 3449251))) (node (node (lf 127554691580068) (lf 112155286831139) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344827939109294114947084) (lf 819749696624312364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 1071941932861472780) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178809) (lf 7674728314962298044424) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 140746615881736) (lf 155655)) (node (lf 7315234853) (lf 139648916504640) (lf 7315234853) (lf 7315234853)) (node (lf 14966988999) (lf 7896125292435443646508) (lf 14966988999) (lf 14966988999)) (node (lf 16040943791) (lf 1071941932995690510) (lf 16040943791) (lf 16040943791))) (node (node (lf 1188989884648439812) (lf 3449251) (lf 7305793448880598712356) (lf 1188989884648439812)) (node (lf 1098981675319574692) (lf 11274813470) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 103367511432038939215151126) (lf 1135002771931267118) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827109511223) (lf 1071946881670430756) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14161207443) (lf 13087604808) (lf 1044942872669519940) (lf 14161207443)) (node (lf 8389107765) (lf 1144026463994478622) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 112155286896704) (lf 6376054815) (lf 6376054815)) (node (lf 2056427) (lf 1107993270875504708) (lf 2056427) (lf 2056427))) (node (node (lf 10773348923200854310916) (lf 819754099167117364) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453701) (lf 138549740404808) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 1130493675550572552) (lf 7047274535) (lf 7047274535)) (node (lf 3195157) (lf 1130537662727225452) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 140746884317196) (lf 7158066364012550996100)) (node (lf 3154468879) (lf 954875276826345539) (lf 3154468879) (lf 3154468879)) (node (lf 1712209) (lf 1144008871808598060) (lf 1712209) (lf 1712209)) (node (lf 1657385143260479568) (lf 936833944576983060) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 9597722763) (lf 3539327) (lf 9076861023945032040484) (lf 9597722763)) (node (lf 93696104730989123407855654) (lf 963864884028997662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526426882121) (lf 1144013269854847028) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204444672183) (lf 1044926383417786406) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 954862087049461892) (lf 139649252352126) (lf 1098987168514900038) (lf 954862087049461892)) (node (lf 8523341871) (lf 94569274802220) (lf 8523341871) (lf 8523341871)) (node (lf 843843) (lf 1135023662652096576) (lf 843843) (lf 843843)) (node (lf 14093884496544902529086) (lf 1098987171132375110) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412526040113556504708) (lf 1135006070465912884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333810761) (lf 139649252048992) (lf 57730333810761) (lf 57730333810761)) (node (lf 15503777959) (lf 1044909888595886088) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 140754334695542) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 9076861011850404134926) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 116561319559252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 9297978763947629002798) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329169461) (lf 882790749182656534) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 918828891447050372) (lf 4832387102) (lf 9076861025044543668262) (lf 918828891447050372)) (node (lf 66524816023605) (lf 819754091852234782) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810635) (lf 9372062981116543303732) (lf 1810635) (lf 1810635)) (node (lf 9372058511608756486326) (lf 138001997414456) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 118209782145171) (lf 94564442988588) (lf 1153051260938453072) (lf 118209782145171)) (node (lf 1663171) (lf 95668786692142) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1144026463994478664) (lf 1990891) (lf 1990891)) (node (lf 17249042680) (lf 1130538760359821392) (lf 17249042680) (lf 17249042680))) (node (node (lf 127005338427527) (lf 100066497658934) (lf 127005338427527) (lf 127005338427527)) (node (lf 1679437) (lf 810742495758942252) (lf 1679437) (lf 1679437)) (node (lf 109412288176133265261412394) (lf 738675560435449868) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3195179) (lf 7674584199774221926408) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 8560172038198548529174) (lf 4764917767)) (node (lf 16308953267) (lf 136347495694403) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269653364884) (lf 7822338317239982850094) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641205973) (lf 140747891458070) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14026924173) (lf 139651063988254) (lf 1108015258624950328) (lf 14026924173)) (node (lf 1564843) (lf 4832362526) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 1144014369366540342) (lf 8389402717) (lf 8389402717)) (node (lf 141303956300021) (lf 17181925432) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1288081172555022350) (lf 918829986595848227) (lf 1153052362329145452) (lf 1288081172555022350)) (node (lf 954875284410613892) (lf 1116992774421282870) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6778560549) (lf 1135023662652194900) (lf 6778560549) (lf 6778560549)) (node (lf 3383707) (lf 17180876888) (lf 3383707) (lf 3383707))) (node (node (lf 127554691563656) (lf 116553870237760) (lf 127554691563656) (lf 127554691563656)) (node (lf 112713566560397) (lf 94562832351276) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 1107970729880502284) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359035) (lf 1153029265873731592) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 1153055654153191432) (lf 548883)) (node (lf 130303739125901) (lf 116553870278723) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730767) (lf 9371864818334892130348) (lf 16040730767) (lf 16040730767)) (node (lf 17114718383) (lf 140747891392526) (lf 17114718383) (lf 17114718383))) (node (node (lf 1122439) (lf 3375485) (lf 7674737337554715590692) (lf 1122439)) (node (lf 1098981675319459988) (lf 117659019165726) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804116066455) (lf 819754092523339828) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975260727) (lf 1107975678689460260) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5704425491) (lf 112163273637964) (lf 1153049061109858372) (lf 5704425491)) (node (lf 12685058221) (lf 117654187327518) (lf 12685058221) (lf 12685058221)) (node (lf 2089183) (lf 136347495497792) (lf 2089183) (lf 2089183)) (node (lf 114852565098911132447113276) (lf 140754334285892) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 95119098552453) (lf 98960543318068) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933703852103) (lf 112161461108812) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 137997836550152) (lf 7986798663) (lf 7986798663)) (node (lf 3211543) (lf 140753327317100) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 1153055654421626892) (lf 2483101701)) (node (lf 7449468943) (lf 112156629106723) (lf 7449468943) (lf 7449468943)) (node (lf 6510223433) (lf 810743594733699118) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 1130531059751780372) (lf 16577880275) (lf 16577880275))) (node (node (lf 5167489035) (lf 11275624478) (lf 140748628885542) (lf 5167489035)) (node (lf 135801968418983) (lf 1144008871808172062) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449987498068) (lf 1135006070465953844) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 140204310421719) (lf 1071947981182058534) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 30238650327047) (lf 878297596391964716) (lf 1153051260267364422) (lf 30238650327047)) (node (lf 17114325167) (lf 963864889532268588) (lf 17114325167) (lf 17114325167)) (node (lf 942147) (lf 1135024762163740736) (lf 942147) (lf 942147)) (node (lf 141304358953199) (lf 140750776918086) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10846928735012479320070) (lf 100059853537315) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99135754527527676485877828) (lf 6641611587432091074604) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915945) (lf 1071941932593037320) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195173) (lf 7231763262812585050120) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 882786896731209748) (lf 13221666949)) (node (lf 532525) (lf 1135023667417153620) (lf 532525) (lf 532525)) (node (lf 64327135043605) (lf 954858784151830574) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434528969722038816768052) (lf 936833944711200790) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9961448981879698046982) (lf 116561319460894) (lf 936856480001851448) (lf 9961448981879698046982)) (node (lf 1405189058732695604) (lf 954862082686615582) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1827019) (lf 954863182198341686) (lf 1827019) (lf 1827019)) (node (lf 66528440393785) (lf 8255111224) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1237129) (lf 1116999921515298860) (lf 140753058463832) (lf 1237129)) (node (lf 55531042086981) (lf 98967321313332) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990819) (lf 1135024762163740744) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 127551604064344) (lf 3219847) (lf 3219847))) (node (node (lf 8486285992611741450374) (lf 1116992771199623222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162629) (lf 810742497369554988) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 882790748511567884) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3244337) (lf 747672310840082440) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208302727) (lf 3178869) (lf 936831191771381782) (lf 11208302727)) (node (lf 31339638579221) (lf 138551552344160) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 9298077843139431333934) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 137999715598372) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1155209) (lf 107213927809068) (lf 7674737355146901635140) (lf 1155209)) (node (lf 1466523) (lf 6442975262) (lf 1466523) (lf 1466523)) (node (lf 761941) (lf 954863183003811894) (lf 761941) (lf 761941)) (node (lf 1153058410315284712) (lf 1130517868833275972) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 303139) (lf 963877534318641198) (lf 1153056760509939822) (lf 303139)) (node (lf 1630279) (lf 112161460944960) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1135024762163822678) (lf 15638241477) (lf 15638241477)) (node (lf 3260681) (lf 1071984265065775208) (lf 3260681) (lf 3260681))) (node (node (lf 7181033515) (lf 117660831105088) (lf 7181033515) (lf 7181033515)) (node (lf 130306960662733) (lf 94564442964012) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135037413930598572) (lf 738675560569667598) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3522875) (lf 8707754990291166740488) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 7674584201973245181964) (lf 1597573)) (node (lf 846771849111306380) (lf 13087014984) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16040648847) (lf 9298113870836938735660) (lf 16040648847) (lf 16040648847)) (node (lf 909421) (lf 1130493676355878932) (lf 909421) (lf 909421))) (node (node (lf 11342520453) (lf 3473789) (lf 8560226089090658467876) (lf 11342520453)) (node (lf 34638441930791) (lf 139649252048926) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108003719927611542) (lf 9371765743541136310324) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 113039213253971786519461942) (lf 882796796832153638) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 10182981059645083369476) (lf 11275624544) (lf 1153055658179723332) (lf 10182981059645083369476)) (node (lf 4362592311) (lf 138546787385374) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348688) (lf 963882476215304256) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224653533) (lf 108859906261062) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125905424130181) (lf 918841538447507508) (lf 125905424130181) (lf 125905424130181)) (node (lf 48933166964745) (lf 963886879764824148) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 891787501265010696) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 1130538762373087342) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3342681) (lf 1153012773601722382) (lf 4630618117)) (node (lf 61026049777679) (lf 1117004865827602499) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 9297969756748374245422) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 1130537656821645332) (lf 2007157) (lf 2007157))) (node (node (lf 9887797121270128132100) (lf 107214061027358) (lf 8560172046994641551398) (lf 9887797121270128132100)) (node (lf 855784546461073558) (lf 95662343831582) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761939) (lf 954862083492184116) (lf 761939) (lf 761939)) (node (lf 140204310323383) (lf 1130538757541249062) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10256777044239291965458) (lf 94568939257900) (lf 1062963868517204048) (lf 10256777044239291965458)) (node (lf 1441187619047702584) (lf 1144008874627416108) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 139646433230912) (lf 1925349) (lf 1925349)) (node (lf 9445881521099733975230) (lf 1044949473161969744) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100617059377319) (lf 100060390514742) (lf 100617059377319) (lf 100617059377319)) (node (lf 7181279307) (lf 7527055302971760164908) (lf 7181279307) (lf 7181279307)) (node (lf 128108541542568) (lf 1130537656016338952) (lf 128108541542568) (lf 128108541542568)) (node (lf 3326245) (lf 1153002877594271752) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3342691) (lf 140747421188116) (lf 1006706695)) (node (lf 3557187603) (lf 117660831187030) (lf 3557187603) (lf 3557187603)) (node (lf 134704470319301) (lf 1135002771931004974) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641320661) (lf 1044920335768289302) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1171595) (lf 13087014942) (lf 936857579513495608) (lf 1171595)) (node (lf 417835) (lf 1144013269854748702) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 1135007169977516086) (lf 2056403) (lf 2056403)) (node (lf 66528306077785) (lf 138004547862584) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1269899) (lf 1144008871808360492) (lf 140753461166168) (lf 1269899)) (node (lf 97926090784102505085681668) (lf 1116991674909655092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 7896161338824648720460) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 138004547862616) (lf 3293443) (lf 3293443))) (node (node (lf 128104447402149) (lf 1144021519950659638) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551661581) (lf 819749695013699628) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389501005) (lf 85221547114508) (lf 8389501005) (lf 8389501005)) (node (lf 3424565) (lf 74772696727560) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3342709) (lf 1153051257046138902) (lf 13355835527)) (node (lf 64325255864357) (lf 1144050653250650179) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106488855) (lf 9150539919346505515054) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298276040563618513076) (lf 1130512369127571492) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 114358739894408) (lf 98967322124340) (lf 9002902928456405270596) (lf 114358739894408)) (node (lf 2056347) (lf 112155286896670) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 9150548930943806783542) (lf 14832804045) (lf 14832804045)) (node (lf 140754200477928) (lf 1044942876092203076) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1351843) (lf 107214061436974) (lf 1351843) (lf 1351843)) (node (lf 12027664485213765386246) (lf 136350717116480) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15906676901) (lf 1144052852273938528) (lf 15906676901) (lf 15906676901)) (node (lf 3195149) (lf 1108013062084804712) (lf 3195149) (lf 3195149))) (node (node (lf 15772000427) (lf 13087014976) (lf 15772000427) (lf 15772000427)) (node (lf 130305886822541) (lf 918828887084433452) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 891797947900542990) (lf 1957999) (lf 1957999)) (node (lf 3440961) (lf 936823495189987336) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 1071931485487562760) (lf 155653)) (node (lf 3020251149) (lf 138546787147840) (lf 3020251149) (lf 3020251149)) (node (lf 8707854107422429315212) (lf 1135001672419442732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324271) (lf 1044920335231418382) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1122313) (lf 3309943) (lf 1153012775078117412) (lf 1122313)) (node (lf 93091568025198314593337364) (lf 95668786282526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 9298122879135705120814) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 1044925283906158628) (lf 2023543) (lf 2023543))) (node (node (lf 10109185075051545919507) (lf 11274813475) (lf 9002947964452679057476) (lf 10109185075051545919507)) (node (lf 8389140541) (lf 139646433034270) (lf 8389140541) (lf 8389140541)) (node (lf 8523620447) (lf 1144014369366736950) (lf 8523620447) (lf 8523620447)) (node (lf 2072827) (lf 1130534361507938372) (lf 2072827) (lf 2072827))) (node (node (lf 55528894275589) (lf 1135002771930857507) (lf 55528894275589) (lf 55528894275589)) (node (lf 14430036103) (lf 117659019165768) (lf 14430036103) (lf 14430036103)) (node (lf 7449944167) (lf 698139315229851656) (lf 7449944167) (lf 7449944167)) (node (lf 3293455) (lf 1071986464089030764) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597579) (lf 3490125) (lf 8707745985290935238668) (lf 1597579)) (node (lf 1062952877763625100) (lf 138551552344136) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1071978771065159822) (lf 9371909854331165917228) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 893033) (lf 1130511268542185492) (lf 893033) (lf 893033))) (node (node (lf 2885787659) (lf 3408255) (lf 1153035864822644772) (lf 2885787659)) (node (lf 65424633258007) (lf 94562832187422) (lf 65424633258007) (lf 65424633258007)) (node (lf 66526426882133) (lf 98962489475124) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775538359) (lf 1130517866820010022) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14295408773) (lf 138549740724348) (lf 1153035867104346182) (lf 14295408773)) (node (lf 4228309023) (lf 783720904437121068) (lf 4228309023) (lf 4228309023)) (node (lf 827459) (lf 963886874261880896) (lf 827459) (lf 827459)) (node (lf 9445872513899808129212) (lf 1130533262130511942) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8412526040113757855906) (lf 107214464090164) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333745221) (lf 1144031964371599446) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 74775045799944) (lf 16040911015) (lf 16040911015)) (node (lf 3522845) (lf 140754334679156) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 936826793724870670) (lf 10000343173)) (node (lf 1071952929991475342) (lf 963886874261880899) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 7896026214343152943150) (lf 16309182611) (lf 16309182611)) (node (lf 66528306044981) (lf 747682760361295894) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13758472325) (lf 107214597963806) (lf 1153035864956862502) (lf 13758472325)) (node (lf 35737953558581) (lf 1116988373152940062) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765696389844770111562) (lf 1116991671688233012) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9372063017957968232630) (lf 138001863180344) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12282159239) (lf 954857684640038947) (lf 8781695128555888640080) (lf 12282159239)) (node (lf 680003) (lf 918829992770109486) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 963882476215304264) (lf 1990887) (lf 1990887)) (node (lf 141304291885304) (lf 1130534362313244752) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 127004935774343) (lf 963870381587324982) (lf 127004935774343) (lf 127004935774343)) (node (lf 13758980235) (lf 9297942734051098345516) (lf 13758980235) (lf 13758980235)) (node (lf 7315742795) (lf 140754333794312) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 1153003977105915912) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3309929) (lf 7305658333195195957270) (lf 2617368583)) (node (lf 12148170899) (lf 1144031961552699459) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 1116988373153153070) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028069) (lf 1130534358420930582) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222791) (lf 138551552344094) (lf 140751447654456) (lf 11745222791)) (node (lf 1548443) (lf 1116992771199516702) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 100062001168438) (lf 1810525) (lf 1810525)) (node (lf 13872496543863466033208) (lf 138005219033144) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1279072875734794252) (lf 95668450951214) (lf 1153055660595642472) (lf 1279072875734794252)) (node (lf 117111747289221) (lf 918834390816620598) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 1135019264605683788) (lf 7315693605) (lf 7315693605)) (node (lf 3482023) (lf 138005084799064) (lf 3482023) (lf 3482023))) (node (node (lf 1044928033423917192) (lf 112161125400640) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114897932) (lf 9150404810258172526636) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639725) (lf 1130534357749841932) (lf 139104127639725) (lf 139104127639725)) (node (lf 3211577) (lf 882780299661443080) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 548871) (lf 3162439) (lf 9076861008551869251592) (lf 548871)) (node (lf 7315234829) (lf 139646432993344) (lf 7315234829) (lf 7315234829)) (node (lf 16040730823) (lf 918828888426643500) (lf 16040730823) (lf 16040730823)) (node (lf 17114718439) (lf 1130534357884059662) (lf 17114718439) (lf 17114718439))) (node (node (lf 1188989884648439812) (lf 3506553) (lf 7674728330355460833316) (lf 1188989884648439812)) (node (lf 1098981675319574676) (lf 11274879006) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116164807) (lf 1144009971320225838) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440279095) (lf 1098968479434702884) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 7748434236364146507923) (lf 112161460944931) (lf 1098986069003272260) (lf 7748434236364146507923)) (node (lf 499757) (lf 116554675683358) (lf 499757) (lf 499757)) (node (lf 8523603999) (lf 116553870278720) (lf 8523603999) (lf 8523603999)) (node (lf 2072701) (lf 1130538759554515012) (lf 2072701) (lf 2072701))) (node (node (lf 10773348927598900822020) (lf 819754092724666420) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166964805) (lf 139649252048968) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 747682759421771784) (lf 7986864231) (lf 7986864231)) (node (lf 3277077) (lf 1108015261108060268) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1089541) (lf 3539285) (lf 8781695091172493295628) (lf 1089541)) (node (lf 7449468971) (lf 954875284275494988) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 9298276000423524368428) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986913395) (lf 85222083985428) (lf 7986913395) (lf 7986913395))) (node (node (lf 7453250302387237781643) (lf 107214463729699) (lf 1153051257985663012) (lf 7453250302387237781643)) (node (lf 93696104730989123407855638) (lf 94564442800158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332425) (lf 918833285130944564) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775440087) (lf 1130531060959739942) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1237015) (lf 139649252048963) (lf 1107994367903858758) (lf 1237015)) (node (lf 8523341855) (lf 94569274867756) (lf 8523341855) (lf 8523341855)) (node (lf 843811) (lf 1144030862041055296) (lf 843811) (lf 843811)) (node (lf 14093884496544902398014) (lf 1107994370387132486) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1368103) (lf 1135014320561684532) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 1135043456814514296) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 1130531058946473992) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 7231754255613330292744) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 1153051256509267982) (lf 11074117765)) (node (lf 4362461229) (lf 1117009263874179139) (lf 4362461229) (lf 4362461229)) (node (lf 64327403610181) (lf 9371765740242601426990) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434676557187077582389332) (lf 1130511268676403222) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1171471) (lf 13086818334) (lf 1153051258119880742) (lf 1171471)) (node (lf 1405158271937331252) (lf 98960341893150) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 2056413) (lf 9372080995515052818484) (lf 2056413) (lf 2056413)) (node (lf 2039929) (lf 114359611818040) (lf 2039929) (lf 2039929))) (node (node (lf 963870385950048390) (lf 107213927219244) (lf 1153052360450097232) (lf 963870385950048390)) (node (lf 1728707) (lf 1116988376374771758) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1117009263874179144) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 140751448268880) (lf 3162371) (lf 3162371))) (node (node (lf 127005875298439) (lf 100062001127478) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928820162635) (lf 7527082324569524437036) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040960235) (lf 747682759690207244) (lf 16040960235) (lf 16040960235)) (node (lf 3244331) (lf 738665111585325064) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 1153029266813255702) (lf 4765048839)) (node (lf 16308920467) (lf 136352529055840) (lf 16308920467) (lf 16308920467)) (node (lf 1098995421161226388) (lf 7896125293534955274286) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641205941) (lf 140754333909014) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1171593) (lf 94569274638371) (lf 140753326932024) (lf 1171593)) (node (lf 1564827) (lf 112155286831134) (lf 1564827) (lf 1564827)) (node (lf 794717) (lf 7822338321638029361206) (lf 794717) (lf 794717)) (node (lf 136905775554793) (lf 891820488761327684) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1288081174635470870) (lf 918829992434565166) (lf 9076897092324469669996) (lf 1288081174635470870)) (node (lf 1026932878448541828) (lf 1135007172930797622) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076773038304034852) (lf 1144030862041153620) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3178761) (lf 17181925464) (lf 3178761) (lf 3178761))) (node (node (lf 1400875) (lf 116561319460928) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 918828887084367916) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307497500845) (lf 140747891376140) (lf 130307497500845) (lf 130307497500845)) (node (lf 3391803) (lf 7674737322161552801800) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 1152999579327774732) (lf 77978150488493595035746308)) (node (lf 130304812884133) (lf 116561319460936) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040681671) (lf 7896161321232462676012) (lf 16040681671) (lf 16040681671)) (node (lf 1144045712696983726) (lf 140754333843470) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11342520455) (lf 3391869) (lf 891802892078989348) (lf 11342520455)) (node (lf 1499191) (lf 11275075614) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 819754093060210740) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975031351) (lf 140748495478820) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3556941829) (lf 116561320149076) (lf 9076861041537218084932) (lf 3556941829)) (node (lf 16980091061) (lf 1135024762163740702) (lf 16980091061) (lf 16980091061)) (node (lf 12986944728738600517712) (lf 138546787188800) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224719085) (lf 936857584546742342) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125905692598437) (lf 98966985834548) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874311) (lf 1117004869049188428) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 882790748243132424) (lf 7986798631) (lf 7986798631)) (node (lf 3277079) (lf 140754334613612) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630585349) (lf 3178841) (lf 1153003977508569102) (lf 4630585349)) (node (lf 25841409253391) (lf 112161125564492) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712333) (lf 7527082325669036064814) (lf 1712333) (lf 1712333)) (node (lf 16577880243) (lf 1062934734143586324) (lf 16577880243) (lf 16577880243))) (node (node (lf 3020005381) (lf 13087604766) (lf 7305793449980110340134) (lf 3020005381)) (node (lf 105015642742935) (lf 810743593928343582) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691900403601495457864) (lf 1144013269854912564) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 140204310421687) (lf 1130534359494672422) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47830836371463) (lf 810742494416699427) (lf 1153052359779008582) (lf 47830836371463)) (node (lf 139650796011694) (lf 94569275064364) (lf 139650796011694) (lf 139650796011694)) (node (lf 548899) (lf 1144031961552699456) (lf 548899) (lf 548899)) (node (lf 141304358887647) (lf 140754334302278) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10847144912193109418018) (lf 100060054945846) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99135754527523827993837576) (lf 6715398563727063498796) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835899561) (lf 1130534357481406472) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227941) (lf 8559928836122088685576) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 891794095985967124) (lf 13221798021)) (node (lf 167130062766124) (lf 1144030862041055299) (lf 167130062766124) (lf 167130062766124)) (node (lf 102762974726248130400632900) (lf 963865983540789294) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 112434676543674628493180980) (lf 1130517865746268182) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1215988393071165446) (lf 117653516083230) (lf 107758045659192) (lf 1215988393071165446)) (node (lf 499763) (lf 98962489376798) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 963870381587300406) (lf 2056415) (lf 2056415)) (node (lf 66528440295513) (lf 16845045816) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1220745) (lf 1135001672419213347) (lf 1099008059235991640) (lf 1220745)) (node (lf 46734412128261) (lf 98967321378868) (lf 46734412128261) (lf 46734412128261)) (node (lf 8929278100447367282850) (lf 136347495694408) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 138004279394392) (lf 3227907) (lf 3227907))) (node (node (lf 8486322021408760414342) (lf 1116999922186387510) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 9150395803058917769260) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 891797947766325260) (lf 1941613) (lf 1941613)) (node (lf 3309873) (lf 1153012773199069192) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13355786375) (lf 3195253) (lf 1153035863883120662) (lf 13355786375)) (node (lf 64325255864371) (lf 139646433230915) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587207) (lf 9371864819434403758126) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664330421) (lf 882795697320525860) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14026907785) (lf 95668786282531) (lf 891820484265033796) (lf 14026907785)) (node (lf 2056371) (lf 136347495432222) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 9298113876334496874550) (lf 8389369933) (lf 8389369933)) (node (lf 1153058410315284712) (lf 107762542116932) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 319523) (lf 95663954444323) (lf 319523) (lf 319523)) (node (lf 56630687899719) (lf 116559507521600) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241445) (lf 1144031961552781398) (lf 15638241445) (lf 15638241445)) (node (lf 3293449) (lf 1130534363923857512) (lf 3293449) (lf 3293449))) (node (node (lf 90068884478223274941366282) (lf 6442975267) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323533) (lf 1116987273641459756) (lf 130306155323533) (lf 130306155323533)) (node (lf 1067481769849749676) (lf 747682759824424974) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3350935) (lf 9002902895471056437256) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 1153011673955860492) (lf 1335431)) (node (lf 1062952877763674276) (lf 136350381572168) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040845455) (lf 9371900847131911159852) (lf 16040845455) (lf 16040845455)) (node (lf 7449944145) (lf 747682760227078164) (lf 7449944145) (lf 7449944145))) (node (node (lf 11342520453) (lf 3506557) (lf 8707800041680603316260) (lf 11342520453)) (node (lf 31339772698647) (lf 783720896249823262) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553853078) (lf 98960878862388) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113038991888536552793096246) (lf 1130511269750145062) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12147925139) (lf 11275075651) (lf 936857580050448454) (lf 12147925139)) (node (lf 4362592303) (lf 139646433230878) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457315920) (lf 112156629106752) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 139104664527069) (lf 138001997561926) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99517413499013) (lf 954862082686738484) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 1135023665605214292) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 1130512367248523272) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 140753461534830) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 140747018272782) (lf 2483200005)) (node (lf 131403384971431) (lf 1135019264605519939) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309199059) (lf 819750793988456494) (lf 16309199059) (lf 16309199059)) (node (lf 66528306159669) (lf 1130538756333289492) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11610988683) (lf 98959536447518) (lf 1153029267886997542) (lf 11610988683)) (node (lf 1107989974220161190) (lf 918829986595848222) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 9150539922645040398388) (lf 761931) (lf 761931)) (node (lf 140204310192311) (lf 140748629696550) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10256777044238822162438) (lf 94568939323436) (lf 1098992666073038928) (lf 10256777044238822162438)) (node (lf 1597507) (lf 810743601713020974) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 1135043453861691456) (lf 1990885) (lf 1990885)) (node (lf 9445881521099197104318) (lf 1130531063778312272) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 96218610196615) (lf 107214598111286) (lf 96218610196615) (lf 96218610196615)) (node (lf 5167996939) (lf 7822203208151649861676) (lf 5167996939) (lf 5167996939)) (node (lf 1117020816129425576) (lf 1107970729612066824) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162407) (lf 6124994647185017716744) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543577607) (lf 3457381) (lf 9076861015148939018260) (lf 1543577607)) (node (lf 7717953587) (lf 1117010363385823299) (lf 7717953587) (lf 7717953587)) (node (lf 117112149942421) (lf 1144009971319963694) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641320629) (lf 1130531059885998102) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745222791) (lf 136347495456798) (lf 108857557303352) (lf 11745222791)) (node (lf 11585104751533025017898) (lf 100059853537310) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1728667) (lf 1144014369366474806) (lf 1728667) (lf 1728667)) (node (lf 66528306077753) (lf 130852286480440) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 156134677839884) (lf 819750800632234030) (lf 140753863868504) (lf 156134677839884)) (node (lf 97926681079912863791333380) (lf 1135006073419169844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 9298113888429124780108) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 130852286480472) (lf 3326211) (lf 3326211))) (node (node (lf 128104447402121) (lf 4832362531) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947140) (lf 7527091331768779194412) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389500973) (lf 1044920335097200652) (lf 8389500973) (lf 8389500973)) (node (lf 3359031) (lf 1044909887320424456) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3162487) (lf 1153052356557783062) (lf 11208417415)) (node (lf 64325255864341) (lf 1144050657881211000) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254295) (lf 9298113871936450363438) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298276040563618382004) (lf 936838892849070116) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1204243) (lf 98967321337908) (lf 9076689904751377694788) (lf 1204243)) (node (lf 9224227824150015983770) (lf 116553870278686) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 9298122883533751631926) (lf 16980353237) (lf 16980353237)) (node (lf 140754200461544) (lf 1130531062973005892) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1368227) (lf 1116988373152940067) (lf 1368227) (lf 1368227)) (node (lf 12027736542807803314182) (lf 138549740404800) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547845) (lf 17181139067) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 1130538761970434152) (lf 3244301) (lf 3244301))) (node (node (lf 11745452171) (lf 136347495432227) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 954857684640268332) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735147) (lf 1130512367651176462) (lf 8523735147) (lf 8523735147)) (node (lf 3506497) (lf 8560226073697495678984) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 1098953083654438920) (lf 548869)) (node (lf 59926403964941) (lf 138551552344128) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898083468) (lf 1144008871808401452) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718443) (lf 1130531059349127182) (lf 17114718443) (lf 17114718443))) (node (node (lf 145136138895364) (lf 3342711) (lf 936838887815708708) (lf 145136138895364)) (node (lf 134702322458773) (lf 98967321215006) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 9371909855430677545006) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69827109511283) (lf 1130531060825522212) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10134659219) (lf 11275624512) (lf 9076734940747651481668) (lf 10134659219)) (node (lf 4094074925) (lf 954875276826345502) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 9372062982216054931510) (lf 6510338079) (lf 6510338079)) (node (lf 2089211) (lf 1098986071620747332) (lf 2089211) (lf 2089211))) (node (node (lf 10773132750418740527108) (lf 1135002774548742190) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503777927) (lf 11275075656) (lf 15503777927) (lf 15503777927)) (node (lf 7986815079) (lf 698140414741495816) (lf 7986815079) (lf 7986815079)) (node (lf 3424531) (lf 1130534364192292972) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1335443) (lf 3539277) (lf 1153030365653811212) (lf 1335443)) (node (lf 1433647) (lf 139646433034307) (lf 1433647) (lf 1433647)) (node (lf 1071978771065127054) (lf 1116987273641721900) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 893009) (lf 891797948303196180) (lf 893009) (lf 893009))) (node (node (lf 2885804043) (lf 3441023) (lf 1062939679261392932) (lf 2885804043)) (node (lf 65424633159703) (lf 918828887084204062) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 1116991671687970868) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204444672231) (lf 91269867700262) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14295670933) (lf 138549740404803) (lf 1044943972181147718) (lf 14295670933)) (node (lf 8523341879) (lf 810742502201393196) (lf 8523341879) (lf 8523341879)) (node (lf 827427) (lf 116554675683392) (lf 827427) (lf 827427)) (node (lf 9335178535360133824700) (lf 1071965573368102982) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412490009117514285188) (lf 1116991674574110772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166948361) (lf 136350717116512) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 137997836812296) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 140753998405750) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 1153035863346249742) (lf 11074084997)) (node (lf 1071961176664260750) (lf 963886881576763476) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 819750796135940142) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 1130494776001740822) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13758734477) (lf 4496818206) (lf 1107976775717814310) (lf 13758734477)) (node (lf 66524279136309) (lf 1135002771930857502) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827037) (lf 1135006070466150452) (lf 1827037) (lf 1827037)) (node (lf 9150697582724241866934) (lf 108862053597240) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 963877534184423468) (lf 8781713142954398154832) (lf 14429642887)) (node (lf 1614019) (lf 954858789789138990) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1117004865827602504) (lf 1892547) (lf 1892547)) (node (lf 17249059068) (lf 1098992668690514000) (lf 17249059068) (lf 17249059068))) (node (node (lf 100617059360903) (lf 963877534855512118) (lf 100617059360903) (lf 100617059360903)) (node (lf 1925323) (lf 9371729710346070769708) (lf 1925323) (lf 1925323)) (node (lf 7449960523) (lf 698136016963354636) (lf 7449960523) (lf 7449960523)) (node (lf 3326247) (lf 7231862342004387381256) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 3342697) (lf 140747555143702) (lf 4764852231)) (node (lf 16308936883) (lf 1144031966183538774) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364932) (lf 1135002771931070510) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028053) (lf 1130537656955863062) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9597722761) (lf 139648916504606) (lf 129749620555832) (lf 9597722761)) (node (lf 2056381) (lf 1135007169977434142) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 1116992771199664182) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543862660726840) (lf 17181139000) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 52228882882575) (lf 95662344003630) (lf 1153056760107286632) (lf 52228882882575)) (node (lf 125907840311429) (lf 963870387090407478) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564549) (lf 1144026463994642508) (lf 7852564549) (lf 7852564549)) (node (lf 3514795) (lf 138005219033176) (lf 3514795) (lf 3514795))) (node (node (lf 1044928033423917192) (lf 112155286855744) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724082885) (lf 9297978762848117375020) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 1098963530625744908) (lf 130307900154029) (lf 130307900154029)) (node (lf 3277113) (lf 8560172030501967134728) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 1153051256106614792) (lf 155659)) (node (lf 59926403915789) (lf 112155286896675) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027382927) (lf 9150503889449974857772) (lf 14027382927) (lf 14027382927)) (node (lf 140203773452463) (lf 1098963530759962638) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 145140366778374) (lf 3187075) (lf 882795692824231972) (lf 145140366778374)) (node (lf 1098977826827436180) (lf 112161460944926) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 9298276001523035996206) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440148023) (lf 1098968477287219236) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1220629) (lf 112161461657676) (lf 1107993268392230980) (lf 1220629)) (node (lf 8389107757) (lf 1135023662652096542) (lf 8389107757) (lf 8389107757)) (node (lf 1827031) (lf 117653516124224) (lf 1827031) (lf 1827031)) (node (lf 14020088513050675216444) (lf 140750642962500) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88255274414894044026257412) (lf 98960341893155) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259987013) (lf 954875282463555660) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 1130494775062216712) (lf 7449927751) (lf 7449927751)) (node (lf 3326229) (lf 1108015258960576620) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3359063) (lf 9076861010750892507148) (lf 872488965)) (node (lf 3154436111) (lf 963882476215304259) (lf 3154436111) (lf 3154436111)) (node (lf 5436448841) (lf 9372062976718496792620) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 137998642118676) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 116561319460899) (lf 1153052357497307172) (lf 1155085)) (node (lf 93696104730988573316399126) (lf 1116987273641295902) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769429) (lf 963869282075738164) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775440055) (lf 1062940781927301158) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 30238650327059) (lf 783720896249823267) (lf 140750776631366) (lf 30238650327059)) (node (lf 12819292335) (lf 918828893258481708) (lf 12819292335) (lf 12819292335)) (node (lf 942187) (lf 117654187327552) (lf 942187) (lf 942187)) (node (lf 14093884496544365527102) (lf 1130538759688732742) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 30239724199943) (lf 1144013269854748707) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874249) (lf 1144050656069271672) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121032777) (lf 1062934733338279944) (lf 8121032777) (lf 8121032777)) (node (lf 3522847) (lf 7305541231908302716936) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 7674584206371291693076) (lf 13221601413)) (node (lf 385069) (lf 1117009268907638868) (lf 385069) (lf 385069)) (node (lf 48933972254741) (lf 95662343979054) (lf 48933972254741) (lf 48933972254741)) (node (lf 112434676557187077582389300) (lf 891797948437413910) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 25840603750411) (lf 112155286855710) (lf 1153052357631524902) (lf 25840603750411)) (node (lf 1405189058262908980) (lf 98960878764062) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1810587) (lf 100060390490166) (lf 1810587) (lf 1810587)) (node (lf 66528440393833) (lf 138002668585016) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1237141) (lf 1116987273641295907) (lf 1153055658985029712) (lf 1237141)) (node (lf 1613893) (lf 1135002774884286510) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1135023662652096584) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 140754334384208) (lf 3187075) (lf 3187075))) (node (node (lf 6715398561535624495238) (lf 107214598307894) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 42336231399437) (lf 7822230229749414133804) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 85221546852364) (lf 15906726091) (lf 15906726091)) (node (lf 3309867) (lf 1153011673687425032) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 8560181045397803286550) (lf 9597689991)) (node (lf 8929043885775664726162) (lf 138549404860512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 918829987938271278) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641074869) (lf 747687708499165220) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14026924169) (lf 94569275613228) (lf 140753461166136) (lf 14026924169)) (node (lf 2056383) (lf 116553870213150) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 918834385984782390) (lf 6241820749) (lf 6241820749)) (node (lf 141303956300009) (lf 1130512371275055172) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1288081174635470862) (lf 918841538044854318) (lf 1153055660864077932) (lf 1288081174635470862)) (node (lf 1026937276495052932) (lf 1144014372185554998) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906709733) (lf 9372081013107238862932) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 1062977065811017832) (lf 3211529) (lf 3211529))) (node (node (lf 3154485291) (lf 117653516058659) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323589) (lf 954857684640202796) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 140754333827084) (lf 139104127393965) (lf 139104127393965)) (node (lf 3440955) (lf 891787498916200456) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1153002877862707212) (lf 1106053)) (node (lf 130303739076749) (lf 117653516124227) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040681615) (lf 954857685445673004) (lf 16040681615) (lf 16040681615)) (node (lf 7449976937) (lf 1130485979774369812) (lf 7449976937) (lf 7449976937))) (node (node (lf 11342520455) (lf 3416479) (lf 1153030367264423972) (lf 11342520455)) (node (lf 31339772796967) (lf 136350717116446) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 819754094670823476) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113039213253971786519593046) (lf 140754334023716) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 5704425477) (lf 117660831776854) (lf 1153051260133146692) (lf 5704425477)) (node (lf 16980091053) (lf 1144031961552699422) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 139646433034304) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224719069) (lf 1130517868967493702) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 99517145063557) (lf 98960878886964) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120453641) (lf 1135019267558703180) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 1130511267736879112) (lf 6912794663) (lf 6912794663)) (node (lf 3293463) (lf 1099009161364930670) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409392645) (lf 3211609) (lf 6125057700878335901710) (lf 1409392645)) (node (lf 61026049810471) (lf 112156629106755) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 7822230230848925761582) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 1071941933398343700) (lf 16309182643) (lf 16309182643))) (node (node (lf 5167489029) (lf 107213926793246) (lf 7674728331454972461094) (lf 5167489029)) (node (lf 135802505322663) (lf 819750793317302302) (lf 135802505322663) (lf 135802505322663)) (node (lf 12691900407449987498056) (lf 7822338320538517733428) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 135805995245751) (lf 1098969578946330662) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47832447049751) (lf 819749693805658147) (lf 1153055658313941062) (lf 47832447049751)) (node (lf 4362592313) (lf 1116987276863143980) (lf 4362592313) (lf 4362592313)) (node (lf 106994141370981130044981282) (lf 136347495694400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099734106334) (lf 114359611883600) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10847144907794593103878) (lf 100060390408227) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99135754527527676485861384) (lf 783720897457799212) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136355080093924) (lf 1098963530357309448) (lf 136355080093924) (lf 136355080093924)) (node (lf 3260709) (lf 1152999579059339272) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7231862348606289805445) (lf 3195235) (lf 1153030366190682132) (lf 7231862348606289805445)) (node (lf 1466419) (lf 1144030866671910996) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 95663954591790) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 112434676557187076642734132) (lf 85222218203158) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1215997189164187654) (lf 117660831105054) (lf 1044942872669356088) (lf 1215997189164187654)) (node (lf 1007677) (lf 1116991671687872542) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 100062001102902) (lf 1826971) (lf 1826971)) (node (lf 66528440295481) (lf 138004279394360) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10067542152) (lf 1135014320024813612) (lf 1108015258624950360) (lf 10067542152)) (node (lf 55530505150469) (lf 918833291304992820) (lf 55530505150469) (lf 55530505150469)) (node (lf 1876069) (lf 1135043453861691464) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 129752774836312) (lf 3260675) (lf 3260675))) (node (node (lf 8486322024707295297670) (lf 1135007169977540662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 9297969755648862617644) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389501035) (lf 1130512367516958732) (lf 8389501035) (lf 8389501035)) (node (lf 3195187) (lf 882780298319167496) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134610055) (lf 3228021) (lf 140747555405846) (lf 10134610055)) (node (lf 64324987412501) (lf 139651063988320) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587159) (lf 7896161322331974303790) (lf 48934106587159) (lf 48934106587159)) (node (lf 134705544077493) (lf 1130511269615927332) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1712269) (lf 95668787241006) (lf 8560181070686570725444) (lf 1712269)) (node (lf 1400987) (lf 138546787123230) (lf 1400987) (lf 1400987)) (node (lf 761933) (lf 9371900852629469298742) (lf 761933) (lf 761933)) (node (lf 140754200477940) (lf 107760394633284) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 352291) (lf 95668451147822) (lf 352291) (lf 352291)) (node (lf 47833655336967) (lf 117659019165760) (lf 47833655336967) (lf 47833655336967)) (node (lf 16443613413) (lf 1135043453861691488) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 1099005862830047336) (lf 3326217) (lf 3326217))) (node (node (lf 11745468587) (lf 10939531328) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629957) (lf 1135001672419377196) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930401964) (lf 137998239203342) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3375425) (lf 9076689871766028861448) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597575) (lf 3375437) (lf 1153012773467504652) (lf 1597575)) (node (lf 1062944631225090188) (lf 136347495497795) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071978771065159878) (lf 963864884700430380) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 909417) (lf 1130494775867523092) (lf 909417) (lf 909417))) (node (node (lf 1384585) (lf 3539325) (lf 8781587017975575740452) (lf 1384585)) (node (lf 65424767508519) (lf 810742494416699422) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 918833285130879028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113039213253971785714155574) (lf 891803996086911014) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 14295408787) (lf 13087604832) (lf 8560226107782356140102) (lf 14295408787)) (node (lf 4362592287) (lf 1135043453861691422) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401323098192) (lf 1117004865827602496) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445872513900345131228) (lf 1044943975603830854) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125906229502117) (lf 963869282075697204) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852101) (lf 1144030864859971668) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 936833943771676680) (lf 15638257831) (lf 15638257831)) (node (lf 3440925) (lf 140754334629998) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 882783598196326414) (lf 4630683653)) (node (lf 131403384938639) (lf 1135019269370642508) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 819750794525327406) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415221) (lf 140747891441684) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13758472331) (lf 98960543219742) (lf 891803991590617126) (lf 13758472331)) (node (lf 1107989974220161174) (lf 954858784151683102) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778323) (lf 9371900851529957670964) (lf 778323) (lf 778323)) (node (lf 135805189939383) (lf 140748629434406) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10256777044239291965446) (lf 107213927022636) (lf 1107999865461997648) (lf 10256777044239291965446)) (node (lf 565315) (lf 819750800967778350) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1144050653250650176) (lf 1876163) (lf 1876163)) (node (lf 9408965512754617893054) (lf 1062963871671484496) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127005338443943) (lf 918841538581725238) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175328511995280900106) (lf 7895990184446622285868) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 136355080093864) (lf 1130538755527983112) (lf 136355080093864) (lf 136355080093864)) (node (lf 3211559) (lf 7305586267904576503816) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 1153055654958497812) (lf 2617319431)) (node (lf 3691405331) (lf 1117010368419266646) (lf 3691405331) (lf 3691405331)) (node (lf 134705007206597) (lf 918829986596061230) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 1062934734277804054) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1171591) (lf 136352529055774) (lf 1044943972181000248) (lf 1171591)) (node (lf 1564861) (lf 100060390408222) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 918834384642572342) (lf 2056395) (lf 2056395)) (node (lf 66528305946681) (lf 138004682096696) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 156136825323532) (lf 95661806960675) (lf 140753998102616) (lf 156136825323532)) (node (lf 97926681115941660810297348) (lf 1144013272673927220) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 9371900864724097204300) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 130850138996824) (lf 3350935) (lf 3350935))) (node (node (lf 128104447385737) (lf 4832387136) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344237589254090412032012) (lf 7822239236948668891180) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315497005) (lf 1130531059214909452) (lf 7315497005) (lf 7315497005)) (node (lf 3408183) (lf 140746615619592) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3211639) (lf 1153055655092715542) (lf 13355901063)) (node (lf 64324987297813) (lf 1144052852273938467) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 9371900848231422787630) (lf 65426781003847) (lf 65426781003847)) (node (lf 9150688575524852891828) (lf 936838890701586468) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1543675923) (lf 100066832859171) (lf 1153030369411907652) (lf 1543675923)) (node (lf 1548349) (lf 117653516124190) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 9371909859828724056118) (lf 16980353229) (lf 16980353229)) (node (lf 1024123) (lf 1062957274601717828) (lf 1024123) (lf 1024123))) (node (node (lf 1400995) (lf 1116988376039227438) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 139649252048960) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 698134917183275016) (lf 16443547813) (lf 16443547813)) (node (lf 3162383) (lf 140753058881640) (lf 3162383) (lf 3162383))) (node (node (lf 15772016811) (lf 136347495456832) (lf 15772016811) (lf 15772016811)) (node (lf 8117504253868195217548) (lf 963864884029227052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960495) (lf 936833944174329870) (lf 7449960495) (lf 7449960495)) (node (lf 3522881) (lf 1153035862943596552) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p41305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134c1fe52e38b421ccc94592e18a96185296fc5b125bb49dc926885ea5b7053c82752d9846206da96bc5f30a9619e296ac33f0ace11341af52d38eee1fd440b9276a5a30d041bd449d8692496224dc49b09a21272965d2cb259f014c0ab52cd8a0a0c8491352cb8692143c7e590a32132126436c843b06de15f42b9909b0df20ec40f58b88a457055404085ab06920e24850904f02a6143c239804921464184843922b213615cc1b792c788761262915c5870d9e03fc31682a10d3a221c3fa8799027a018c0709038907342641a480750b560e24239817d0b5a1b8496384b5106e20e441a889110d6223c43a88630f22187c84f841b0c1640e40aa904f2456418403180ff027a0a8485192c92142156c13e86530a5216c2964c62f0afa1552963c09d0692111c1b7857d21421144962c155209d4b0e227835ea3130d1c8c452b5854e4ad2960c033005e406a95fc593090a0dfa95ed2a300c2219404692bb908a1dd2161c5a700ea0e22160c2c105d20b0a95cc43b08d94ade03180a30029490e0b99242a56b05d495852b38f821e0e4408782a563162c03481b8a55f05d407f829d037204f43e192ad90d61e52149c19702520a3e14982e1051d4aae3808505065a1cb4954d17d02d9475e04091d6a3c70ccc8f152a78ae616da952c4cd098e0cc439d46838d561d6233ec3c1084117e6341853d0cf917de2fc853b0bed4a8e2c485b0a54316040d5529f88ba138a94ec32f05754a6e29c853b0c294a662bc83fb0bf14a5e3fa8866a52b15e48de418b82e600e4107818a8d9318bc33f46c58d8a1514364529382fa4a462d481d6a51f22ac3f9c2dd10021fca946c2ad114e1f8644587e0a517168439986c2a5131b0c36082b9092d4a1e21e8638a50b224443a528382fe07e401552818e66185293fd27724fb4974047526180c2498293dc29f037149e62cb927786820df293ac05308d519561a0806d06fd063e2b4818f0caa49ce3db887990d621e2938c26305f949be17282f7043549b60be85a50aa949ae0dc92698ffe1db2933c08b0f671ecc932c8910edd1f4e44087d2a4c71ffc42f526186820df492fc08b24bb2034447876ca4b73b8c13c8e3a9057222c415525980920dba92bc5550e1218cc271525580a60dba929c5990b71225600a87b1111e1d323b0c8950ec24946424851891130c0c19d47638ec62222927c33f06b90de61a08378a49b223c406524b899e13841ff5249853e2d8a923c173031518c63848630a48b0cfc2ae83a106b918c631884e2a48709e42af803d031949062ae83a50b6148fe0ba8069053a06dc91ec2cf0f7a223c3f1523b8cea1c8a91cc7070a221af439d45e18ce2197c2aa44bd861e178438843e5909e21443fe43e187c212f41f2523789ce12b428a52358e0a13f433387269063122c41887aaa467146422881608e4b13fc3925231878e1c2c28986070e7a0bac2e9522f8e0a1c8c392862f0aee1552916c05306d51d4e00a87530ea148ae0a981eaa4531c1c350873b09a218e2913c51b0e5e48964508846a4470ccc39f52218ae60da290fc57503b616ea90ec091096a473c3b947e78abe062a3acc3310e711d3e3f187e70e9e1d6443e886324371a7429185b0a43309ac17e521789f6100a90ac3490b3a0e22909c263057948468ff87e4a41f1d6441c84b48e7f1c1c39f520d90d61f9a905c34706dd48261a3817b00aa00aa903c4fb09c54726005800123911e2e448878aa40b383470584e2a40747fc43052018b0201541b64809908a20228e4c11b239212d28ffc8910f6547f623984b48f7718bc363475f8ebe1eea8fdc15b0159473e4358838997b09f465e47a7a39e1e9a8fac40f23e947b68f687a6a3f317ec123476b8f4e1dac8fbc8470a3547d62068246a3e716a40ea51f1815a00aa8f7c17d03ad47b64518846a3d7047c092802aa3d307dc12351e789f611a28f2d1d10a35478e38385130c261cf28f0c17d0b56075a8efc8070efb22043be478d90d61e328eec5ef17e547268e4878aa3b71c1439251d9912220128ebc5ab03a94756423882f914620ba8e9c79d109147468c18848a39f228c44948318ec620c28e6c809108a1ee28e5c4ff080947264488836a38f1f6c445879e8e731c1c39c51c5801a00042ae835d0b62470e402889110c14706190832b189d46fe321830b0e1d46f62e685f2a37707dc12145c18b3616da2dfc5bf0a7217028dcc767113946de05785d5235d21b6094836508e11d963b2886ca3330c348cc51b59142224a8d5c309235546ce178824aa36305fc0c082fca35f07dc11051ad8e0a0c5c2f78726a3171bfc8c551ab8dfe13e4321870ea31b0c6c8c651a9a3220cea8d3c7f90f3b225c3ce51a5862607dc0c891a307ea08723e4c74f0f9207d28d1c1910626086a3ecc8970fb146861a5834d09c5467e21c848aa33b0d94015519b821e18ec235519989f21774388519784c646560fb831305f9464e27c8160a323460c3fc518f863a0c6c61f518d84b20ab28c5c4f90e1d46262be836ea30f1ec43ffc88f0f791da63b487fe90ab1d3c42a8536a30b10ec2355183912e22528c0c7f722ff228c3d3517d91521eb642887ac9143228c450517b815e08828bcc31304391e8e45088a30fed1d9e3b387a2a2ef13b418181608a3f141c28ec31f02d912e628f84b90a3945d62e982f709c5) (ReplayFast.packedGroup 6 0xd241c487510926428c84c86d9015a4c242de908d0ae242842268d4d02a24ae2056c59d06920e2424990a321321b6450e8e7d03ba026c841829f19ce052c07980ed005640e41e4822f015a07f46324751a10e41843a89083053a027c99e4751a10e16741a4838903ba4c1c2de908d0ae2428484c86df089a35340aa92b888e30adc7e5909b02a61d42236c46d099211c23ddc06d26611e5603687bb01211d4683090930ea2420c843829d0b2e01ac1a0909908f60dfc409886b0f2a4d1e09e80ff25891d4684990610b3e07740be81d5052a1d4295bc6b109351d46035834102aa03cc0769099209e406c81c847b01fe00dc09e87930f2a2244435875110264adc296837ea68b4b9c1bf5343a4ee4d0606b933f8f062042991c29d213211ec991837ea67b420c0769039045e2d8c5a1929d065e0bc4120533b82a6418299cc2e304814c1e2cf81dd260d4cde4478790a66b149c2909333853a06e298ec34726394c4629285230a42121495f82a1102a4c4434e5331a5e64b9c048532f87821092048c17501214ca699492c09aab0a7c14e8d5521454cb6827932b81fe04f2994c59d06923a0473e802d006a00c4846904f0ae60db41b783f907d60e2422e92eaa64f0d242b9804f06da0dbc1fc802b087e138a992c341054e4afc991d2ff25cf4b9c40a53218b2649da98fc3490ade4c7602783fb06d94bae28784e28f774bac3e3435d8b1e49da15bd09b06ba149c290931d21460adc841908700be0a7c3dd527d8f7a47f6447876d00010ade15b927d2126426400087770fea20ec2cf86cd0aae47f4982527da4fa4c7697882b6a637018493b53198d42155298ac06125e50ade2ab871726290ace15982b705f94c5e2909260a62b424c030852124fd4c4e3fa888690af224442b8536a6232114442530f82fa0752986c88f10f94c2e3b78088a6131674983c5730b794bee9328088a5eb0184945d2f501111a7e002813c86bb426c1ae928b0d3d47f61a4838924aa47f2945d09900021ddc3fa883b25f61b342ce83490ade0e24239928b09694c1685093038de2429292ac44724a94bf684f841b207149ee0ba805f0123165493d408f8b9a17d2000c08f0002024297dc59d25f91a7e34f92fb21051a7e84d93032126018484c808f0eee1fd440b92f30d3d4c0e84d859f06ba4bf62b785b688c7080c2fa437b8c5e1c5433c435da13642741bd84632106421c02f859d0692023c3ba88450f8a0d7497e829d053e4184851930189260e2297ec1750372165434fd2f121450d7634f909925fa0d748308ce7053e428c249921486bb426402f808f0ede22444028775108a4bf43b6888f0f221fa43bb87f510760a74167827106b91a7e84c92fd0b3a1a7a97ec6cd0dbe428490ec5710e2d355624990608e2f16742db4463a10e05f484e90990b3a0d2423191d723c21c5c6aa85b5071211cc90e8001005a00d4047908d0eee0dbc3fa8447107612d290ed21d2517111c85286f1214249562268451211a49548274d55a516118c8f0808501c22c0407d80af1a26355419c851f09da058c977c79d0f514a2e0be846323c20214096805d011e1db4447877f214a4a2c15090a30dde089c1a4815701c240e407d8d1301ae012c16280a10056047465852cb86920e22945d09900ba023c3ba8845214a1db444787910fd21ddc3fa883b0ede2244402812d0b3a0d2404282cf04e20d7437786f10712428423992cb096a11348464717a13216741a48e810d9a1b6436f90a5214642842b8862f251615540ff83c70ba5118e2ce84630d3f1a7c38b9060a4cb49944024717869205241c4469f852a426402e808f0ede1ddc3ba876d11221fd4422888f100a20ec44387e90f220b44167827106ba1c5c851847d096a12dc09f84e70a0e0c7c97790a48d371a7c294869aa5df39fc37890a10c5a1a7434d858d244d1c5e2ce83490d620e22364c03525a90d7602e9099010a4bbc846833f006a0d7c1ae86c9088e113c1ed90a3209e406c23e804b0e2e04f2977c12d0b3a0d241c4847302ae12d409e8053088e1c5e07e812a8d9300d41af92d5088e42842b886c888c70a5484c817d0b3a0d2436686d90dbe428c85082b90ae218bc830855500ba023c3b6888f0f22428c850862f0ae242942ce8e811cfa4bf4239848d092204f407f904f08c6138c2e892ee88c7118c38b8678a5fb4bf4360437b86f6426a97fc1750b2e06e297ec73325dd49ae0ba829d0f7749ac047437ba12642643dd837b210d4bee97b9092a5f308bc0db437b8d9a01841a086d90dbe023c85290a321421ddc3ba859b0c5e1fd442288170f8a4be484192fb05720dec83052fb86821b1c9458473213e163c1bf52f9868205d42cb81b906fe0a5423986c6a4fb426403090a324fa4bca3ddd093213a1eec84192f780c2023c97ac77725d71fd440b92788f77424c0309099011e1ddc3fa881725e6428c2cf817d0f7640e497590610572075c11f92ef8c36427a3ddd09300c2426404787770fea205c97990a310761dbc44888050682021406692ef20c203ec3dd908d006a0d7c22792da8f770ae42cf817d068e15cc027836f06da111c27d80bf096a00ac2398107021611ac37687baa5e70d042c9847906fd4bc637790a4a5df424c03092eda132023c3bb87f5102e4bae1a0837b88f60dea974c76d01194b9e42287c4a5cb)) (q (ReplayFast.packedGroup 6 0x1ac46a691e11072423484c908701421b8419b90a50dd6428422684b5106e224440291d725894b6619b80a121321b84966c09f17114b0e05180d6a3af00fc8eb529f8af24c728cbc32f232d496642887f0a09f1fd43e3480d866e055440648358782100a3bac5a10ee9203684980a1210e42643708399209e16241a08337253e418423d837f101a223c41a84b5088e114422790a1211a15f41a39258a53f054c19b51c3807e49048e191d6a5231b5c048922ba4c616c28f9c17d057247ca913c4d9093d487622a921b909220a644b8828a3af0cfc2ae92c29f970d0490e4e7f88c24a7a1bec58706f935560ba823b036d0d7e19f835e8f7b05d40dc479182ea162c99947758e661b023a7c07d02fa0ae4948437b8aee0dea34dc58924ed12de001808a86fb219c443921a866f3f2c84c837d08e61ef484980a1076216b473f908703d60cdc830849321461a6c6a6908300be355404887c70fea12da34dd087066e052483044b78dc2161c3a7883b110e12d425b861f09ce1a6a19bc0a10762017491584730f7a424c05083b102fa475c000829500ba02843708473076239fc3bb87750eda1fd4422888f1076221c3f48791096a12dc30f82d1027e139c19b85070d36489c85186b10d7a2eba3dec0a107620d042c480610f7a0dfa957c55b0db64a8a94bc0310119495630f92fca0734d143b6437da1323f2c84380a10b5a07ac1be834907622e1492a906100fe053c1c4904f0b5600c4841805f207149561a480a1076211f402e90a30b4e0e24040922ba106162c935521d88f60dfa8fec17525b140e61a480a1011a1dd442287c50c3e40e484f85a3071140e6050808100f6420c81c91f18b164bb21bec37d2125426e2c492dc86fb3f2c03080a1073a16241a087bd06f9406e2e687150be121f694b877690eb184c91147bd81420e743c7d1fd10190dbe3e385370fea216a15bc7bd111e075e3b68086815b0d2403f930081430284841836f214616540eb86cd210e47c484d859d069202b403a83891aaa11cc0ba90a50de24284316869d110621ac3e182b68eff01a4957471789f611aa1b7d35103ad0ade0dc81b500ca08c497e41d7a10e42640eb90a10dbe426c05687170ae60ada0ebd1f1243a426a056c0a12106421c8f88349015a426c7e5805f03ae005c03f9061053a1dfc8518595213211f41d381d5255e4234850904f0ae611941b7477fa1364bc499841d79f9602848419087213647c42ce8349015a3a0473e838908e6355428781d7214207548518493091a42641d3908d0ae6055c3a8c05306de0db4230934e83af426c981933083ab017c2ca86d30ea10286843909b23e216741a4817d01020e2498386cd014207740e981d50d62428c0eb90a10c5a0554827827d2456413c8509099211a4d2c43d81490fea41843c792f883af4c0c84d40a1a1324c1c36691f121361674056834901020e24239817d210e39fc7e59329074e42342b993272142495499d90a30c5a21f42fd841b082a40e402d80870ede1ddc3ba876d11221fd4422888f10ea20ec44387e90efe12cc05080d7044e075c14a869d0d361484275864c814347c484d859d069202041c4850f02fa3a0473e80a10146406a34dc69b259a0b4293ac505244d21f699d90a31f964c9c84d9099015a0e9c8468573260e1b348f8859d069202041c4850f210e21f41509061091e49d484d91f1210e4c1c3668fcb264e4cec43e82950b3a02040be80e103ad21f6851909f0b1a4284316909b213202b41d3908d0ae647c4040859d06920e24239869d110e1fd43cc887d0876123c1b7906100a60174996487da146427c2c691f1213616741a48081071211cc850862d0d3a21f444787e30a1e1264167827d25b54cee84d92f1260d4c9e84d9303260d406e993901aa60f47c484d859d210e4cc498381dd0b7a15c485090990dbe0ade0aa82b6a66347c484d80ad1f9642641d39330a4eb109426583c106da49d49104717a1361c5c8f8530584fa1b4c9a451f1a3e2424c84d80ad21320e6c7e59087260a167c99d9082a60b02b484c838d211a426c1cd8fcb210e1b349a6908300da165c9a890a308f20a7c04887c70fea221c34e862d26094d46978909aa69f0f04271534d8ae6109e0ee85ba8847108c2698426a697159c2298652a6930a7c91e8090a68b035c99ec88f0efd47c684980ad2132421c8f8908307363f2c99dd33b0b2e01b423d9323a55e4b128f8d099015a426c1cd838d1f964c1c84647eb91461fac16e40ad815a4c8c8f85331a6264232991c08100f640e403a8fcb00fe0164841908720c24c2614e9308a6271674953530982ea08bc0009269036547c68f880aca5f303fc227803f02354bb60ba92f8a57318bc36051f1a12647c4039807100b2420c2cb908720c20d049914cbd88f632f2945c56f011d47c67e5909300b247c403e9083029e413c018928a997b0d0465e51f1a0c2016484992ed1f9532f62cb934508e30a7497f42b7a1324234827844f210e4284147846d197902b615b8fcb213611c42ce8349071202b404f9087029235348418d5516c535360be91d6815b027c056859d06920e248438d4d2106355499e4d4d86920e242878e7d02fa074c8eb832f0d620afc24c82f104d2136404c80f301da47c250ed2b301ad1d46048862d0d3a4c4c3e3414b8d620b02056d0870b3a) (q (ReplayFast.packedGroup 6 0x15d489880f3205e028c992922122d14d8620390ab008e03e48a4862922c2077c9afc575034d4d768b0915722da1b6c37c8b88a6b7463444ac0ed2095101e0768895080d23c621d92ea912b03cc825806302e6060c817821f00720824051815520ba03fc04f90eb04f223c444a5359808215ac9aa827910161d7c0c6535780da165c8fe5355889e0d7a9a9d21105a54cd6314861f266a45229a8c269057d4d2e9a59160a69b15ac92391cd06bd4d2e30f9168a693167c2ba9347a61e074c0d49197034d4d062c081a8912b22540c3533f8b02069a99dcfcb08f6483e9078812a66b10348b453338a1e12525b3c2c1053a2d9a203c15320f1100620084cb080d4cc62cb806d0462205a981c03f26054cb611f85a523dd427611f909c827303fc09c4fcb80d63f2a994c6590aa94c9e28c87cf10914c96033835d04664d02991c26305114c761359060a62b07fc2aa531189a21364212530789ae138421052df8b12157496f51df8ac6028c01d820d0176477c92753058b3215bc2dc5303889e0d6a980c6f121254bfe1e083fca5fb0cc417e479180d21e4297cc7ed0f351dd631786eb0ee94bc69268e80a5bb173442752db8aba1b840dc52d98242043296bc55b0dba16c28d6c03b23594b262b3835ea58b1ef4973837ea57f1e0406b52bda41a0052959c03724ab495406b52b180924abe2b9836ca13f08bc84f52a181ae4cfc1c05291943a06ca944c47b0efd4a1e14e91c2a4f31e2c3c952598a42493a92ac7830ea9491623484d907fd48ee1e083fea473028c3a952338af220d2916c465231148ae03a9214a44316642dd521f878a47ea73dce791cf6138a900c3d5249d47ce2b785baa3e301948f851e18b1606da8ebc5a32595470e74091bfa5ce42328d6c3d52489466637e862f0df5463603390a2902f205c740518b8af20db28bac4d109b21082852c32f0579428e7408597045e205a850c2950d95427e06b92b3036d205e40b904f036d42762d281d2a133426484a838b211d42661cf8393211532f63c68014914716ac9654897819e1d4a448c4ed24651d461a38750911f16a4944488b873a4af20c7c173031d220e2c592909103017c9a4486f80d64c42436c06d197921ae385917487e30d1c1f8486987324aba42ec05b23e1075614f81d490b7017c982485980be4bb2428c0692669213e1a392c8908b01b4992484386824afa238c06d08e11f9e0b987e6897b1bfc25e48418e0a48ea41fc4fb10d91c4e37f8712831305cc0c4418782e6061a0c6c17303190d6619f835886b70cfc1ad4361867e0d8241ec2c5231906ce0ba81b286ff0d041bf41b782ea06da0dac17503691cae380872a8e631c04398472d8e021cb2412c6ff2331200637f91be8e1f1bfc387438186820e02388c6ff0e211cbe380872e86f71bac1bd47af90021eba3d2c8010f491f5e42887d69047214442747f590a220923aec7f50eb91dde3fa8776877f21141df475b908a1d6a40ac84510291e5e42287968f0b21143c2456d90de15b2410c86f1045206e437881a820b222c0824819911620623edc88b0fb51f3e44b87ce8f97225c3e5481d912e20822e5c8a30b951fb645187ec8fbb228c3ee47f190d6220a3c3c8810f0d098644882608eaf22443ab477b91221dea3a6c88f0e99172e43485ca8adb21742b6453790b614da3f7c8590a6d131642184c48fdb20f426247d7908213123e7c83f09890efe40e83be85bb1fc416e47cd8fde0b723e5c7ed05b909863eb826083eb1f3c0fa47878f9a07d23abc7cb03e904163c38104802b1d5c00a47558eaa00523a6c74d00291d6e3ad80148ebb1d7400a50938e2a15dc96b435d80ce0d72846c06d25fd0b0e1a482c2a10f0e6c98a508382f64a82830c709250d062e2b2818a9d0301b493c47258e0a1c9273ec347245921d61a3922090cf167c90f410d82b2043231cc7090c7108060bf82008e6f1c1c39b473b8e0e1cea39ec7070e79074e0be81d283a305f40e841ab82f606aa0d4c17b035106960bd81a4834f05ec0d341cf82fa073a1b5c34706d50dc61a383708ba71c2c2e947238e0a1c8a390c7050e411c7e382871e84df060413741a382f6068a393c7050e4d20e6188918a86db0d1c1b64369868e0da241bc07d23e520362898874815b169c0564805866248e23f4c08123c11e661a3920088bf13fc8d643f187e20db222dc2f105d60af21bec43b092908961d291c281430cdc0a980a08373162c0ba922b0371028683080a106fa01ac03192552125087e10f82e304490e26265842486fb426419b92c51d020cdc73e880d06fa1e642d5807306920e2428780a1074a423422d90a1100a421c370847320c24cac13e8797108a1fa4167445b80920d242be849d06da117c22d934e900b20341be87990b560cdc03983490712143c05083a5211a421c83082a12146123419b8049069239f40508e810c4a187c84e909f0af2105424e920706d91f1e26282dd24b221023ccc33720c2420c034880d0142162c843909926460d243cc833686fb4264830880d06920cdc05090870dc20df484181750b160a7495887c70fea20ec43392410b6242342ab849d088e12d43ccc47308fa0b0c851437d901a16ac84c9061210e0284370833700ea0d241c4847325b2201485182a106fa1fd43cc9346900b16ac19b807506920e2423980a1210e) (ReplayFast.packedGroup 6 0x4240829039080e40347c88f8d083a105c083802d006600d401890ab222a41742ba8e7f2415041e0839039020a106c8988407201a104c8a483972096022a083d039020a106c8988407201a104c8a4839720960424083876f0eda47648ff924d1d0249dc865852103b642ac875937500664e5c923818d205e45b4101827901564174025922d222a494e92783cb019545862cb81b6a0f3499c9ba504ba0720414203904b201904260829039080e4034084904b80c2412a084c1052072412c203900d22c200b401a911500624174017902f20f242ac08381052072101c7c88f8d03d201e4055834702f600ac084811f275e0fe41f5841d09c54586203900d22c20e742c492d324a54a1e03c932ca4a7101c046900ca0f3101c806916120f244c41ce8589275542760199267276141e6082841b2071041e0829039083641e4203900d020e42ac0199039020a225c865805f25d2427489851718b321bc42dc509da13a41e60829039080e403420d9131073a458481c85992715041e0829039080e4034083841b22620e748b085990aea16ea083d039020a041c825c41b2261041e203900d020e41740189039020a225c97a90ca9f1f114c9644107a0723e3c203900d020a225c865805f2096041c84e876d20f202328abc473052a4b1284ed039020a225c9bb5079806a00bc88a902f015648227c7c10500ee01ec8988407201a3e3c8b0839d209740e40828897219641e494390ea9f1f40e40828897219601ec898807720f2005c2ba81a904e243ac238829d0f86483416786cd24a5225e03c909c891f162c3709240820b43ac0828407201a412c02d91712196123c9849078891f053c2474105820a4e1c88a47cd814606cc23ac0d3025e1d4a082c10522ad11863b687ff10b908e63bb8000820b0414817846122c245a48a4934904711186203900d076208e69d991712196101c806904b0eda1ffc11c885d22c108e63b6924d020a40bc247805322e2432c81c8f911f1a15cc8b4914926923a04898836d24160fac20c8e7e820b123c02991712196412c203900d020a45842c5922d22da156c8ab83b10db64ea443e85b0820b123c8ab8407201a1184898839b22e2432c2cb83410ae6412c051802f00a6043c0ba805b1f1e0db41e593a90ede1db43bd87530ffe493405d81b7211a3f2c1bf830d046a08e412f8475020a1f32230c573091e014c1b683c1091e15cc029920b08c20db481c80af081a100a247d1712196101c806904b00b640e47c88f8d20ba00c487580870ede225c8ec9079278a14842cb858b2262458403f9157278e44542b991d7081a106420a848f09c603ec02783f906d94f1e01883a726a94f168258407201a016c8b890cb20ba00c49e248978eda4cdc3ff876f02ea4db414e80ff0a5606cc44b8138a78b021c3b687ff25d94f0e13c8186a74716049d153c18ad209fc04387b303194cd602680faa2e34cd48b0904b20721694875917110ce42aa9dfc1db03514e1e2039387201945c6203900d0066016c043876f23fe4e5c8b693a122e14ef63b9920d059d4d1e2c08055268d4eee0e99197261d4ee695d8086a76b01442bf828703514cd69da933522614ede027836aa76b101c806839d0b12412c02d92d32767101c000900ca763157c9ba53af8b0201541b8538b880e40341c8938b0b754eb60a782bea75300bc02d808aa7470154905534b8796493a81cd03926954e762b59354a2d315cc9d25039880e40349ce913120720e6c8ab5039a2d24e7489890392662432a81cd3a3222a45a49ce91310b1e101c80690391f223e3403c93a921564eae0199260a75301549a253a780a648b29d2c04f07e14e8e8b4939d2262163c203900d273f00d4930539da07245a4207939ea693101c80683ad22ad4d160ed9348a3fb16448fe5039a09643ac203900d22d240e4817939d005a000c0198035215644542ba9157268a1db400083ad07e245229a2c407201a08cc02d9344a73b101c806916900b64e743b7876d23fe1ffc9d190cb0b3e219c8b890ab27424e5c8b653a38b2221629cbc27b272d4e862b886f10b6d4e7e3109148a073101c80691690466016c01780a320724e76203808720194e6e1e593998ad6493a9cbc56903194e561c89276a40315ac90053938b1e00bc9305391824e0a329c7c3c30ba54e3613182bea423484416752f1a5e21db29c5c57322294e260459269036d4e1e1d39156a70b205493b5383814608ec06b53818b56074a9bfc05b24be0d729bec74d26f71de405d537988560f542008b2ea6ef4bc48655375807208249235373807e09e40c65371a41a0b4a9b7c47307014db6034829d0f794dae1c7806b25bd4da62bf81a8a40701041c7818d24064a8a9b1c263065e0afa44ac4c70931101e2039161266a22529adc313235d101e9ad8895080e42ac2ba9362a6cf031c20053638b3a16ea9b0c12723094d760a1810ca6b7225420390ab03be4cd48b04895880e42ac8ab913126c645841cc80f3112a07649ad90ca912b4d8420390ab008e4d740d4831311294d768ab913126c645841cc8407215615fc9ae4895a6c246bc110915722624d8c8b08399080e42ac023936721964d9444a536785d60bc403981cf03a60afc2a3814125054d961178b42a6c744c420390ab22ae4d8c1c68393222a452421a8798a6c7225420390ab03be)))) (q (q (ReplayFast.packedGroup 6 0x2504a31820d28c1518e26784e1080a0bdc1768de11f0a518c1218eaf046202e44b7546383b6187c7b7494185ca0bdc110946502b6056426784e12412101449d82ed1282518c6f08f851dfe0f5479f946d126603c4123546d846651ae0788e08a8c70b9417b8221099e13840ad815928ca4824202893b28ee518aa32c93b05ca0bdc110815905da056ca369385128251e4123824302fa00ac1a3946501e251aaa32d3851bc251947445479a70a05640ad893328c651dc7c28e8904623abc0be9465005551de4a083db02b2056ca3c802b0a820db4a3b5479868e51de30d8f02a8c73784a30c61b1bc54e169c294611bc14e16104820d1d11428e8518233045e3aca851c4e109ae133c26e8df50462481249dc2e505ee0884270815905da133c0ad9463270a51dc120893b02f64824a38802b080a0d24a3c8dcd1b8e374c6ea806521460e3c1c88ddd03be35faa3cc20d28fa24ca49dc2ed05ca0bdc110946328ee09049c284e102b2133c0ad9479041a24ec499802b068e1014a3ec94107b651ee74d822f1bf151e66e68dc71b9608bc105893292770bb417282f70442518ca3b8241270a08344998251127551c60ac815b28e151de9c282e505ee088427084cf0826100c209815902b651dc106894128d60d1c015854106d951de20994758c4e3762a39d269011551c60d3817b0a7e00aaa37c31f067525060ac815b1282250c015546ba8d60f5c1e98dd2a8d737641ed8ef0a70b0b9417b822128c605640ad9385005651ac77f854106da51b627084cf086a100aa35c2e505ee0884757817b1d12378410484e1099e0d3c81c84050f6225043ff83d51e7e51ac2068f22a8d7165c036946aa70b0b9417b822128c63abc6f084e1099e0d1c1a484051dfe3c8c01d859700da4e1474482090ad6250c92383d50f623cfc3ff946ba5da104c70453859d5e0d247918597068e3bfc01d853f034e4e147b781df1b5e0e4493053859d5e0d24791806d0b2e0d1c77f838f28ce4e143e291f10c5238240778f3ea8cf16b40f4546382b2056c0be802b068e0d2429f94631bc23bfc791803b28ce3a240d381d903b636bc7b783a928d31624930546784125196a328f6f068e3bfc2b5820900760d2479188f303ba36bc1c89466a8cb0d2479183471dfe0e3c49f5463899e13841a3840528ca082c4a1946b28c6133c2708347080a082c4a1946b0b4a0b942ed94691bd951ae10583470b4a0b9426783db0c4a3bec2ed8f0f28d3255c9d08726a8cf018483c54658a7e0d1ca32820d12860f6c73a81a703b6189477d54659b96069c0ed94638c4a3772499c15902b624cc498802aa8c3082c6e5484189fa0c54420520f88f2483c979545f8172058aa2ec1bb03d1516e0938156a8b30d341a48496a8af15e42bb8466a8ab13ac8d487108ff71f843fd54538e1651462e884e2a89f05fc0be8240a89b141438084ed0f9d50de1439436a89707f412354498cc219cc2aa54478a0a45b49128518a2db0c9c8b65445a3a6146a269c4d909a61262a21c16f288347b428c543f914245fc196941702de17ec0668428a44f143c9138428a87b14142838af8a877440c7fe8391223d50e606f838508454f6617182df037a4f62a1bc57f035550d60de81e0a86707040f054318c260912124c6a90a221cea122c24905d60912a17c50f02861262a16c6a91019506635e9418992b50b465882c9192950b616582c519cd05c609680cd02e150ae0dd845b0485122e344848aa8530ccc39e54278b520742a12c4eb1001508e221810ca8430e1433e541f80f2073aa0ecd4d0845506e3019416a833052415f5417865a14343975415879247ea9e4c10f27914b862a292e0a82713d4388528f8e021a2c12c928f0e5947e606691f8834b15ec0d254118d561cea8b6c50522d912f627a84bc891710e4252848aa81f19a4391540d8792036c8fd540b838e4a72a04c75b0fdd4f5e28493d6a80f0c843965405913e4b12a01c30b0c961c3a446c51510462232a00c19104ca0a229f9c0c327e54ff60fb80e10c264ff29ffc1f727fb0ccc12353fb84c64fe60c88288a7ef167c2db53f58c061cba9f9c0bd00554fc60c881e0a7df098c14653ed89a6100a9f5c57924154fa6342812d05814f9e286918aa7cb11ac26c84028feb1fd41ee53e3824e11aa9f0c7e10f554f7e2d281d0a7bb228439753db887e04329ecc0dd048120b63d2882ca7af1a2439653d5862213e42ea8710a7a706449e793d18e2a08729e7c19105154f3621d8496a7970e0c2aa53c98c760a329e2c07900554ece44e88230a294eae0638220a7170cb43969387a2fa05ba9bbc0af0baa08829a4c8a523062002996c2f104394c2621d8466a5d317541ee52d389e2190438752c989820f8a962c641107149768da870ea45b1f5c454514981724522908c6950e59462e193916d8d161cb28a4c35122da45241f0516d860e13bc05c811902c9452641087a08feb1fd444e5131843644560fd85f0a1d7119c865c053231542ae2bb867b0a9617c2832c12d0d0a0afa82ec1bb04813efe2ba81a49f7b41747df806d00d63ef27dfd05d1fa201a47df505d80ba017c0309064a097017c1cd8597011a49741bf50398ad64dd2817c575201b011c0d34f918ae616ea3a8d39704f6484220ec57122e1105e02d8086880f4dcc084c7b30001041e2b98750820b) (q (ReplayFast.packedGroup 6 0x3e9c7cb840d1e8d3e9e2bb948d1f32406c7d3548d8aee18bc1bd8f9d1d7a522e2e6926ca9133cb4798837b1e55521e1a48a211b323cb479886c90dd63caaa42c57928c5520e2c386d50b61520638a82f705ca424c2fc9479833a086aa31c3ef06d93726030808c9283113c5c7493b88f2412a3e9c66708d5107649d82e505ee088427084cf083a37843e984051dfe25046d78047270a372479194631c1203bc79f83d507162feaa31c0f928c551d61c68f56a8c70334983537989ae10826e4c41d05ca0bdc110893b0fa63bfc4a08daf008e4e1426784e1080a37846e4840d1e7e0f545fd839f1ead372620e893b128236bc0238e8905ca0bdc11087d31dfe378481c87b50efa00b49c280451c6a3e146e482ed099e13749bc8f3f081e47d4704823328fe11a41a88bbca6f302749bc4dc9a69a113c7ab4941883a0b9417b822112761f4c77f802d1bc2250474480511dfe3724a30c3a71ead37266e4876f23b238d477f84cf09ba3d5c2349303089e02e45fe4941a0721ee495d8001082e0e441d189408fa700b402a804900a64e147448daf1c6a1f4c6e4cdc91ead477e02e80869b93000420b839b075a25067048f23081e3cfa3e9c76f23fe4f0c76c441d9276026417282f7044224eca30841d0fa608346e483db28c6365402994750796133c26e8875128211aa6e4c41d28c224ec17282f704421f4c8ef840d1b32368c106802d28f2518c0c587b50efa3724a3fc0a3017551e627084cf069e0e342028bfaa8eb18946d451df8c4e367a6e4c4131b051f4e6bf8049008e01149c286251bba1f4c2cc93a11bd91f4e6e48dcb1ba60b9426782f309ba379c148846f28f11076a30841d0fa6375420694748fa7107449d87d30736376a3e9c02d00c2022c3b791d923fe477c6e585650fa5477e0ac815b241201446e98dc90ac64f1c6ed47d3a70a491c6e5441da8c224ec20e87d328fe477c31284131c09477e030802d0c4a477c77d80551d0a062c9dcd3b90f71477e1c891dea8ff00b42068f1f28fe1dbc20984171bf551fe2ac84e102b2135c26784dd02b647648ff818b1cf6482477683db0752493aa36d269275138b69d887b92576106c20b8dfe97af0ebc20d8f1e821304249d847d3883a189c3128f3a883b518449d802d083a15949ba87b925761f4c8b8856526ea1ee495d87b50efa083401680870012016c05d83d717ad1f4e20e856526ea1ee495d9461127600b420687d320f24ea403084131bf51f4e3e9856526ea1ee495d802d1c5a45c603080869c7f104c6fc4e2d85ca083417b82211e56060c17284cf05e6137478c83a71dda014c1488e2708d609fc2288bce8fa715949ba87b925761ed43be820d005a1f4ca324c1198223c541d68f1898230e5c1cd8f368fa70b9417b82210fa6014c106894097af37fc20d8f1492830f2c43a859905ca4a9c9d0866f246a2f5c77382791c7d1f4e1ed859927423c3a20ec20d127600b417282f7044213840ac84cf09ba056c20e87d322e248240288575032e1014608894107b63b0c74d805f010e1db43ff80911e1618bc37684690cfd25065e684cf09ba25047118bfb074e38b2608c4cf09c2101417284dd0e4e11bca368bcd1822302471cc64b023238e2a36c3db1d863c1c711827d17af176c5eb5171810a07823e9c20d28c20b9417b82210fa651b42b891711d2951b62cc84e105ca133c3938b390bb62cbc7c884048fa7518449d82e505ee08842708159099e056c90480510aea3efc202820d05ca0bcc3e9441d841a518449d82e505ee08842708159099e0bcc0ad947f2906107490480510aea3efc20287d3851a2cbc8b883db1e1d10762cc81d3044e4c3c44b820d05ca0bcc6f9946d1d2a028c3b8841d29021f4c1458b3704aa0b2c5935483a8c21664106893b005a006c26784dd03b6521c6f994850146520c3b7877b01760f2c1ed8e7500a615cc953887524da196c23554878826189c0505485a8fe51842cc820d127600b46f980a329061dbc3bd80bb07b639d495394810c1647baa41c02d082d5206366820d005a0a54a36876f0ee61dec90680bb07b639d40298e19059e09f474a86f11d1951fe4338e70a3bf0f6c8ef547988a609fc5e7546192765184a3c861b1b660124781547985ca0bdc11084e1099e0d3c20294790c3636cc0238e8aa8f3082c30d8de31b660f6c04e8b2ea8c7518c02a80491b11518e6ca80471ce9518617b82ed28c6091c49d802d28c251e42b2861b0c4e378c7a1840f1e4e018483c839b1eb951f62078f42a8f3186c745546392760b9417b822128c2186ca3154778a0e510aa36c02d09c2135c26784dd010e018402e8e7b1c8605244515463a70a13842678de31d16518ca368db300921014a3b8f02a8db378c016818b0f6a1ee43be946ca8ef0f6c597546da57651b4a3b8de2a8c715946f1802d03161ed43dc877d25762024a3180491b6651b4a3bcf4307ae5192a36c4e109ae133c26e8417010e4814030840f1e4d519605d8009010d518e6f1802d09c2133c2028f0307b62eec553924f28c602746d9546389c2135c26784dd07220e8c05d8f271e86033c2079204a8c324ec17282f7044213840ac84cf09ba056c9048051080a186c7818de31c6e0f6c1068b2f032e2f344a0c11908d2302243ec87d000124ee17282f7044205640ad893b28ca05ec90494710056) (ReplayFast.packedGroup 6 0x15bc17b82ed031e3844121856f1c2236341188dc10e2a36440bd8d95099e13746db8bd512c201440cb8d8508de114c13e8c3692c305640ad802b1266094c4b04bd585ca0bcc7df8bd528e1384617282f30b3e076c2dc8fbf28e219a45eac0510519063e6c48e1104121c3401d82e505e636446e0871517aa36dc145827b031e0d445e54bd59b22362417282f30e2a36dc145862d04f636f43778bd50dbe368a708c56b26ea15ac104803b0f6a1ee43be880928fe493c6c1840f1c5a366206ac0d51e323842960c033005e372a78cc41d0ade10d40474e11883a03542c281091bba36a477d802f1c223a1481c856b0f724aec78c9079275201849924f1987224b02708cda91e323844030805b264b3c7c20d8e049c2315ec04783cb0b0a3bec045876f23b2493c290840d24c23c7a095c051286d035608482f705ca086c708812b1bba3c640ad815924123bec19f802f264a103478f806101aa022c113876d08264cf49618e04a64b3d447bd8e392583103478f4e3980c2497c84340d5805e0184045876d267a49343b784131c0a49849688e81014603542968eab0ea61d3c0988e5a8257166420e85cd05ca0bdc10d8f1909ae0bb471c932502561cec960412b89ba16640ad815905ca0bdc10d9209083a15ec0bd85cd099e0bcc37884670c72155409592c190ce4b02095c01b0de2166420e82e505ee086c2bd874102554c962cc857b0b6d4b0617b82ed0c2a104c1204e398b32107417282f7043615ec2db8599083a0b9417b821b0af63c640ad8159241205ec26784dd0dde1bb42338723258200ac095c12b234616ea095c159025628545128e3913314b062cc919d832616ea708c109083a173417282f7043615ec78c815b02b248240bd8d7f1b2a36a42cc840d1b32368c708802b0aaa01440c98d850b72113c366919d1b1a01b49608da31b32483c6de519d8d9a368c6cc930f112e1a946c18dbd00ce483a708c40d0b3215ec7088d8d03b616e48ce92c18dde37028cecda31b32135c26e919c9c2338446cc519d9b7a125423c89169c23165c6d18d910f7636f47088dc09e33056c0ac9209081a1b3c6cc8d951c5b0e346d146cf8d9e0e441d38f188d9f3bb41cd8ef48213107417b815905ca056c08486cf1c5a3e9c904821b0b093e9e2068fa707520e747704fa79b320e3c6ca4e2d821238b46cf83ab1b4538b60ad8159021222b490486cf075e0e746ec92c1014238b478a48ad915a0ea41d78ef0915b367c1d08d948d9f042436783b11159380630f8f02850f1dbc0434109850e0424456c61f1eb9217630f8f26850f0a1c8ce8e01264a00bc0ad8159241210742bd817b0b9a3e9c770833f0aba104c2068dfb0146016c9d4876f0eda47643ff933d06be493c42e80d7088e0f2c74f82270bea16940e98193032200ac0958e270226046445687529f4f0a1c8ce8e011f4e4c960ad81592412374c30f8de3006a4c92700d19d050e187c7008dcb1bc600cc992c40d28d2375280dcdd30b0b15e42c24e01850e0424017901b1c023a0a96fc6291bb1467608486291e6d406ea3485ad09c2135c26784dd1cf6427430f805f00b63c9c74f8dfb03d6225a700d09d0c3e016c7ae841b1c013e9e01794689c7f138426b841e850f0a1c367c61f1b650dee0519324850f10746e0837b1b2a35fc367828690fb106c07d46cf807610346cc85891c2236f42c485cd0aba104c43e8d830d9e019c6db92770aee1c5440785f123b24d2a708c5cd0b421ccc20986151b06089c0518067268521f620992df00ce360a1bdc41d05ee0564172815b2412086c30f8db30b9a15e42fa83ef050f18a46cf4109883a0bdc0ac82e502b60a1c0848d7f1b2a15e4904821b1b124ec430f91ff1b6621842e6837b0db636dc6e087150be50dee0ad8159241236242af92a3291d0426084837b1ba621f430f86291e063bc47878e110eda493471f8ee1881a3bb271fc589210e21a4a438f0b1e0e11cc3ba4e11a75238fa1bdc41d05ee0564172815b2412086c1bd887d02b605649048dcb0abe187c95186291bc637542068dd886f715e41bd815b02b248242bc861f0c523a2c050858587de023a1bdc02f04124ec484e861f0f6a1ee400480610efa4aec05d83cb0c5217d42c285cd1e4d042620e82f702b20b940ad86e10db61b54761920904360dec0848ee086f737ac749909d0c3e018402d8f991e5a106c708410982b60564904834702120dec6f68e95213a187c02f948c8213056c0ac92091f4e37b40848e949f4f1c542bc834702b2056c2f985f70a9e4672143c41d050e1b846c8841d050e000401a86d50db615743b791d906be187c25294910b12162c01a855d06be111ca448349249e0f2c80d8fa7235a379aa48c61f006a15743b791d906be111ca49876d249a521c31494912911524e7cc8f9d06f63e5aa48c5a30b9a0d2430f876d0ffe1dbc8ec855d2036217402f81b7044e106c30a8e130e663842a43c06106fd16162c28dd91e864ea420d8dfe8b0b10342078de32752382a143c55d02b216142d8822510c221948ec91ff257600046bf8d85007640e41af92d51b12111c6db8051050e04aa2c2c5850b12521c3b794910002523e6cc8629291d521e8ec9486a92300046d954878b1616242c385850aba18a4a43901b1b663664a47c40d1b3d406e01a86c9249e0d7c1e584472912))) (q (ReplayFast.packedGroup 6 0x3732095c10901aa04a4507841d09c20bdc17284cf005e38440c1887d043604ac1ff8eed25164e4c781412b8256384417282f70306086c5fd834705ca0bdc0c1821b01aa10740848129141e15bc0ac815b030e00ac0be854f0be63cdc0178e9f1e62017c38a90790ad23caa0c3c2e505ee060c10d802f0252014c1b28bfd1e6e389c08c80010f66061a79bc02f00c2063a708c0d5021204a4507841d09c20bdc17284d7099e1374708821b1cf60184017856f2726022c745876d0b9a4a2c9268f909c2300bc06a841d021204a450784e102b2133c0ad920907fe38447768b8103b63a7c763805f01161dbc3b691d90ffe493c1ad80910ace111ca444e11805e018492f80d5021204a4507806102b60564904802f1c22219c740927724b23a6a708c06125f504ae000876d249a1dbc1048203005e035420e81090252283c2b78e1102564e4c79b8e8b0b9a4a2c7c8c5f324963c647408e6e9e330d1c2cc82e5099e0bcc26e926d1e3216da79bc20309c2056426b84cf02b648241ff8527a516107a095d1d90412080c0ac815b1cf24824776833f249e149c2b38f2b0256389c0588f909c2303540848129141e13840ac84cf02b6018402f8e9f1cf248240ed83ff1701283e2708159099e056c6ee8da91e763c7c0178397068201847088f3704123a140bd920907fe3bec5078a11016200ac0288e3126163e468ec875302260d6a79bcddd1b523cec78f8e1100c20e5c01784e102b2133c0ad8f371d0a05ec90483ff1df62fec508802b00a206747188cad02320224932835a9e6f01841cb802f031d38460308397005e05640ad83d51df64824742818fa62e41e2094c0d5021204a479d818f0c423dca43ec3a31f2d063e06a887c82530d240c780d5083a0bdc17282f309ba15bc09485cd24da1dc40ed821b0bea17cc925931311461a8c6f3c6590c711dc62b783490b9a49b42d584e1099e0bcc26e8d4d1f224c1435283ff0c7219642f841298ee20354094858f1b46367c1cf8d948b1f163c77a83a31e6d163e1d383ad1de104a606a81291e9a18847ce41299c22138406a84cf0ee20ffc0ad81590692063c0be802b005a107426e858f1ba6376c000876f23b24b546f386f10e2a5204855812908d1163e7088771083a15bc0ad81590692063c0be802b005a16ac06a858f1de23cdc000876f23b247fc96a90391e8e028437881db0b71163e708877102b605641a4818f02fa00ac2c786211e05163e2c783d5005a1884000876f23b248049818e8b00a238da4a0c50d27151dc60ad81590692063c0be802b01aa138426b8053084a1dc405681568ee3228c26b84dd093203840a487e88b1f18847ae418f81aa1dc46cf8d7f031e10742b7834909c2056426784dd02b63e642e6858f02f6482401583ff1b2a01442fa83d51b0a064c6d184691281163e20e818f1f32173406a856f09c20bdc17284cf0436163c1ff85f49f331dc4708c0d51b3e18846d9477181aa063c2ce841d0ade0d2427082f702b20b94267815b0ee2373402f8f991c220ffc4b08dd301161dbc3b691d90ffe47f46f185cd0bea17c410d8ddb02f64b5401585551bce064c32c93049f7f022c93491fc9f331dc406a8dd9074638446e947718ee20d240c7859d1c2200bc06a84e1099e0ffc7cc8fbf22923a8c1d18e9aa293017c15b91fc9f7f3d0c1d18f029f3310742b782f702b20b940ad85cd0bea16ec10d819302f600aa3b8c0d5031e167420e856f0692138417b815905ca133c17984dd02b638441ff87710b9a17d42f8821b02f600ac2aa8193260a3c6632c86390dde1c8a3b8c02f069205640ad8f1902f600ac028877100be022c3b7876d23b21ffc8fe8f431e0638dc1ea93031eb93c660178f191d463a6c7378f97a07247349004f19805e017c045876f0eda47fc3ff91fd1d1640e47814e11831e05640ad92090b1d1dc675186211d65163e2ce81e11f21063e06a81091e76188443e8f7281ab04240c78da90b1e03542078ddd1c0a028c7b9823300b600bc06b87830ee2105a2c7c109031e36a46ee802f01aa3dcc78f858f1ea20e6c930418f81e2035427084d7031e1674214418f81e20bdc06a82e5031e086c20e856f1c221f4a785cdcd1d663a7c1bd8df49c2305ec0ac815b069246740154bd59ba637546ed86c925e6379c3768dea92c300bc01a8dd28fa7138426b8428831f10d420e85f7099e0b940c7872302b605642b785f50a9a153c01585430fa6035421585d505ee0bb417984dd12c238440288bd5032e090c23785b70dde03c415e90a31d263c2c5db8c51186645246294f0b84a62eec5da8bb3177a0b141a88ec29d272ee41298c4e9c1f3cac7cb835d1c1d2586172818f083a1f4c0ad81590ade17d42a6854f005617dc26787230a86035417b82ed0b7616dc0f086ef01e2091c4b04e2d8b1e49826e7cdcf1d8e3b0c73880610ad641e261bcdeb1e1640e4749496185da0bcc70891ef275a015a0c7c41d0bee1c540ad81590ade17d42a6854f005600b42a187d301aa0bdc17682f30b6e1bb40c78e1100ae03c412393ad23dd063e20e87d3031e03540788c371f323acc705859512c130de75e85911c26258602d885912c21f1405192bb1bb6374c1d3808a92c3016c84f47d38ade133c26e83ef21960da42fa85f70a861f4c953418f81aa10746bf818f086a17da0c7cd951b66) (q (ReplayFast.packedGroup 6 0x3a047918f970ffe1ef414a8f429f2f16540568f8c9ebb0eb47ab4f438eda493402d81591d023c8c03f814d092604140488ed89c7f05d499e87ff036e06cc069852b025e1d32708c50d02dd374e037841c97af0e5c5eb4dc7a67e3a226decf4323fa3a8a6dbcf271cc63acc3b88f5c9b6713e418887109b0f460419d4d7f81024e0265ec09301be03ea437ceaf1cbe3c8c76c8f3f0b2e0e5c93541cb8136072c6c180771b0e01e46c6807b1b32364423887c5102a165c02c838108f6368a408ccbd0235072e0e58d99013602046c6807f1afe028c02c8d91045e361c14e92908397368c1b980cd09c2135c210809b1b8e363403e8d8708f6135c26e8373092e35fc17b82e50396089c1198db3102208846d7820d04a22fc2408c09b00fa35fc17b82e5102221bc6d481db043636241048e1090df173403e8d8708f6016400f83990b124b44407881523fe21949d888691b1236dc2bd926d1b2218bc3708dbd10de16c2408c5a50b9a185403e8d8708f6016400f82f309ba4f7c14a881125a2203c40991ff255a4cac6c28dd31b524ec46c4857b276a49b435a86389ba7173417682f30ade4c1493686a5057d20461cc8f968397026c6e38d8d00fa361c23d84d709ba0dcc24b8d7f014601646e981bd039638fc06b878310220e042c48f97a3e636a271fc47b1afe0bdc17282211b5e08345994e118b0a36541c68d8708f6135c26e8373092e2ffa6e9c09b00fa361c23d84d709ba0dcc24b8dd31b520e646314dd389ae13741b9809b00fa125c6c3847b1afe0bdc172843510ce31b410d80b9177d371e04d85971afe028c02c909e92db1aa424a4933873621b23b8c47b209504ae032909e825315e4024946281ab113c5c1409b81aa03e406a841d025625b404d81291e7607743b8412981aa04ac0be919d01363bc40ac815b1b8e04a4023802b06923c541c7890a8253026c095896d1b8e03540be919d1de210742e684e1099e0ffc17b82e509ba086c4998129165e011459683510bea2cc42bb846e9b8f0354095817d233a10744b685cd09c2133c1ff82f702b20b940ad81d904360274015853f0be9026e06a812b02fa46740ac815b1b8e374c0ee81d9013618a477d8e851e3e0f5401d82090ad6491c1c591cd249d374e314841d0256138426780d502fa46741ff896d0ee2225c6e382f702b20b940ad8efb07aa4c1c1a4802b008e086c742820917f60e7c7a84771912e138426b87709b8f04ac4b6841d09c2135c6e388970c5237743b8c7710841371e06a812b03ba3842507c61f1bc525b606a812b12da138426b841f02fa05640ad809b8692026c015496d82560bdc1768e3f27020384123493d9bba082474249339bb223ce10480a08f0b283c6e9452782921ac415f412b91e604aa0c7c4e109ae133c26e8dd5041239ea095c2e505ee24cc10d818f01aa107417682411b8e04ac85185270f0a08247cb93b10f72202449e91ad28f524f62bc804906da46742bc896d12793e5e702822f1d5525b62e685f304a210cc8ee47859cde08bc6f945278b9a138417284d7099e15bc9458599249617cc30a8421093a3e5c989412b9b8e0bb417b824102560b94499821b01aa107427084d7099e149c2a085490a9e24c410480b9016239e47378df312da0194925849d084a035c3c287c51f323cde73791f11d09149e0c78dc705da0bdc120812b05ca24cc10d80d5083a13840ac84cf02b646741ff8f370a4e00ac7ce9201041239d41d08e84a403026c5924f9d89c2135c7ce519d82b2056c1a3804900553cde0c782ed05ee090409580d509c20564267815b07fe149c79b802a9f3b4a2c2124f3781362d0a6e3c2f702560b94499821b031e035420e84e102b2135c267815b1baa0d242128dc7005601241ff8f369b8f035417682f7048237346e3822f013e23da7ccd3130be618547cbc6671f231d043914f37a51638463148ddc941f082473a496f89c20dcc9bc493381aa13840ac84d702b605ec023802b06921084479c0ed01a9149e1a480d51baa3bb41ea80ed06923a7c17b82ed048237ec117896e831f03540ac815b02563c541a4818f02f6011c015418f9d46376406a82f705ca0bb410d80a1041203b41208dff045e2c9404d893282570dcc06a84e109ae03b4210412982b2056c47788f3005504261b98e3e81ab03540958d9f02523c540308e111bb2042450784e109ae107c210852725ea3a8c79b818f0141149e06a8129025630446cf412b883a042406a8129141e138417b815905ca135c0ad812b0796149c708841f08424a2c10d92090d9e3cdc7c883d51dda4bd474d4f919baa4bd46e64e1182b2056c960920912c1149e09583cb021203540948a0f083a138417b815905ca135c0ad8d7f07aa3654904821b0a4d04ae20e810901aa04a4507856f09c2056426b84cf02b604ac6bf8d991c22362490483ff1b2a00ec1c58e3f0b9a17c42108dc10e2a36dc2b3924f100649347408d8d1e6f076c44b4f1981c203ea708c12901aa138426b841f05ca0bdc0c1821b083a042406a8129141e15bc2e68599251617cc9258f19030f07842dd412b81aa04a460880d5021204a4507812b1baa01840ac815b030e372c90489611ba621f6045876f23b24c5c927418780c210742b782f705ca060c019821b01161dbc3b691d9249a4e646e986211bc617342f98f191d02) (ReplayFast.packedGroup 6 0x794917478589ae0bb417984dd0c721c5439d437f875e3c541d4886f1dd9063e04d8059031e16241ce927e86f71574927418f813601646ee8e05005e1f4c045876d0ffe063c72d807d1d56165c42c418f808638146ee809b0fa60dec7b985cd00b200bc045876d249a05cc2bd8775003a007c04282e5099e04b442180831ef616940c7822703ca48bc2e684e109ae17c421a842083cb1734940418f8fa60164017808b0eda4cf496141738eea026c02c804305ee0bb493792c10b0a022c3b7876d23fe49340c7834103ca089c12081c7048e01f40de87851d0a37747028e5b02e641e410480a30ea61484541813106fd1e161a0809b00b24b04045876d267a4934937858906fe1e146f98dcb1c86028c0698131026e23fc3a64785813601642c48043213a18a49cf901b1bb1063e78f818f0fce39e20f2c7852582010c3ba858528d2026c04281e5038a01f402c92c100861dd42c2808b0eda49343b791ff003a3a146ee8e051cb640e483c837b10863bec2b48f731ef64b747bb4585a4de1f4c78f83af07523c54776858510b91f4e1ce839b1ea11e163ba87850fa50d766f9835d1d151e163ba9307008649bc2c28e09164a063c3c283911685382693782511b8f093c595493d8d7a127a3bac09b010a01ec07d8085013602043ba81e505da01ec17b824100b2005c021840d290a24f47558e6f1b9a371c74d493d8136016449e8f731d16378c7818dc78752427249ed2c124de026c02c91fd0f8a4aec0458dc704762c943c283a912791dd604d8081010a07a43ba4de19d56187c7594dd3a576477a6e3ce05075237e26d7d1e50e2121be1f787988eeb026c03d8081010a1dd4851807b081a03ea3bac2ed013601ec17b8081048201640428a8501f610d41c2842b0f322d0c5a28b4b1692258427b8507094e145c424879d0a0e13dc043876d267a2d04181831f02c6510c05980d683a30bdc1768079048e0742296c04d0a591dc61a38e83076205f4270815909ae133c26e815b00a638d40158e7b00fa1624721847b1f96204c8e793eb088e119425a86db1d1914b62bd8217034d1076079809301350fc60ac815b0a9a153c01540958db2483a021c41d0a5a010c704807b00de1dd2021c52d083a010c72f807100fe1dd2021c7711dfe107400b80431e7e21bc04a8daf006600bc7448de10b020fc204ac86f0ee23bfc20e801700863cfc17b82e5012a03d46f082210072371a437cdd310de3abc3b88eff083a016400b80431e7e02546d78ed91bc2075e051822f1c7e075a76cd16907e216040f24dd3819a21bc75787711dfe107400b80431e7e0bdc17282ed048208bc07b8221267e4e14592486f8a5a107404080730eeb3c8c6d7839b1ead14b63b88eff083a005c0218f3f05ee0b943ba8daf10de01e4040807d1c123c8c72f80f70442378401793a901461dbc3b6924d1ba606f42968abb154a09345754dd3965a4cfc9c2452d868201646e987530a5a49826e9c13125a121be0218f3f28d63abc3ba8daf083a21bc72f807f1e46165c0218f3f01ee3784a36885890df3abc3ba8daf083a01640218f3f01ee3784117802f2752028c71f876c8eeb010c07c8f3e8ee310743b880731b5e00d40408f230eea016400b82f705ca056c045876f23b247fc43785210b12493c7b783cb10ce3a2410e924701964e12437c41d0ee20204791877500e64e7c6d747718eea10744378daf006a374c7578daf1e461dc47ab4dd39d5e21bc6d780350eea107402c80431e7e01ec03f8e091cbe08bc045876d01ee38fc0518de08ee301642cb87711cbe01dc704947310b121be7578775083a0bdc26b82ed09ba01bc03a80711c1209047918e5f1eae125c117847b18c51dd63ba94611b5d1ef6117829d082e49a40d94775883a01d4a3a8f22883b107402180f71e7d010e02187bd01e63782021c86f1c1236bc02d8dd31d1200cc7ae808b0ede1db476c91ff249a4e5c7c480431e4649841ae92d10b263e142398f8d0eea3e4a021cdd31b5e21bc7048f5d0f7a378417b8043009e0d1c1768e351d5e09040f093649c6b05640ad817d010200aa021cdd31d123bfc2b580410856133c27083fd10de38243de8de102b6010c6d783a300b6022c7cb876f04064764065804b1c6a4f1c7ab404385ee0b940ad8043043a032a7cbc56b00823d0e93392469ba71ef46f0815902b605ec0268dd31d5e3d0c7cb920900563bfc1a48f231f32039c6d7803525e93e663de8de102b6013421584e102b23e5c0bd802b06924de27cbcf970856138426b842100de36bc6e98eaf1f2e3c8c7a192f69f2f01fc03d8f431ba6397c7048eaf05ee0bb417982411db20aec117829d187d3d0e7a18f5d1b5d3d0e7a180751e460e4c7ab4f438f7a3784026817b02b2056c904802b06923bfc1c58f229ba710ac27084d71ba601e47a14dd38f7a3784026817b085613840ac84d702b600ac1a4842110df1ef40748de08f7b02bc3de8e091f2e374c6d787bd1c1210ac057841d00be06b403d807710dd3e5e75780790135374e3de8e09015e374a3dec7bd1b5e033421584e1015e135c210807508391ef6066842b09c202bc26b87bd01363d0e04084208f7b02bc3de842b09c2133c20183af07463dbc77f857306da005c20e47bd8146016c75787bd1cbe00bc9d4876d045e38fa3deceaf00b63d749d4876d249a))))) (q (q (q (ReplayFast.packedGroup 6 0x10c0b983730136063c030808b0eda1ffc047856f290a16143b8859f00c2022c3b6924d10ce0d743b791ff23b20dcc2db8dcf272e383c3768bd5186e40e471c8ef48ee30dcc78590a322c1161604d807925ea1dc20c7c01d003e15bc17b82ed0b9a16642aa85bb0b6e101c30a818f082606f4120440789ae0bb417984dd0d421cec9d08638831f138426b818f0c290dfe0748420866f493c8e6924683cb138426b81e5031f039421040178b3a005c04d82f705da0dfc20d8240811f005c04d804d0096013c016818f011e0cdc421840700c2216442e8869011a16143b6924d06b921a6781937f1bf1217600b809b009600b47168e3690b338b476e4585a4ce1612203ceed1c4e39e42038ec69087005c3e9c0e901350cde00b809b009e1b3a047c04302e60cdc2cf84d709c2005c04d837f047e063c2b7842107ea030c0474337866e063c00b809b008605cc17b82ed0fa616641bf881781c209023e9c0170136013c74d8e9f072200b43b8ce2d1d650cde00b809b009e063c36781ad009a010c0b9856f010a0cdc2cc818688c7165c40b4337805a017c045876d0ffe49348fe8e811e4d063e0b980850086063c0d6833686ff006400d856f05ca133c2e685550c2a210c2f880c90be5063e0b9859d002e010c2b782f709ae0bb426e8463031e48548fa85b70fd21ac40a48498831f05cc00b809b009a063c027802d06fe1dc4000876f23b247fc3e98ec3273a39c23e9c0170136013c025804d05ca0bcc14484dd099e11a401680430fa639d47c793031d1a0f2c74a86f10e2a42aa3e9c0430b0a4f0c9cb82031e0e4c0478747719dea3a0c76884078ad6101a2c2c56b26e50dfe0c78017013601340258e19009e388c2b5802d02e6010c27084d700021dbc8ec91ff2732491c1e5820325160dfa231c18f002e026c026804b009e00b474d8e1d1cde15ac000876f23b24d54753437f81d2109219bc59d002e026c02681e123e5063e0c783a71d4e05cc00b92150b3a026c02780430ade0bdc17682f30b1e47d42db85270fd1063e00b809b009e3a6c00b809b009a013c73a804b1c4605cc2ce802d008615bc17b82ed0b1e103c8fa8ec30b6e37e43f482790d9a105c14a93bc82e702140218173031e4a7c19b83a9115a3e9c7004337831e05cc021929f1df60e9c7a8418f831e1f4c75583371e3e118c2cb837e88c7063c3e98eab00be05cc042804308c616147424337831e1f4c755805f02e60cdc77d80350086056c3b8801700f6118c702808b1d0a1dbc3b6821723b21ffc06592ed079649623b8c349031e05cc0ac815b0ee23a143f3c17b009a00aa3b8c1730fa6063c755805f066e3bec01a808b0ede47642b5846300961dc471847d3831e05cc19b8efb0fa60d2471a804b009a38c4742856b00023d443b791d9278d1f4e19b8efb006a010c0ad8f1f00c21f4c7428217009a032c1e5887c8fa7018419b8efb08c6012c718856b00c200d4045876f23b21dc69aa8f5088c70cdc77d83718ad600d40ad808b1f2e1dbc10191d924a50cde94f8042831f05cc042804302b60dc41a48629031e00b401a80331c6a21643b880cb0fce085c19b418f8c520dc40b984630fa6063c1a483731c6a013c7708ef08fa705cc1b8846306921f4c71a804f1c011f9e2bc93a488c7118c31483710fce063e2068ea300be103420d818f1bfd1f9e23187d38c520dc442e90a30fa6016c045876d0ffe47846f0446382e60dc41a48e35009618a42318e2b0c3e103471b446386e20d2471a8173009a18a402180010ede47648ff8db71f1e21a42e6840d01423d1c3f3857708c521a61a48e35009a021417b82ed10ba091c0f58d7e90bb03343e9c61f09c2135c26784dd28fa48123bac23910151dc673a858583d214b21b8c17300861f4c42e802d006a00cc01885850c52010c0ad88590eea032c10b8e751c3215e41b884651d061dc47468f3724c621a242ec62910ba51a45074db787960dec42c4a0f8086056c78a83f501d6032c6fd8203042e016c73c808b0f661f9a42ec0430b9a030c062804d0096013c42e876f0001217602191ff10ba388c73a855f031a17d413f85771e0d21768ec804328d2389c7c78f2b0aee17d23e9c1730fa651a442e477590b2056c3ba80cb01d6085c050485987ea0fec77847d3808600b401a80330c3e1f4a2c2c4e109ae133c26e815b1cf6161477647d382b63c0c2c28e8a8eeb056c6fc8df30b0b0fec230c21701950dfe0169260831f11840454173813605cc03c818f1bc2026c0b98079031e010c3ba837f0b0a1f4c0178a0e8fa7026c02c808b0eda1ffc8f08231013601e403b8db68b0b026c02c8ddd1d563dcc0178fbe86ff16141bf87d31e3d0dfe1ce837e831f05cc209809b02e601e43ba818f10b23c7c6ee8eab17af00bc97a48598eea05cc0c7927d0eea05cc0c788590b12498401792de90b31dd40b9818f10b2010c04d807700f23a7c72792b51e5a16840f28f3090b3026c03c8059044e216478f8e9f24fa478242cc09b00b221646ee8eab005e165c9c44859813601643148dd91d4600bca3991e0831f2f5c79d839d1e2905ce3ba809b00b2007c02181730af6063c78f8dfb1baa028c1bf93a90eda1ffc99e91f11d3e035c11382331e4e17342d2926d0b9a138426b92e10842216447fc4350be121662e6801d003e0b9426788438f0a) (q (ReplayFast.packedGroup 6 0x3b1e2e6821c9d87144c39d4eb785922b8a759c2f105c60bdc7444eaf85e20b8c1454eab823a00aa753c2670c713a8e145828d00a2069a4a4c949129a155274fc5dd18193a6e133865d24513a361e385d29d1709940154e638d76398a100c3c3078a0802744d1b1262a0bf2742c25705e20aac0d6824a9d070c7c18d8ae29cf701349af4e7983da088a713ce27052139d617e91b103f61552319c6330aa939c603981ce9cdf183c2aa4e638d6a155272fc43d08cd396e0fd938e9caf1aac4064e53863646a2727c7690675392e41c8e45821e18ec2364e438a1605ba71fc609271d38e609b850b02d938de2ed94129c6b049c2364e31833207aa716c5550d5e072415e4e2b84c63782713c2f104451abe35286af0aa9388e0c881ea9c3b143c2124e1983ee0872707c03d2781382e1c5909a9c131c0493a435b871e0d6a0f2c03d03c91ef602f87bc9c0b0c14a2a4e0180be02326e4c39b1b9115ae2b592029bff0e9496d4dfb80be49aa6fcc32b27e925861e089608f9b140c3e641cb9b9a072a084c569021137d603093949be70cc4a0c4deb888650ba6f1c097286500c601891de9bc30c4c9e74ddd80824d32381c06525d9172e38185ca84c305e413041f582ee07d23e4c1770f911e1e0bb87868eaf05dc3ab43bf86860efa6cac30d1b29360e2868d82941f0c9c50745b9862a16e2230c31108c1109e28984269bb701b48b04dd989e2500a364c3a70d91375601f8f8e9b9f15d49df4dcd869238d26e5c055267d36f60ef902e914702044514db780aa420a6d4c32d22fe22842868d8302da1a1409684989b3f0ccc30781bf2375366627484310a35365627b945e9b2313dc19d91a728bd36363cc929f043536260b78d858466505a6c1c32d0e5930de18884f90f3a460c0b093c91071304618a81270cea0a325eac1bb2539283e284921092df14348bf88a102da0a8439649678a0a14624b2c66f08d5258691983fe8157099405548ada85a21f63a591e290d3140c42ec4ed0a3120c6418816c90b30bac16f821c9023028c01b8810908714643f3d2250e591f36250919e8ee30cbc82e476b898e1344353c66f27c516e633487208b1f0bc41708191043902ae121824701564f122c2c313265a0a2a270c31303224cb49e74463860a4b4a230c4f902c5109e30686a70e6d10760b187a5113e1c42203c6a90ded0fde0298e7f27d50fd62f7872487d3181c2aa437f8ed605ba1b8c6a726310d7e1f483f709c50d762bb948a86b700d42ae8589011a222c3b7876d23b249341af84a5290d0cde019855f11150796228827f02350746915850f0ae6127495884fb08764d3a0e5c57306da02049059215037313ec1e088f0831f167c213418782b2056c3f3410984fe0632047c29d03710166333872280870fbc2f840178086138417b815909ae0bb40ad8059083a072c6d181871b06023c6cf8109031e36641a4931f1b2a0e7c0e88d8d048208bc00b89650056101c212401789c2135c00b842483a3016420e8da3011e367c08481cb0086063c6cc931f1b2a0e7c1a48e350b0a012c6c48d8526b236420c7c08f030e25ba084c41d00b20424047c41d011d061e02c841d01d2072a065c56b019505ce06385f08213367c3148da881d701b423140cb80820cda047c05901ee072a045c0410ad6491a02cc043011e022c02c86cf290a304202cc08f02e6010c27082f709ae0bb41a48e350196026c03d8241080e10941a4808f1c6a010c045948500b23a6c1d38ea680b305cc0458349011e38d4065809b00fe01ec02182ed05ee0904203948508c203ac02c8109074e452478141099cae1ef476840eb9bea452470540cb81d2022c021929f019610342c740cb89c2135c07b84248117023c02182f702b20bb40ad818708c2032c1a48e35081e090420690a312ca00ac02c807f01ee0bb417b82412146258c4b382f301161dbc3b687ff267a03ac8fe8dcd1bea39141ae82bb187d03ae27084d7099e13746f18eb3240a1f3473140cb89ae042426784e109ba010c0b9808f030e521477680cb1baa118404d805901161dbc8ff90391cf61dcc906876d0ffe15bc0c78f2723fa3a7c2cf81db277e07442dc8271052a1b341678ec68197010c0ad83f501d6032c6fd821700b60dc473c4187830e0dfc0f241878692023c0ad815906b600ac04783491c6a05cc021817b0b3a15bc042818686b707940b98043263e0d240478e3505ee0bb40ad805900fe01ec120840721461dc410b80cb0796216401a808b0ede1db48ec87ff06b6493c42184470a424c040db8ebc90b3392c74d8f031d8616449354843806a493c2908567036e3ada203c01d0b3a0d242b785cd0c2a155420385b68ee31dc43108ef11b7a00d4a39477182b63a2c78180331f2e022c101876f019647649cd41e5811e042404d81e50ee1063e0c7809a8ee3016400f8f151bb238d403f807b005e3a8c7298dff0f7a3b320f2c09b010a079403d80fa83cb026c08481730086063c3108f268213023c0b9804306e60184084802f08c21dc404d8dd91bb600043b6924d25e637ac2cd86211bc607946f647718086023c084846106e60dfe27084d706fd1186019803502b652144b08e7507ea11822c2c1db0a590426084837309c2135c07b837e88eb173417284cf0f0a1ccc917435d814611d2084c09b06e605cc021818f0212) (ReplayFast.packedGroup 6 0x88aa4bc3310a2651f4303873ea92b17942f58e62a9271aa49635491a55a04f2a47c6ab0e7d52363f88698a913191c6b554818baa087aa3ec5130aaa398c306873ea8f71af49634637a36e1fe2137c637088609baa09c2c5270d013618b85ef009a117aa08d411194a504c64b5411a8f6504ca08547b9a6e0b1c66b547584d60af2a39c1bb28e30cbc851546d83b609121c4c4c7071146ee0dd832f23753dde1908f76a8d7111431c5469a85e1cbaa31d17f11423cfa09fc301283904ee09f800b02755186333845ea7c3464c41c810f27c1517e1628d02a8ab0c2c71b5437a72646e46ec542f862250baa19c193013a07aaa17c8a51156393e8e38e4ea84f05ec0be81e2a83f1ac437d405989fa0162142c11905095076190941985960ceaa0ac7f711424f5a41ec12d0d0a20f2a09c2c505923312a08c2cb1a01502e1b893f589fe4fd2a04c50b1ae9501633386f6a80718ec39353f58bd2199438f502f866240ba994c4ff0e4a1c8c2f185e9265114de31e86450a6d4fb62ce8554a7cb10e422b53e38cce1c7a33fc7210a9614ec27e867e847b06ec3b8824505e208f29e9d3d30ee14f8631d9184a7bf2b541628ae29d870cc476153d385e22f529e7c2c51a09471e18891c6a79709a45ea528d864e1a549468a0ea793044408a875ca77b15ec9de53c7838e09029e2c2b104814f0e13482fca78315d40d453bf8cb641829dec04703514ec67ae889323554eb68bf88a11eba0bc479f53a98d6205240a58d7f09354e7e30c8710a73b052428792c6a73715c4340539984fe20e29cac66b0df94e4e18484f3023205829c5c7f9270f0c6c19d51b7862213e43ce9183236d3cfe1968f3e9c730c9471c5385912620028dbc461236e1c429a4c4f926924f9a9c0c59b0d954dfe3ce81608fb701549a042818fb60a028e3c79d2306464c13e8838855b04dc28582ad27c205b2142d1c7050949863358554a4a713e4188925308c10136110821d009a4da27c2c34d068e119a025c04d00960a2232bc65724c2341232bc6571af21a3c6ba46578d161a546b846519f0a1fda291c6570a461942737c6091cdd02ae98a80aaa6f3173c2144ea3862a3a8c3935377851a01441454f7b832e3dea4b7c32712de1e6a9b9c50d065a05b29b2c3150cea13f43935359865a25ba708c32d1c214d567ae87f6a69b15d42b8828e839f143c0e7534b8bf603341225343a83a091299fc54b0a861b1a996c5a90d8d3dde7bb872e847b1ccc11e532583fa505298fc3c711e14c66a0b832d0a1a4e1a98bc57b0be508f611e82bca62b182c3088554a4d722849358701064a45fc4508e11261603343f581ed048d4c3e1788246a6170c9c2868d83054a05b2982c04b009a0a3a7c8c3150cd23e42981c44309c548462879210a60305ec0c0828aa5f7109421183c7279528d651a8a3900553d76286832d22fe22847ae52f78662504297ac2890afe0a32979c685093d1c4e27a85db0e250b763d682dc9d470a2c2bd8ea28403080417e4f859142360a0d8c1231f0906be0d881af28114bb635582bea5bf464441c52dd89f60ff296dc5a70d854b0e35e938ca583098c6f952538f4a494a95ac4db099a11a2902c59924094aa68d3833aa54f1a3c952c4391063142c41852758c0e49d2948c14528154a062d28614a4fb144c39e873b0c0e398a93ac60d289149be18986730bd61c827b7c685025a3dba935c5fb282d49a61889192a4cf1104351865d1d4d1e1e3c38754a4c70cb428692a9282d4986680868919f1491e9238838a4bf0e3c7f650a3865a428a79dc3111e75496613182ba883b0c4427c841ca4a7227c3895247912622845075233898e132c21451f9862647e2908c3c10851483e26f8428a40b166c39f52038a1e107a900c2f1043547e60cf8571051547ce2fd8422a3cb166c36151e18622464c3d29404a3bb02140ab43e98a26109c1f4873ca35b142c1968a0f026e4aa28cfc32b27ad46760fd8e8ca32b043c0ab4f2d86223cb2851c1f7048246ec06685fb214638428c0c247048216948bec073261d45869f082aea15707ac0f180732525428e8be9416a13f1144387509d889a436284dc5091bf141969ef9064a10713d41eb8710839f45d424b407da84e1fa40e7807d093541963f4941f084538b61318f27232e1c24716505d89f64f92825d2730ca540e6182870ea05f1af439f501b835a0912716c263232e0cbc3858e2c9f7f143c4514fa78cde3e76093828e9f33064410f4f978e82478a7c9c7410d564a943914f8f83fe3a322e9c3c70c0e174a7c6c31527a53e268d0922e9f0b065c1474f7b82460a227bbce4f11553dce1a883e081570ba417880aa9edf4aa46c14f5d9b0641940b64f57899213642024f4783023a2a791c3211e453cfea0b91f91c213cee8c1879d09f2118438880af1e6f17549ad4f31898e4fb2796d1830f3a0c4c27c8c3708c21c4417893769e571c2c0fd82fc9e4f0c4c0cf866d05153c8e449889f1e3f25bc7274ec38d563b0a78ac65d05193c3e0cf866d051d3c2e289873c9e0f06440f14f0389f21c4216dc2db046e0aaa72bce5710f93bfe194816e9df7056413291949dc313e41888ee102c13bc60ce8123051d3bb68629075053a4392770d1b910713b7676e8ba683a701f40e94edd85922da276cc28f1b9611b2768c12d02ad3b3618e831f1585))) (q (ReplayFast.packedGroup 6 0xe9c88b559f8d9a567c1cd83a721b243fc88d9091015a00cc8368751052a0a746a690bcab3f17742ed8fcf20263fac226808b239b01048e6559ba1ba43441d38fd88197032c2da85730ade1bb43778b8b27c638fc9fa8b83165a2e042ef958a819716d42b9856f0aea1bb4377959b16aa567c37785750ade15cc2da8b7116c60b1486c90ed2112176c2ee80caab3f1bbc37685750ade15cc2da959b16aa1aac35885b516e21a145c68b8506421424a179406ab37566c7d38d0d2b1617742c28beaab3b1284434559b84a616145965599a25e02b46a69077053a432284ed09d21e153c628294f1280d3f5e7eb838d1fb13f26283851b244a360a7e3cfc7071a3f22acbc391211d562eac5916e86c320241b0559584fe055482847e78a0a1f9aac9c4fb08cd5646050914f04f64392ac7c8a30d623532ac6c0c7043d47368e68360a6a745bc87690ad222e09ec0209353272d562e8ac844d222d56269398522ab0f474c28b5585a12e0e3484852efa4d24bbc0b65583860a259ca8d884910a6460c3b490390da60cea9c8c263272102ae13380aaab0319a4aa2540b8e82502aabfd4db0ff955f61998738883f1834289841eaaf7178c9c755798bd219c43935577865a4f5aa9ac301283152de28184a90a3151ae184816086b701841ad4dc980663722992c3032a6938fe18b94b6821307fc71f403d807a0422071c0e326493e3e136946a8c17182c7c742f785ee005c2ea82e5044155d601980a0a87f1434a1f528f864e4a3a5b3c12d16cd11d62a284749b5f13ac6d752a986064aa2ab9c84910d14f7628293dd0a3155c67f283a1200155be14593a7051155b61868162a56f052495b556b8f3a54c2a9ac30d2a6955a656e8a0f15f1559eab18a1909422852ab2ca19137a28a48d688cc80af067402b5563894e12b4523556197f2511c5ec555f9b2a2f62954d2a902c5110e08e8442962f14142838503162d55768dc84bcaab71e7423080af062608841788c36a2f730dc23082f122f5222618f88889087141c1968842aab330f462e91ad18a9555e4518422aaab135426f8424aaa7143c24b54dd89a25372aa8d1ed0a35553e2d58554aa9b2f648d68bf0aa9720dc24a50df89d2139c5c750d79fae0e3c7ec4b9ba1ae0e4486f436b86d62e0c2508b8486d712b42538b9a809f013c1b555498a724b2a265c4d9099611aaaa3c30d02c1551618a8726a9e353c445447e78fce146aaa1c50512ce0c849eed3dd108d55062829406aa7f345c2568d2caa7b0ba416f828aaa5f05eca97553b86423822a9cc5850f3211b2a9bc4d509be107aa9ac31117ed4b6621f92d8aa670ea48804d91861a3642a98c30302c554aea95910b0722449aa97c17f043954b6a958fe5071e3fbaa95c39d075243d2a94c4e909ce3462a93c4e909ce31aa9aed3a32475110e221935ca4b3052492c4e7d8f320da473e857d051d54962b885750515548e2b9920aaa4313ac2738d2aaa3f1a2c34a8d30809f0154027551d862a5124393551b8a0a210aa8cc74f0929545e1748290aa1305eca84551586da00642aa55139a1e12c46985511818a00aa96cc26525b140362bd900ca6bb09949ae4e75862639d2a87c82908a9543668f8d9517e9542e66d8e391a6554260be81e0aa0f1e746ca5505a23a44e41ce8ffa9d5715e41b44045808a3aaa544ca8b152e0b24544550386621ad4a3a40578246015aa80c137288147b68f6816ca883141ca20816ca9ff0a743a852fd8e0e098c97e54fd8a061462027c313009e014c71354fb85e20b8c14854f9833e15c42c254dfa9be34c42578d24a9ef099408e810c80ef01dc03c9258a9eb315471c8c3ca9e713ac81c51b189d613a46904e8ba3623a2c17e54f19046146aa77c07700de055aa76c463060a46a2a75c50702dd53a6283831f06fd5386a708d29095a344aa73c31b055553966c3816e82d7141c0b554e395420b2455754e1896212bc68654df8952128469454438a0e0c7ca2154dd89b210a2a6dc8230971536628184869e7f22848bf81f7065e3cfaa44c09f0b665222a6bc4c90c7153569c994d3a5de38e2a62c3292989498632d9260a9a30f040638435242d533e21284e3087a4c52a66c4fd0a2648c438f91db0bc20b7c306873ca7c713f49f1540b884e144ca0585e32461532e190831f1639502e994940b05be1ceaa64c4fd0bc21c8aa40c43524753c0e188879d2306118478180af29010a163238284a98f37e48da8e36a98b45fc3ee87eb02d208d415454c38376205aa60d1b50e2152fe0a281c705811bd62b785770de952260e181e88c831904a448cc68c83190c32054bd8376116c3b854bb96d22d641628b78a8bf517c66354b9858a331a319d1a10c66138aa5bc5eb0cca1c82a5ac197013a0782a59c259055b0c9415654b189fa119a9e5c141279552be3379390a51b04dc94654ad8706126a9d6c63b050932ee19793ac8c83190465d54ab84b20a12a54c50f1b510dbe0ba836f0369529e61c82c5188d52961c28082a9470c1438854a18d46110424a52578b4e495a372c6850dc9527e0ee86fa9edf0cbc0dd832d0a1a2f547b782bc9d3f3a7c6b285df18513a7e2ed8e9e87eb0c5c1fa47fb84b20c6c9c387fb0555527618b86590e454e6618b82fca3274e648c9549b8af617c2142c309050939e60c18e78850b0a149c954998182) (q (ReplayFast.packedGroup 6 0xf2c1f683e7041a00147e2814f1f761c5c8c2827d09a210f4319803d052a48c4365413b8e0651fc3be87c0807b48f4846400580da11ec238829d0f7e1f0c3bd92ad241a473c09d813d05a212cc002947f09da53a2005d16903ba219c828909d0016014c1b69485079600f401993970f6a1ee43be92bb22e200cc813820928c900f67d8900f0316082401c87b50ea21df414a947f1f6e4a1c30d90108017408412f800b1f763ec401b803d0ea21edc0f29370801700cc005939684bf402c897905b00c2383a0f2c31b0f6e21e43c687b10ad206b4342800b1b863eec7d8833908a207941048653001e03fc12f852f1f8a0abc3a787df044e1f243e5400b8f724aec3db878d1b92415c0f2800b1c1d42768ae9013073644da83dc36120f3166c2dd5067a182452489a505fa0be419c89783972281419e1cd83ad2249417e8058fff07263fe2828cfcf21520e6c84b43eb87d6449487f839f225d408613c827b20bd3b9e89b90c129fe41c26eec3a7006a43243de90769bb743fc1d3912e907741241d390409017202c7f5900b073e3ffa405c80b075a0e9c884480ba2220e8c8a0475f80661d421fdc3fb20160e4488843fb871a0e6c7f543eb87d644441c5914087d70dcc1c98dda8473561485441d79202241c16288fa831b3a5c74a81d1212d016e27d8717230a134426d843d0c664e3c17882eb05761cf4365403186c2166c2dd8239031a1bb437790f121d20d8402d805300aa012482890891fbe00f41cd87b921c24aec056803120cd016e77583eb1fbe0eb41cd90e521c24e9420780ad0396408481e9067216600bc02d81d687d73b9c77581d103be0774870908921660e4c036859721ca04a48b490ed2042062c3d887ff0e0647f481e841321dd08e637782391fbe0fac0a9906687d71bbc775818d1dce08e47ef81d121c20d8487486ed21e237742cd86cd0b7607748598597267508e6377818d21d21d7c83383eb21c21bb487883610d9a3774405823910750fae3778eeb031a02143af9067259e072c85992af079601741b083eb21ca4e94a42840f204243b481e802f014602243b7877b041a02ea1f5c6ef06c206343af8085259e4abc21591dd24163b9c775907907f60fac8768e7f083218648775079831a0d8437780850ebe419c967920b0b364abc8ee845d09f601747738eeb204220d4017835f011212443b692cb267a01ec20c903d270643ba6eec44708a2482c02990508ebf1bbc3af80ad21c11d7e37780611bba1d7c8594ddd831a1bb437790f1106e076c8448569006641e48109169253e439431390ec8ebf1bbc97880610ebd202e23d84b48ebf053c94b9050831b1bbc86c90e90dda43c40c68fdf0d92202c3bb8035214e0224030805d21c202b4833418da14e1bb437790f121b2159c874909d06c2166c6ee90e5031a40841ea835910161d7c83d85ba8cab165c32a507b83be4dd4844418d8dde429c37690d921d241ec87690f1215e422402092d510161d7c2b3818d21e242bcaca9088a15f077c296507b8dde377431390e49bbb0d842cd85bb214e1bbc37690e9213a43640ef90891bba082483d50a78dda1bbc87890d90ace43a41b0859b074e0e7c1c68fdf21ca438420780ad207a419c206806321de16ec0ef81dd211242cc8fe87bf23fe4dd483dc0f520413bb686d838d21a5376e884838d22490d862b9856f0aea1bb437783610fca47fc6ed90ed215a445cad1916e9bb71bbc37685570aea15bc2b980cb214e0d843f291ff1bb641ec7769090a0f70e7c8574ddb9bb65614776838d008243849cb91369ddb436488d827b041606221b0d0a7019615cc2b786ef1dda0d846edd117071a44ca1b0ceed214e566406585b50ae615d42ab86ed0b361bbc36695851bb60e3402090e1226e4e5cac4844d0f72176c1b04ddba1fe436488d827b041606243d887ff05a60b3c12882951bb645f485e4eeda14e566406585b50ae615d4376859b0dde48ac358917d26a60e7c776887b0ebe41ea9a9c0ad0d9a41f686c911b212241b483e90bc9ddb429c06585750dde0e7c77687b120f741ec857d59f0142103430d90aea0f715cc2b785750dda1bbc36690ad26a6094c0454eed8196429c1cf87ff20f6166c2da959924561ac48be86ef1dd941f614e827b059d3bb6056861b2b163bb483e840d20e9562e862840d219d3bb605680692b160a74776840d21dd562e5b08251036541ee3ff859b0b6a566491586b122fa02b42b9856f0aea155c37686ef0d9a43b4856958b219a45bc83d827b22ab194c294936ca14f15bc37790a722aa189c8ac5155a2b24504206861b22b5439e219842f1725429e85386ef225d429e36686ef0b361bb42ba85730b6a566488890a70f621ffc3db920d22ba43a4854827b00821d44169829504a245f46ed90c8a14f1bbc37685750ade15cc88895a1214e439c8aa95a380824e5aad0d0a92b3f082c04555998ae61bbcacf91110dde567c80586ef0196567c87485b50aea1bb401a83910d9a42a48ae8751052a5662acfc0cb0b6a15cc2b785750aae1bb437786cd2b3e5684ad190131f9e3f7cac4c041089a09ecac49396ab471bbc37685570aea15cc2da80cb0ade567c7f595a187360e9c848911b21b21b34019827b031a1d443d887b7052a1ffc43c864f0a5243fc0568d4d217a4db48365273a4e60632acfd59f201e) (ReplayFast.packedGroup 6 0x1ecc9cb40038d9a1bbc376803120f60014007800b221200b48208065045e00bc1fd8feb21fe02b4836829d0f7a06cc0018a1c805f446c0ef909104f600bc87f80ad20da103491f8591223100be2cb923f02a641b2016d11b081e43fc1fd81df047209ec0a9803d053a41b2007c6cd0dde1bb4018907b000a002c00783a7071a00b405683eb1ff244dc0ef8567089a08e4020827b272e1ec43db87ff10f2194c294870301de410a016c6cd0dde1bb4018907b000a002c007838d074e0d84017844d005a077c4058fc51ff2103c01c827104fa3eec02881ab081a080c034829d1f6e08bc0d987c10f061f1413e8dc3067e05d4808859101ee3ec401d80a302760f641e7875b01a6040c0b392f928d500be36686ef0dda00c483d80050016003c1d3809f202500b636686ef0dda00c483d80050016003c1c6844d005a08e4838827b007100b636686ef0dda00c483d80050016003c2268567074e00b4020827b272e00e43d887b720ea1ffc43c840f0ca640d42948702805b1bbc83d809f1f9d003e0d6911122ba450400783fb201644bc056840f1bba20ea007c1df215201049cb87b10ffe003c056912f0b2e01b438191fd052d003ea7f9076801710ac40583eb03be077491580ad08e6002c007911122ba42a483b8041053a01a49cb87b10ffe47f40d9915b045e106c824400f873e446c848907d20da1f8c14e8069266e1a7c3a8400ba17a0e7c8644005a0f600c437686ef000a002c007802d22ba43240ee886720be402c85480ad005e072c02e80531c1e416a016c02d0726021c056805a820f077c0ed8fd4810f417c0ee90c080b7016c0ee8ebd03a1016e1d68fd5259e072a016d14f218a0774433905f1ffe55d405080ad272e00bc6e987b8801f001483d803106c21bb4377800f20be01240ef920b005a56448a784470d9a00e40a99074805b1bbc002800f20be41ec0ef80310dda00b48ae912f215209ec2b4805b0f621ffc238815320ed016e0c49375041640ac94f9158805b0014377800f20be0d8483d81df00621bb43668393212e44dc13d8569005a1ec43ff905f0092482c22387b710f2194c294936d02a641c2016c18926ea082c813929f2265003e005800520f61bb4377805b001e00b47a68f691d2a0eb40ef8dc0805b1bbc37680050016016c00780ad005e00c4366802d228242a49d18447007209f482d845d020e1064310915a805b1bbc37680050016016c00780ad005e00c41b0859b0d9a021c1d680a102f64e8c3cc8447007209f482c845d005a4b2c03d81070832411c8a687bd0b22000c095402d868e00b2043c00b03a21bbc376800500b6003c056802f00621b347ff8fcf2746111c01c827d1f761174043402d8d4612440168554810f074408384190c42404201cc29d059e1f8c01c87ff10a1016e8ae914f1f420eb40e89012801f00c43778005001602b4017829d06c21b3413d8569001e482c22382cf00731f943f192850ffe4552017d07520ee39ac1d681d11f8900b61e18e7e801f00b43a8400b800a0d1c01883610dda166c37782e70e121c2c7b68fa51e9e15541d6839302f605f49808dc51e6a3a5c760922b015a09ec3588e6d053a262a002c34706c2166c3779169000a103c007800b05de0b9c38482f90e16385420685552a2a3e7c0bd817d07de088c74b8ec104963e54107823b1261002e0078005081e02b48b480310dde002c7358e130072072c75e802f1b8201d404d402f805e1ef201cc0530092055a005c0050072072c0054039800a074405692ce801f001420780ad22d21bb43778def206637b480c901503a2018c7d8800f203e219c0e5901d00a6383c80b400fa2d21bbc0188005015a40646f686ed206637bc36681ad053a002c01680550ea24072005c40b015a0d84376859b0dde482c1b6948507da0f9c73f9185242a0074206805a800b45a483d803106c21bb437786cd0016021c0ef8129000a40cc813901d2062407c13d8569041606243d887ff08e2054c80c400586c2021c95883cb025241ec0ef86cd0dde1bb4018800b000a421486680390412062c3da877d28fe03bc81d400586c2021c024920b088e4ac41e5812920f6077c21580310dde1b340028039031900161b080870092482c22392b1079604a483d86cd0dde1bb4018800b085606dc007915d226e45bc107800502a641fa007c4470d9a09ec9cb87b7241a21e43c687b50efa1ec43ff800f02a63b9a007c06d001d06de1b080492416111c95883cb025241ec0ef842b00621bbc366818d831a42a4856820d000a054c83140878d9a1bbc3768361006241ec005916903ca0abc02f82d1005e0adc0f286ef22d20b4436686ed06c200c483d800b010e00bc157805f213a4e8c82893b9272d021e0f286ef22d20b4401786cd0dda0d84018907b00160abc12f83cb00be42742238365010e1dbc3b9877b0f1647fc942920d272e41448fe800f04e206ac101947f036e0e6c14bd0490826456a0dbd0670826410a007c00f036e14842948652801f0b3c14d82970452148c16986ff060a093405d800f09f21fac08d879b02c10b46815839b204d097e84e836d0f3200b482893970f724aec12f42afa1920e6c860425f805a017c04341e58dde1bb484e86cd06c200c483d800b22d2166c7fc8fd51f6237046e2900b08561b340f0950910de4e8c3cc900f088e)))) (q (q (ReplayFast.packedGroup 6 0xf0e6248c450d123132153c2f905de090c17a82bb1d3239247658edf054e12141e143e79e260e446e2429782f60bd417782bb01ce07a42ba81890e161c2419c82970aa90b464ed89c70d12275214bc3490366135426d8349093e0bd417782bb0e0e26f450c8a290d2a3b9475d829d1cd106ce0d98da71e3a0e4477c41b38366365c1cd8eee83670e341d38d9c83131c2c38484d50e0e166c36594590aa9039e38584df05f61354266817b03b2039c0c4815303660a5c1a485a724ae0ce42bd8359081a0b421acc3ed1df20e8479c42d187b20e94157c6251e010a5e17a82ef05761c2426a870709b6125c36585a1052e0e641ec41b59d323b7c1ac91fc8367054c0c480e703b2077c1f384d509b6127c15782f505de0aec0d981b51e3a4e8c7658ea11ca23cbc168829d08fa1dfc67d8e2908ca1be21f3c1d902a60624073804709aa136c0bd80750932475c1f380ed2aa90fb61d283ab1de50f9e03a84d509b612648eb92cb0a72160c1a482f909be0bd42078155021a00ac8fd93a507b20e947868e4d1d3a3b14712847d0efd0f6630f8f60878708c4622436f9dd61b5c7d542d18daa1b8477242c38c3e3d120dac399072a189411d41b383660e3c1cc8ef883673c741d28eee8313054c0ef81d91d5a3b5c72e81891e42165c0aa8f55251238ca0c4c1df03b23ab4073815303123ab476b8e5d0366106c7ba859102aa3d54719877f08e611f41618f7c83673ab476b8e5d053a0bd417782bb05f209040d98f7502aa38cc0da85910efe11cc16141b59eaa135426d8c470932129c62241b386921c2c38484cd02f6168c20683390aaa3cf477e857b25fe3dc41e98c40831308c40da40e783be07640c480e70ffe3b5c75681b302a639720d9c06908e20a748fe8f21036606d61ec8f748313039c92687ff03b20bbc17a818910c247640a982bb06de162c8f881b500d24db48fe8df71dbe3b547e5841b1d9506d638484d50e0e136c7248df11cb206d473482d11ca2125c03686cb23fa168473242d18e16137c17d84d5099a05ec1a485a724ae0ce42bd857f1c9a398473382d1081e39520dace59053e1eec0da8e510462106c732436f83b2054c073924d1c8e0dbc1578ea100d649da1b7c15303b2391c74c82f505de0aec073818910c6473c98684d509b60dbc2d38ebb1d52126423e82a119c50dbe1e183490e161c240bd83390aaa3a742bf8eb90dba0dbc75d82a10c5a1a7423e8ea886df1c2438386cb08e60dba1e1c3490e161c24383817b0b06161c19c85551d763a742bf86cb0d863ae423986cd06df3aa422684b486b33b2c0368e9885371b5c36a8ed481cf217c40181d903be062476b8ead01ce3c843ca81df03b2217c0c48ead1006039c79080eb03be3df40ec8ead0e161c1c113823105363dd219cc70b0e1205ec1a385810aa90b462b0844d07a60d62073c1df03b23ab438582f909be0bec26a82ef099a136c0bd834906723bf41688f7d24ae15fc7aa84671ef2113496a803b1bbe039c1208e07045e3182168c1df03b20ce477e833f06923ab476b870b0e120bbc17a817b0d0a165414f82bd05a215542ab857b0afe3dc47bc86d30c5a0dbc7ba83c307b308bc20d8e0687873ab414f859500ea06d43e187f10d3a11cc8eb436f8462170c1b742d19d5a0a7c17c82ef0b460b4219cc3491d5a3b5c38582f909be1c2417d84d505de133417a817b0b02495c2aa8f7d057a168c14f82d184863dd41188c3e8313011c385870902f606241a4824b0b0215542d186250c3e18a47c394851e89092e38582f905de1c1c125861f1dbe18a42d1861523ea3b3a125c3490e16137c38482fb09aa13340bd824b24ae15542c185a305a20b4e30f8f0485a3157430f85b10dae3e6a12fc61f1f0d092e2bd857f0496162c3128eb08497189496b8f8a83130be4177825f04960624113824105a20b4c31484131d490b4e0758eef091e3c72168c7050e0e3b2c76281d10d9a1d0c775418983123b2c74c86291d9e104c8c68df6855f16242c58ea083131c2c38381890537168430a418985360624786848f1ecd062636b829f031215748e18eee85373a8474e8ebb0dae0742125c70b0e1205ec1a385810aaa168412586251d6204a43148ea484970a6c12586250c520abc3dd8f2502523c5a157c10502523d2a125cee529061564314824a85371894314823a852f187c794425f8c3e3b7c75a86251f0e097c78281290c523d1212fc48f1ec1092e76d81291d9d08ee7ad81291e7108e62ae855b1e11083e2cb8703230e022a104c8270f4a36520f2c4310bb636ba0e8c55d071e4a8a0dbc44d0ace194a0c6c4790b261a720c4c58b0b61059e0358485070104ee17893c4820f0c8427595828207180c70440d3861e17746d740cb8a0e36ba043c5bf019641e202dc7f90ffa00e63ce9183104600be4488838801f0b249c3400b8782481a002c20b1e85000e01886ed0dde1b3483d80050016000c00781dd01f24312007c6ef000a003c016c3fb1bb63fe2007d07b2a121bbc3768031000a000c1fd880b001e0d842cd86cd0692103c205802d20163f540838dc52026370445180811f9e102435186b1091a4a4cac4855509c6182c0ff91f50e1a0fcc16f85f701ee086a016c035074e20ec8ae90c9082e219c3b790a923fe4e5a007d11b217a3fac87f8867081e42448208033082e) (q (ReplayFast.packedGroup 6 0x3d8222ec1b51ea90f6615e924885371574028808d1daa0a6c0e8885f249a1174754889707b11176036888287df054472c43d980a21a6c0338e02878718947ca4359836a187c7aa42d3945a176c52942c3811a1c2438293b5256a19e211dcb8d0c062d0a0dac0f109aa0dcc04685752442483a07ac2f905ce03d2075c70b0e0a17c2028c1b501d601449d181b28313023426f84cd07fe14b41fe4051847606240468051024e4f0211dc189011a16fc0da80eb011a08ec3ed81b28477133426d8964831308ec0da80eb1b5a3c841cd8188847706d4075823b073a0fba11dc3c31b3903d607a8220836b03e404680eb09be133426d81b51b961f6c3cc93a3018e1a9c20185bf0baa08ec1618f1707323cf2161c3ab07263c8211dcf1d1eaa0e5411d41b5836a0b0c78e838b1e710b0e1cf838d1e2d06d67778ef307263be2075c0eb036a0f6414b82c3081a10d43cc82d2858703ac0da83d9052e0d6407581b507b20a5c19c85a30c520b0a14bc08d01ce0be41738efd1b960ce43cc85a3018e3dd41108129052d06d607580e7036a3bf410bc0e7011a085c6e542af90e621dc42a877d002202ea0dac0eb075e0ec40da82af067106d60da8ef288170a7c5b543d981d6365c19c85a31b6a039c6d6861d1b4202340d1cdcb0b020be4173886f274a0882075c1a301d60e940bd87090e160d242aa82af8b460f620d1c0eb074a0ea41a78359034601d46d341a38346011c6d341a38a724b2c207857b1b4e0d2404682f909be0b9c0bd80f523f608840158443034503ae07382af0af63dc4075840d0c363dd2157c08d01ce12346d68075008e0d240bd846503523ab402280eb9e7a0e7c7aa404582ea09c419f82f909be03bc07a8e071bbe47ec032802b008a03f47198811089e3d52073c17b0aea0a9a046c0e701d6076c157808d0b560ce4205845d1b5a12361d38f5488bb0ea41d28da68817365c77e83b11df10236157808d01d6076c0738d9d1e420fbe1d88f1c855f117404682af1e2e03ac0ed8f210e161c143128f250af623fa157c0eb03b6102c22e817b08ca15ec2bf82af07de3cf43128f4087df123431283ee891b00d47bc8f550eea4b52157c48d011a03ac0ed817b1dde3bf4232857b055d123604680eb03b61c2c384817b068e160493684651e52187c79044658e161c241a4954e88bb189c314808d01d6076c3848f211ee218841a4857b29163dd2205c08d01d6076c073870b0e1205ec6d68d9d069216ac2aa857b0c4a36c21bcc47906f10236073808d01d6076c6d6840b1b26369c370845d10be49342c4870b0e0a18946d8857b0be2010c1e58d97238a1a6a22ed2a303a2155c0218d96881703ac0ed80e7011a36b41e1c3991b4d023607581db08ba0f0c3c7808d0672160c98d408d80c2117407581db1dfa00d4046876d249a1dbc8ec840b1eaa1b248438f791efa1bac7c1440b80c21db4926840b26423df2205c061081611cc968445d873a1624030927e88331c2438385a905721b2a205c7090e0e16a436044098e121c1c96d43fb871e3752021c70b0e0a18a43128da1008636c21f9cf090db63be21f7c40d04bd06d620682d28257017c0da8f21081a103c7ba8e070b2247f43e2812b257612da0dad331231a06d47ba43c387363d5210bc3390b463dd41e18ddf042e186c7b843c38672168c7ba82f905ce02bc110886f052f188479e40eb81ce03ac0f441b58826381a0b3c7090e0e1b043618473052a0fba075c297036a135417782f509b605ec2ba82a701d616cc2cd8599057a0f0c24a870702ce0fcc1fd8ceb19c61a247d543fb8e0e0b2468b951f1f550fce3838ce71ab2354434a8faa87db32546678c9d058e344a1e1c2f505de0af40bd8575054e135426d83c31e5e12541f643c387363db40b3c7050e0e1d0a075c17b0aea0a9c14b81b502ce039c3858709067215540758eef006a06cc384870707860fcc3778f3487873a84797927b0f8a4aec70040eb89aa0bbc38382f509b60f0c1c883fb057a03ac51489bd0d2a125450c40eb9d7603ac9988f9a87f70f0c1c884cd09b60fec37786ed08ce28547b6844d1f490fee384870707e71b040a486c287df46fc32a43c38e121c1c74e859707863c341f786c10d8611cc14a81b3211a4b9ca4343ef8dde3c4a1e1ce9d24f61f1440a90871df10a5e14b81b501ce05ec6d68575054e36741e1833907de365a1e1cd8f0b2e01b417c82ef0e0e0bd42d9859b0b320af46df82431b6a024414f82310f8a0f0c40a936e87df0d3c1538d9d1b1e0fbc6df81b30b2e01b4384870707e61b048ab86c287e71bbc6e243ef9b3a363c14f91c3069e06ca153c70b0e120d249f641b581ce0a9c7628339036a3b2c2ce81e8836b0a9c762833901ce364c1b982971dae166c2cc8ee5036a1f1440a90871da90a9e07381e901ce364c1538ecb07223a641f9859907dd0fce74c80eb07df4cc476f40eb8e161c1c30a822701d50a9e385870902f60d2414b8ed70aea4fb214bc0e728cd06267aa839d1b4d059e17a82ef0576039c26a84db02f607a42ba8189052e160c2d985990b3a127c0b38dbf1dca3aec7348f2f12663d9a0b3cfbd05de0bd415d82a702ce0fb617c82ef04861c1c7508f29053e0fb20b3c2f905de090c38381671c8e3ad415084850786180c67f41678e0e024414f87c5102a059c73283ed8462) (ReplayFast.packedGroup 6 0x286c0b38431142106d60da846683a346e46d941b78f3a460c9348453107106d623481a38c76043c770418fa2fe233450d89e10a3e03e47684189889a113c770416786960d1c1a684fb08ce4b741ff863b0baa02bc9294165a3061e741a3883924d218ec087845108da2852095c349068e0eb41cd90f2800b159400240f581f203cc479902881df15bc2cd80eb800616da073c569008249cc0db40d58cea4e4204ac30f0bba13ac388408d8dba1d4201fd58702c900ee01f803b0e0a1c1c3a38f4e807702340d1803a80d71ab424a40519dd61b847c14043862246a46d9403f8c5200fc035803b067202343ed80512746010c093844704e20b9c17a828d0cde16fc76b8e331eaa035475685a91efa1b6404a40d58f764cc47be85a11ee901ae01d834f052d00fe01f803b067218a410b80439e4216643108f28807f0dcc215870b00760d1c3848581036a00ec19c8581007e010c3108dad0b3236d201fc62700a20234314862100d63e1c75a852d17ae00fa035c03b0672014404685991ee23ab42968bd71bbd00fe9988de4807700fc313803a807f01ac01f80e701aa3dc201fc03b0856062401f8051011a3bbc0758f250a5a375c1ea8b8081d700fc777803b08560624028808d02cd0356314803a80d700ec215818903a101160a9810c807700fc035803b0baa011406a80eb01f236b2075c0e71b3a03d46de40d5808a00fc06a8f21007e15d4028808d0e161c240bd80eb12161552075cecb05de0bd42cd859f1e5e0f6475040d581ce01140358051011a0be417780d502563ab2022c06b0c4a00ee01f80451dde3c94046818f1b3a4034101852d1bae00ec0758f2100a207441e5837b100e1df4a3f80ef1bf9063e046852d1bae00ec0758f210af60144384861f1e5207440c783cb1d420dec9328e00831f242ca4540eb811a14b46eb857b00a21c2c38280eb07964c5c101818f1b3a08944338ea0844b017c700876f0eda1dec3ff947f23fa37f42098f28831f014404682f905de1c1c0c792211e52090c11d404580a20234385870902f60d2407382251dfa3dc4296857b1bbe11942aa803b1d5a160c2d18f75046208e46d6804700ea01140d4423980be4e22112c40d00a205ec112825f0af61194125422590be1ffc0bd861f1f0e15ec2328eb523e2103c70640d5a3ea35fa035c70b0e0a0624161803f1e2e039c11c403f81aa00fc035822481ab00fc03581890e161c142ba80d50be23c02112cef30c523bf206ac06b007e189c779403f80d60624028808d01aa00fc0b3c3d3170100fe01f857502ce043c0358051011a089495a87090e0a19e434086cd0dda09c479c8f4b1d9e113c04a4225821e133426d846f05363d2201fc0d502ce043c0358189011a133438284db007e15fc23783590c463d24229822486b33cf47bc83d308a62e3a01fc0d50ac6059c01f806b03120d04028808d0e161c24382870702f60d6479e83d3172e244c4868b99249e175c2aa88030c32160c3ff8f7510aa49b42d08ead1efa1a4c84643598c4a0352161d49b1e8103560b3810f00d60624028808d256a0b0c2bf80d50e161c142f88f5a8587059c08792b500a202345c1844f08a63d920dad26d2a6d059e04684cd09b6059c9da846703690a6e5c1844d1e7108e63128f3c836b06d40b3806b031207447a0808d276a3d243828f39089a08965ce85db171d07463858705293506d60468167276a01ac0c4870b0e0a06d41e981d10aea17c42ba8051011a1c2c384817b1f1608942aa859f0b323ac49988f86844b24542268f5a83a30f541e9808d276a01445c1835306aa05541128dd11bd2377c6c086dd00c2382c0e84225811a4ed42968edb1ee23e2c6d886dd111506d6046806b031201445c041679c5e3884028808d05ce1c1417a817b256a059c2bf92f506b238ea0b3c37309aa136c0b384951c7a11e45c2416782ce11ec0da8e170b2e20dc70f4167a56a0dcc26a84db170a125c41b8e1f02ce1954719881510ca123a0b3c70b0e12166c2aa8167122a1bb42268e3a836b1c24383847308f6385c41b8e1f00da49dc8e18815052a2194365848f0b3638ca035c051011a0a6c0da858904724ed416186cd00d64904112885f249a3f2c70b835b1c7a20dc7408e1e86b716241bc406b847215fc384829b011a4ed40da858906e6014438584d509b605ec7128ec506b6125c726806b08f63f2c436891710263a742aa92ad0b524cac1508f0c86b708e42bf829b011a4ed40bd80511c4a054c6cb8061252e1db49268491210e3c3211cc1b50b120a6c028808d0e121334382870709b605ec233823906b60fcc78485b110be218c926920d1f9639341f784511c4a05446cb8359210e521c1388f0d08e63b1424882cf0a7242821adc1b505360d6c2c4805107de11342278ee31b7638ec37081512482399c42f924d1f950fbe26d84cd08ce01440468b82836b0a6c0da8051011a133426d8efd07de119c7bc844d17050fbe0da8efd0536014404693b5256a035471942c38afe0b0a04ac4792392025214dc051011a0a6c246845d1df23b5436e8f670b124b5c430885f23b21ffc92683fb096638bc6d383ef1d5220dc9b58e5887df1e441f744b38b1237d2248d24d0e161c2448585550b523a0474e448d85363d9c7b2857f05861bac7b6435997162e0c3258b5485373be422e83590536))) (q (ReplayFast.packedGroup 6 0x3f6c1c086cd00ce401c2b380091fde0ddc1ba90090c5a059c394869910fe221c942904f0ca6024413d8fd303b63f320b3c53f0a8e0d1c1a4952d200216dc37b8fef00124024803862d07021b34033856706ea06d40b381b307e60a5c4578a570e8e0cf41a5834d0e1a13fc32684e310e6104442a85fd20090fce1a4853f0a8e0d1ca9690010b760e041ec85470a9a1854802853f0c36400c2f883ef13da09444b843ef868e0d34a5843d981c252f21c0c347069200b4803806708a63ee429f8547068e0d24a9690010b6e002437783491fde4024242814f1f810d6ea9e92128013019c1a3834903660f640b3900706b60fbc52383511462002428991a109fe0094531400980ce11241a88a5b09ce22c429f8547068e0d24a9690010b6e159c0da842b1fde369419e8a670a0a000c91b9009108e21342c9862d0fda1d9400485c70b8a18aa004c8570fde203c1df800907010fbe1ec8347069254b4800853f0a8e16dc1a4834d0a1e0fba1adc53f0a8e0f641a383492a5a40042db854d069a0a5c23384c709fa17c480183ef06b50f66033854d0a7e0d241a3834d071a0f641ea829708ce13f42f8835b1fe50f6629f85470692019c1c683a51fe216dc7fa8347069a0f6423384c707df000c24a43d98a7e151c1a48067071a0e947f885b70b76113495b8fd9138627b43668349071a0e947f88347058a000c7fb862d053e039c7e881db1f8d0f56ab18a5b0946292a1bdd3a100590de61a4834d26650d6e51885db14c5019e29f8547068e3f941a48fe107323f9c2db802d00064e847f4847906b212b403389f313da126c0a7846c80cf0d1c29f85471fca0d247f083991fce16dc09580031fd211e42c9825101e203dc7d98fad00ce028c950435986920d349998a5a83a3144c1ad41b586920d1c0da8fe51fde0e2c7fd41b586920d1c0da8349068e44041c8911c82cf0d241a386cf1b45059628383252aa103d68c39396804b0594012816701ea027c09541b782560d241a390f3074a447c0ef90db01420d241a390f3074a447c1f585470a7e16dc9d086cd00064484891827b0c5a039a0c6c091053e1f0c3f8818c825704ac1a4834703a103d60db816501ea0e8c1a4838b1fde027c0b340f5836e059c0128165069244741c8838f1ff644e40ef81dd0142430c07680f5041e4112161c3a924bd06de1a3802522020d241a390f502ce00940b28395072e151c29f8349068e0fac7f2910b03be077486a9099217216dc01ec3470d9a1bc4001910d221e09ec14f803c82cf00940b285470a7e0d241a38167036e440487a83950b76442a0dbc5470a7e0d240db838b07420a6e2dd9126836f151c29f8349223a0e3c2dd913882cf00941a4816502ce054c0aa85470a7e06dc1cf83a5071a097e2dd911e836f0d241a383eb0a8e14fc0db90f320d20e6423d91030b7a1bc4001846d0936558c52d41b78a8e14fc1a4834707260eac2dd90f682cf00940b28349068e059c0db81d183a23f841c98fe283a30e7c1c68fec836f3fec1a481b707163fba0dbc3471fc9059e012816506920d1c48f8167109204ac25c81b587460e5c87a412b874e04aa0b3c3470f3a460c0b384611b6602bc2ea84011225059e0b28347031e0d640959100804b059c012891e805307449344025836e059c525802506f228e2012c02502ce03e40da8a6d09f215342a3853f0aa200a46d984bd100217544a489a501ee3e62014c1b702ce292c188854d0a8e14fc2a8889d113e1d9c3b48d951292236c4fd946f001e0b2c4e789a506264e42012c16701f206d453681b714960c44386854d0a8e14fc014801f00361544012863b0cf620e4093889d113e1d9c3b4843513f628d40078d95139e2524131831327f106d60da92690f4a227c0db816714960c44014801f003600941bc8e37146906d60db8167149605941a48347069a043c12f863b1072224c8bf81b5005a055c26386eb025a125452d88db13f6142c28e425f821e0d1c236424baaba365211cc349068e3f5c7ed4167836e10ac11c824b109210d412f834702cd092e215816509f212e428d84b1094e140428385050496237a11cc0f901ee06dc215816509f21c342a6853f068e10d42f8823910920d6416142398a8e14fc1a484b90a360e941d3838d0a023fc47d78ff30b6e0f6c14d422582ee05e43e541b78856059422381b706f612b425c8849085610d48c18db30baa08e441282252ab6250a1bdc1b7286e269407b843506f50f4e27c87f51b650dee00d8029004a007c51a870d0a9a151c29f8551068e176c2f8891f204a3e6405c8948836f10ac0b28351036e062442484b9086a28e20dac347069a06d21bcc347069a479c0d1829686b70d241a6896c86b31e748c1846107b636ca125c349069a092a161c16714590a6e1a4834d0a36140c2828a3112da290a14bc4fb1f09097e11c8a2c8497235c4b688ea84730c4427c81e51c6e176c26087f484630c8419d4225945a50dc4cd4217948e12a4527418f86221e748c1908308c1059e3ce91831c9649a20b2ca1b09f2059c0b2851b0a0e23320b2c347108e21243ce918302ca49a441c810f0c7611b450a81b7031e44020b3c16708560c441a3879d230611846d980af210617542008a1082cf10ac50d834906960d343d4884902ce2854ace8a190a1e554c210812d019a05ac46641678856) (q (ReplayFast.packedGroup 6 0x241a4834b0a0e05bca0b80cd0842144c514449180122332247c4311c111236096816488ff0c1471b445d9176094446441d1ab0e4e4a0c6c47f0256002450a847f025613b422e800903a20d1cab389e1031a4444424879d272645dc4cc84530cd2457223fc02501e9117601280090e822892227c7411d8511264f0825112d10e761ce8fe288230f9419d43fbaa0e21221f7c51106920d341f743f3813e4fc21f7c14912790fae01288e487b302bcab643d5a72620b422c438fa32251ba1c0d06b072241ba169c32105a50dee27f8f9086f319a41bbc31505190d6e131833125d90d6686b839d0752434219ec63b0dc90b4e180941528390ade12c82c7055b1a3c156429b86960d1c2f780c723950a5e236823d0cf5097e0048a1a847b0d1c1a6823989fa11a2107d1a702c1077e0c8828e83ab36548e984b8836f0cac9ee41b5825a06ce342849a831b002450c956729f903d60048a2481df1a141bc406d8cde38d2033d2250a2900fe00489e0807b0094512402da36a118a00fc6810df9006e175821a8013006c00485470a7e0d241a3803d007e00b41c98067003e3bb42dd85b72742077436686ef220a42dc883862d00da0632016c067007e00f400d80090a8e14fc1a48347003e43cc86885bb0b6e4e840ef81dd0dde43ec01690b521fa09ec14f8433134a0d6c4e7403f8036151c29f8349071a0e941cf8067036e097a01ec00901f20d241a383ea803f0d241a3801f21ee0eac879401f87320e4c881401b807e0d1c033801b0a8e14fc2db83470012007c01f80670036077407790b90366077c016803d222103be1a3803f00ce007c004801b0366077c01681dd0a8e0d241c58041218601b40da913b07d603bc9d0913f01ea44f20dac03f00ce002400f8347003607741c590c30366077c016959f0f621ffc238815320e506ce86a838b21c503d607a809081d7082c107406781f2002201fc01f00120d241a390f500ce42fc0ee803e80cf019c00f834921ba42540d681e3225e14fc2a385b70d9a0d241a390f500824e84377912b225a0a7c3a8406786920d1c87a801f0012077c01fc03f224d017e198823c803f14fc2a38349003e0a6c1a4801f068e43d4004803f874203e488e401f8a8e14fc2dd801e805b0d241a390990141007e004834701f2006e00d9101071e44e200dc3950716442a004c5470a7e0d241a38009047216ec01683470692002411c85470a7e16dc36680eb036a4e84377801b0e52007c0ed803f00be09ec89583912219017e016800906920d1cacb9094807f0d1c1a48009047214fc2a385b70d9a03ac0da93a10dde006c394801f03b61d040338025140e26b41298eaf12ae03dc8d14035a9b6227200fc02d00120d241a38035225a44ac85f862d24f60a7c2ca801e806b0e44887910d2172164c316927b053e007ea4687c280370d1c1a48009047214fc2a385b7036a006c095874680370d1c1a48009047214fc2a385b7036a1bbc9d080eb007e1b3401686cf0366007c00d87470e1a0b4c0ea8035072244b4895862d067a42549a290bf00be0adc93d41d5805a0d1c1a4800904721b3c033842b0366007c00d90f5221e4434316833d211e4d1414b90b904fa0a7c0ea89c30a0611fc27392372436115a19ec033272e15a413d87b710f2193a169c3470692002411c853f0a8e16dc0da86ef274203ac366802d0d9e06cc14a82d3221a0cf43af908e867b0d1c886853f0a8e16dc366801f00364d14160829704fa053c82942d3852a0d1c1a48009047214fc2a385b7036a1bbc9d080eb0d9a00b436781b3003e006c01a8391225a44ac3a89095268a0b0485f885b029e415214bd10f110242e201fc03f01d700b40048349068e43741c890d4807f00b4004803f07220d1c075910f13f60d641298251129a25ec1ec93fd139e1a5453b40eb801214fc2a38347069203ac11c403f8a7e0d1c1a480090472151c2db8003068e0d2400482390a8e00b401f837b225500fe1a4802d225a00241a390f50a7e151c11c85b700ce18ec01f812b13f6292c1a88a3908be094c4a6403f8c7614fc2a6834914e600fc14b8a4b0c96269416985f3129a177489442d38a8e0d2400f8de1234a098c8f789cf053e42fa01fc54d0a7e0d242f8803f225100b61a38349001208e42a685470a7e0e6c1d385b70b761b34acd802d00064e8487e90fb05a60de41ea812b052e17c401f90f885a718b41d3839b06920d1c25384ad03aa42d40ed908b006615a49cb827b209508e6a95839b07620e9c87b41b5868e0d2401641678a22138a095c66707dd019e09581b48013151c1a483470012019ca96837b2001019e1a483470012151c033838d074a0dec7f8403f9472176c539400980ce153429f8349001211cc01f838d094e0f5414b83ef147217c453985db1fe500fe00485470a7e0d2400f83472a5a40042db838102ce0a5401f8297000608e48048695053e295c7e9880d23dd00fe0b383810a7e151c1a383492a5a40042dd85b7036a10ac0048067007e0fbc01686ef0e82402434a8a56807f153429f85f120060b4c2a6853f0be20d341a3846709ca11b40879003004a28fc53985df07b6140c4ab84e1135a0c2401f41678702153429f816713860a5c1f789bf0be227642ed900282cf14fc2a38347069254b480085b7000614fc2a38347069254b480085b70b76) (ReplayFast.packedGroup 6 0x1bc0f58d4c80df0144775803b1d82079c2054033800a0144775803b1d2e01a46e282e705ea3db40378fab00663e9414586f704f618b465889a71102039c1cd8ec11e263cd42b98464806700240378fab00d237147b6803b1d2e00cc38587090ae201c42aa82a70b3e3cd449d8ec080e301bc7d580691b8a3bac7b6800500a200ec74b817d1d820a7c44089b904f20e9c72093a71e2501be00480051dd600ec74b870b0e120b9c17a859b02a20d8437680030aaa3e94145827b1329014677586cd00a205447d586d91ed901460288f6c800b01a46e280771f0601bc0be80711e6a119401d8e971dd600cc14a808d1f4a15f478983a90aee3e5445181491cda0174002407780de05f40388f3508ca3bac01d8e9700d2371401985710ae63e9478993970f7220243648f6c80e30024037817d00d23bac01d8e970e160be438482e705ea01c47c1859f0aaa15c42b9856f2a4a3e941f38f95043a09ec1058bca80e30dcc037803b1d2e01a46e2870909aa0bbc38382f509b601c415f83370d9a223a038c03b1d2e01a46e2806f05720dbc19b406f852a00ec74b80691b8a0bbc17a8ec1057a0aec0568f35211a1f1495d8dc91ed901a677582f909aa0bbc17a84db00d201bc039807500e238541208ec11e6a39b415d822f053a01dc7d5849f090a31120a8c7090e0e4792034cf6d00d23b040c5818d042e06d47b68eeb1f561b6426d818b1146135424c817d08ca00ec74b82e705ea07742b8952502a21bdc8108b5a842f01a4760818d042e077400185be842f01a4760818d03163db40dacf8307560e947a78f13081a04a4291418d82fa062c23288a31eda135426d818d093206d47c18051259a1bf42bb83c2836b0b9c38282f503ba0d842b8952517162e247d2864316a906360be818b08ca155c7b68eeb015a3eac36c818d03ba15c437b8b88831b3db47758fab00763a5c7c1948310c247fc921814f1c81062e004817d1eda00ec74b8eeb05ce1c2c17c870909aa1c1c26d8f35031606340da84950b5220dc44782b90aaa077436686fd0aee15f47c18f95043a3c4c105856b17b60b145f541b59eda3cd40c5818d1dd610647d586d908f23544a4f8b84831b3cd47b68eeb00763a5c17384d505ea136c736849708f60554720828904f232ba0c5c00902fa1c2c3848399071a3e0c789859f0ae61552034cf6d1dd6054c73680691e6a11c443687bf23fe062a034c0091cda01a4775829d05de0bd40d682bb0e161c240c684090b4e06d40018361137215520dac1ad1eda00ec775870b1f06078c37e8dff1202213c789418d9cda06b47b6803b1dd6135426d8fab093211f490a81e316cd062e01d8e9707260e641c68f4f1f063c4c8b481291bde062c7ca407780761c243838b3f187e42ac00191e48097002419781f704c6465c77d815b05ee012c0158077278d061e1c1922681eb0bc41718288813701546e5935b268100fe00480bf2a2100f6004857b2915009600481870135002600488530ed200fa004c009007a235c012886904bd00fe01e803f04a622dc07a829b0606003c22e88c5237622d201ec03f04be00942769443019a10a401e40f5807e097c01e818d01ea09444c140f584be00f40c6803f04a64ff44a94009807a14441a4834d0012125c096856901ea2332095c2d5067503d6012825f007e03be18f9440804b097c01e818d06920d3401288df095212bc46b88d30a22125c1f5814f0479009612f803d031a03bc10b8507007e0c7c14d834909da009407a810f22ee1e6c3ce917f109205bc28d80cd0acd03d611e80f481df097c01e803f06920d341f78511092e04b428f917f0fee002412f803d031a00fc5108563137900f612f803f069212cc2b2812b05a203bc0048a21119a12bc0da8a150f3600f414b834b821e45da077c2d101de0d2a01ec127001208f401e434b892215944a080cd0afd0b46248856505a22504066834b0afe04ac12f84a7095228822bfc56504be00fc25994071152208c14d83490972159e21584228697159412f803f02560c8450c8a5f096215a4a8d42d18696286412f812b14be12c401f8565096615a428c884711420b4414a82531bf2159c4a3456989da097a1a5c5650d1204ac0048a20825715a4423800904be12cc27680250a32146c512812b0696559a2b4c349007e097c2b288a12a821a148bf84910a3e04b424d832109661cbc00495650c0632ec4b4456792e63cfc4e343d98f3a0f622b2c0091451158e181800e8abb1a24a03455b813e51722acc6850f9915463a48840836b45fc450851f036a501a2a6d1d312cd032e30d80ca80cf10cc0338df886970a6c1a4834b0856480a2a3c303046110a614d83490696144c214453f8a0a37e2081c32b02050d1e033916c852f14fc2a88347052d085e10b84af0942297a297d46323ed14b607082448a53451c30f91428a473e7c30d8f9489cb1d8438844cd85f21332168c4e505a229f434a8a5e897b46d425e4521864e382228ed4c1282d1396168868b0d1e299a266c03b043912de19693dc896b043c057815e88930c54a07429b8bf6002412f829b0856112451489e109da54ea224c61300121122106c30d041a058a259c5050a0e23aa210c03b05f20b9c10e429b8bf6002446689e1063e1084423825f119a141c4f082531b3224fc508829b00791086450917f04be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0a09dc2e9027515260a4947a8a830cbca61448f80764d12232c4fd0b45035618a80d4882313fcabc420785d6081a0bec17d08c90dbe2f38e5a867300ec73b43238076362a0d7c03b1d0d05d60ba81ae85f31c147c442ef85d23a1216dc2c50ff50ae628782ee809f3aac02742a786620dba13dc32305b508a619c9346843315bca7c420b86620ae2103c2f9054d075e2a9820a830310d40dc930702b605641c2803f00560d94925417f8a22488c0ff84e482f70f0421a8e1c82e71444272873a82d71d0402c40279f4e372c03640238822146200ec3170bde4eaa00cc01d0e9e05fc0bd80272a5e087c8bc82ff062e008c36480af02d60c74063801902e602bc0be817b0dfe11843cd87a5113e20e413a827b0fd608a411580e9206d05ae0bd898712ee16f427c846112ba1e94103889f100225fa013c01d0e9e05fc0bd802702d60b7c10d80f304a2542447b41738b8624920b5c5d5002e05fc0c0816b0e0a4e620b5c17306261b241288173062605ec4c389770b7a23dc4ae82070a91009e2e18906803b1d3c0be817f02f6007401380c704360b7c40b40278046153c2a0817f02f627940eb817f09ee008c2ea801702fa06040578219083a280c38282fd06320ccc50580e9048a27dc2fd848e804705ec0bf952f043e45e418b80af018e280c23087a5113e171a00ec74f02d600740bf817d065e09040bd85c3124a0c5c074821a803b06040bd86ed00460b2400e85c312420c4c14586691249008e31983030046027c01385e114de195447040278a9e15040bf817b004e02bc10f81d784360c5c2f840278c660062011c17f02f6249418b85e104361b94487401d8b86075a00cc019003a009c01192a90dc213b451a46ed8b8624020b5c17b02fe05f43868f0302e61ea416f831304821b2406685bd02d618cc376416b82fa06042e1929d1166246c096816a8b7b0c0c2de474f8b8623ba361c6c328dd1d0e6c28e1082e7153c2a0817f02f6086c0b9952e8ddb2304a7589ca8dd7096494646e5815e1b8627b92a88a9315242a085b7284d1b6e39287270de21d222e2c8491b3116c618184f702c108de2509440840f05f40a5817d0302081c35583310579081e10385c31255081e36485b1285e2c5c37f830302fa05fc0c0817b2a821cbc34286db0fee1fe48bf879d2306471c8bb8461232653cc6d98277015e1fac10382bd0582171484082df025a086c11b851f15391b6ea17872f09da0c0c19d91c710921b56310851a8d9f129c434447181fe11c2364c5c311f51b1e14581a305111b0e3fb917f114219ea360c3051ca61c3a357c4eb071f0c14165838f10011a7e8e894b68d3b4b7c19d4565826e1592349c3030ca919ee708934b282d19e625784748cab141c276833b25521fdc3fe80af22fe208c0b7851b019a194e21580fa8c670c7c18d88c08c5f13ac28c4623800a06e2116c8a10fd608b4397461d861e17742198dae8c3312c4a2345e18bde0c5ca9745c7932251544f245c582fa060485245c3813e54222dec2c51e064e2a2d8c31f0642239a2d4c12d26e5052e0a4814a8b47199c8c245958a22524a2c9c74923b5162e35e880c8b130b14a594587852e1d622c1c6b908f1160616294aa813b02740c981e08aff19d49b0456b8376484a2b4c24704be0902266c26300961c2401d84cd047a0a2a2b3c6b12979159625292a68abf361c0b6455580da1e647d341d983b245f20ffc1ff2af5148e21a88348a2f073c211812d0bf6498a278c50308e9139635c86b3011d136e3d1854689ab1aa432c83cd08f1116625084390a2e486c22c403d83ee47a412091af007a086a107c303041e151a259c79d23064f8224bc35107b91246096847ba2fe147a23cc5110e6d112e3ce918324d2466c38743d589e604641ea43cd8c1a181c04743bf862e527471f91db0bca023a056c5a123b6173405642618b9a168c047410182020a641308793027907d68bf87ed0fd605bc05485c5079a0efc0fa43d189e240e418287110dfe1464424879d22ee1184089844b022e028c993874d07a21de4a3f447589ce146222ec8a511521e743d6845c88e3224c44e917f0ece11760b78429a4d22044230429fa1d2457c14f90c8884b141c8f68516883318bc37586c68157144c1e386070849002600480aa8817002473a4409801254721f7c0091e8d0fae0048e8a87d30024a6443e78012502a1e1c009299d0ea600494cc871b00249304371801252521b7c00928f90d760049496869b0024994434980124c5219bc0091cdd0bd6004927485df002497d42d180120fa215cc00924f90abe0048e88854f0024759429b801238b214bc0091cc509fe004837084bf0024a45423d80120d7210bc0090d5d082e004847483cf00248f541b5801251220c6c00927e5062e004928282a3002493640e780121782056c009245d023e004855480570024015408d8a221aa439b4077855e194a024c04900ea4b2c24e81b906d901c6275850509c901be0a7849880d3094c596405d8ed2504a002c0050e0a1c1c3a340519d8a09ec7844033807600cc7398e9104fa386a019d25b04f609fc710400580763a5c77580691b8a001402880331f06157c03780711e6a10240568f6d1cda0ec402e808f1d8207acac7407180760cdc74b406f80663eac37d80331f06001402880691b8a00ec74b83371e6a) (ReplayFast.packedGroup 6 0x21c44118253165a2e1c2828d99099a2e0437883f489ab18ac296823a899b21c44118d9904a62e0422f8b2c853f16cc2cd859f0b321d0423c87390eb20b7c2668059053e0dac5c344cd8b662d8a247c5cd26f1006600c84cc80a300640284173803205ca0bfc01902fd060600c818088ef00642c34261803209821e6c0190799117600c84e4815b006405643bf80320efa210c01909a9012e00c804a807f006401f400980320022204c01908110fa600c83e887cf00641f343c380320f0a1d4c01907510e3600c838c86e300641b842a780320a9a1aec01906b90d3600c834c869300641a4433780320cda17ac01905e90ae600c82b885a30064168420b8032082a14dc01905350a5e00c829685f3006417c427f803209fa10bc019042d079e00c81e6836b00640da418d80320632073c01901cd023e00c808e805700ac00cc5c3120e006412988ee8033080c00c42ed85da135c39e43d181fe00dc0d742e7914245fc28682e702d90e8618992fc86c304b49794323a2da1e8c2b142fda2fe22849b982e7a7d2360a15ac1951c310ac621d850f055b0e0c03540e5837a039412242559a9a552a11ec4ff0e4d08a615a82b105f907d607f80630e9906be03180a324a90576040848e829f06e445140f98d4a09ac15f400b887a002a045c3612729000e37b80030df901460ac818d05ed00f6190850528d100ce197944f03ee09040e3855d23d217ec2668771044e00f40198a8b16f64ff45bf926316fa2dfc2938b77065a14344848905025a04d409882bf0d0a1cc445288a90f3a1eb423092691c22028c9594033807a0cbca2781f70482071c2ae91e90bf613343b8805100662eb49fe8bb1063e2ea427693dd0a4e2e8c2538b8a80674ff4197944f03ee09048f483d1038e15742fd8771011600cc5d7408b863e0a5493194171eba22a4a17879b0fee1eb447c88fd08c249a42a38e11014603fc01b82cf00c64af2019c32f289e07dc12081c70aba47a41e8877116be50dc5cf8527174a2eac28584f9063e0cbca2781f70482071c2ae800100660bdc17e82ff03921dc410182270b7a0794045816d055a043c09684fb057e055c35280f9248a08a41b18569043d022e28584f90dfe0c7c77092ef02c21e6c3ce87a50ff2212444f833b0a3621a46d9827508ee07d2028c03d065e513c0fb824123d20f443b88a9703ee1dc4543832f289e133454c8241038e15748f485fb27fa2a6c190942f0e5e149c2848a92807b0cbca2781f70482071c2ae800100660bdc17e82ff23d20f442668771007a014454c8a870c860b2c34e832127fa2a6a028c32f289e07dc12081c70aba000401982f705fa0bfc8f483d10bf613343b8831f27fa01440458b5f11f223f4286872f24c63d7427c88a90f36224c0b087ad08c603fc708806308b9022e18f864305961a72028cb5d17624d5409f403d865e513c0fb8241038e15748f483d1099a1dc45458b7d16a64ec49fe8b7e80670cbca2781f70482071c2ae8001031a056417e82ff018e02bc8f483d1099a1dc401e8a9900662a3a01ec03d00a22e5c5ae84f702c61e6c18f832f0dc232ec1658bb1175a05049764051807a10742ed82ad172500f65be8b730067176c20e4001865e513c1738709007a07dc21085d5099a1dc400080af083a2a62000c2e7065e1c2401e80af08421c2c8f481f7048205442bc856f047a1754383944f07a2071c2ae85fb099a1dc40008051060200cc087814f057e1a14045841d1761022e18f850d0e6222943ce815c80a310745ae40018406089c5a9803b00a203cc07b82550fa21f548ff92bb011606bc19180a1074200022aec32f05c209a4135818d0079133619781f70482071c3828317099a06340ac93c2899b0c5c382832f03ee0bdc90c803c87a30c4c26642ad855a2e3c1e884ad17010f462ae8b5707a209445a2455d89da141c28c88490f3a0ab49c98b8e87a313b42838519108e0f445cb85a30aba2d941298b2f062e1c14487804a8b470c7c27685070acb0c0c011455da2fe0b2471c9359172a2e445cc85498a221aa43a083330e750f4618f84ed0a0e1464129884923065104a3b8063055a2e3c486891107a111c6165802285ab14442a442ad8aba2e54223890d122213b418f8507055a2e5c18286af04a616f42b28b57165e05bc28f82c9024e0c4c0318b6527de18ec81c84711dc10ab62ae8b9509fa168c2b282d506022d5c06a857f16ca0ab45c845a385960b245ab80d516c915962ae8b9509da0c7c283802309622e022aec55d173215945b285a31142505c30185e08b47141c27685a3172e199c27e879b108e14648bb810f230a2e442538b808b4715945b2855d09da141c2f888471126168a2f8cb99063e141c8bf88a102de505c11985e199762d122e3c6b1273915962ae8b9909da46b45c885c70aca2e5a2e3c43b09fa1194353810f16ae0b1410745658aba2e648d68b9106061594a3782c50aaa2d5a2b2c43b0fee1fe46d484c7096515762ae8b9709da141c1298b2f0aca2d9419886ab0b7a147c09682bf05c2171c28d8251109246dc5a245c7a1ce2e022dec7a922fe460c42385a3a946189c28d45658aba2e5c27685650a3e05943d491830c4e528a2b2c12d026e16545c8455d82d60c5c1298b2e8aa717ec0bd42db86020b6a19cc3250ac9014602883388a9f14142ae42c38742)) (q (ReplayFast.packedGroup 6 0x13b43e086d30c9e111c26d84ed0f82141c28c82d9288204b4423882f09e21c343768533000e0d142958525068217c4a6c86850d3221fc44392850eee193436b89d30582248c8ef81c10386027c9658d9a8daf199c7b1464f89b613b43e082d70a0e1464424879d02c220a4423882f09e21c343768533068a14ac1a086d70be2536434c887f0f164a14327939314aa293422789c08c9f136c2768533067e004c00383450a4a046c32784548daf1bb4369ca650f2a2972278c4db0a0e13b419f83450d9a1b4c3f887c10a320b5c42488530f3a20a43b48161021e1b5c27887c513e2291400784550ebe2712278c4db09da1f0416b85070a3221243ce8161021e0b64a20812d10a61da44148847105e0d141a085f129b21a1427889eb13825064198938d133913c626d84ed067e0d14278878f08aa26d44c9875f8c760dda36bc6cd09b61fc43768a0d0f0e2992369c4db0a0e13b436989f10fa212742588a168da7111c26d850709da0d141a084a90be252dc3e088471092214c16c82d7105e1e743b494d902c21b5c4da833b28321b4c4c689030ebe19d404f8db88daf136c25484ed0f820b6416b94b710a61da4424879d02c20d041a28847105e5364a20812d109a206c22380d51076506434284db0582277c219833f0682277c45183b30dae3b2241dc685025a0b5c16c8013000e0d044c9811b06761e2c36b876f058223f48ef809f038236ac90a8d9a906f237425888ca9033505c70893731b0617ec40c407784fa083403b46ed906e136c28284ed068a0d0ca2688490a3610ac38093270f52229446394170dda38449b98d830bf627c440cc0cd025a1a1440c483789b61414276834506865134424851b114a0c84415c6210e5d108621094d70799207e26d843107ce279a3eac26b1bcd1f16522899f0de3136c9c981190f3e20ac3ea46c98d5a1a8c04745cf886a4cba26dc9f909b629ac3788a370d9213cc27c8a4914e2199c2e74791887652a2364c8d913f21e443e28a7506860d1438087d71152501c34284c50f5e1fb43fb8547106e1b247088979054203344e694bd12391bc64fc879106860d143e28a750e0213dc3f683210fae22a4397881f0de11e463e2879114e9136e3e28a7509b61e4628688d889b724744fc87c514ea136c4e6879112f2236441b84f309f213dc5248a71146e035438289a30ea20b4c52c483793f21f1453a83210e020d141a187d7098a22a43d78d888f23136c4e688d9037627e43e28a7506063dbc36182630f21136e4fc87c514ea0b2434584db280d1df61a283430ef91f163e289f88f1f0d141ea45cf88be1e3a271c303026e142c2af42f988823a9a176c7070e7a0bb416f82f909c6173c8ed428584b20b1c1424833862e1ae422e81b50bd6067c7134831878e179443547cda4ce3c3c04746d18da21c3a3b6c4fb0ed905c628987cc80d7143c1c1806b093605c4a6e482d91a212b44654827819a10ac40cc4d31c39205e39980ac8ff71fec468481593fe12bc4f54813870a554a408ca51095a288a405c4a71445202653c84b11445201e53084a914f1200e3d48e389003128451747fb895e23723faca65094229523f8c7f114ba12bc52247f18952128452646ed868a0d0c916832d0dd91f7e4f884a113d51f5619f834509ce115a20ac6bd082a40ba3e2c253129609443e247d385920b2c4eb92c11355105620a849e8fa30b2416589c501aa267a3e6c74b0e751f169fe89788c8f10c432347c384a222e23e0c3450686141c99347bf84a6256a3ddc74114191ede25c881910951ed607081808f6717ec070817a8f2b1d047b547918596268a3c7c25312951e1e52a84f18a060cfc1a284e70cf213c424e88490da6543a24ec3450686146424e884705ae1fb234fc4eb0d3e200224ec3450686008c16c932680eb01d4aa4849c89e30d141a094d923aa13c23bfc5af0dc51df693484f925f11dee90285b68eeb098c7b7476d878223c421d815b02b211a40a38385279911a60f3802b06ca11a23afc013001a001c08d878b050d1d6600287518372060406f87d28ddb1bb423e8d828e9f49e409e47438c42505a323c33f06860c1427a874287ab191c1ea47438bb61fd471b46f1867e0d0c30d862107b91bb61a28343098a1ebc0b646e5860a51ba364d37302da0c7c5064641860a1bfc1a283430fda1fdc449946f0dbe40e2319c5db1b6517c61a28341026e122441987af1c7117863478325026e20c22d3c3150cd23e4a024c5a70091170e19781bb048616b61788f6e8b4735b46bd94371991161e8bf88a10e850dde13183768b0b0d0c1a287ce8abb05dc10287868a5b0c446d7407b80f6485226bc641198a35a43258d7689ab16cc0c89179043216140fd865d011d1336197942a853f0c84182810709d60cec36c86df24ba550211dc5050a0e2c42065c2e9236501a62d98599170e2dc40348b8d151a0a7c2768507063e2e2c2de825302de2cb406693ff04a22d0a034c7290b662dc406580690e8d032e2d98a8d0e5216cc5c38b710b36167c2cc859d099a01a411d8b8b09aa0c1406544cda2e6433c89a884524c501a62d984cd00d1135621580e1084513362d98b87099a16cc14f8b8d0b3e16642d684d70de2117c5c0843109d21352272c61b2a75135e18b8b8d07ea01645c090df08621356a9d861b09a913362d9829f171a) (q (ReplayFast.packedGroup 6 0x1c3e086ff0022012404f89268093136c27680070f820b5c283851910921e740b0810f05b23b44a204013813e03ea003c4db0a0e13b41a283430026012437f8311098a1f5c2c287a5113a212441c87111122001c4f540498026004440884da8027004426d80490dfe05cc404801114c2004c38384db0a0e1654502812d0a3e45fc423875100ed05ce02486ff0022202c26d40498026004426d850709da0d141a184c50fae1ebc44e8173009218ec41c81cb08e638e440389d70d5619ac32d835c83970d0c1a284db09da141c3eb889d02e6012431d8839098a1da43d78013002229840e58303063e0cec28f87d3025a165453c41cb80220d0c1a284db09da141c3eb889d02e6012431d8839140905ce26d850709da0d0c1a284c50f4a0044087877d28d6049c4d54049802201241818311140901261a1834509b613b428387d7113a004402485d51b6605cc51e8717144610ec2538a6082e7136c27685070b0a1712024c4db09da141c1a18345098a1e940b180af09961614424851b08561f5c44e84470022485c0248db300ef366451e404989b613b42838343068a13143d281630b0a212428d801107ae28f44f3800786860d1426d84ed0a0e1f5c44e88390b0a212428d84c50f4a058c1eb81610ed214d429980070a561494298831f0676190403b40138022136c28386ed09da0d141a18a810dfe0c443be84c50fae161408787a5113a21240b188390e22146c05790830c7622442ea842b1482417452a40118022012426d84ed00261f0416b85070a3221243ce8161021e1194376817314f6214c3b482d9087613f423586751362506450641738022012426d84ed00261f0416b85070a3221243ce8161021e119416c9441025a10ec27e833f068214447b58f1b1dee11ac96393130e2a1ccc7a98f590c2e3d7a009c049002210ec27e801303961444102945702e61c8c32f82b908f2160c17642b9815a098424a41738a220b7c172873d28a605ca102c511087613f4382871f23b619c416f82e502e6514439e41cb8026136c37681cb057229ea0e5c6ed0022016450683170f7d004e00880490e0a136c28386ed09da072c00982ff14f611940878161040a511217fc01309b61bb415cc4b1144d004e17f831f009200440e5836b002645fc3fb9419001e0b541bb401389b6141c276836b0026146c21580490a220c7c008843b09fa147c0b7812d019a4b1c39986b30d7a0ed415c9418876b10ec27e84db09da0ddc2b182b98ff21e740b0810f08d619c415c437789fa15fc4c64013863e0044223804908e6136c2768013001a001c423884910a645fc3ce87690a3e0584a0c800f0e9e046a1b5c0490a221d04008870509b6141c276836b0a360944a7488471302094c066917f0666254428f91e9025a1ccc963436b89b610c43a88a3a85ff1bb43dd89ff09b612c44ef42058dda136c21887511481072e181830909fa15fc4c9401189b613b400882ff03960b5c181820485ff004426d84ed05b20c7c102c2050f81072e00881cb05fe1bb426d8a2714261d042578a1e85ff1bb426d84ad096229543a08a4c840b1bb426d87bb1029072e26d84ed0a0e1464424879d02c2043c4298769288204b4008804903961d0410282ff13d6003ca0c89c1133a0cc496142ff89b613b43e08ed309b6141c276851910921e740b0810f025a0bfc048890885ff136c28384ed0a3221244148345067e115436e863b0de21e740b0810f10a61da4426881b009211cc009800d000e0d04007813d255a1dcc8ef83b513760ddc4cb420589b613b428c88490f3a05840878829067e0d1452689ff0de2115412989a90c76254414781911245072e376892d0123027c0ab401189b613b40088f6b0f81004626d850709da02441a18345098a1e943b487af009211cc17f8303063e0cec28f953122ee05bc0e587f3040a00420e5c533001a072a008c011001a14c41158757257d0bfe26d84ed0b0a212428d86ed141a207c40a41cb84e60402048c04909b602440e58a4d095a287a0e5c4db096212bc50940918dda136c0e586cd06823ccc23986ed0a66003429582490d5220141998fa90fd21a5c75f8887209e024477441cb94aa12b4513404989b617c402487df0be2136c02487f105fe1d040e583411e660cfc78882d909e2141c276800700ea370c1b5851b29d2211c8bf8655114605b43de8ebe86d7136c3f882ff08620f9c4008a2a8397072c2f884db0092141c2768345068613143d7864d0a3e04b40ab809f06d5193e33483768c9b136c2f880490fbd13c62f884db009213c20e5c5f109b601243f882ff0e821c140e584f186061f7a0e5c10f09b6141c2768345068605843cd879d22fe1fb442482d90a3605b40e58ee885ff1bb43fa84da83970cfc29583411e223ccc02981551b860eb46fd8ebf0c52072c7c04049809213c426d85f114ba129c50f40498be2136c28386ed09da0d141a18049098a1e940448a65094e289a044c66709fa136c276874102d64f8c16f82ff02c2043c236846b0af2134439d873d0b9a09fa024c5f109e2136c32784a70dda289c33384470e0a1c34299833f001a001c29283410e8205ac9f18f111e6635f47d182e105be15e4326922910f609843bb8739011201246e1464f8cce1bb419f8a650e8205ac9f18f1105c20b7c2bc922905a117c627884db0dda) (ReplayFast.packedGroup 6 0xd1e28283468cdb499c336808e84c34a6c13048779d1a06d2439c43b09fa039c233c46708d6432c39348638fd2218caa94871909214c68c1853080e7388c0c88f0702aa0a24131807290db0c440f24531a7aa14c21b4c4e906d106de30181b690cb10cc08148638fd25462385c70b263d215e219837e90a3215c9404583a8ea116c428407380e6054c2c148618f32363410e42c386da4fdc161485f8b3e17c230ac5cd0b32185242dc577052109be1c1826e90af07ec76347338a221ccc24f4837839220da42ac70509fa23c20b3c70702cd21462f88220847310ec11c484f898e4b92422c511205d20ee36b94a4906f1afc1604831832203d48d1482d82ae204c0f3481f85e207ec15f86b7011d1b1e0c886c68faf07a43eb81e08c4b1b241c686f68b7715142dd402f8f5245fc3ce9183108e00ba294c5290c3618948a24815a262087a318c1911d5e468a2c1c7e92526126a1acc3591735007e8cc801e8af708842bd821a889318c49cd43a589d613a4639426f888209bc795808e8453062c11441d189da12b40e8433f87620e947f1424984920ba404686a9067d10863068582867f38fc210833e80730c4401c43698862040a156c44906d2132426382ac8073229401c88a890231b8c15086e88aff13f42bf480b99a633441a88cce90131e5c2f89580900f3dec06043698be216e2027c3690afa013a1b1c67706c501fe21d849500fe4b1a25fc4bf0cf120062ce849a881313fc20447fb866e05fa01ad2c5095e00d23fac5110e824bda3f9c4c50ef11fc6577939315991fbe21d84fd062e199c232923508be43aa3f6cd2d272632aa3efcd0d272632723ebc5750b6d1f4e17092008fa3146c3e2c84910a61da429a47c389fa0f1c1e480e703ce11aa3e0c31709fa10ec28786b30d721ccc2f8883101ce1c9a1b7c4330971050e0a181470dae062ca4c4367888217c2064c7950192103c20d840106de0d9c047478782b24c0a060c787018200aa3dfd3a327d6088a3dec31f2a691b0616486c08f77176ca51437f8a0e0dfa20ac51108291ede62c84af18a5118e55f8ac708c62b123d7c321108e3c7c4294797899222523cac5ed0bce023a3c3c78700550fde334845e873b0ffc1fb8402858750ec161839d21e51e3e25684b88f1710ec1c686c906c70d8cac947878316487a3bec6ad29591dde22086388ee75374aa9476da2fe22849b98d83025a1a1424d8d4d0cf51d7e0a493628ebb064404bc09728691d6e1288ac48eab0c04a09475390a61da4a9a46d7828e1b5a3a7cd211a32376464f474da88e336a378c1f704351bb657784af15e91a9e21d84fb0d4d1b7621692368daf050c01546d38436087c2b791148d8f03d49e8828e8d4306448d1821f0e2a3aba34cc60b01cd1a5e0e182e68cd716641224655837651d2328c5e3042d0abe0e482ae80b30c5c02c464d87b60eda323ce3f04fd19062578c148c6b09fcabe462f827a4ab400a46178e820cfa2f8c5eb0bca023a2e2c6691c55161632885628abb214c02ec30100b914de69a951f19a914d618291c728dd0ace15986352659021e184816280071bdc00180870df914ce2ea8f5689870d94236449d893a130a298c79d22f514ae38492188a4b067c0474007800e15720fac00703e906be00381ae8853001c21444f1800e14da272c007279105d6003817489b7001c3aa4015800e0052265c0070eb91316003874c8987001c3f744b3800e215a24ec0070eb51226003875287f716bc37343d78bf63dda185c30b03c90f461228be103762cca1dfc263186d0b4628982d08507130c3f58e7905050ed63a08e3f05a31cec35082d086ef1fe42b1436b8626064413186c6868b38dc218803486874b4c8e8867886831394296433f884e0efa17fc19f05150bb603180cf05b31e748c182d885cb1fdc4238893067618bc36f94f285b3001c18884f924d2058c71b80ff006e4df216bc32d0e0245fc450930b0fd50ae611587ca82e7462c3d1800e81133844044953082730fec6cc4089800e0f448bb407789ee0cb4370896f2a6101261758f5c8023001c321806323563b8444e80ff022a1d9c09e846124721e4a006c79b108e224c23090830a35001e00384db001a004446a84a7119500460068007118e1bb447484db002201dc46e80490ff501de00381388023001c26d87f9001a20dc00384db0f3a003437688e90022238c044882c8023001c46384db0f3a45dc8c1800d060620e43238451119e234427d84b2801b001c26d800d0ffa208c03b400d800e003446a8011118e1bb4474817311ba158c46181cb86621af40b84173800e003446a8139918e1bb4474942d0f85003600388c706061bb447484db09da14cc00683450a560d041a1850310d24c9c24e88471092214c16c882f0f3a1da424494d922ee04b434282a1118604e4198938d0f2e22fc44294190d310046376800711d21c1c26d8511002205cc3b688cf085a232a0b9c0110dda001c47488c709b612e442488530f3a1da48bb810f08ca2374024c56305aa230a008c0070dda23a4024874111ba00444654049800e234437888bf062a136c0248077897210cc4654049800e231c37688e9100a230c37888bf09b613b419f83451092214c3ce88290ed245dc22a8563021e18ec46e828d05d20922008c4db067e0d042d784330f6e0eca003c4db09da)))) (q (q (ReplayFast.packedGroup 6 0x152c8f18251188e32241098ac28833106460f8d75049e478c64044198b962c7468284191855172e8f18251188e2f0420c8ac28a9735e458e82131a0908a604282291d8634ec295c25318560064252c251191908a604282291a6e34bc69d91e30416315c29c853b049e2fcc18b926f07d232942528d26845302141538019045212061288c8084530a9c00c822900320944646831723c6082c29c853b24de0fa461c84a518f10a9e1298c2b23c6245a042c0850e8234ec58e8d7504a613dc61582a71a0a38e427182c50f5233243ce84b517550a9e3a08d3b04a630ac1288bab119e3232042c085054e12045798d371a5e335c27b8e39056e1ea4652879d16f212d618b84b489030214153874927fa3a0c49286e128223b740c8809f03d6078410c93f687770eec2ff85d903e6172a153c2a715e62fcc6978cd70833534c6ca42a78e920a9c48d880d0c2603841998e830dc2504476e83152862091ca2580e5037e0bc420c8f7b051a047401542a7879e0a9c05c8c26879f02e45f942a781722ab460f8be304270b2427140858e92247c9fe8085042634dc114c2511911084e3a482291a5e13dc5bc8af30e924ff462b8329062e0cc4289809f01e2329404384a50f361e84693917f0eca13f472180cd079e084c07d842b046624ac816862b0c0e17543388726842713f418b833101ee02ac33887270baa084c2f580170a560a9a1e7c5af1a2108a69fe8229070309445a54229a7fa03c4181890d0f3a1fe411482cb0587094461c4229a8de0cec18e8ac281e3236413181fb1f1902163a4891f0a2602bc4938d371a5e02140a98b790282051418b83310e0a0bdc3508ca5094a349c27e80f1240a24140d0854b0cbe0a5c98e40f182820514a19822903d102163a4891f124e2de43a4891f27fa144c4938c5713ea34bc69b8af3016602dc27b80af0662027c3508ca50612129469384fd010a19340b0811104e63444495842f0b5e50cc0f481eb114606543cc82c301e20f3c1c08fc2879f142c194813509121dbc8ef8fb51b563fc47f3822b09020f3c3e3408589fa027c69b83310a2634442d7892b03d207ac7ee88a30f320212495d205120a16da326c50b065227d4057879b0f4245fc40d87651c8605b406680d1026203ec244842b0ede105c68885af112a12ac32644a5887212941ea4927a7fa249605b830304a202bc64489751586320449282cb18721a845a549258a160c7ca37855f0fee04c48bf81af1c85248e3c6811a924305dc0bc87ea923f1d2448d88dd166a094c5bc491b92362476127825318ad246e5f9891784a22f02016c321005a4f5a48ac42f115716bc31546378c0614721aec6ab06b918c619781bb042e51d2225c6370dc904ae286831f0d160b244a09407019a229c45582450fc21da40d6812b0555068e188844a81eb06448d18631034603d2485d19f1215244e1648042897b12f49f34911819a47ca363c309251d12d635084b50d8d243e16284e2921b13dca98490ba6e638446c180ff01a21a2c3174909888206822c2c68b0b09241e1a4934284474ebc1114905862e17ac2b887269207440c89c83a71ff922be457878711450ad618b85eb05691a6618b845b0d321c9a22dc7151cbe17c20f1c19103864fc40f180f30b36116c8d14901910249a2251c4a32549216e189819123463e6440a82f110b523fe07f842891fb190c165869c91f74dcc4408e1091f338e43d3863291ef04c40d748f189ea0c1479187ba91df0c6c2b248eb89d6528a338c65f0ce20a9a474c5050f361e743d288a11092227ca0b939f0a35239e6ca8bea91c70cc447148e584a62a7246dc43111b604e2471c31704c63cac46c48e183ca2fda46fcd951789237607081bb2861066e0cd833691b7177c96448d984c60cc46f081b50d76070c90948d78bd61c542f28371263a0a9a45cc1fd1171235617b919691a70bc4171828c91a319a417d48cf83ee1502368d183060a1c442ea955a85f7064431884b5051d0a7ea8f868919b10a6e14d82fb0095041e18283210a0a041c14f82e50ff222848c186d12a8123362198d0a9197460c04a4011a356224c8bf937300223842464c30503c9231e0fb88a11b061a14a0b85fb22fe38440669373025a0d840c38d4d0be23a3415a808e918b11046f348c3810e2306a3588bf822a22ee08881ae91730cbc93848b781ba00aa45ac5051b3122ce16f91b68033038400c400d862213a4006452d8bb614b2458d463270922be6bf8081031a503410d81930055225e8a0915b01e208cc82441d38b4a074a10fc659011d06860c685f10442087c0fd818b0342023a44ac5af046618aa26ccd9515650d86450917f0a1e50fc9b98d8309b20d823eac50702710d662198afa810b02141ac44e3864a138a22cc50308b109869708260882b136420a46478e82191a32ac32f0ca9130e1899400824b049426143b58a260ed2005c70900151a9635287d4912307dc3b8415d9b9a05722b5c32f0ad51a76181869c88b3139c22c455f863e157a02dc31100b5012e189804a8dbf1b7cac4488f8866352a445c4331a8d221e18e8321063e2b22011c4eb060a008a2b2c4ed0ac9206645287a91031221618a81b50e450d566ca8bf886a70d541a9849c910702dc440c0ff035d1e363c6801484931d04124487f8cd218c243dc5af06a20eda43cc18d2345) (q (ReplayFast.packedGroup 6 0x3dc0618dcf0a51012617880488037171461c83170bca17c438a821704d63e3c98e818d18f207e49c9802b0f36064c00d8f5c86db171461c8195062e0b9c04e879b06da4e4c63c84fd00b2116c91a41738e521d240b9822883c74fc40f181c1084105ce0b9841584a22b0a0b9c50d04a23224181841502e6311a20acc89062e027c20a81c10386108402884191871108618b819104c637841448661023a068220ccc8904e20b4c2408c8109fa1c2c1f4441586420b9c9f887f7027e30e20cac5b5032a07aa10fc741043d0bfe13183170d760a5c0da82fe876b13f4393867105df07ec2e940738e8201ca156c09f05590b0e198948e855b135471142a9812600aa0cdc6ab297e027ca5e81bb2796078432a84cd01b2066c01542a785962e9a146ceb7163102360fb808c850f1e742d8427b86a242ea0e9c33124264e340e9873e80c30ecc030822a849310bc7b9422b89120a1a0f9c11d024600aa0e2c12d232905a63a085b90cd2179432386f682a307dca088edd1df602363ae8878810b0cdca144073a5ee1aac34184d1098e183c30486a5011e199437a871e80df01bc0398085011a34ea07cc3110c964e4c8dc8712811b03e457993fd18ae05a466b81c51a5e108469c83111c6e22743b39269021e07cc0a8808d194a181c3e641f39a720c4471b889d0ece49a4087889b0eca176c20e80af112603e457993fd18ae05a466b81c51a5e144c37f8d3703e6329442d8b7883e71f741948259058e0a143f594c51a4e04b49638d110d0a09ec48a41c591f234e20bac3110dfe0964088863f04fa19243e582a903e605d20b4cd390622176c76183311a6e3c2c71b85fb11361d9448a8d1081f34ff462b85131a720c442ed8af30e9638dc20e8893113a02bc8bf876703f249a408780f919ae38e469786a91bd60544652831324ce3c3c1e6873f05d20a240ce86d70056024c0ab4151862238dc449917f1c7234bc19486ff04b250dc3f58d270b2a04b4115816881f32bcc9fe8c570652144c3558331038a1cfc69786070a1605b409682bf058203e417082f10af60542042c06f00e602146bd94cb0bb6010c20e8251015e2eac64680f501c222449e78cc8810b0a3404288051d064ff412482511916311c64485db12250a363a58249a7fa02140e28e8304a2322c2ed841d008602bca5380f50701071635493fd0a261c1c0a4814b256e0cc420a82bf0f2e0b8417888ae810b4ff412884f7191632044ba8ac30bb61eec20e850b063e224c05b917f1c8623dc0b6407380e6020e69c824b17e501ce74f8229083222b48f184f70e8e08a472b85cb04a630a45568c1f29461e9c71c406f810a143c1da80831a76335c14682491a6e01bc21082051a4e0a141778ca480df0a341248d3719ae01bc6938285194a2de412493fd062e143c213807304321dea037c50f08761f0403781c4851b13dc5f983cf1b2a177c3d088211a2210bc1f183e107720d4400b88551a4d020e04283b51d06020c1468d05054e0b0c664852b24ce0ab2295cd790592158c37087f9015e1e742d8810f10622eaa161c317058638fc02c8d6d0b0218ec39085e50d921bda161c3170a1e35e414285631ada1fdc27e87dd23b617941f4838306fa20f49e642a78e920a9c66492670cd22eac04f819109c207ac42f93f0854f1d543fc879d0b624e4c08784651ad90a369fe8249051a108416182a685df49bc1e387370d6611742f8923085870c5ca088edd24de16dc03942a79d064ff41248421040a0a9c18186e1067602bc3fc879d0b62043c1618b5924de0bbc1e3c60705ea0f3422e82f885df108428783c70e6d0b0e087883127fa0b0a153c2710b05081618b82050bca0fa2146d3fd051a0a9c177838083f307e4a0643c78d6620cc2f8919c85df09249fe84f704a2322461c8563234e12d2153c28d27fa1d543fc879d0b624e4c08781c504a231e2146d3fd04a2311a0e2c50f09fa10ec3e0823908d60df42be87150cbe0e0c1e683c7011d020e04283b5054e1064741852b0e82172c2878253184e2f4c164856308860c5437087f70ff202bc3ee879d0b622cd404f828d0c1a1ae41c1873f05d20bac7bd940d00561b5c06f81c501050a360878741051a184c97182f505f20a3c0cc83cc851b043c057831508861d0461382c91d06143c146873f0d0a09445e080e1286206f407182ef0bb33dec015428d862a0ba4175828d0e2a21da2e5c25317c514ae3a083030a1e09c4a088d9106762f8c61387f9050a1e7460b85b109fa10ec087823908d615f438a865f079a0f1c047845d07060df21e3c3c710d5109e17582e91f190ed61da8d3b0b16211448e860d17e62de435e81491be60b0413481c1031a109a1dac3b5100a14aa1dac1490a1e0ed418b80190b96052c95b86b1275207041c184991bd624222e5c0190e920b54960858384a212066448ac318f230e41659393234e2222213c6bd06620c5c2c18df3038209ac0d043b5876a1fd420cc25318550ed63a4858b0453247448b4085810a08a41da8af31a5e34ec66b91e318ae093c5f9821f1a6e0ce415b8d27108232921dac4190902016410f8b1d1a0a35b46ba8e3929aa1ea4664879d0cd216c408781df1755087e71f8317084e0ed430b82e90b9648c410f87208b9713242f285f10e3a191c31c454b89121dbc8ef44818a9635d48f184808a97) (ReplayFast.packedGroup 6 0x11043c28166866b198419a8337242607fc0e481b486a710d433e40e786660c54608930f082213fc38286090c1e205c19b83e901ce10f48308735047a11bc179835e852f0a5c266433589fe205c0ff82968493144c070824885b70ccc3a093f505b60d341708335066e07fc04743358e82196491442db8a86183c31a42b9823e079c01f921e854f0a9c5ac42ab8bc617a414b428d807e20d2137c72323b615dc105425d8bd21022124c6130b9d08d61e5801a842f098c33487751d4504062178496814f0d4486a408385d20bc4133856880df1c0445087eb1b061a1c080401b803603f45848d1d1aca01bc0418d67042e33bc0538cb9062609448d68c6f1ac208d422540a7842e33bc2868203014e347210bcd1d04a2085c63740a784b20b1418f83050dfe28cc3aa855f0fee1fe4099917f0fd60b64053816e842f233c5c940fd80362c2400d8d1d01fa359c181825118de094c606801919de46b46b08217046b0b1465c821d1725085e67791ad1ac2094410b8c6e81fb006c041c0831a3a4ff41288c6e8107006c037cd1d04a6303200dc0fd15e601bc394801b01fa34e41888e37112622842ed84f50e8e143428e94c70bf6315c6c180e10d0a020c8f4824505be0cbc66b8a0f27ce34bc69b8deb0042039437d818d03b61b4a041c0fd0036020a0b9c0df005503f60378321003603f458d85db02e6010c20e80af04a22a5456188cf01ea4f7a07ec06f003608d4124822701fa13dc12d825d1e7e4d645b4425d91261eec5d440fd849207dc113850d0642027ca39825d032a096c13788a50f52360ca0b937302de19ec15085fb019a06f430d8d03139247a420e82df015e02dc40a81f9035e064c07e802a84df0c0c27b879d2306058c3dd80af1a06468ca5c425da8e6089c12d941104ab023408e84c2849313dc1298c290f7623c44498cbb17c508d6037801b09ee14341908251191625d42ed87bb083a224c44e80b722fe1d9c9b9890102dd01de906801480433534a6e850f04aa1dca00dc06f00362bcc03b802116f1078e0969267062e1df40d085f110261324ac041c38df2219ca9e402189ee027c0e181e30042329407188cf19ae46b411a8d2e81c72294454879d0f5a16a4071423581c20c5ca0b8d830bf61a148f480e5048a37ac17481bf118a06820f1c8cf19ae0c5c04f8d370d1646b44a08d831a5e0334452821d0f3a3294142946b010e349c08780af04721bc48d7886f01f5070e27b8bf3079e177cab680170f361e84070917f10424dcc09693d319ae38e46978d11085e09241f18d270772215203bc01b09ee01bc62b824f17e601dc5bc417986a6115a03bc09f18ae180c579941b24c62294096879d00ee038c4688ca481c74654a35407795e614341968c57283622a43d6816f114e1f8404f83170e521d2469b807719ae038ca0893f11c4649bc9fb40e3813e315c301872901c632949f8819110a243ba071c68b0d8e096411a82aa80ef1ca43a48af318ae1434196941b11521eb40b788a5013e180c380807701c6078c65240e38f3a51ac1848273057101de18b90ef045e4a6c97090b30382070c940825f084219fc8ed401b80de006c1c08a95044e054418b81790032096ca5d86691de22da403b91ad015e2e848d792670be2038c36b877c84b70c0c19087010a8e1fe4112826e82f3089c0a883210e02006476e817904dd05461298b348257243444185b0803701bc00d812b119e0c5c382815109ee008412d8ad515c61d5416287f7041e22840878119141e2c342328b1284b7008415a8317044e096c03b91ad015e46bc37880e30bca064c12e8cc10a1e1b5c364877d06ce126212ec30306421c043aa82c504b21fe413781770f95096e01088cf04b6325a010c6690eba023401081de84b7233c4e480e1062e080c113827104b602bc14682db235e1bc42fd8193048a06fc6e791990be1096e286830309ee0c8438081630f361e848bf88a110424dcc0b7941700c618042fe861b0c420f841f183bd01ae1e043c187570fd6097412d84b306ae136a16dc9c901c207dc18b8227064202bc05b91af0de2038c38a871b03263394430828d0bf60394122802b037e03f42f88f8f0d0a1a8c34c894119f233cc0d784a2851b02dc2868321282e498c45288a90f3a1eb42d888bb02dd09be286830309ee0c842a392a90abe083c3fb80b701fe45fc135c1af02dd0876221808c842f143c18b83210d860cec3fb8da90882231a0a8c8cf03ee0c8439487010e9213dc0bc815116322b8c146868b0ac64aa43fb80af1142468c3958ad50bf60b6c070901a82f30c0c0bb817914d227243e5837682a303844678227042e0544a0882e903221d740468289004300840f942178a1a0c0c27b8321255240f410788830abd06c60d693f0825705cc095809f01c2012427b82530b9601dc8d680af183e038c10b8bd30cd2110c0d886d7005606f4a524217a35a307c3aa82c50fee083c3c88119182d04ae095817384a62ab2095c3030a1a094c613804917c604ac16483d6809316b42a0401b80de05cc114809f032a0c5c39482511586006c623833500ee46b40578c8105ee012443f8c388093143c13887550fee0d841378da880372b0c04f8195064252242e2836d038201242f8801b0d4a1324a4e404998720c5c91a8c7927261e6c45094170bf618840248221043a))) (q (ReplayFast.packedGroup 6 0x2d3c04f81911c4654c405786d2830f0c7c28384ed0aca510c1648253019a312c5a78bc504c6027c9f881c10626201a003c57f0366001c3db818709e6549c2578c7f18d610c412d86d91f91061e2bf87b7066a130c257812b84a62ef2003c1b50a0e15fca93851910921e74423917f000e25f462c8c71288604ac28f4007836606d4283857f2a4e1464429876910921e74423917f08e6001c0c394430a3e018c8bb95310ac6043c07f80af006e028c09e88310f2623d424441878a0e1464423917f18ba0cb4a23951b096e4dcc7088c3d0d0a17ec09680cd06c20b040c38385084235fa003c5072a4e1464424879d108e45fc267831f2886147c1298063060615948bb9531178e2eec5de806f01fe045c05984b70b92001a267cc5102722eda0dac1b30e920c5427f83350e4a1c8c2f181b509b6130c18f850710ba211c429876904a6133c5e386971649136e2768c5d065a0dda0d9c57f0366136c279cc7b096b12b463241b38afe014c28395270a3221243ce81b318b231c412985b1121a2f0c08780af07f506ce2bf92c100a6141ca93851910a61da4424879d0366133c2b18b3f03ff027c25a82fb27e2388c0ff866110bd06ce2bf92c100a6141ca93851910961d8c426881b10921e746298c3d18a20c94218813928822edc0968c4f0b5e0d441d9837303660a843718b4109bf18ec17d41b383661b9a26dc4b1095e318226ac4cf0bde031c7cc8563167d133e2b1846e8987094c5e1418b88862ae45628ac7062a15fc55f84af09862af421884b910a61da45428563156e098c9608f7b0e92094c54e926f0322062c6f1887889872ae4029833511c9128e01b81ae892f316c2758761092d127e62d82531789125e04a8bb688df11bc61e4481826e05921bbc4b706ee51da23cc433157511be1298bb488d32124ace445d8f3a0bea22cccdb258a334a22bc4611b6602bc29941d38d56074a213d513083312a42538d12853f0a7c29b44118d361b9a1ccc4a90731102625083ff894e3432100c4df04010fee4188b4c87d73cb4424412191be31ca085d2d90242042c38b43e9886255fc2b143e3895a0dba19ac4ff0bde0cd21ccc6892a350d3660c84ad18050cfe33794af27221bf437b826727010c1e9d987ba85c7064418982891bc2043c31d84588487081c12142e1a9a2002c3ca42b9878213ec90b929524750a5e19886ab050b05049a8423584d208d203cc07908450a06170810c84d309a419f890284d30e7c1d583ad1fcd08fe7fe950507323fb211ad5711ff5088e26b90f083ff49bc0c8831723b61c842c78859098e133c3308f2b0e7a1cec2d0808e839b0e045bc41ad837e03841a48244834b3aac111418b85d605242219259103e07340c54183828a05040c641518a1e1b5c24f40fd8382063200dc01b01c603f2073c1f526f5038e06385ef09fe148a062c0d9289502b6134811f27b5025e3c3803e80930b8c056401b82a22fcc00d815115e5006e0248151050a2de400d84ff02a2025c33482db2b0234ec2f185e9042e335c8d68d2f24ce0f8a04bc09f003613fc0a88d37012e34ec3a483350eea178c66b88850d1606fc4a081e9019a19aa04bc3150e0a0aac199817f19ae34bc19c8d270cea049c1498c1101ce0bc417980d901ba0faa024c15115e601241428151194a0c1c5bc815100360b6c69d84ff194a031466b809703064f6417182df04b2027c16d8d3b065a07ac0f085b50b6606b40d280e31a4e50149f186850bc61e2c697813722c238e2071c2590a1a0cb49c984f30f36038c8bf816d1c22033412385fb0e621a1415093ad0ded069617182df05c20b6c69d87190dde46b49358d2f0f361ddc9c9808f1a4e07fc232823f0571025e0a8801b018a335c16d8d3b09fe329404b8183830636dc8d68d2f034a349c3339308834b096408c93930f361e7c9ac8280812f027c00d82db1a7613fc04b81eb0b6a16cc36d834d0e2a178c377808f235a3e3c697877708820ba4178926b0f364e4c693846508d2036415c40c5813e13fc0dd945d291207842da8db7035603140d281ff0b9a174420241a58c62023a024c15115e60a140a887050036329469b8049046a335a024c04902a22de2024c01b02a206940248d3a834b027c0dd81e103d215d4a8181a5066e042414b428582a2093c62b4235850a0adc69387511a5d0546129815117c608a411a8c0d09fe0c0c5568249185614348d68c1f0f663ddc16282c917a6309c59a83350cd2499c2f185e907c7023c36485b30df105461148253155a0f8c615804902a10f8e1298235181a092411443e186ca0ffa19ac3152b02164a12fc315015a476c12f9212851b0f0414642ab89fe098c19a95451d460aac2b54335862a0ccc339833487af12ac1fd41a58bd20aac0d28655066e13321e7c74127ea05ac33393e305c20b7c91485e304fe023c39c85990de50f1e07f83b9822e06ba1bbc0cd0aa50db621a931108463a9c2d5808e86cf1434a04428d8f0e143c21a817b0cfa09841c2828c85f313fc41a89610ca105fe0bf85e30bd21fec22e866105f105fe27f954502121024339860f02fd0d7e089862e80a70c5428884ff0e0a0f0421a81670f0e036c06f803f005620d41ff896100a6178c02a83c708ba11e439f87152a2d059e28884ff0e0a0f0421a932f0cfa1e1c0558385007e100c4b083cd08ba) (q (ReplayFast.packedGroup 6 0x8c1dc81fb863e0c1428384eb03ca16f428f816f1c7204b40668c7718da4b64093866f107e07ec0ab43b9800e1aa4054812b04020db401183a50a0e13ac2de851f025a165424d87e907e62d1a011c3a500460a721d2c50709d60d6c09685bd0a3d0a76182850703ca310406380f5167d008e18f850709d6008c14e84a12a010a7618281e518da031c07a8b4880471aa401184ad052a141c27585bd0a3e04b424d87e907e62d0a011c295063e141c2759441004604b4150829d09361fa4863436d84020c444af85070406079462880c701ea0db4629876b0d4e074c62a8c4f187a129c1af436d92be0c4c101836d18aa1284ace835f10920efc61e436d92be080c9608c3d01e20d7e192850709d61464a209477109204cc3ce82d901461182100c20103bf2afc093866f03be2a12100c20115820b9e1f5959c84031aa4100425f895a2aea100c44304be051c100425f8886126c1c28201831a03d454241b586260802095c007015213ac12f850705ce0c7c0958fa700da372c04f945b025a16f40b6412b84be0b9c09582e704a606d42568bb885f71aa437c84d30f2e100c1fe93052a450b9e2838bb70c3a313a078c4ad189d02a600380f10152316c563800705ce05e663e84ed0a0e26140bc82e389da0c7c2838847109245fc3ce82e285cf3e9c0c88b4e82f314642568c6682431fcca3f40a987ee15540b483f709da19a4090850701520b9c0bc82fb0c9e043c8bb879b0f3a228442486d5282d0bee28382fb1b3231acace8c6c85f71c04181831f0a0e211c42487af22fe1e741128c43188a147c0b791772a6204c41dc42e782d20fdc276866902ba05e43808303063e141c173884710921ebc8bf879d044a310c171c51f02de0b8c8bb42e78a3636642198c5e82f3141c63a8d9910921e7417d8b508153141c1fb895f18a631442188d99108e21248bf882905ce3174380832d26e63f247048e11025a018c34285fb0c0217f41af8c552ab2128421c86910262193c993810f015205e21afd26700d62022173c6690e82169c20394f482430fdc2768669157a05a456485051b32212422e8a8481e3001c0788fa700da372c04f945b025a0b9c5638c5b0a3e1ea48bf879d108e04843538c670d9e3212173c06d1f4e372c04f945b025a049c18a816b0afe03546088b1704ca0534a77825f2ab2147c3d4917f0f3a211c27695310a3602bc32940f1800e097c078849e85c70f1ca9840f185c60d7c17380f106da0e940aec669062a098c95b86b102964ddc145815d0df10e96181850704a62eec5da8bc707431ebc6cc436d8cd20c5411e85e90bc60db2173c4ed02560c7cace82e71092193c1a5c79d06950db693386c90df2023c2d9825316490d7e18f866909da1d042d3840701e204ac173c4a1288204dc23742e38cd20c5428384ed18a6133c1bd823d18ba17a42f1832d05c63154250959d235a51dca8d93dd108e30f406686850bf60db417342e398a6499c26d86c9011e12b4034c0690df1097e4728ab8836710cc9d9400f8a32232c4244007800e06cc283800f18b20c1412981e5178631c4063820d096a31ec09383fa841b0c4c283820189d621c428c41cb80c623fc0b0400f800e06cc28384eb039612a425884af1d260c4c627831f060a16f40b6816f03ca04b40668c61024e4b64007932302ae067462f81fb81260302007c00f03f6318a007c063060a31044b5800f025e1fe43ce842883f710ec0938717187e18ec36041cb8a0e13ac28c88490f3a06d436884eb0622058c0b080af021e20c45a041b58a0e13ac28c8849230602543ce870d092e24bc182944301de058c03180a305b106ce55c8ac5036606d42588aba836b13ac0838ac904a62a7418981b5156e098c9608ac1186e55ca0dac4eb020e2b2438382c9063638142b285db0a062af43a88ac083671c3456284eb1572041c5648305157e118c1a1889f0a061da456081cb0ac62ada0c3c50722fe4d6428f816f2552083c09784a2826b00dc4914017861a55b40588161006e0d7a003c007002e04d425484a718c904d664184b118c5005e0038187002e323c62d8c85042621a4625884904a61e745a78bc522ee0c4c0c8810f2645005e18a8507002e0c7c0d984ed0a32510c077884910a604b43ce8769026a06d409b81fb12fa31c42d8890d0166159401b81f50fc60b3a0fdc4ed0a3221243ce839922ee54c408780af05ee20c45a88b3f07420cc40fd82ff271906d66418b4922ee158c0c8810f2646311209ac50709da146412988490f3a03bca2180f1026a24bc09885b1094624320d9c3cb026a17bc0638f9916922d34063845f0cc219cc19a87050366098c19884ed01de04b417b938d0d76102a0d9c4d507ca21a209ac0f109da0c0c434944301de2124129813502621e74497816322ee00dca3f80a30fe503c61298bbe802f316462a8869108e21248bf88a10f3a20a471c9577187a317413180d518a610e400b80f118a210c41718b4081e30fd40788b40802f30f406a8c530662098c27683150a0e2edc267830d2ada13fc0b080af021e4fbc97a863b0cc211541a7820d002e080420290930bc6097c23b418b886212020c3cab9158a2b0425484ed10d221243ce91772a62043c0578a8510622392003c18b000e323c0c384b118cd061e62d85070886061c63983a51b3221243ce849f0626) (ReplayFast.packedGroup 6 0x23a40b0418d81320aa20b4cb2310ca2c0a0a1cb1f16462b9c30c8b0282671c1c3a8412b862204aa017c311005d01b655484ad1549014e55784af155100d60298035006201b4099814304a2141c68d886d1a65050e12884ed1a3610c4127810317e205a469a406d80a600d4018813304a2050c699843502ba2fc406381f9031a34947d3806d0cde042c65e9208831b27bc13d84ad1a1d0576283861d1a1d050e1fb822a80ff200437c40538062094401a803100a601fc2838143236205740c4825f02050626691886d1a8105768d884430652141c354825f0a36211c8bf816d025a1df424d838502ba06340fc81f3005602640ab415d8d52499c2fb815d0c0e0f3433686f90b6a371a0aec6a90a1e499c39f82e905be0bac746866d011e549437c41438886141c334815d0afe0624a94825f0206348c66e813902ca078c5fc407f806200d4029843500fe1d6427681430e8e06e40f78d2d10ca34320f7c507095a345c14e8d14837306dc8a084331a2d050e22184350cd213fc0b380df01b607cc01f802b051e015491d407f886a0ca41bd86a900fe548422192c1054203240a18d2b19a607bc5f74143837212b466781ef17d50326933844300fe10d418980c90c1a181c1e6866d0f2a067c778814305f5032606381f9078210d40bd9439240600ac1c180c883df0c4437f83290a0e07bc04a8893040245fc3f5809f1ce205b414c82a3054a42c2150c6a90e0e0f0421a850f24ce5104a3b812d019a1df43cb849902f6077c055866d09ba0f3401f86f9073a4d320dccd1519b610cc2568165227e0a84871407f8d521c1c28792670cde10ec15881b9107e01fc1b183f1011d0a7601c941a8403224c44e917f0ece05b40e2926883ff1774187863683131d04203405380a62bdc18881ff15da10c42ed81e50c66130444e83d310460d3c25c806d03122bba0ffc05315ee093c55180c701ea2a2a029c4ed00a62bb4218824f02062a8c0b48af880a708040da4035806200d4029825113de07fc699842704f713b41948507288251dc28c8063019e21248c1827a83ff109c27683290a0e51dc06684ed0a3221243ce81b71a6a0a7468d813917e207fc5bb429d8a2610d499782f508be08ae1278bf080a700c401a805304a208aa095c507288251dc28c812b109108ae283822b053a0cd4258825f1a2a14b468543359a3e21b469e429d8eb25382115c74b00620ca428384ed288251dc28c81b7025a018c067884923060a7412f828d0456347c3198d3c851b10ecaa99141081a225a115c0630a0e13b428c8849051a460c3ce822b025e03fc22c926925823502115c4ed0a3221243ce822b13d210a4695422b84be13b428c884d103621248c1879d258a2804690815f045621ea167c5bf22250a7621a828d08664502146d1831a2a277413dc82505b1014e029822f84a200c20b3c50f0e0a13fc0b3828c80a700c401a80530afe538401884ed0a0e14640db88490f3a08bc69f950d03fe2dea117c57f09da0ca4a3b944104be141c28c884d103621243ce80cf00c606dc1278233045e09ec6968b7503fe2fba13dc57f062a09ec3a48d2306aa345c5bf804f06a2064404f93f110a2446213dc57f25820a740af82cf03fe013c03e85bf16e216bc13d42cf841a557c49c887b025e08aa0afc0b7022e057a14ecbed03fe2dca12fc431119908364738d0a80a70834029855129c1083627684ff0e0a0ca4a3b80cd0a1e014c1464035806200d4099c25115e100d6018813304a22bd457b803509622baa01ac311006a0d14576403589da06dc57c87070ea22bbc01a81fb88662baa099c03104a200c42bf84ed0dda06dc57c813303f62bb421884b910921e740ff8a8a83f715fc27686ed036e07ea100c053066907ee0298af883bf143c21a9420836b0944099c24f154500c60118031186501de18184ed063e141c6cc8431108e212442994e922fe1e743b4851f1c72243419d806302620b3c05180b700ed04ae3ce81ca806300c40118ab50a0e0c0c0958c3b03ca30d4063831f09da16f40b780cd0a3e04b459e809f02ae03ec087842b288a49a2095c02300622ad428380e3186a3664423884922fe1e7428f9177167a04b4078c10f012102a628382e30cf1016e25892508063008c619802304a62eca011c007015204ac01180f1110e06d4018805b0a0e0c1418984eb0e1a1d1c099833f18fe05f61a086210c4e1472099c3130266098c0a48f2702f904ce62186a703ca3102018c007015204ac01180f1110e06d402d8507060a00c40ef81fa806302a4003812b004603c40da88870e1a1d1c02d83051e4653cc475863b0baa1bdc37e82ad0d0a00c4955894126b204bc09988f50f3610a20efcc7f03ca1a9c63a405b80b6141c18984eb053a098c793820d00720efc25087a91092147c28d812d02fa1d0c643417d8d62052c95b852709a61e5c7df817d05d622ba02dc5070626083401c805b095a1b9429887a90a3e0a843968c68836b008c00380a902562b240ef850504be06d2078c313157250f462e80f118a61dac33793912ab21a9c21d8c511b520032078c31309d6080461e83bf109203c428c420198ba00e4a0b85fb1b061a1418984eb052a556429887a910924dcc708851b025a209a011c007015204ac100836d074a008c1dc8c431f4e064459f43b9800e02a4095820106da))))) (q (q (q (ReplayFast.packedGroup 6 0x5c113815d126e2f7c0548be482bb214c3b485631832253c171406f8606141c276851910a61da4a3788490f3a45dca9880372886028c423917f0a3e03fc087812d00c60c7c113827104ba01bc239815d047901be09e8793091205dc4ac806f129d097618188530ed2158c3d78c2e847b2fa449b83e4842f55345fc41d5802e141c2768519108e07545fa956104c60cbc7ae8bf883ab141c2768519108e20bc00b8bef17ea07545f8833917b20e7459541d5801e05fc00b8bed086213b49608bd9064a51042838519108e45fc0b788490f3a2fbc426881b103a04bc031815f12722fac43d83510a960ef405983de802f094c0ea801709da003c10b8aef095a2baa10bc07f15ba0aac10b8b170a32211c4508af9141e2bc210bc2ab042e08960d38aec842f499c334831504ba08f457c85e3064e023c36493dd0df217ec2ce80e12421075612980170dda005c276800f03aa085c57c85050a32211c424882f0f3a36545778af50a0a0cbc13183150e922bb439284ff0bc622140e482bb24b204b42458af0842f005c27681d515f22bd4a238adc83ab069c1248aec834f10c40ea418790920894171415d84c60cbc9f7936305520aea03fc3150e0a069c327403989da0c7c0c3817705ad005e1298039001e005c03f8507027234b468c825d09fe085c0708cd3235a3494933834902f501fea7084ed0a0e089c28c8847109245fc3ce956d2a8e02d469689e911f5005e0078039002e01fc25684a10a0e04e46878d0b00d3499c334831504ba08f42f1808f0d9201a203fc30d09da141c28c88490f3a55b4aa380b5021e044c1bc864f04ce141c28c884722fe2124113807f0e020cb411283e480ff141c28c88490f3a211c8bf8669062a0d5466e825d047a0c9471c85e3288234d404786c9025a01fa00bd4e109da141c28c88490f3a551c089956d016a211c8bf8039044e005c69f89fd07c9005e27685070a32211c4178039002e057414f8263065e3d7469a839d16fd057628384ed0a32211c8bf83251c72057200bc22708e60b6c00b8319065a33741f88b7e802f141c276851910921e7418694772882018c00b840314110b6e27685070a3221243ce9547022655b405a884711420c948b69477288228240d7426b865e0fc201cc253001e0aac01c826a85570ccc3a086691f220b6c18384c70e7a4a2c37e426b8a0e34a413594df027205fc68c426b89da141c28c88490f3a365468c817f055634941508cd28073003c7cb800f09da141c01c85190cf2537c09c817f1a3d00e6424879d108e45fc007803904d6543469882ab1c723362135c8490f3a3654423882f07f60c941358d1b055633521fdc84710921e746ca882f02ba0ce4135c24919a20e745b9415d908e45fc283816d02de13b4424879d2a8e044cab680b5044e27bc0d7403989da21243ce9547022655b405a8d95108e45fc2838227258205fc66889e3064a09ac0b6400f89da003c0ae8aa915462ac41fd8ab30a0a0c841a0803910550fee55883fb0a0622b455543fb862207941248aa682bb0fec0ae8507001e13b41138271062211bc214845902fa307222cc31f0a0e13b401c84ad08b2212428d84778c421cbc603446f82ba0c441fd8507001e13b41138bf912722fbc47481b9005e058c08b846382260f9222ec5b51c610fee0ae8507001e13b4113827106220fec214845d03ca0924604445d894212b44568bfe88b30c443ce9183213e0582214c31f06221bfc283851928865104424879d044a0b8c0e5442197de12b45f543fb82ba0c44283800f11c209245f6415d801e306c5fb8955044e0b8c1f18c04801f0c34007815d07f6092c129807195da1774038824915f10fee00783fa881729fc201c7010449003e007815d09da100c283851910921e74aa381132ada02d4423917f044e102c1298d4114020f92205c5070a3221243ce8d9504a60924690400f82ba13b4283800e87f7094c57b415d82ba0fec1298aee87f70574256825315d50576276815d07f6100e1298d2a87f712b41298d1482bb100c138830d02ba20941298893113a34b44f4917f0ece0fea203c1cb26e5057628384a1095a209412980d3230610ac0ae84059032345a201c507080622b420284a1049204e46ae4405849204e46b14403849622b4124825307fb346c2508d1887f74dcc0e58e1087ef1ac43af43f1837649621a1c1f3051104ae283851910921bfc1888343044a04aa1f5c87d15650e76131856b073a2f521f2d373035e38421a6c3e1184107be1a684af03dd0f8625084a918310f4e0d79476878f2bbc9628af4878b18ec76c42af915a50f214fccd319ba139c14f884285430c9409b85e1097651020d3c2632522069c0f94025866e0ccc3838025055e09120d3c15b1171011e1478047034e4d7c15086f8877f348c5078cd086ab0d5469143b989ce567421c921c874b2cac5948563166d0e76096855886f7092458b41b989d60c440dc436d8866146a1b1c2eb17b10d162068244817f07f406c83c5017e47ea12ec5390a76097219ad37f10910c1e3a085b8837f06fc2d981e885f70e5c89342f5808e4cd2175c30d09da0582154c1c925710a960fb831328f10a8e2188306854314f429c86ca807f13ec1e080df01b600fc1f0802a853b1c1c289934e853310cc68a422ba30620620f7c4b117f9078e0e5816c8373) (q (ReplayFast.packedGroup 6 0x146442388a104a237e45fc405b84e2003c011803500b60376253825117d5016e1949441026e09445ec402784e2009c00780c4804f09c40078035004e008c239805b049a109a02dc271001e00d401384a70952300a013c4ed04e2003c01a85030a3221243ce802306525104098884728ee0344067802700b6111c06e824d264a062caa3956d140204d206ec32904e24c940c5816102c6255409a402784e2003c011803509da0374013824d08310376138805b01aa003c0118329088e00d4281847328ee1464a2080cf108e212409b917f0f3a009c12683632ada02d40bf402780b60354013405b84e2003c02d80c5836a008a02dc05b04e2003c042c24f004501c61aa84ff2901016e138800f006a11cc0bb802704c6008c19484ed288204c409b812d28ee0344067805b06620afc342807104a22fd2038c47302ee0944434884b0ec6213440d88490f3a211c41780cd0a0624e45f784390a26121c1b9806f06a62fb2037c82f0a0610e424384ed0862057c244876f0fca203c20b82cd10f6104202dc4ed04a201ba013c271001e00d4011847304a20662007c00f004e01c4129805a80e301c402d84ed010a2ac4557810707d501c600780d5010a016c2bf8253155e2aaca718aa10952140c477405b810a003c57a8aa3061a031457b824b15da016c57884a900e1016e27d8af709da10ec15781a300b62baa062c4ed15ea03542bf8add15e21a3ca5b884b018a1d8c54483d715d502160078085004f009c06e80f301b219bc0ae814d0216155206ec1270cde234c06e81bd27b2090417494ae81e7027ca2d40cb877e346a058c893113a45fc3b38236810b003c04280f30162032c06a825309da0c0c18f850704e2049c22381cb1db218ec0ec870f048e09ac44941d9984652dc61641cb89da0c0c18f8507108e21248bf879d0a3e05bc0e58b38819702c412980b104e2003c0658303063e0214283844709da2ce40ec851f02de091c0e5c31f0a0e062c0e582e5129d032e0798085001e049c38284fd062a19d442093650e920ccc236846b1b9615e426884dd087a53ec14883370e7e4cfc15985f5019602fc41f80dd07dd02c6079850709da081c00780850162098c06a832f1656211c4248f5d230621f400b40b189da003c0798199010a141c0588207884e1462058c8490f3a211c8bf8507088e09c4186816302c202d4058817f064a2d820bfc16f02da018c07f811b0f1213144d9813713dd03ce0428271001e15fc079817f04a6081a135c18b08f5091e09387a5113e0f14a7942078606141c27681d90a3e2ce4283831f088e0e940fec7f70ff21e740c540f38886049c131832f252205243af88371db2055c35b867701e602640768207011e00ac12385d123f505fe007857f010a111c0bf8b7d061e0254449889d0ece09c4276850722fe07f411bc18b02d907f6196832510fa33720c5d17f0dfe05bc49081ca82ff2fd45ec8bf71272062c1af4085801e049c04f8085018a03640bf82530a0e0764768851e81b3098c0dd93cb252252d401580d903fa1dc20bfc4ed0a0e06640bf8157025a08dc04a889322fe05b41928cd5296e336211bcd33296e34f20bfc84902fe460c04a81ef9a6604dc66d419997ea2f640538bf0818b049c33a884126ca30441498f9d11a61d24174826704ca066419b8569018a22da042c09f001e141c093857f04d6055c09680850a3e094c0ecd17f0fee13b42de8c2d0ac62f9a042c00f0afe05fc3a5843b0a0e049c276851b0a32076414c830f010a3e7423687170f31021631d86770cc61c3c449917f02da4dcc1928cdd0a2202120eccbf5031712c45f5417f8a0e211c424917f2306147c0b6832519b620945ec415d8d4e1552053c4a9054101fe66e806d864a46b409b82371a5901a661188c91815011e5ec8bed03162fc2012c74d1a79005e04a8d40801f009400b804715662aa4276800f05562abc0298aa300d22aaca5b884710a620bc3b4856315420e745414069a58205fc55083e9154d011e00b802509da003c023806d00fe2a8419386690a0a1464a8d93dd10921a142fd879d0df22a8c8bb810f15060384a36828e808f141400b8025155213b455780530cf2511c4238aa11142011c555854f1545011e19783f115050096007815d0556003c0ae807f0cd20094283801709da01a405380470a3607640f7825d88662ffa0f7c4a1235a2f7a0eccc1d09423092023c31f0a0e211c424917f0f3a05b48bb812d021e055c04f8046814f2fbc2508bf080d313b4007815d00fe009428380170842029c28d806903b210cc5ed41d98a0e13b428d842b060605740078669002e089c01c879b22ee54c408780af051e075427f935c83ab141c28d8d9908662fea034cc1d095a01a46cc8c12814f0c7c03f86690a0e211c424917f0f3a05bc053816c82ef0f84320834c82bb005c0f7802480df2fd45fc8bf1065a0e62012c507001e13b428c8847109245fc3ce80250cd201fc03794430a3e029e8bb80cd025a043c1bc828f11a60ba412382410b4a07640ab406f801e009403f850709da1464423801700de2f648bf8e3917e101be007802500fe0aac276801717f22f645f785070a32211c192935906ee2fac73e80a717d9009628384ed0a3221243ce8017001e0c540ea944322ee0334087806f02ba098c94893ef26464bd4330802482bb) (ReplayFast.packedGroup 6 0x16245f3830b17b903be129805d09da141c078806903aa211c3e287911861017612984ed063e141c08b811b23c61d0402e8bfb01de1d4c6cc405d896210cc610851b0b16214c02e8be48237045c12982270a0e046c01c8121086610c45fd412189da0c7c283851b1c12211c2fd879107a1046e6038c13184a12c46cc8c2f10920d2c232411784a6141c25484a701de03c6253850717f6301c6cc91ad108e32ec5ed40ef97f6300c6cc807310a601745ed40858a0e003c5e684311b3253a4423884922fe1e7408b851e80bf00f4283804900a613b4129805f04921d640428c25184609741a0408584a6003c2538bcb180e13b418f8507180a50bc23b834080bf089c129800f0e0a09243da8085184a2f4401c8be100be30842588bfe80bf13b405f866700be049421981770d0a53c2042c249044e003c25484a71796301c01c8c0300bf10d427680bf0cce2f6c09281770d0a0be4aa080af2ad6229201ec1b50092014c007803d02fe094c553805f06420c6c5598aa105aa2aac28184a906162abc0398ab080bf2a9c02f8ab1061623f42828503155e2acca168aaa80bf2a9c02f8aab154a12c4557854908ca09ac0878287109100f6024805304a60664276824915661414042803d15610216382805f0f6a2aaa02fc4a71549012602481b509da0c7c283851928822124096825304a21e7459280f122ed0126042805309da0124283851910a61da4424879d063e510409688472886089c22382530236045c15187552a6a45dca9881150222017c0d7894f12aa113c49b405fa2fe089c11e8cbb04950126276800f02fe094c553843109722124429879d23061da43dd875515622a8427e832f01de136454193d303761dc402f813b048a012415e40ef8eaa2a8419093dd2a3617ec34284cd15050216029808502ce0f2c22384ed0a0e510c077851900c621243ce8253022e45dca988251022a0444051892f0241059e0da808580a6021427683cb088e046e283851910a61da4424879d063e5104096944304a6045c3aa91772a620454051947f0ef207d449b93d311d9045e031800f126a45dca98803701fe046c051878c810b13b4029808504a6188412495431565021627684b910a61da4424879d09f6003c124843503320c048bb9531015e48ec6db80a104f208c41298ab280a7014c08b80850122141c0b38bef027234620b3c053022e0214048850709da003c0de879d1092072a048caa3049e2ae2042c11700a602440428bef15de141c0b383ff1a49059e0b38d0d0c3a34aa042c091095a12842578aeb0a0e13b400787df0f361e743d288a11092227c28d808502ce2fac103c825053102165f88c551a62021429f83e71a690246276800f0122081c5f78241849e314a103c5070a3221243ce800f27262f241278030822f014c08b820715de2fbc3ea8d18840f13b400781bd0f421e7441088490172141c0e5c25f0a3502e65518aed0172236a0dec241048d045e02984ed022e06f457782491a5a0cb468684a7086634942a98e08837b045c029800f095a12845758249086a1f7c687879d0809045e113805309da003c04885070a32211c424917f0f3a045c65089e917de021ca3580b5022206f208bc05309da003c04885070a3221243ce884722fe089c9c98bc9131e0bacab68113022e06f61f282490fd9024657787f1046e1e74a1e884908e900e6181875500721fda029c053037a13b404882530606141c0e58c09128a36642188847109253a4128917f0f3a081c28f41cb8a0e4e4c3cd879d22fe1fe442482510a3e1d546cc8bbb165e04b49e98bdc81230c0c283800f04a62f340488d98837b014c0e581bd04a60a141488c1d04920a4e1288bbc85230c0c276843505221e6c0b180af00262cc2148c31f0a0e45fc450851f2a821cbc23e85fb02f63052142c4ed272650dc079879b0f3a45fc45087f91092147c3aa812d0a0e146c1288621282e092c1248bc507ce2f0a125cb3b17d24f4c5e3420782c222fc0b141bd8396003c1298bcf095a2f2a048c847109245fc3ce851f02c204b408780910379072e18184ed063e141c00794410a3204b4424879d02c2043c0ab809f040e06f61298b2680a7092c00781cb02fe0a140de9393286e1e743fc875504a6014c558844f15410a16142823b155204e45834285a7261e74424825304d72a9c45a8ab28397072c125c24b036a09ac0de939309421e743fc875504a6014c5558aa10ace2a0a135c00f15a612b4567424b8332092c0dac1b511c9092e276824904a62aa4559854d2725091e9c98bc8848336541758d190232327a112c2251545072e0cc81cb0972094c2188aa6846f2b34577943701e62bdc1f38af4840f0c7c28383cb09da510c28c94411092018c3ce91772a624e4c08a81110146094c4a2812083b30dec56041cb90921e749c981bd84a62aa20d6c1b707c90666007817f84a62a7a0bbd4bf065e0a1401541598e82199c1d482d10af211b20a6c43b0f86215201ec3410c4200f209ac2c70d1e0f5a085c7f90ea903ce9c9879d109212bc25f83d481bb283c3d18754818b34b49f28d34810b0254699405b8b6e15140d64027886a00fc011c159087e0a72007c271001e03142768271001e0214138800f00460ca4013803500b603cc1ad812d01ba5102079c271001e008c01a80dd04e2003c01180350a06))) (q (ReplayFast.packedGroup 6 0x3262077cc99198632cc09b843302c902e6281850715e101fe03f8d34816b10b43c74095885a13a41a886dd09820f7202ec50300b9024618e8ac680bb12a4238402f9a1a345464e822b1bb1009e6538ca3014e324a009cd2d01e634fa007c0130172003c07080910a0e0334267832909da097c1bf400f805e004c05c8027001e13ec27680cd01c200fc00280ad00461d4410b80f110ae02d2017c0130172009c0078aa315ee025444e805d10460dbc575400f801e036c0178bc917ee50dc5f7402f819a0384283802f04824e4ca1b879b18b645fc77f402f8a0e32846548031005e3bfa06dcacd15de50dc57b4027824a13fc009802701b500fe21a803e81b7004c09284ed017204e43828751019a037c06d80e1086a079c078803f28ee10fc07784268273038404841258172004c066800f024a2a8c5e48bef272603cc3cd8bf522fe0f9c7088bf8824b003c00980b909da0334070812507ce08dc283813308661f7c3cd879d22fe21240b7851906521eda099c50709da0dfc28d832910921e740734125a87a0244078816f0f521e7412780e681e30cb41948c5c81cf00c49c98c528173004c06680b9024a0384283831f02de1ea48bf87f704a61e7427694e9288608bc29a93932a6a04cc09c80e70862303a073c79d22ee043c07380f0827310c4604412584a6038418f8507019a05bc8bf87f70f5208bc29a9535026604941288bc2826709445e241258a0e033418f816f0f521e7427694e901c208bc9c99177021e10ac149803f087e03ba056c1410159046e9c98b0e8173004c07081b480e32b6c29f803080a7505c2fd85c28093096416e8e38808f53a4119953a807b1abc63340178f5e146a009c0170092004c283803d00a6003c05c84ed00e224e45f68bc9176e10c46cc830b06120ca41bf884917ee0344067879d02c6058405b810f02221394073950d02ee24e41948bed08620dfc06780d1002a4ab42838d9910921e740078bc906162fdc073950d108e45fc0b684fd10961d8c426876510360eec0238295027a083408bc8950b5e0f6c1d9848506ea13c437140e782d60b7c0ac40b980e22fb45db836917f101c62838139049e314200bc017007a014c08d80170092004c283803d00a613b41868071086a144c099932f084e0f3c15c80af02c61e743d28849113e081c28d4071800a1d4403840b5989e345c0ff8d1480e313b40388d0f1a6a21940924071894e093c627401787960124009803d002e141c276851910921e74007893917922edc043946b065200dca3b944100bf033c07340178026141c276851910921e7402984fb2ada02bc00b84350a46258428980ab265e017c2f94017802602d428384ed0a3221243ce956d015e460c01e800f002e01c421a8db7022d02d628384ed0a3206dc05a4073a62209848ba4049817213b40098507007a014c0078049028e059c5f68bc91b320c2c4248bf70f3a01cca868177896208320b3c1470a0e04e40b38d1b285a347c2588d0a82cf141c09c84a71a15051e2768507028e2fb45fc84311b323f24423917f0f224dcc23e8bf0828f13b411385070272348c05a81ca809302e401e80530092046e3ac8bf1094e2faa024c0b9002600f40298249044e003c0248759024a129c18684ed000a046c68b8d15037202544748461027700dc08880851125012638280490ea2109a024c705017e13b41138751024a129c0908d1700921a146c18435114a0f6417c412589da141c69a8d0f016a0db2090c4a71a2e46b4667411b993a129c0c08ca28173046c05c84ed0026141c28c88490f3a00f4029800f02422fb45e48431061651ac5fb810f09fa01cca86804711ba2caa023c00f17922fb4283851910961d8c424879d008e557c21d8511058e0594235812d024901ce2a48073008d048627685070a32212c3b1884923061e74423917f034e0bac04a8c9f021e348427e81211a3e04ec66888dd16e504ee1928e39058e05b468d812d087614442358125867a1262090c54900e6346c71c8cd08237092405cc4ed0026141c28c88490f3a211c8bf8227007a003c05c835526e6384405a893911862f2205ac84722fe4dcc424879d09da0c34175956d016a046a05cc053007a004c27685070a3221243ce8847044e003c09080b91791048621a84fb10921e74423917f09da089c007830d05d655b401b80af247636dc08b9373023703fc04241179a2e10cc47940ef8cce1c5a069c4d109ba0f0a05cc309010e51ac08a811117f202168bf8701065a24841f24069828e204a009c03d00a62a8c276801300ba2bb410480b880bb01a455c808515f204cc02e408589da07ec0814069849250f40fd80d315ee1c143da805d95e2129c5754013807a13b45518053044a13ec0098ab9036e2be4289843502664cbc57885fb10d22124426879d23061d94ab68095015e2bdc29183cf15d6175457a84331155004e1248aa309da50f428c88490f3a55b4057843500262a2a024c1770cce049201ec05d007a0124029825301de03c4042806909da141c258843304a2146c5e18bbf108e12442ca40f189da141c07884311b3209444238bc722fe3f243c8851f08fa2efa078c251177503be042800504a206045df4085894e01a61288bb880bf0f340eb800a80bb00f4283804900a6111c02f84ed04a6021402e80ef1cae22b440680690d0a) (q (ReplayFast.packedGroup 6 0xeec08b413392be30f419283d302c902a627680a8820f02440078317096213b409988491096214c3ce87630ed2041c56687f115ba16bc16381350dd22bc431d843b08be019a099c4b106dd041e2b18251156d024600783170962004427682950122141c28c8849109a20a440d8765020e04cc018898f065210cc2d794772882038c0eb812d193e328444a83510baa0ecc1b9813f194621144028733086e1324a018454827f13b41949477019e0344a2085070a32212c3b1884d103621243ce884702621214037413389da12c4283851910961d8c4268765103621243ce8847052a003c079808728d600dc08880e303ae314c68c89e908660ca405983bb0266510406884e5002a045e08b9490827b02ec1dd8116820f13b425880a98a0e14644298769060651bc165822e8123003c0088091159a03cc0eb8aee812308bc008800f01e6075c028c251157d01362768af722ee54c408780af10622a62009c8530ed221248c191ab012254d2008c00f0022004c0268d171ab22c1418f8b8d013e233c34982c919d501363a48013001e0044282804d1a262c04181817d1aae0fd400c8d470742339a026c013001e00440fb8227000a13b4083832d07320134028801d046e1614a238d0f0f6a5382028c4ed00a21614345825f1f9101462768ccf136e337c0548431065a0e6428287e70a361a2c4238ce10f22338a026c00f020e07dc00284ed065e233c79f90a300e21fdc0e481c7086201449dd813d009a08b4196953511620a6209ecd0b027e32b2083c4ed0462006411540118026004468b808984a231a2008c0130022009663282511a25004600991c10e9213b40078025073205dc04483f5020e277464e80111a29041e2768107024b09446334089a38213b41cc8177027a0224081825104bd02266278c5f00b70b2c12d40258e92004c276800f02820fd4115401380b6003c00984ed004a34fc59084330a0e146c4248853175e1e743b488cf2a6245dc4448d07015e043c1628831199500963a4805b001e004c276817f096210cc2d780890972211c424884b10a645fc3ce87630ed20094092856302ca38e44088a091a6a18ec0a1835f1a81050e0fb8317003a2184691872309fa1fb4696821d06a20b3a092c4ed19ba0c7ca9891772a6a02bc0878b6f1062326a012c4b10026003c02d8433011212e442987691092460c3ce88470b5e1d2400288cf003216fc0128f7f041a465c6554089801e2be425c88530ed2158c54d88cf15d101c628284ed0a5d016e282800f0026089c276805b0866146c423884910a645fc3ce876900e23f2479f808926b22224450800f22fe19ec79f951f06c21e446a68d29043a4e4c6534089a6e613b466c89d1011101c628284ed001e146c429876910921e7457a816b2a6245dc2a38b1f015e043c00c8a9715ca20c41628ad680b71414007801309da12c421985af068e1454423884910a622848c1876900b60094038832d1e7e55dc0958125030633f2038c4ed0286003a02dc749001e454c2df82b500b5019e27e84668027019c0e58067002612c40388c5d1a82282413d8af880e308bc44384ed059607e42b2850702cd019e00984ed00ce01c44328c5880e308f411784330449019e28284ed0962146442380670062161c0384067896213b4282851910a61da44249183027e46ac0338c5a802705a400981cb9a7e09446484013801e1d241fa8169037a0c5c27684b10972212442688530f3a1d943b4820718ba348c57c80f106fe22542ea91db0e4213f431d87ed1a5a004c01a83510395081e103822e82d3003c3a483f509da085c1208169020600c20b4c50509da146c424879d108e0c2411e808728d600dc0888168848310b4445423d8eb62bd210bc50509da12c428c884710921e7403880f1288251dc10b81b70061085e450917f0e0213b4184808728d6248405180370222085a038c5050a32214c3b48847114208f4103854f006a01c211ec1b7157108de6748107199d08c6575832315bd08b664e8107196508ae57581071605089628284ed008e146c3e28c8e842f242c0d7420d844e13b4a988563085202bc68488d5199908265918f3b15b5050e0a18af71e762b320a1c54f29e2041c58a868515b21d7c0a14025896246ac0128d410f7a2c8a012c00f09da04fc0128f3f15ed081e4439534804b04fc01241fb863a07e6a9a9191284907ce1958701045906162aa804e82e702f40b94183843a1db2086c43f021a02b4174918081af06640d040638e02018c24181310d221f3c1de80d70f021d5c25984890f960d5c0c282750ad905f618284eb0a0e05f20a2c35b03a605140c181f31061077e14d81f70626031c0ef857b23460d2432e800283bf03840fb80c7086a468c9a141d7862e13f413788d7062e0ed20eac37105de0bfa0e5c4a1077104062778100834b4edc0d241bd8862223a0afc4ef02bd008e27d802281e30c7c07841b981860a920dac4730069001e1388006835b037c0ef41a78a0e0d9a0ccc6a3118906060188c3882ff080c007417784e200d205ec0bd03f101ae356806a82d713b41a04011a69200420b4c1030109018603083b682cf05a45634135896210cc281888d0269056628384ed0a32211c8bf81ac828f139c08c813882832bec5828369157504f6656803106d232d209cc507066a1462092cccd288e) (ReplayFast.packedGroup 6 0x21243ce80a702350056276800f000e02a428d88490f3a45dc0879531015e03849fe81f7062e00642bd8221002a020c1bc4015802a21243ce917709da54c401b884d103602a45698ad115962b3c56d88bd022602cc2908351095a187c030401590a61da4424879d27261d545704013801e001c00880e127fa004c06380e3086a13ec07d874712c2027c04980990006030432d80ad120d004e007801127fa001c0098505162e171c3f7815d15d22c8c56d804f0215004e008800f03ee001c27685550152146c42488530f3a013c3b49177021e01740374011801e00440718013002a2bbc57b800f01b60b9c0bb4015801e0044071801315ee0c4406382f709da53443118aeb0baa2bc405c8711094e06ca009c00f002200540718035002500560078011018e0bdc07194d10c46175400a850304a2076200ac4ed0026528c44e88230a36094423c401180222ae4576801515ee176c319889b113a2084411805115de025457540518022003c55c8aed002a2bdc3198893114214fc57c8513062202f400381e50172171c2ca843b10c61b5c04e8a8a802b003c003821f06d22be2008c011002a00d60289437045d005600884ed009e02a43fc88490a36140c2828035002a1d541174015888e094400a8ab68023004c0078007043e0044282803584a22b22008c00f0022001c10f8034815310c41ac4035806a094455e403584a210c401a803080230044009c251158d00460078007043e221c27685550fde004458b80a90a36094400940a9801e0c5c91a86670606211c42488530f3a1da48bb833b021e09e4139827d00ba07b41088e8f0fd5029e4298769001e50dc3aa8ae1119e2a42048c4fb017e031c3ce9183236e3c0c0d18215087e115c04d93d9241101be0378ad8809f003c3ce91831e06013c8bb406f801e1d5457388cf1531017618b866710c211b2027c8390f323912008c0110061013668584a71a3500f642980270ed21d545b64035910e0c0c276851b108e2124429879d0ed245dc9c9833b157e2c4413981f2804f0c244248e4f10a500962768139038a510200acac105aa2afa009c431157900461288acc800f003c00893fd000e00940098007007a0054018822f13ba345464e827b095200d200ac507000a13b418480f3002a0ca4013804d1a2a34340f287511a1501360798507000a1ef435787fd1a9e208c6cc87511a9100f60098007002213b4007803d00620ca411789dd193a00d425480a7296e038ca3b9441199e211c424884d1096342c06880cf025a04c419881d70f3a206c3b1938d1a1a1a14037403d8026001c00884ed001e03cc01e804f1a1a144c07181d704be333c0b280a7025a0134687404f80260ca40798309001e0c5c2838007002213b43de82cb00ba1ff42af94e5104604b4066851b0856013c07180ab039e0e0c4398d991a85013e6cc80e31a8900f6184850709da258c627831f0f7a0b2c3fc855f255253943ce88c0804f009c357869f1a1d009e68a805d1aa5005601e8c4e8027001c5808007002600c41288aea8027001c00980f304e2001c008800f002a0fb4575800f062e03cc18484ed231e0cec954805d0fee1fe43fe80af0f3a1f6440e882328d6043c57e8adf15fe13f421d8259047211ac071834f0c762bec2188d9909824ba4141401583ae2bf2009caeb157607ec58140078022003c9fe801109da003c0098015004e09c401a8007094e0ca4a20812d026e09444fe8cd904f60cc49c681d51a79009e00a850700260044276800f02fe009c62c89fd194e0ca4219837f03a2146c28980d1019e34a4423884922fe05b409682d91a7a075c66c8e391a62013696386b90f820812013c015002608bc01382510a0e13b464784330fa1009e00a8507002600442768027094e12b41288c7b190610cc16a851b0aba3122013c015063e0c0c28380130022003c0a38565058a094462481d718f500560098af50eb6004e00884ed001e12c40098271006a001c36788490f3a460c00a874b004e029c194812b04a2336c2d7820b04c647e48a94027801e013412883c708c2049c057883115150056367884d0eca206c13884b1002213b40078015014e0ca4a3b9441025a094421985af004e26cc0718cd1112a17549b28cd3101604fc1d9402786260cc4131938d0d760bfc29d8f2b0b6e3d4200ac6cf10961d8c424879d001e12c427682510b5e005456e868f07ae1b8c26f8a88802b003c12885af0962004406a8aef01c62bb402783511dea442c47185be802712c400a874b002602a40138031131e09ec654402789da12c4283851910961d8c4268765103621248c1879d108e05fc079808728d646ac695803702220a6462d8a01065251dca2080a301a204b40fa84cb051a1de409e8d32802712c41b788492306004c56691ab15ed004e009822e802b12c400884ed001e0c5c04881070a0e1464426884b10361d943b180a9002a00c46498027065210cc2d78165102251dc071812d0c76033464f88950baa1c9c39084c909fa32841a883b306e61ccc91940158962024408380a909da141c28c884b0ec621343b2881b10921e74423800f062e03cc043946b006e044421985af01c604cc19494772882028c0688015058e2044373863b0c7a191434681171a3227a41dd849c822f13f439385d5112900560518111006e26cc66884e5002a)))) (q (q (ReplayFast.packedGroup 6 0x181401b85610939007e62d8d2b1a2a12b40db4017801e00340018011000e51840028751086a004ca6885d5002e345c6a08d3518ba2824253827a802f141c27680170062146c28c81210866343a00bc50709da009c01188931b660a62006c0030022141c2768021002e0034239817704be146c424879d23061f7c3a786331a560744654400d8006097c00885070006008400b800d22fe13b428d88490f3a039c194816d003e00fc0f7401f802e007c010800f017a000c0088507000e00fc6958d151a82074428981451951005e00f802100060044283800709da003c18b821f1a5a345c691953f037a0d440e883e3195621240da8669105201fc00b80c4803f00840018011004a007c2398177007210ac40c802f230610b43a740398a0e13b428d88490f3a040c073401f804a1ca401080030022141c00f842b001a45fc4509373004e07bc065842d031e343c2348d0c801b13b4423800d07fa1462012c011065a000c283800709da003c18b825f0a361f9c704801f108e1a142fd850f06c236a48bf8deb00d60e14484401f8006004428384ed0a36211c8bf801e8043000c0088507000e13b4010825f0a3621248c18039004a171c02686331a46011c668404d9a82336c023c48d0b2900960088003000e00842aa8025007f141c276825f0a3621248c1863318a2278c026827a804b00440018c5b1a6632a468a8329094e0c24012809f16f900e628384ed0a36211c8bf8791003f007c9b9400d89da211c006851a80630cb4423884922fe22840b7816d282e03340f785fb07124c440d1400d801a10b468a4027865a45fc45082fd02de505c451891080470cb4283851b06fe382442380cd0bf6555c17e40218aaa141c276800f062e087c91a86670fde019c078825f0a360dfc4238849019a45fc3ce807302da04b400f8cab28d6043c236812902ad007e28384ed0a3621243ce88471142506c7e4803112be315423e946b010e04c408a8158802f043c9f740038022001c007802727fa03840108017018e038c21a80fb0e8e027c04c81df0006462400f85ed0801005e00793fd03ee089c28384ed002e00e401f81bd0a36008c53f82e2807f141c380817d007e36641f18d4880730c0c28380391abe07946b740398606141c0be8d5d0862366403887af065e33d200bc00f27fa089c28384ed002e00e40de851b10920b8c3ce8929272609544d74039802e003c00c80e1044e02f428384ed0e0200fc28d85192b3a36641f1842b1a8a337c28b8039070a013c0234017801e00649fe850709da005c0de8cf70a36214c5cf876904aa1d5465f4017801e006411383030a0e001c36684ed02fe014402c8d4319da10cc00b4059800e003c00c831703ee0c7c28384ed086236647e480712a76211c34282e90bf645fc3b68deb033201ac07281a080a3014467691ad1ab50146380831f0606141c27684311b32096ca748fc92a76211c424884d0f5e180430f861b0bfa45fc4908cf10a3e018c03b404f8372110c015403f863e0c0c0c34021801e001c01380e127fa07dc05e80110042031c07183c1086a13ec07d874712c248ec002815302aa027c049809903be1f6c069802b007b0a0410d4021801e001c07093fd044e02f428384ed002a0084011851b02fa06f2010c227004210cc2188d48804f009c007803d01c60044128804f0a0e13b4018803f286e146c2198c60809f09440bc4027801e001c01e80e3079600440098027086604940be8088804f05fc1288026807b004402c803c808f32dc2568cac807b014400780bd0a0e13b428d803d04a200fa01ec0070a0e13b428d88490f3a45dc087884722fe147c096831f0aaa013c0ab809f012602640158047015a165401e80ee808f141c276851b10920c7c2aa804f015a00f40188047199901460288059886210cc1288c5e80a3001c007821f0606141c27694e90a36211c424917f0f3a147ca98917701fe00dc8bf851f04a202144c481ae807f21243ce91770062008c08c8c7c803f007c2dd8680804f0c7c181850709da53a428d88471092008c8bf879d0a3e54c48bb80a3006e51fc3bc840b03e9008e424879d22ee211c8bf851f23060c7c181850709da009c41c802308a2062a011c31f09da009c21440218606141c276851b108e21248bf879d0a3e54c48bb812d01fe00dc087808502ae027c0278bb08027144c063843509f6534401189610bce00fc13f932f0c1a0f3417082f3277d004600384ed001e00449fe80e10026008406380e3086a1d1c57b80fb03be024c04c80db0eb202440608af1114a02b4ab440218026003c576801127fa50f457c80e115d6014457786dd108e2124450879d230618cc57b801915ba55a41938af10e5e1cb42fd8685048a37ac3f8808d00410146009800f000e004457693fd287a038405e8555159a00541858af6802b07dc18b805d0cce016427e923510c2079c033845b070e1844a6e4013801e001c00880e127fa07dc0098015006b031c07184350e8e03ec0ef809f012602640a98155000603048c493692476086c2648280802b004c007801127fa13b400a84c10a0a08ec5858b05016a21243ce881d2a624e4c08080af1e6e2b6a00ac00f000e0044054801301c24ff40fb84ed0a3621243ce9531015e00543a3803504120c8470487e70bf61a1412291e905be086c43386fa806b) (q (ReplayFast.packedGroup 6 0xc6b540cf8006307a065c003162503260018d2e818b000c6b940c180062c2205fc00315c502ee0018ad48173000c57940b780062c6205ac00313e902ce0018d1c8157000c68840a9800634da053c003197102960018ca48147000c663409580063322047c00317c502360018c288113000c556408780063032042c00317e5020e0018c2680ff000c48c407980062e8203bc003169501ce0018b3480e3000c54a406f80062da2036c00316f101ae0018ba880cf000c5d5406380062e4a030c003174d017e0018c6e80bb000c64040598006315a029c003191101460018b1a809f000c69d404d80062c72024c0031acd011e0018d7a8087000c6bc403f8006323201ec003185500d60018c008043000c69c401b8fae16fa00bc799029e4e8a009c0030032315c01080130006093c5f94013800632946978013002e000c69780030662329400d8d391a6e190c0b88685235622643b18d1109561dfa009c00318ae34bc579850b194a00d466b8003026e0ca4285801b1a721bfc18494d51c7201249778d270f521eac0f881150026460c3f081750e26347201ac00318ae0ca400180bd052e063400d8d39286e349c00982010c663472010c00300322bcc62b8d2f0a16006c69c84f9194a0c2469d86031bf2531c0ff851d114a34745f985d523063764a688d268033000c010801b003200d46638d73163600f44878d02807b000c00d82511916066c5d44035800600640108035007a330456a8c9704a6138c1288e3917a652ec0c087a9013e367c0ca9183236e3c0c3198839042a4f640c98cb90c76042405f808f04fe3e3c015403d806a006401e93fd00063a0c01f82c50b9500fe001825300622ab201ec035005a000c1018e83007200c412894a6806313e401840398006105201ac003003200d4129825117a64ff40c0403580060064010801b1cae00b4001851305861834303801b1cae1aaca1b825118f22d2c1c6931d013e06541ae4031860a1bfc44492a90d3a010c3fb87f90bae176c3ce9269022a09dc3f580a501761de412887c8805b000c11440198006006c00c8d731af62c6c128803519162ea412988cf1851006600180191992094c016825117a606044678b588033000c01094cb007a50bca1b82530072038400c81a70062505c39685fb007e02f48f482df089646dca5d82c50f52027c0728cf302da079c768403f80062f8c34a8c1e8033000c00c8b128073000ca658039034e00c4128872d19021a54623403d8006006c3a38003299650bc129803d01c20cbc01f80331856233c5d540338006014c0198b34807f000c5898b1d155a142439785fb23d100f600194cb0072069c25280030e5a1a1437b863b1072080404f83808073000c5898b1d21362b0a018c003006235d201ac003198e00743758d028063243c682402d8006330456a91ad192d00861298003006235c40018031004200b40138d791632243c1288d011cae3222018c003005a009c0188c291af609449fe8c8a806300840168003059646ac44f876904a222245568b1d27fa2b0a010c003198a000c0138cc7000633040018ad500062f4c18f850b0426094464b8181119e0084a76802f863e13e4181888903fa157a016c003004e00b40178d71004e00b401780031632309c48782511a0232244678f3f00421fdc444402f80060b4c6b9832111f900b60168003198900b60018027064233044d08cc70d1214249eb802d114a22a43ce87ad15aa0c4427c832103c62502013c0030035009611a8269004a240c1d1910a804b0ebca994023800617e4111402180060a9c5bc401f8fd201e48f7401d8006517a00ccb1d01ba2b8a00bc00319ae34dc15b8af2802b000c6469577191100460018656801f0f04975400d86264fec0e940078b3e0b02001c007001e00340fb801527fa038401a800f001a4ff400a80030022141c00c87470312003c0fb825f00e2005c16f8d2b1a4234540d284ad06a2444200cc00f001a006418b80e127fa00540fb82270006004428384ed04be069428d88490f3a007400f8d171a5a54fc5048d2319ba0d440af8165025e40fc0d7910101ee408a00fc0070cd2003c00680110a0e13b428d8847114245fc0fb832d0fce01c433d868503850076008850709da000c0078007001a097c28d88490f3a211c8bf8019062e4ff400a81f7044e1f7c3f6832d0fce382403886850bf60ba400e81d1192601b4651806b1bd60d841c280d6803b21243ce884722fe13b44f48d191942021ca358111016e0f9200bc1f70a0e13b428d80711166212200ac00f000e003407093fd03ee001400a80c7003a13ec1e0843529a21d1c91d896101a603ec0ef8365013e024c0aa93bd02a600f40604015801e001c00680e127fa02f40fb80030022141c276825f002a146c0c48847109201c479f917f0f220b7c8db950a801b003c003800d01c6005c1e580030022141c276817f003e0084011851b0a3210240bb84331a1a50dc64e402386221bfc2838847109245fc3ce80e724d211841948037124205b402f816e8043038c05e850709da316c6958d150532350419481d1095a144c6548425019205140f7401f8a0e13b400f83110042146c28c840902ee23a421987de80430c441968701108e21248bf88a112421e748c18e1126e6360ca0b80e724d2118441c8db3019e034407f862d0b1a) (ReplayFast.packedGroup 6 0x5c40c68685002a03c406e856305921fdc3ee94e7036201aa00ac001003a00bc01b830327fa000c41c8db30c7617542708101002a0cea007c02f006e00740138473007220e46d9863b0baa1384007404386060c4c61b87f91bc2040419d403980a203c410980dc805f000400e80bd004e098c19881710d6a1aec01c802e807f1d2c1054039862620e46d9863b0baa0a2c1778524806f00740138021062213e40548037113a1d9c0b18161015e043c418806c806f002c0138021003a4b1441c8db301aa18ec2ea81272a7100c60138f2d0041000600e831304e202f40138031000202d405c8021009e02a427c83110a1a00dc071918b0d16229445489410f3a460c3d692c5080d00de1968263186e22943d48d83282e4f5c9b98e110d0a17ec064812d019a1d7c1609227088635fc04085d8800300c400e80bd004e0004028804701e2161406e802f84c60c4c013803700d5000600e803102120c4c05e8001016e013401780bf04c630dc45293d70196110c038818d27e203f407a4001803a00c418980bd0002010c01780db04c6019c01bc09f03224fc40e08342805f158c00acf2d0ff10006018801d000213e408480270e8a0c4c13880bd0a1a00541788263006e040434e92a9041e00bc31d8453015e111c77887bf21b100de05e8265031a098c1788e2327e2468c2c7859f01ee185400f4015986e22943d48d83282e4dcc70886850bf604b40668233002a017403b8443244e0e142ec4001803a0c4c070825508960404000804a806300c400e8027006e0944079825500d500de0188109003a00e401b802980520954038403980620074128806704aa00fa01bc251003a0c4c0058063021e045c78784f904e200dc2ea8045055a03848d7829b069203dc9a140378a1a1bfc18194a3083a224c058803722fe248423140318016009c05c80210166013c18886ff065a14342ed94c700e9007600e80270062008412880f28063002c00e8031016600ce128805e806313e400e80290026143c2ed803100b2029418880f9024a035416a843b10c6044c05e809f013a1b5c0494031800611fc44e889f04a21d9c3b4818127261b9447e80d30206171c0294029807202e200ec00b004e080c9fe80e1003a00c40148051017202dc05d810911f900a611380290042011c078805b014500a627c8029012a013a014c5db0115007601393fd01c2089c0058203005200c42ed80510042011c051812b0032096c08c801d0b8e0342018c027018202cc07780a700920cb4018942f058a00cc0724029804e4ff4113800b00c2030405980ef014e0c0c0248db3005204ec20e4061804e4ff40058061021601a4045802101a2028c08c812a81170cb42868701044e01d6188863300521074449803722fe24840b6888102dd01a602880bb01f2035a030c02727fa1d1c07081f7001602f403480610a0201d415880930dae030c07d809929420df404586250692123c746409983ee124c8fa840d0df60b7c12288670da5024e21d882c80eb00640d380b880d3027c0c6815302aa0432030c227004e018400c81090876171c03481e702ae04b403a8051008e007412d407589f2528c449889f22fe1da40b6811480c3009c05c8021009e18cc196820080af030c02b40458bb6017a007c07900e20184037821300d9002e05e800b01320634007826d008a1b5c0aa9422808b02f4005800f018e01140498545086a4b2c0974045831a111404f853d0132009c263850f0a26520490580ad023e11ac035807900ce01bc31d9246801f031c21a80450f2a3cc40074045817a002c0c6809f013201d40638539035203b4a40920b023e10fc3e9804481db002c04c8093086a0f0405e84c9023a04c48eb80ed071104c621a800b098e04be076867c823b0e0c0a885a12405002e03a80c7086a0f0407d80e10026143c005800f0a860e0c20f9203250216640f48112801f031c17b843505c21e54063812f0801002e03a8435018e03ec07080130a1e0bdc013853d0a8a002c00785f90e9604442db91650c52453a007c075086a031c07d80e100261c2417b8441001e151428780bd0d4612543cb841b02921b5c00f809d022501d605e80c700ea038421a811d024720c40894075886a03ec0a9818d088653dc96c84c922ea01d4a40411d817a048c08e818d02e603ea097d3a32b19049631b804e822f099c78a40e9822e03a40924095812a0e3c0214125824a018e095802724d200a43ce87a5020e1fe444f847f04a2018c02f88cf04aa03943aa80a68257009c07782530b6202343ce87f91112094403580f3119e095400e41298b6203ba092c0270237008405992690f4a227c31940e9822e0d3c09280e9005217542ee811b010903a61a78125086a49a4014879b0baa22849b38401109e03a499785fb282e094c128803d049203fa092c0270042009c21a825304a2023403580f3018e027c78c4121819238e4071411b886a4d9a08bc0b9007202e4013805124d21e743fc811584a601c40448255119e02ec3aa80be8007000c766411380060732088c00309ad042e00185a28213000ca65410780063a7a081c003294d04060018edc81ff000c5e040f38006322a078c0031aed03be0018d6481cf000c62340e5800633ba071c00319ad03760018d0281b7000c68240d780062c3206ac0031a4d034e0018c7881a3))) (q (ReplayFast.packedGroup 6 0x1b200fc0450009002614d93fd0009001e00f8009000e004c02c811306d60052004c01f001206ec02f401f800a00ec8f1803b000a002c377880c803b008c04240098002002200dc02700561d1a004c01f003600840a5802b003a00240f0401d805601640018067003a51c4038401b8002008400380030052006c00940298042000c06c80288043000401080148053044c1f980148043001401093fd00520034011805d01060214164808e80530ccc2888052804300140138045001a008c01080190172038c012c0c9005238e401287a880472094449917f04a6048405c4021800a4ff4199808500e600fc2d9802d1d3600ba006c005004e00849fe800c803b01c403f80770062019a008c25300de023c007c255003100160138001003a1d1400780050022094c0448083011e161401e401180b2038c054804f017202cc25e8084801f007400880270e8a1b14000800f0bee041c082400f80221b1421a9151001e18a40219166803b000400e801f813e000a00ec0010006008c01980270e8e0074000805903d6228c2cf85b5006e10d402680410bba00e48de92991e32007a020c089011e00f48d680ce8073403c8a58055226500de01385f7020e403c899805722b1008e01981e1004500ce0138747003a00dc01181e90013009c3a38001001210d42fb8107002a1e6402880e1068900262ba8001001236dc0d5804d00f60bd2004c5750002065c00a80e11e32018c004833f00660122011c01d004500de0008035002e076c73d8f1920c900d60138435114617dc083879900a1008e038806f00ce46b403c401d8002009c3a38005000617dc0838015013e182c8ac900f037e012c01a9163222e16d43128874800b000400a81ad078210d4287800101c20014001809f01f60104024400d84a60032007c0110d8a009c3108627003a46f40824007800e027c02f40078a1e052401b80070b8e507c358879709a6126437b802709ba11241fb803a800f003c9ce86bf029210ec409850f006e20140ab810f03ce056c1e4814d01d2001473f80471fd6001c02d400f806e05240ab810f004e008c00780a901aa478401040238072008c01480f10596028a02fc001000500de0228036800f16fc01f800680b7012c01a9112800f016c00385b680b716fc01f85c0809b013403240538ef600fc2df404187f2025a01fc05300b601a42ba85730ade15c402f911722de42b402093970f621ee43ff92bb007e4134207841300a244cc8b581dd26ae433201fc03f00a244cc0ee90cd0b2e1c0a01fc40d22d600fc86681dd082e403a02fc05b004e10d4030405380b601a42ba85730ade4364876805f03ba3f7c02990e1081a186c877405f8c3643bc206841300bd016e034804321ca15c42b78575008601a42b9855722960284884914f2282113436f85db00b501a62da800a80cb0194884405fa1c242cc84480eb2079016e8e6959e808710ac2b9856f00b2010c20080af0c4e1072021c0430166094c02f4059804e008400082530119013602c804d00aa3faa02ccff900b643fa028d00f2266014c88b4049809244448a0805b20150126024910900b23faa024c049006a3ffa023c7452221003e129804709f200ac08480010606022401e800f0f36224c934846110721c4408780af0c7617541478107002a10d420087750135003e015803d011245fc4508e11282e03342fd817b001e021a023c02b00020234028804700d21dd40354069849a03ca015c0270002395c00a402589f20c448c18e37104a02cc0488084802f00ac00b802480cb3ffc029912480c70b7c99c401b8376517400d859b0b321332030c001020d017e000808680bb021404780cf09c6022201ac3a70069016e1d1803480b30eb401a4057873600d202ac3970069014e1c88034809b0e2c01a404b876200d201fc065007d01261cf8034808b00ec01388ac8077000400a401780aa00ec6e68016804b009401a4043885e00d2016c0270e8e00b404f845d004e092440685f70c1609fa01bc0270e8d00ae015803581560004129803480674e8cab7403189f207fc01b402f86660cdc121402b805600c401780331fdd00fe2c88d5480731c340888ee08053029406a94370041003e1888029001d00de301941b24c64c6417688a4801f1434380800e806700c41ca9000806300ac01783ab07263fc2017c3af075a0bea015c23f2a0a0ec41cd911e80531434a63401d8d8a00448b94015802a021412880fe802b093c1298058801f176c03a400d804e0232005c0270e95000e036825300e5000600e800b0002144c9fe8003001e043c0068015005600a4017803104a20172017c02f006500c671c825101cd00be3d4879d121a02bc091402b8172038c06480311005005605e8443031a06140ab80570dad003e013811b00c600a2001c00127fa00dc001801d0626002c0138303001e227444f87670ed20cec00a810f00564c8c0cf803e80574ff400e83130202027c0c893f11c461fa410c859f23de037c418828901ee099c1e68422802b49a4094400f80024ff401b8003003a00bc00a800f107218ec021400f802a003c0178037060600049fe8003003a0c4c00580bd004e03bc07880dd018a13dc2b182c908861fe4954818d0f3a02bc0b0810f10620a2403e819d02e620ec0154015805e00dc000801d017a009c12b82e904ca) (q (ReplayFast.packedGroup 2 0x1c2ad80148013001c004801b283e0004001809f03d207ac01a80168013007c0068009000e027c0098e2300290036004800d002202e4007802301110046008800d004e007400c8024803b0024006809f000e388c0028333003a027c22e80071c4600b416840118022038a004c1130042002400140218032) (ReplayFast.packedGroup 0 0x900060004002800b23c60052001c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41305 : (runProg 6 (evenMask 217) (s41305,get4 s41305 0) p41305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [60] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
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
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h20 h24 h56 h64 h72 h76 h80 h92 h100 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s41305 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R Z6863 u108 108),(R u1 Z3 1)⟩,⟨Z1091,(R Z4545 u96 96),Z1091,Z1091⟩,⟨Z1973,(R (R Z5468 u100 100) u112 112),Z1973,Z1973⟩,⟨(R u56 Z2792 56),(R Z6142 u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u65 Z130 65),Z3854,(R Z7490 u92 92),(R u65 Z130 65)⟩,⟨Z1328,Z4731,Z1328,Z1328⟩,⟨Z2204,(R Z5572 u112 112),Z2204,Z2204⟩,⟨Z2997,Z6372,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z420 1),(R Z4266 u20 20),(R Z7741 u108 108),(R u1 Z420 1)⟩,⟨(R u29 Z1501 29),(R (R Z5274 u79 79) u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,(R Z5699 u112 112),Z2382,Z2382⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6552,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4411,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1791 u39 39),(R (R Z5373 u20 20) u100 100),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2558 113),Z5956,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3384,(R Z6671 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,(R (R Z6991 u64 64) u92 92),(R u65 Z28 65)⟩,⟨(R Z1145 u88 88),(R Z4580 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2025 103),Z5496,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6192 u92 92),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z194,Z3880,Z7543,Z194⟩,⟨Z1370,(R Z5210 u79 79),Z1370,Z1370⟩,⟨Z2243,(R Z5601 u96 96),Z2243,Z2243⟩,⟨Z3026,Z6416,Z3026,Z3026⟩⟩,⟨⟨Z495,(R Z4302 u20 20),Z7773,Z495⟩,⟨(R u29 Z1557 29),(R Z5311 u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),(R Z5723 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3206,Z6580,Z3206,Z3206⟩⟩,⟨⟨Z928,(R Z4449 u112 112),Z928,Z928⟩,⟨Z1830,(R (R Z5403 u20 20) u112 112),Z1830,Z1830⟩,⟨(R u113 Z2612 113),Z6000,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3455,(R Z6706 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R Z7136 u64 64),(R u1 Z45 1)⟩,⟨(R Z1195 u88 88),Z4619,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),Z5523,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2958,(R Z6232 u64 64),Z2958,Z2958⟩⟩,⟨⟨Z283,(R Z4206 u79 79),(R Z7604 u64 64),Z283⟩,⟨(R Z1410 u92 92),(R Z5229 u79 79),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2303 45),(R Z5638 u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3046,(R Z6448 u64 64),Z3046,Z3046⟩⟩,⟨⟨(R u76 Z541 76),Z4334,(R (R Z7802 u64 64) u108 108),(R u76 Z541 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5329 u20 20) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),(R Z5752 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3291,Z6612,Z3291,Z3291⟩⟩,⟨⟨Z970,Z4487,Z970,Z970⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5426 u112 112),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2680 u100 100) u120 120),(R Z6026 u64 64),(R (R Z2680 u100 100) u120 120),(R (R Z2680 u100 100) u120 120)⟩,⟨Z3501,(R Z6772 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,Z7312,(R u1 Z92 1)⟩,⟨Z1278,Z4687,Z1278,Z1278⟩,⟨Z2180,(R Z5544 u100 100),Z2180,Z2180⟩,⟨Z2979,Z6276,Z2979,Z2979⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z4246 u79 79),(R (R Z7704 u64 64) u92 92),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1485 93),(R Z5251 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R Z5665 u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3072,(R Z6522 u92 92),Z3072,Z3072⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4380 u96 96),Z7835,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1737,(R (R Z5352 u20 20) u96 96),Z1737,Z1737⟩,⟨(R u49 Z2527 49),(R Z5802 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3331,(R Z6640 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z4516 u96 96) u100 100),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1947,Z5448,Z1947,Z1947⟩,⟨Z2754,Z6082,Z2754,Z2754⟩,⟨Z3575,Z6839,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R Z6867 u108 108),(R u1 Z8 1)⟩,⟨(R u24 Z1107 24),(R Z4549 u96 96),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2004 103),Z5474,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2828,Z6150,Z2828,Z2828⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3860,(R (R Z7521 u64 64) u92 92),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1354 u92 92),(R (R Z5196 u20 20) u79 79),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2211,(R Z5578 u112 112),Z2211,Z2211⟩,⟨Z3005,Z6382,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4271 u20 20) u96 96),(R Z7747 u64 64),(R u65 Z441 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5280 u79 79) u112 112),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2394 45),Z5707,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6560,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z905 u20 20),Z4417,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1815 u100 100),(R (R Z5379 u20 20) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2578 49),Z5974,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3412,Z6678,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R Z7009 u108 108),(R u65 Z32 65)⟩,⟨(R u24 Z1149 24),(R Z4588 u100 100),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u103 Z2029 103),(R Z5501 u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6200,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u1 Z207 1),Z3885,(R (R Z7551 u64 64) u108 108),(R u1 Z207 1)⟩,⟨Z1381,(R Z5215 u79 79),Z1381,Z1381⟩,⟨Z2248,(R Z5606 u96 96),Z2248,Z2248⟩,⟨Z3031,(R Z6424 u108 108),Z3031,Z3031⟩⟩,⟨⟨Z505,(R Z4309 u20 20),(R Z7777 u108 108),Z505⟩,⟨(R u29 Z1567 29),(R Z5315 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2496 49),(R Z5735 u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3211,Z6588,Z3211,Z3211⟩⟩,⟨⟨Z933,Z4459,Z933,Z933⟩,⟨Z1834,(R (R Z5410 u20 20) u112 112),Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z6006,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3462,(R Z6711 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R (R Z7157 u64 64) u108 108),(R u65 Z65 65)⟩,⟨(R Z1199 u88 88),(R Z4655 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2144,Z5529,Z2144,Z2144⟩,⟨Z2964,(R Z6252 u92 92),Z2964,Z2964⟩⟩,⟨⟨Z292,(R (R Z4212 u79 79) u96 96),(R (R Z7617 u64 64) u108 108),Z292⟩,⟨Z1420,(R Z5234 u79 79),Z1420,Z1420⟩,⟨(R u109 Z2314 109),(R Z5646 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3050,(R Z6499 u92 92),Z3050,Z3050⟩⟩,⟨⟨(R u76 Z548 76),(R Z4350 u112 112),Z7810,(R u76 Z548 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5334 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),(R Z5759 u100 100),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z6620,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z980,(R Z4493 u112 112),Z980,Z980⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5432 u96 96),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2694 49),Z6034,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3517,Z6797,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3801,Z7354,(R u1 Z102 1)⟩,⟨(R u93 Z1292 93),(R Z4697 u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2184 u108 108),(R Z5550 u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2985,Z6288,Z2985,Z2985⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4251 u79 79),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1489 93),(R Z5257 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R Z5670 u100 100),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3078 u64 64),(R (R Z6531 u64 64) u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4384 u100 100),Z7844,(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1759 u100 100),(R (R Z5358 u20 20) u112 112),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2531 49),(R Z5844 u112 112),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3339,(R (R Z6650 u64 64) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z4525 u96 96),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1956,Z5453,Z1956,Z1956⟩,⟨Z2777,Z6092,Z2777,Z2777⟩,⟨Z3586,Z6846,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R Z6880 u64 64),(R u1 Z14 1)⟩,⟨Z1128,(R Z4556 u100 100),Z1128,Z1128⟩,⟨(R u103 Z2011 103),Z5479,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u103 Z2832 103),Z6162,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3868,(R Z7530 u64 64),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1358,(R (R Z5201 u20 20) u79 79),Z1358,Z1358⟩,⟨Z2232,Z5585,Z2232,Z2232⟩,⟨Z3011,Z6392,Z3011,Z3011⟩⟩,⟨⟨(R u14 Z465 14),(R Z4279 u20 20),(R (R Z7753 u64 64) u108 108),(R u14 Z465 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5297 u79 79),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2420 109),(R (R (R Z5712 u96 96) u100 100) u112 112),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3182 u64 64),(R Z6567 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z920,(R Z4426 u96 96),Z920,Z920⟩,⟨Z1822,(R Z5384 u20 20),Z1822,Z1822⟩,⟨(R u49 Z2588 49),(R Z5986 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3422,Z6684,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R Z7030 u64 64),(R u1 Z37 1)⟩,⟨(R u24 Z1155 24),Z4600,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u56 Z2044 56),Z5508,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2927 113),Z6210,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3950,(R Z7586 u92 92),(R u14 Z255 14)⟩,⟨Z1400,(R Z5220 u79 79),Z1400,Z1400⟩,⟨Z2259,(R Z5614 u100 100),Z2259,Z2259⟩,⟨Z3035,Z6432,Z3035,Z3035⟩⟩,⟨⟨Z525,Z4314,Z7789,Z525⟩,⟨(R u93 Z1592 93),(R Z5320 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2500 49),(R Z5740 u96 96),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3237,(R Z6598 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z954,Z4467,Z954,Z954⟩,⟨Z1838,(R Z5417 u20 20),Z1838,Z1838⟩,⟨(R Z2652 u20 20),Z6012,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3488,(R Z6730 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R (R Z7247 u64 64) u92 92),(R u65 Z69 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4667,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2152,(R Z5533 u96 96),Z2152,Z2152⟩,⟨Z2969,Z6260,Z2969,Z2969⟩⟩,⟨⟨Z317,(R Z4227 u79 79),(R Z7688 u92 92),Z317⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z5238 u79 79),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u109 Z2318 109),(R Z5654 u96 96),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3055,(R (R Z6506 u92 92) u108 108),Z3055,Z3055⟩⟩,⟨⟨(R u76 Z593 76),Z4359,(R Z7817 u64 64),(R u76 Z593 76)⟩,⟨Z1723,(R Z5339 u20 20),Z1723,Z1723⟩,⟨(R u113 Z2518 113),(R Z5776 u100 100),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3319,(R Z6630 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z984,Z4501,Z984,Z984⟩,⟨Z1934,Z5437,Z1934,Z1934⟩,⟨(R u113 Z2719 113),(R Z6060 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3546,Z6809,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,(R Z7369 u64 64),(R u65 Z116 65)⟩,⟨Z1307,(R Z4703 u112 112),Z1307,Z1307⟩,⟨(R Z2188 u108 108),Z5556,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2989,(R Z6358 u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z4255 u20 20),(R (R Z7731 u64 64) u92 92),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1493 93),(R (R Z5262 u79 79) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z5687,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3089,Z6538,Z3089,Z3089⟩⟩,⟨⟨(R Z750 u13 13),Z4396,(R Z7848 u64 64),(R Z750 u13 13)⟩,⟨Z1763,(R (R (R Z5363 u20 20) u96 96) u100 100),Z1763,Z1763⟩,⟨(R u113 Z2550 113),(R Z5854 u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3353,Z6656,Z3353,Z3353⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4531 u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1963,(R Z5458 u96 96),Z1963,Z1963⟩,⟨(R Z2781 u120 120),Z6108,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3595,Z6850,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,(R Z6931 u64 64),(R u65 Z22 65)⟩,⟨Z1141,(R Z4568 u100 100),Z1141,Z1141⟩,⟨(R u103 Z2020 103),Z5491,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u56 Z2843 56),Z6178,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u76 (R u72 Z178 72) 76),Z3876,(R Z7539 u108 108),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1363,(R (R Z5206 u20 20) u79 79),Z1363,Z1363⟩,⟨(R Z2238 u108 108),Z5596,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3021,(R Z6408 u92 92),Z3021,Z3021⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z4293 u20 20) u112 112),(R Z7765 u64 64),(R u14 Z478 14)⟩,⟨Z1553,(R (R Z5304 u79 79) u112 112),Z1553,Z1553⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5718 u96 96),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3197,(R Z6574 u108 108),Z3197,Z3197⟩⟩,⟨⟨Z924,(R Z4432 u100 100),Z924,Z924⟩,⟨Z1826,(R Z5389 u20 20),Z1826,Z1826⟩,⟨(R u113 Z2602 113),Z5994,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3430,Z6694,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3729,Z7087,(R u1 Z41 1)⟩,⟨Z1165,(R Z4604 u112 112),Z1165,Z1165⟩,⟨(R u45 Z2084 45),(R Z5516 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,Z6222,Z2942,Z2942⟩⟩,⟨⟨(R u14 Z267 14),(R Z4199 u79 79),(R Z7590 u108 108),(R u14 Z267 14)⟩,⟨Z1406,(R (R Z5224 u79 79) u96 96),Z1406,Z1406⟩,⟨(R u45 Z2297 45),(R Z5620 u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3042,Z6440,Z3042,Z3042⟩⟩,⟨⟨(R Z533 u12 12),(R Z4325 u96 96),(R Z7797 u108 108),(R Z533 u12 12)⟩,⟨(R u24 Z1617 24),(R Z5325 u20 20),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2506 113),(R (R Z5745 u96 96) u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3259,(R Z6604 u108 108),Z3259,Z3259⟩⟩,⟨⟨(R Z960 u20 20),(R Z4474 u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1871,(R Z5421 u100 100),Z1871,Z1871⟩,⟨(R Z2676 u120 120),Z6019,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3495,(R Z6757 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3773,(R Z7271 u64 64),Z88⟩,⟨(R u29 Z1255 29),(R Z4675 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2159,(R Z5539 u96 96),Z2159,Z2159⟩,⟨Z2973,(R Z6268 u108 108),Z2973,Z2973⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4235 u79 79) u112 112),(R (R Z7696 u64 64) u92 92),(R u72 Z329 72)⟩,⟨(R u29 Z1476 29),(R Z5245 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),(R Z5660 u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3062,(R Z6514 u92 92),Z3062,Z3062⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4365,(R (R Z7826 u64 64) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1733,(R (R Z5347 u20 20) u112 112),Z1733,Z1733⟩,⟨(R u49 Z2523 49),(R Z5787 u100 100),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3324,(R Z6635 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z1018,Z4508,Z1018,Z1018⟩,⟨Z1942,(R Z5443 u96 96),Z1942,Z1942⟩,⟨(R u56 Z2737 56),Z6070,(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3564,(R Z6830 u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,Z7390,(R u65 Z126 65)⟩,⟨Z1321,Z4723,Z1321,Z1321⟩,⟨Z2197,(R Z5567 u112 112),Z2197,Z2197⟩,⟨Z2993,Z6366,Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4261 u20 20),Z7736,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1497 93),(R (R Z5267 u79 79) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5693 u112 112),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z6544 u108 108),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4403 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1786 u39 39),(R (R (R Z5368 u20 20) u96 96) u112 112),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2554 113),(R Z5867 u112 112),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3372,Z6664,Z3372,Z3372⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4535 u96 96) u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1968,(R Z5463 u96 96),Z1968,Z1968⟩,⟨(R Z2786 u120 120),Z6130,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3615,(R Z6855 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R Z6864 u108 108),(R u1 Z4 1)⟩,⟨Z1095,(R Z4546 u96 96),Z1095,Z1095⟩,⟨Z1974,(R Z5470 u100 100),Z1974,Z1974⟩,⟨(R u56 Z2796 56),(R Z6144 u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z139,Z3855,Z7493,Z139⟩,⟨Z1329,(R (R Z5193 u20 20) u79 79),Z1329,Z1329⟩,⟨Z2205,Z5574,Z2205,Z2205⟩,⟨Z2998,(R Z6374 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z421 1),(R Z4267 u20 20),Z7742,(R u1 Z421 1)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5275 u79 79) u100 100),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2383 45),(R Z5700 u112 112),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6554,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z883,Z4412,Z883,Z883⟩,⟨(R u103 Z1808 103),(R (R Z5375 u20 20) u100 100),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2575,Z5958,Z2575,Z2575⟩,⟨Z3385,(R Z6672 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R Z6994 u108 108),(R u65 Z29 65)⟩,⟨Z1146,(R Z4583 u100 100),Z1146,Z1146⟩,⟨(R u103 Z2026 103),Z5497,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u56 Z2852 56),Z6194,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u1 Z195 1),Z3881,Z7544,(R u1 Z195 1)⟩,⟨Z1374,(R (R Z5211 u79 79) u96 96),Z1374,Z1374⟩,⟨Z2244,(R Z5602 u96 96),Z2244,Z2244⟩,⟨Z3028,Z6418,Z3028,Z3028⟩⟩,⟨⟨(R u76 Z499 76),(R Z4303 u20 20),Z7774,(R u76 Z499 76)⟩,⟨(R u29 Z1564 29),(R Z5312 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),(R Z5724 u96 96),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3207,Z6582,Z3207,Z3207⟩⟩,⟨⟨Z930,(R Z4451 u112 112),Z930,Z930⟩,⟨Z1831,(R Z5406 u20 20),Z1831,Z1831⟩,⟨(R u113 Z2613 113),(R Z6002 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3456,(R Z6707 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R Z7144 u64 64),(R u65 Z62 65)⟩,⟨(R Z1196 u88 88),Z4620,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),Z5525,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2959,Z6238,Z2959,Z2959⟩⟩,⟨⟨(R u72 Z285 72),(R Z4207 u79 79),(R Z7605 u108 108),(R u72 Z285 72)⟩,⟨(R Z1411 u92 92),(R (R Z5230 u79 79) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2304 45),Z5641,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3047,(R Z6494 u92 92),Z3047,Z3047⟩⟩,⟨⟨(R u76 Z542 76),Z4336,Z7803,(R u76 Z542 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5330 u20 20) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),(R Z5754 u100 100),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3311 u112 112) u120 120),Z6614,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z971,Z4488,Z971,Z971⟩,⟨(R u109 Z1905 109),Z5428,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),(R Z6027 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3503,Z6773,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3797,(R Z7319 u64 64),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),Z4688,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2181,(R Z5545 u100 100),Z2181,Z2181⟩,⟨Z2982,Z6278,Z2982,Z2982⟩⟩,⟨⟨(R u103 Z342 103),(R Z4247 u79 79),(R (R Z7705 u92 92) u108 108),(R u103 Z342 103)⟩,⟨(R u93 Z1486 93),(R (R Z5253 u79 79) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),(R Z5666 u100 100),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3073 u64 64),(R Z6524 u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4381 u100 100),(R Z7836 u64 64),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1755,(R (R Z5353 u20 20) u100 100),Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z5805,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3333,(R Z6643 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z4517 u96 96),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1948,(R Z5449 u112 112),Z1948,Z1948⟩,⟨Z2768,Z6086,Z2768,Z2768⟩,⟨Z3581,Z6840,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R (R Z6868 u64 64) u108 108),(R u1 Z9 1)⟩,⟨(R u24 Z1108 24),(R Z4550 u96 96),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2008 103),Z5475,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2829 103),Z6154,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3861,Z7522,(R (R Z164 u8 8) u20 20)⟩,⟨(R Z1355 u92 92),(R (R (R Z5197 u20 20) u79 79) u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2212,(R Z5579 u112 112),Z2212,Z2212⟩,⟨Z3006,Z6386,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4276 u20 20) u100 100),(R Z7748 u108 108),(R u65 Z447 65)⟩,⟨(R u29 Z1507 29),(R Z5284 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2395 45),(R (R Z5708 u96 96) u100 100),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6562,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z906 u20 20),Z4422,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1819,(R (R Z5380 u20 20) u100 100),Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z5976,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3413,Z6680,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R (R Z7021 u64 64) u108 108),(R u65 Z34 65)⟩,⟨(R u24 Z1151 24),Z4595,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2030,(R Z5502 u112 112),Z2030,Z2030⟩,⟨(R (R u56 Z2861 56) u64 64),Z6202,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,Z7559,(R u65 Z221 65)⟩,⟨Z1382,(R Z5216 u79 79),Z1382,Z1382⟩,⟨Z2250,(R Z5607 u96 96),Z2250,Z2250⟩,⟨Z3032,Z6426,Z3032,Z3032⟩⟩,⟨⟨(R Z510 u78 78),(R Z4310 u20 20),(R Z7779 u108 108),(R Z510 u78 78)⟩,⟨(R u29 Z1568 29),(R (R Z5316 u20 20) u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2497 49),(R Z5736 u96 96),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3233 u64 64),Z6590,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z934,Z4463,Z934,Z934⟩,⟨Z1835,(R (R Z5411 u20 20) u112 112),Z1835,Z1835⟩,⟨(R u113 Z2617 113),Z6007,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3463,(R Z6712 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,Z7165,(R u65 Z66 65)⟩,⟨Z1200,(R Z4656 u112 112),Z1200,Z1200⟩,⟨Z2146,Z5530,Z2146,Z2146⟩,⟨Z2965,Z6254,Z2965,Z2965⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4215 u79 79) u100 100),Z7625,(R Z298 u78 78)⟩,⟨Z1426,(R Z5235 u79 79),Z1426,Z1426⟩,⟨(R u109 Z2315 109),Z5651,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3051,(R Z6500 u92 92),Z3051,Z3051⟩⟩,⟨⟨Z554,(R Z4351 u112 112),(R Z7811 u64 64),Z554⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5335 u20 20) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R Z5760 u100 100),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z6624,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z981,(R Z4494 u112 112),Z981,Z981⟩,⟨Z1924,(R Z5433 u100 100),Z1924,Z1924⟩,⟨Z2705,Z6046,Z2705,Z2705⟩,⟨Z3519,Z6798,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,Z7356,(R u1 Z103 1)⟩,⟨(R u93 Z1293 93),(R Z4699 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2185 u108 108),Z5552,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2986,(R Z6290 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R u72 Z383 72),(R Z4252 u79 79),(R Z7725 u92 92),(R u72 Z383 72)⟩,⟨(R u93 Z1490 93),(R (R (R Z5258 u79 79) u96 96) u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),(R Z5671 u100 100),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3079,(R (R Z6532 u64 64) u92 92),Z3079,Z3079⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4385,(R Z7845 u64 64),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1760 u100 100),(R Z5360 u20 20),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2532 49),(R Z5845 u112 112),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3341,(R (R Z6651 u64 64) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z4527 u96 96),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1957,(R (R Z5454 u96 96) u100 100),Z1957,Z1957⟩,⟨Z2778,Z6094,Z2778,Z2778⟩,⟨Z3589,(R Z6847 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R Z6882 u64 64),(R u1 Z16 1)⟩,⟨Z1131,(R Z4563 u100 100),Z1131,Z1131⟩,⟨(R u103 Z2013 103),Z5480,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u103 Z2833 103),(R Z6166 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u76 (R u72 Z172 72) 76),Z3873,Z7531,(R u76 (R u72 Z172 72) 76)⟩,⟨(R Z1359 u92 92),(R (R Z5202 u20 20) u79 79),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2235,(R Z5587 u96 96),Z2235,Z2235⟩,⟨Z3012,Z6394,Z3012,Z3012⟩⟩,⟨⟨(R u14 Z466 14),(R Z4280 u20 20),(R Z7758 u64 64),(R u14 Z466 14)⟩,⟨(R u93 Z1531 93),(R (R Z5298 u79 79) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z5714 u96 96) u100 100),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3183,(R Z6568 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z921,(R Z4427 u96 96),Z921,Z921⟩,⟨Z1823,(R (R Z5385 u20 20) u112 112),Z1823,Z1823⟩,⟨(R u49 Z2589 49),(R Z5988 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3424,(R Z6686 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R Z7035 u64 64),(R u1 Z38 1)⟩,⟨(R u24 Z1158 24),(R Z4601 u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u56 Z2047 56),(R Z5510 u96 96),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2933 113),Z6212,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4190 u20 20) u79 79),(R (R Z7587 u64 64) u92 92),(R u14 Z256 14)⟩,⟨Z1401,(R Z5221 u79 79),Z1401,Z1401⟩,⟨(R Z2265 u12 12),(R Z5615 u100 100),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3037,Z6434,Z3037,Z3037⟩⟩,⟨⟨Z529,Z4316,(R Z7790 u64 64),Z529⟩,⟨(R u93 Z1594 93),(R Z5321 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2502 49),(R Z5741 u96 96),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3242,(R Z6599 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z957 u20 20),(R Z4469 u96 96),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1839,Z5418,Z1839,Z1839⟩,⟨Z2663,Z6014,Z2663,Z2663⟩,⟨Z3489,Z6738,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z7250 u108 108),(R u65 Z70 65)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4668,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2156,(R Z5535 u96 96),Z2156,Z2156⟩,⟨Z2970,Z6262,Z2970,Z2970⟩⟩,⟨⟨(R Z321 u8 8),(R Z4228 u79 79),(R Z7689 u92 92),(R Z321 u8 8)⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z5240 u79 79),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2319 109),(R Z5656 u96 96),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3056,(R (R Z6507 u92 92) u108 108),Z3056,Z3056⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4360,(R (R Z7822 u64 64) u108 108),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1729,(R (R Z5341 u20 20) u96 96),Z1729,Z1729⟩,⟨(R u113 Z2519 113),(R Z5777 u100 100),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3320,(R Z6631 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z985,Z4503,Z985,Z985⟩,⟨Z1936,(R Z5438 u112 112),Z1936,Z1936⟩,⟨Z2731,Z6062,Z2731,Z2731⟩,⟨Z3547,(R Z6811 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,(R Z7370 u108 108),(R u65 Z117 65)⟩,⟨Z1310,(R Z4704 u112 112),Z1310,Z1310⟩,⟨Z2189,Z5557,Z2189,Z2189⟩,⟨Z2990,(R Z6360 u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4256 u20 20),Z7733,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1494 93),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5688 u112 112),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3099 u108 108),Z6540,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4400,(R Z7851 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,(R (R Z5364 u20 20) u96 96),Z1765,Z1765⟩,⟨(R u113 Z2551 113),(R Z5855 u112 112),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3355,Z6658,Z3355,Z3355⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4532 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1964,(R (R Z5459 u96 96) u112 112),Z1964,Z1964⟩,⟨(R Z2782 u120 120),Z6114,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3596,Z6851,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,Z6951,(R u65 Z23 65)⟩,⟨(R Z1142 u88 88),(R (R Z4572 u100 100) u112 112),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2022 103),Z5492,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6180,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u72 Z179 72),Z3877,Z7540,(R u72 Z179 72)⟩,⟨Z1365,(R (R Z5207 u20 20) u79 79),Z1365,Z1365⟩,⟨(R Z2239 u108 108),Z5597,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3022,Z6410,Z3022,Z3022⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4294 u20 20) u112 112),(R Z7767 u64 64),(R Z483 u12 12)⟩,⟨(R u29 Z1554 29),(R (R Z5305 u79 79) u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5719 u96 96),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3198,(R Z6575 u108 108),Z3198,Z3198⟩⟩,⟨⟨Z925,Z4436,Z925,Z925⟩,⟨Z1827,(R Z5397 u20 20),Z1827,Z1827⟩,⟨(R u113 Z2603 113),Z5995,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3451,Z6696,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,(R Z7106 u64 64),(R u1 Z42 1)⟩,⟨Z1167,Z4611,Z1167,Z1167⟩,⟨(R u109 Z2110 109),Z5519,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,Z6224,Z2946,Z2946⟩⟩,⟨⟨(R Z270 u8 8),(R Z4200 u79 79),Z7591,(R Z270 u8 8)⟩,⟨(R Z1407 u92 92),(R (R Z5225 u79 79) u100 100),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2298 45),(R Z5633 u112 112),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3043,Z6444,Z3043,Z3043⟩⟩,⟨⟨(R Z535 u12 12),(R Z4326 u96 96),(R Z7798 u108 108),(R Z535 u12 12)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5326 u20 20),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z5746 u96 96) u112 112),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3260,Z6606,Z3260,Z3260⟩⟩,⟨⟨Z967,(R Z4475 u100 100),Z967,Z967⟩,⟨(R u45 Z1879 45),Z5422,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2677 u100 100) u120 120),Z6020,(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,⟨Z3496,(R Z6763 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R (R Z7277 u64 64) u108 108),(R u1 Z89 1)⟩,⟨(R u29 Z1260 29),(R Z4676 u112 112),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2170,(R Z5540 u96 96),Z2170,Z2170⟩,⟨Z2975,Z6270,Z2975,Z2975⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4236 u79 79) u112 112),(R Z7697 u92 92),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1477 29),(R Z5246 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R Z5661 u96 96),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3066,(R Z6516 u92 92),Z3066,Z3066⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4367,(R (R Z7829 u64 64) u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1734,(R Z5349 u20 20),Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z5796,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R Z6636 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z1019,Z4512,Z1019,Z1019⟩,⟨Z1943,(R Z5444 u100 100),Z1943,Z1943⟩,⟨(R u56 Z2748 56),(R Z6074 u108 108),(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3566,(R (R Z6832 u92 92) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R Z7391 u64 64),(R u65 Z127 65)⟩,⟨Z1322,Z4727,Z1322,Z1322⟩,⟨Z2198,Z5569,Z2198,Z2198⟩,⟨Z2994,Z6368,Z2994,Z2994⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z4262 u20 20),Z7738,(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1498 93),(R (R Z5268 u79 79) u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z5695,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3103 u92 92) u108 108),Z6546,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4404 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1787 u39 39),(R (R Z5370 u20 20) u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2555 113),(R Z5868 u112 112),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3373,Z6666,Z3373,Z3373⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4536 u96 96) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1969,(R Z5464 u100 100),Z1969,Z1969⟩,⟨Z2787,Z6134,Z2787,Z2787⟩,⟨Z3616,(R Z6856 u108 108),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R Z6865 u108 108),(R u1 Z5 1)⟩,⟨(R u24 Z1098 24),(R Z4547 u96 96),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1975,(R Z5471 u100 100),Z1975,Z1975⟩,⟨Z2802,Z6146,Z2802,Z2802⟩⟩,⟨⟨Z141,Z3856,(R Z7500 u64 64),Z141⟩,⟨Z1330,(R (R Z5194 u20 20) u79 79),Z1330,Z1330⟩,⟨Z2209,Z5575,Z2209,Z2209⟩,⟨Z2999,Z6378,Z2999,Z2999⟩⟩,⟨⟨(R Z429 u13 13),(R (R Z4269 u20 20) u96 96),Z7745,(R Z429 u13 13)⟩,⟨(R u29 Z1504 29),(R (R Z5276 u79 79) u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2385 45),(R Z5701 u112 112),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6556,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z903,Z4413,Z903,Z903⟩,⟨(R u103 Z1809 103),(R (R Z5376 u20 20) u100 100),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2576 49),Z5962,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3388,Z6674,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,Z6996,(R u65 Z30 65)⟩,⟨(R Z1147 u88 88),(R Z4584 u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2027 103),Z5498,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6196,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u1 Z200 1),Z3882,(R Z7545 u64 64),(R u1 Z200 1)⟩,⟨Z1376,(R (R Z5212 u79 79) u100 100),Z1376,Z1376⟩,⟨Z2245,(R (R Z5603 u96 96) u112 112),Z2245,Z2245⟩,⟨Z3029,Z6420,Z3029,Z3029⟩⟩,⟨⟨(R u76 Z500 76),(R Z4306 u20 20),(R Z7775 u64 64),(R u76 Z500 76)⟩,⟨(R u29 Z1565 29),(R Z5313 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2493 49),(R Z5732 u96 96),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3208,Z6584,Z3208,Z3208⟩⟩,⟨⟨Z931,(R Z4452 u112 112),Z931,Z931⟩,⟨Z1832,(R Z5407 u20 20),Z1832,Z1832⟩,⟨(R u113 Z2614 113),(R Z6003 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3458,(R Z6708 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R Z7145 u108 108),(R u65 Z63 65)⟩,⟨(R Z1197 u88 88),Z4651,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),Z5526,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2961,Z6242,Z2961,Z2961⟩⟩,⟨⟨(R u72 Z286 72),(R Z4208 u79 79),(R Z7611 u64 64),(R u72 Z286 72)⟩,⟨Z1414,(R Z5232 u79 79),Z1414,Z1414⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5644 u112 112),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3048,(R Z6496 u92 92),Z3048,Z3048⟩⟩,⟨⟨(R u76 Z546 76),Z4341,Z7804,(R u76 Z546 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5331 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),(R Z5755 u100 100),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3313 u96 96) u112 112),Z6616,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z972,Z4491,Z972,Z972⟩,⟨(R u109 Z1906 109),Z5429,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2687 49),(R Z6028 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3505,(R Z6778 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,Z7323,(R u1 Z100 1)⟩,⟨(R u93 Z1286 93),Z4691,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2182,(R Z5548 u100 100),Z2182,Z2182⟩,⟨Z2983,Z6280,Z2983,Z2983⟩⟩,⟨⟨(R u103 Z345 103),(R Z4248 u79 79),(R (R Z7711 u64 64) u92 92),(R u103 Z345 103)⟩,⟨(R u93 Z1487 93),(R Z5255 u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,(R (R Z5667 u100 100) u112 112),Z2329,Z2329⟩,⟨(R Z3075 u64 64),(R Z6528 u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4382 u100 100),(R Z7841 u64 64),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1756,(R Z5354 u20 20),Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R Z5809 u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3335,(R Z6644 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4518 u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1950,Z5451,Z1950,Z1950⟩,⟨Z2769,Z6088,Z2769,Z2769⟩,⟨Z3582,(R Z6841 u108 108),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3642,Z6876,(R u1 Z11 1)⟩,⟨(R u24 Z1111 24),(R Z4551 u96 96),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2009 103),(R Z5476 u112 112),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2830 103),Z6156,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3863,Z7523,(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1356 u92 92),(R (R (R Z5198 u20 20) u79 79) u100 100),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2229,(R Z5580 u112 112),Z2229,Z2229⟩,⟨Z3008,Z6390,Z3008,Z3008⟩⟩,⟨⟨Z455,(R Z4277 u20 20),(R Z7751 u108 108),Z455⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5293 u79 79) u112 112),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2398 45),(R (R Z5710 u96 96) u100 100),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3158,Z6564,Z3158,Z3158⟩⟩,⟨⟨(R Z907 u20 20),Z4423,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1820,(R (R Z5381 u20 20) u100 100),Z1820,Z1820⟩,⟨(R u49 Z2586 49),Z5978,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3417,Z6682,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z35,Z3715,Z7023,Z35⟩,⟨(R u24 Z1152 24),Z4596,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2041,Z5506,Z2041,Z2041⟩,⟨(R u49 Z2895 49),(R Z6206 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z244,Z3922,(R Z7560 u64 64),Z244⟩,⟨Z1383,(R (R Z5217 u79 79) u112 112),Z1383,Z1383⟩,⟨Z2253,(R Z5608 u100 100),Z2253,Z2253⟩,⟨Z3033,Z6428,Z3033,Z3033⟩⟩,⟨⟨Z512,(R Z4311 u20 20),(R Z7780 u108 108),Z512⟩,⟨(R u29 Z1569 29),(R (R Z5317 u20 20) u100 100),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2498 49),(R Z5737 u96 96),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3234 u64 64),Z6594,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z936,Z4464,Z936,Z936⟩,⟨Z1836,(R Z5415 u20 20),Z1836,Z1836⟩,⟨Z2628,Z6008,Z2628,Z2628⟩,⟨Z3465,Z6721,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R Z7166 u64 64),(R u65 Z67 65)⟩,⟨(R u24 Z1203 24),Z4663,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2150,Z5531,Z2150,Z2150⟩,⟨Z2967,Z6256,Z2967,Z2967⟩⟩,⟨⟨Z300,(R (R Z4216 u79 79) u100 100),(R Z7626 u64 64),Z300⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z5236 u79 79) u96 96),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u109 Z2316 109),Z5652,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3052,(R Z6502 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R Z564 u79 79),(R Z4352 u112 112),(R Z7814 u64 64),(R Z564 u79 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5337 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R Z5771 u100 100),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3317,(R Z6626 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z982,(R Z4495 u112 112),Z982,Z982⟩,⟨Z1927,Z5434,Z1927,Z1927⟩,⟨(R u113 Z2708 113),Z6050,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3521,(R Z6799 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,(R Z7361 u64 64),(R u1 Z104 1)⟩,⟨(R u93 Z1299 93),(R Z4700 u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2186 u108 108),Z5553,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2987,(R Z6292 u64 64),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4253 u20 20),(R (R Z7726 u64 64) u92 92),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1491 93),(R (R Z5259 u79 79) u96 96),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5673,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3080,Z6534,Z3080,Z3080⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4386,Z7846,(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1761 u100 100),(R Z5361 u20 20),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2548,(R Z5846 u112 112),Z2548,Z2548⟩,⟨Z3351,(R (R Z6652 u64 64) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z1042,(R Z4528 u96 96),Z1042,Z1042⟩,⟨Z1961,(R Z5455 u96 96),Z1961,Z1961⟩,⟨Z2779,(R Z6098 u64 64),Z2779,Z2779⟩,⟨Z3591,Z6848,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z6900 u64 64),(R u1 Z18 1)⟩,⟨Z1139,(R Z4564 u100 100),Z1139,Z1139⟩,⟨(R u103 Z2015 103),Z5488,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2835 u120 120),(R Z6168 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u72 Z173 72),Z3874,(R Z7532 u108 108),(R u72 Z173 72)⟩,⟨Z1360,(R (R (R Z5203 u20 20) u79 79) u112 112),Z1360,Z1360⟩,⟨(R Z2236 u108 108),(R Z5588 u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3018,(R Z6398 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u14 Z476 14),(R Z4288 u20 20),Z7761,(R u14 Z476 14)⟩,⟨(R u93 Z1533 93),(R Z5301 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2456 u64 64),(R (R Z5715 u96 96) u100 100),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3195,Z6570,Z3195,Z3195⟩⟩,⟨⟨Z922,(R Z4430 u100 100),Z922,Z922⟩,⟨Z1824,(R Z5387 u20 20),Z1824,Z1824⟩,⟨(R u49 Z2590 49),Z5990,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3427,(R Z6688 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R Z7067 u64 64),(R u1 Z39 1)⟩,⟨Z1160,(R Z4602 u112 112),Z1160,Z1160⟩,⟨(R u103 (R u72 Z2060 72) 103),Z5512,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,⟨(R u113 Z2934 113),Z6214,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u14 Z264 14),(R (R Z4192 u20 20) u79 79),Z7588,(R u14 Z264 14)⟩,⟨Z1403,(R Z5222 u79 79),Z1403,Z1403⟩,⟨(R Z2266 u12 12),(R Z5616 u100 100),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3038,Z6436,Z3038,Z3038⟩⟩,⟨⟨Z530,Z4317,(R Z7793 u64 64),Z530⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z5322 u20 20) u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u49 Z2504 49),(R Z5742 u96 96),(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3245,(R Z6600 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R Z958 u20 20),(R Z4471 u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1842,Z5419,Z1842,Z1842⟩,⟨Z2669,Z6016,Z2669,Z2669⟩,⟨Z3491,Z6742,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R Z7258 u108 108),(R u65 Z71 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),Z4671,(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2157,(R Z5536 u96 96),Z2157,Z2157⟩,⟨Z2971,Z6264,Z2971,Z2971⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4231 u79 79),(R (R Z7690 u92 92) u108 108),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1469 29),(R (R Z5242 u79 79) u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),(R Z5657 u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3060,(R (R Z6508 u92 92) u108 108),Z3060,Z3060⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4361,(R Z7824 u108 108),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1730,(R (R Z5342 u20 20) u100 100),Z1730,Z1730⟩,⟨(R u113 Z2521 113),(R (R Z5780 u100 100) u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3321,(R Z6632 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z986,Z4504,Z986,Z986⟩,⟨Z1937,Z5440,Z1937,Z1937⟩,⟨Z2734,Z6066,Z2734,Z2734⟩,⟨Z3550,(R Z6817 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,(R Z7376 u64 64),(R u65 Z118 65)⟩,⟨Z1311,(R Z4707 u112 112),Z1311,Z1311⟩,⟨Z2191,Z5558,Z2191,Z2191⟩,⟨Z2991,Z6362,Z2991,Z2991⟩⟩,⟨⟨(R u72 Z392 72),(R Z4257 u20 20),(R Z7734 u108 108),(R u72 Z392 72)⟩,⟨(R u93 Z1495 93),(R (R Z5265 u79 79) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),Z5691,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3100 u92 92),(R Z6542 u108 108),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4401 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1773,(R (R Z5366 u20 20) u96 96),Z1773,Z1773⟩,⟨(R u113 Z2552 113),(R Z5856 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3357,Z6660,Z3357,Z3357⟩⟩,⟨⟨Z1065,(R (R Z4533 u96 96) u112 112),Z1065,Z1065⟩,⟨Z1966,(R Z5461 u96 96),Z1966,Z1966⟩,⟨(R Z2783 u120 120),Z6118,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3613,Z6853,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,(R Z6958 u64 64),(R u65 Z26 65)⟩,⟨(R Z1143 u88 88),(R Z4578 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2023 103),Z5493,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u56 Z2846 56),Z6182,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u76 Z181 76),Z3878,Z7541,(R u76 Z181 76)⟩,⟨Z1368,(R Z5208 u79 79),Z1368,Z1368⟩,⟨(R Z2240 u108 108),(R (R Z5598 u96 96) u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3023,Z6412,Z3023,Z3023⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4295 u20 20) u112 112),(R Z7769 u108 108),(R u76 Z488 76)⟩,⟨(R u29 Z1555 29),(R (R Z5306 u79 79) u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5720 u96 96) u112 112),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3201,(R Z6576 u108 108),Z3201,Z3201⟩⟩,⟨⟨Z926,Z4443,Z926,Z926⟩,⟨Z1828,(R Z5401 u20 20),Z1828,Z1828⟩,⟨(R u113 Z2604 113),Z5996,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3452,(R Z6698 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R (R Z7127 u64 64) u92 92),(R u1 Z43 1)⟩,⟨Z1187,Z4615,Z1187,Z1187⟩,⟨(R u109 Z2115 109),(R Z5521 u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2950,Z6228,Z2950,Z2950⟩⟩,⟨⟨(R u72 Z276 72),(R Z4201 u79 79),(R Z7596 u64 64),(R u72 Z276 72)⟩,⟨(R Z1408 u92 92),(R Z5226 u79 79),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2299 45),Z5635,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3044,(R Z6446 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R Z536 u12 12),(R Z4330 u100 100),(R Z7800 u108 108),(R Z536 u12 12)⟩,⟨Z1659,(R Z5327 u20 20),Z1659,Z1659⟩,⟨(R u113 Z2508 113),(R Z5750 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3261,Z6608,Z3261,Z3261⟩⟩,⟨⟨Z968,(R Z4476 u100 100),Z968,Z968⟩,⟨(R u45 Z1880 45),Z5424,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2678 u100 100),Z6022,(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3498,Z6766,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3780,Z7285,(R u1 Z90 1)⟩,⟨(R u29 Z1261 29),Z4683,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2171,(R Z5541 u96 96),Z2171,Z2171⟩,⟨Z2976,Z6272,Z2976,Z2976⟩⟩,⟨⟨(R u72 Z332 72),(R Z4243 u79 79),(R (R Z7698 u92 92) u108 108),(R u72 Z332 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5247 u79 79) u96 96),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2324 109),(R Z5662 u96 96),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3067,(R Z6518 u92 92),Z3067,Z3067⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4374,(R (R Z7831 u64 64) u108 108),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1735,(R Z5350 u20 20),Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z5800,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3327,(R Z6638 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z1025,(R (R Z4513 u96 96) u100 100),Z1025,Z1025⟩,⟨Z1945,Z5445,Z1945,Z1945⟩,⟨(R u56 Z2749 56),Z6078,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3572,(R Z6833 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3850,(R Z7394 u64 64),(R u65 Z128 65)⟩,⟨Z1323,Z4728,Z1323,Z1323⟩,⟨Z2199,Z5570,Z2199,Z2199⟩,⟨Z2995,Z6370,Z2995,Z2995⟩⟩,⟨⟨Z406,(R Z4263 u20 20),Z7739,Z406⟩,⟨(R u93 Z1499 93),(R (R Z5270 u79 79) u100 100),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),Z5696,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3104 u92 92) u108 108),Z6548,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4409,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1788 u39 39),(R (R Z5371 u20 20) u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2556 113),(R Z5951 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3375,Z6668,Z3375,Z3375⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4541 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1971,(R Z5466 u100 100),Z1971,Z1971⟩,⟨(R u56 Z2789 56),Z6136,(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3618,Z6857,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,(R Z6866 u108 108),(R u1 Z7 1)⟩,⟨Z1105,(R Z4548 u96 96),Z1105,Z1105⟩,⟨Z1976,(R Z5472 u100 100),Z1976,Z1976⟩,⟨(R u103 Z2827 103),Z6148,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3857,(R Z7514 u92 92),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1353,(R (R Z5195 u20 20) u79 79),Z1353,Z1353⟩,⟨Z2210,Z5576,Z2210,Z2210⟩,⟨Z3000,Z6380,Z3000,Z3000⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4270 u20 20) u96 96),Z7746,(R u65 Z434 65)⟩,⟨(R u29 Z1505 29),(R Z5278 u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z5706,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6558,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z904 u20 20),Z4414,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u103 Z1810 103),(R (R (R Z5377 u20 20) u100 100) u112 112),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2577 49),Z5966,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3405,Z6676,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3679,(R Z7008 u64 64),(R u65 Z31 65)⟩,⟨Z1148,(R Z4587 u100 100),Z1148,Z1148⟩,⟨(R u103 Z2028 103),(R Z5500 u112 112),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6198,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u1 Z206 1),Z3883,(R Z7547 u108 108),(R u1 Z206 1)⟩,⟨Z1380,(R Z5213 u79 79),Z1380,Z1380⟩,⟨Z2247,(R Z5605 u96 96),Z2247,Z2247⟩,⟨Z3030,(R Z6422 u108 108),Z3030,Z3030⟩⟩,⟨⟨(R u76 Z501 76),(R Z4307 u20 20),(R Z7776 u108 108),(R u76 Z501 76)⟩,⟨(R u29 Z1566 29),(R Z5314 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2494 49),(R (R Z5733 u96 96) u112 112),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3209,Z6586,Z3209,Z3209⟩⟩,⟨⟨Z932,Z4458,Z932,Z932⟩,⟨Z1833,(R (R Z5409 u20 20) u112 112),Z1833,Z1833⟩,⟨(R u113 Z2615 113),(R Z6004 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3460,(R Z6710 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R Z7151 u64 64),(R u65 Z64 65)⟩,⟨(R Z1198 u88 88),Z4652,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2136,(R Z5527 u112 112),Z2136,Z2136⟩,⟨Z2962,Z6244,Z2962,Z2962⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4211 u79 79) u96 96),(R Z7616 u108 108),(R u72 Z289 72)⟩,⟨Z1417,(R Z5233 u79 79),Z1417,Z1417⟩,⟨(R u109 Z2313 109),(R Z5645 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3049,(R Z6498 u92 92),Z3049,Z3049⟩⟩,⟨⟨(R u76 Z547 76),Z4348,Z7808,(R u76 Z547 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5333 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),(R Z5758 u100 100),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z6618,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z979,Z4492,Z979,Z979⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5430,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2693 49),Z6030,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3506,Z6796,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3800,(R (R Z7352 u64 64) u92 92),(R u1 Z101 1)⟩,⟨(R u93 Z1287 93),Z4692,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2183 u108 108),(R Z5549 u100 100),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2984,Z6284,Z2984,Z2984⟩⟩,⟨⟨(R u72 Z380 72),(R Z4250 u79 79),(R (R Z7713 u92 92) u108 108),(R u72 Z380 72)⟩,⟨(R u93 Z1488 93),(R Z5256 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),(R Z5669 u100 100),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3077 u64 64),(R (R Z6530 u64 64) u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z742,(R Z4383 u100 100),(R Z7842 u64 64),Z742⟩,⟨Z1757,(R Z5357 u20 20),Z1757,Z1757⟩,⟨(R u49 Z2530 49),(R Z5810 u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3337,(R Z6648 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z1039 u92 92),(R Z4519 u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1951,Z5452,Z1951,Z1951⟩,⟨Z2770,Z6090,Z2770,Z2770⟩,⟨Z3585,Z6842,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R Z6877 u64 64),(R u1 Z12 1)⟩,⟨Z1114,(R Z4553 u100 100),Z1114,Z1114⟩,⟨(R u103 Z2010 103),Z5478,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2831,Z6158,Z2831,Z2831⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3866,(R Z7524 u108 108),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R Z1357 u92 92),(R (R Z5199 u20 20) u79 79),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2230,Z5584,Z2230,Z2230⟩,⟨Z3009,Z6391,Z3009,Z3009⟩⟩,⟨⟨Z459,(R Z4278 u20 20),(R Z7752 u108 108),Z459⟩,⟨(R u29 Z1509 29),(R Z5296 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5711 u96 96) u100 100),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3181 u64 64),(R Z6566 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z908,(R Z4425 u96 96),Z908,Z908⟩,⟨Z1821,(R Z5383 u20 20),Z1821,Z1821⟩,⟨(R u49 Z2587 49),Z5980,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3420,Z6683,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,Z7029,(R u1 Z36 1)⟩,⟨(R u24 Z1154 24),Z4599,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u56 Z2042 56),Z5507,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2921 113),(R Z6208 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z247,Z3946,(R Z7563 u64 64),Z247⟩,⟨Z1386,(R Z5219 u79 79),Z1386,Z1386⟩,⟨Z2254,(R Z5611 u100 100),Z2254,Z2254⟩,⟨Z3034,Z6430,Z3034,Z3034⟩⟩,⟨⟨Z524,Z4313,(R (R Z7781 u64 64) u108 108),Z524⟩,⟨(R u93 Z1590 93),(R Z5318 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2499 49),(R (R Z5738 u96 96) u112 112),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3235 u64 64),Z6596,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z953,Z4465,Z953,Z953⟩,⟨Z1837,(R Z5416 u20 20),Z1837,Z1837⟩,⟨(R u56 Z2645 56),Z6010,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3467,Z6722,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,Z7207,(R u65 Z68 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4664,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2151,(R (R Z5532 u96 96) u100 100),Z2151,Z2151⟩,⟨Z2968,Z6258,Z2968,Z2968⟩⟩,⟨⟨Z314,(R Z4219 u79 79),(R Z7629 u64 64),Z314⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5237 u79 79) u100 100),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u109 Z2317 109),(R (R Z5653 u96 96) u100 100),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3054,(R Z6504 u92 92),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4357,(R Z7816 u64 64),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1712,(R Z5338 u20 20),Z1712,Z1712⟩,⟨(R u113 Z2517 113),(R Z5772 u100 100),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3318,(R Z6628 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z983,(R Z4496 u112 112),Z983,Z983⟩,⟨Z1931,Z5436,Z1931,Z1931⟩,⟨(R u113 Z2713 113),(R Z6058 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3524,(R Z6805 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,Z7364,(R u65 Z115 65)⟩,⟨Z1304,(R Z4702 u112 112),Z1304,Z1304⟩,⟨Z2187,(R Z5554 u112 112),Z2187,Z2187⟩,⟨Z2988,Z6350,Z2988,Z2988⟩⟩,⟨⟨(R u72 Z386 72),(R Z4254 u20 20),(R (R Z7729 u64 64) u92 92),(R u72 Z386 72)⟩,⟨(R u93 Z1492 93),(R (R Z5261 u79 79) u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),(R Z5675 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3083,Z6536,Z3083,Z3083⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4388,(R Z7847 u64 64),(R (R Z748 u13 13) u16 16)⟩,⟨(R Z1762 u100 100),(R Z5362 u20 20),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2549 113),Z5852,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,Z6654,Z3352,Z3352⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4529 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1962,(R Z5457 u96 96),Z1962,Z1962⟩,⟨Z2780,(R Z6100 u64 64),Z2780,Z2780⟩,⟨Z3593,(R Z6849 u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R Z6916 u64 64),(R u65 Z19 65)⟩,⟨Z1140,(R Z4567 u100 100),Z1140,Z1140⟩,⟨(R u103 Z2019 103),(R Z5489 u112 112),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u56 Z2841 56),Z6172,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u76 Z175 76),Z3875,(R Z7538 u64 64),(R u76 Z175 76)⟩,⟨Z1362,(R (R Z5205 u20 20) u79 79),Z1362,Z1362⟩,⟨(R Z2237 u108 108),(R Z5593 u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3020,(R Z6400 u64 64),Z3020,Z3020⟩⟩,⟨⟨(R u14 Z477 14),(R Z4292 u20 20),(R Z7762 u64 64),(R u14 Z477 14)⟩,⟨(R u93 Z1535 93),(R Z5302 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2457 u16 16),(R (R Z5716 u96 96) u100 100),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3196,Z6572,Z3196,Z3196⟩⟩,⟨⟨Z923,(R Z4431 u100 100),Z923,Z923⟩,⟨Z1825,(R Z5388 u20 20),Z1825,Z1825⟩,⟨(R u49 Z2591 49),Z5992,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3428,Z6690,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,Z7082,(R u1 Z40 1)⟩,⟨Z1161,(R Z4603 u112 112),Z1161,Z1161⟩,⟨Z2083,Z5514,Z2083,Z2083⟩,⟨(R u113 Z2939 113),Z6218,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4196 u79 79),Z7589,(R u14 Z265 14)⟩,⟨Z1404,(R Z5223 u79 79),Z1404,Z1404⟩,⟨(R Z2267 u12 12),Z5618,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3041,Z6438,Z3041,Z3041⟩⟩,⟨⟨Z531,Z4321,(R Z7795 u64 64),Z531⟩,⟨(R u24 Z1611 24),(R Z5324 u20 20),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2505 49),(R (R Z5744 u96 96) u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3258,(R Z6602 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R Z959 u20 20),(R Z4473 u100 100),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1844,(R Z5420 u96 96),Z1844,Z1844⟩,⟨(R (R Z2675 u100 100) u120 120),Z6018,(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩,⟨Z3493,(R Z6747 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z87,Z3767,(R Z7264 u64 64),Z87⟩,⟨Z1254,Z4672,Z1254,Z1254⟩,⟨Z2158,(R (R Z5537 u96 96) u112 112),Z2158,Z2158⟩,⟨Z2972,(R Z6266 u108 108),Z2972,Z2972⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4232 u79 79),(R Z7691 u92 92),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1472 29),(R Z5244 u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),(R (R Z5658 u96 96) u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3061,(R Z6512 u92 92),Z3061,Z3061⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4364,(R Z7825 u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1731,(R Z5343 u20 20),Z1731,Z1731⟩,⟨Z2522,(R Z5786 u100 100),Z2522,Z2522⟩,⟨Z3323,(R Z6634 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z988,Z4507,Z988,Z988⟩,⟨Z1940,Z5441,Z1940,Z1940⟩,⟨(R u56 Z2736 56),Z6068,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3555,(R Z6829 u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3845,(R (R Z7382 u64 64) u108 108),(R u65 Z125 65)⟩,⟨Z1317,(R Z4708 u112 112),Z1317,Z1317⟩,⟨Z2193,Z5566,Z2193,Z2193⟩,⟨Z2992,Z6364,Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4258 u20 20),Z7735,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1496 93),(R (R Z5266 u79 79) u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5692,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z6543 u108 108),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4402 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1774,(R (R Z5367 u20 20) u96 96),Z1774,Z1774⟩,⟨(R u113 Z2553 113),(R Z5866 u112 112),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3359,Z6662,Z3359,Z3359⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4534 u96 96) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1967,(R Z5462 u96 96),Z1967,Z1967⟩,⟨(R Z2784 u120 120),(R Z6128 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3614,Z6854,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3671,(R Z6970 u64 64),(R u65 Z27 65)⟩,⟨(R Z1144 u88 88),(R Z4579 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2024 103),(R Z5494 u112 112),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6184,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z3879,Z7542,(R u76 (R u72 Z184 72) 76)⟩,⟨Z1369,(R Z5209 u79 79),Z1369,Z1369⟩,⟨Z2241,(R Z5599 u96 96),Z2241,Z2241⟩,⟨Z3024,Z6414,Z3024,Z3024⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4296 u20 20) u112 112),Z7770,(R u76 Z489 76)⟩,⟨(R u29 Z1556 29),(R Z5310 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5722 u96 96),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3205,Z6578,Z3205,Z3205⟩⟩,⟨⟨Z927,Z4447,Z927,Z927⟩,⟨Z1829,(R Z5402 u20 20),Z1829,Z1829⟩,⟨(R u113 Z2605 113),Z5998,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3454,(R Z6700 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R Z7130 u108 108),(R u1 Z44 1)⟩,⟨Z1193,Z4616,Z1193,Z1193⟩,⟨(R u109 Z2116 109),(R Z5522 u100 100),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2953,(R Z6230 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u72 Z277 72),(R Z4203 u79 79),(R Z7598 u108 108),(R u72 Z277 72)⟩,⟨(R Z1409 u92 92),(R Z5228 u79 79),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2302 45),Z5637,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3045,(R Z6447 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R Z537 u12 12),(R Z4332 u100 100),(R Z7801 u108 108),(R Z537 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5328 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),(R Z5751 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3263,Z6610,Z3263,Z3263⟩⟩,⟨⟨Z969,Z4480,Z969,Z969⟩,⟨(R Z1894 u39 39),Z5425,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2679 u100 100) u120 120),Z6024,(R (R Z2679 u100 100) u120 120),(R (R Z2679 u100 100) u120 120)⟩,⟨Z3500,Z6770,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R Z7291 u64 64),(R u1 Z91 1)⟩,⟨(R u29 Z1266 29),Z4684,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2179,(R Z5542 u100 100),Z2179,Z2179⟩,⟨Z2978,Z6274,Z2978,Z2978⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z4244 u79 79),(R Z7699 u92 92),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1484 93),(R (R Z5248 u79 79) u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R Z5663 u100 100),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3068,(R Z6520 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4377 u96 96),(R (R Z7832 u64 64) u108 108),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1736,(R Z5351 u20 20),Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z5801,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3328,(R Z6639 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z1031,(R (R Z4515 u96 96) u100 100),Z1031,Z1031⟩,⟨Z1946,Z5447,Z1946,Z1946⟩,⟨(R u56 Z2750 56),Z6080,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3574,(R (R Z6838 u64 64) u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3852,(R Z7396 u64 64),(R u65 Z129 65)⟩,⟨Z1327,Z4729,Z1327,Z1327⟩,⟨Z2203,Z5571,Z2203,Z2203⟩,⟨Z2996,Z6371,Z2996,Z2996⟩⟩,⟨⟨(R u1 Z408 1),(R Z4265 u20 20),(R Z7740 u64 64),(R u1 Z408 1)⟩,⟨Z1500,(R (R Z5271 u79 79) u100 100),Z1500,Z1500⟩,⟨(R u109 Z2363 109),Z5697,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6550,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4410,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,(R (R Z5372 u20 20) u96 96),Z1789,Z1789⟩,⟨(R u113 Z2557 113),Z5954,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3382,(R Z6670 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4543 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1972,(R Z5467 u100 100),Z1972,Z1972⟩,⟨(R u56 Z2791 56),Z6138,(R u56 Z2791 56),(R u56 Z2791 56)⟩,⟨Z3619,(R Z6862 u64 64),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41305 ok41305)
