import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s26230 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6420241640352802766872) (lf 57349) (lf 57349)) (node (lf 1026919682631049348) (lf 9371864822732938641460) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5436399631) (lf 1098969578946330662) (lf 5436399631) (lf 5436399631)) (lf 16577896691)) (node (node (lf 92919001325703) (lf 94568469331996) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416781) (lf 891797947497889800) (lf 59926672416781) (lf 59926672416781)) (node (lf 9076798002144061571270) (lf 1130534361642156102) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14093889002893308837950)) (node (node (lf 14161191059) (lf 7822230222052832739358) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1130511268139532302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1585337444088922192) (lf 114359142055956) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3211559)) (node (node (lf 48932092846089) (lf 7084360466799689891884) (lf 48932092846089) (lf 48932092846089)) (node (lf 8523341855) (lf 11141341222) (lf 8523341855) (lf 8523341855)) (node (lf 197919140266084) (lf 118761215164496) (lf 197919140266084) (lf 197919140266084)) (lf 3342691))) (node (node (node (lf 1409392645) (lf 9371729699350954491928) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 139651667968076) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430150867) (lf 138004279394352) (lf 14430150867) (lf 14430150867)) (lf 1103514964915290292)) (node (node (lf 42333143932933) (lf 105563585773596) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941189316623) (lf 1153059502443986952) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101272277) (lf 1130531064315183192) (lf 15101272277) (lf 15101272277)) (lf 17249067201)) (node (node (lf 99516071190675) (lf 117658348077086) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416524441) (lf 16845537300) (lf 12416524441) (lf 12416524441)) (node (lf 1990885) (lf 738672805482364950) (lf 1990885) (lf 1990885)) (lf 3359035)) (node (node (lf 972878684850651272) (lf 117659287601196) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1153027620231151800) (lf 15838961772) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941613) (lf 9445705833427346587684) (lf 1941613) (lf 1941613)) (lf 3309941))) (node (node (node (lf 7231862348606289805445) (lf 7822284261949826400280) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57728186064937) (lf 116561923440716) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327135043605) (lf 1130531062167699512) (lf 64327135043605) (lf 64327135043605)) (lf 17249001705)) (node (node (lf 112710479093893) (lf 9371900838335818137628) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416622121) (lf 882790748511567884) (lf 35737416622121) (lf 35737416622121)) (node (lf 2056403) (lf 1108016360619688046) (lf 2056403) (lf 2056403)) (lf 3514795)) (node (node (lf 7822122132367603810436) (lf 95668786282536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056383) (lf 1130531059751780372) (lf 2056383) (lf 2056383)) (node (lf 16443580645) (lf 127554355527716) (lf 16443580645) (lf 16443580645)) (lf 3260743)) (node (node (lf 8117414155484147122316) (lf 117659421818926) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 891802896575283236) (lf 1630279) (lf 1630279)) (lf 69826438324271) (lf 3359103))) (node (node (node (lf 10134610055) (lf 6420178592157042720796) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962452104) (lf 1130481580922486792) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 9003002017000365523092) (lf 1130533261996294212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153056760913527000)) (node (node (lf 9597722761) (lf 94568603549726) (lf 9597722761) (lf 9597722761)) (node (lf 64324987297813) (lf 1107970729880502284) (lf 64324987297813) (lf 64324987297813)) (node (lf 778327) (lf 8560262102494514708488) (lf 778327) (lf 778327)) (lf 3391773)) (node (node (lf 711652314142883974) (lf 123156577386536) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4094009373) (lf 1130511268676403222) (lf 4094009373) (lf 4094009373)) (node (lf 7449927751) (lf 16375513136) (lf 7449927751) (lf 7449927751)) (lf 3277145)) (node (node (lf 10773348923201055662084) (lf 1474612) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12249124497688531386436) (lf 137999849750566) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 17248936145) (lf 9371648634557661675544)))) (node (node (node (node (lf 1106053) (lf 94568200896536) (lf 1106053) (lf 1106053)) (node (lf 1324114368224616454) (lf 1572928) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 12322920488879407054918) (lf 1153012774474874918) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 2007157)) (node (node (lf 756688309476966532) (lf 7895981168451274506268) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130303739125925) (lf 972862740790706184) (lf 130303739125925) (lf 130303739125925)) (node (lf 9076798002144061472918) (lf 1130538759688732742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9445881521099734106334)) (node (node (lf 1220629) (lf 1294366) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 1130517865209397262) (lf 35737953542185) (lf 35737953542185)) (node (lf 1013431976714764496) (lf 10066722838) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3457325)) (node (node (lf 119307280507029) (lf 7896017206044386557996) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819226783) (lf 12349300792) (lf 12819226783) (lf 12819226783)) (node (lf 197919140266024) (lf 127557845188696) (lf 197919140266024) (lf 197919140266024)) (lf 3260777))) (node (node (node (lf 4630683653) (lf 7527082313574408159256) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 112163071557696) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134419) (lf 134150821412912) (lf 14430134419) (lf 14430134419)) (lf 13798732086116386390102)) (node (node (lf 10537246859) (lf 117658213859356) (lf 10537246859) (lf 10537246859)) (node (lf 91277957943850287122169870) (lf 1130484879725854732) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 778323) (lf 1130537661385048152) (lf 778323) (lf 778323)) (lf 17248821441)) (node (node (lf 117110136283283) (lf 7896161313535881281566) (lf 117110136283283) (lf 117110136283283)) (node (lf 516147) (lf 1130494775867523092) (lf 516147) (lf 516147)) (node (lf 1876069) (lf 9445471638550141501462) (lf 1876069) (lf 1876069)) (lf 3375425)) (node (node (lf 1286299) (lf 9371864818334892130348) (lf 1286299) (lf 1286299)) (node (lf 1613893) (lf 16846323828) (lf 1613893) (lf 1613893)) (node (lf 7315693613) (lf 972878680487821360) (lf 7315693613) (lf 7315693613)) (lf 3277175))) (node (node (node (lf 2617319431) (lf 112160387203096) (lf 2617319431) (lf 2617319431)) (node (lf 92919941079177) (lf 139652204838996) (lf 92919941079177) (lf 92919941079177)) (node (lf 119311307530389) (lf 1130537659237564472) (lf 119311307530389) (lf 119311307530389)) (lf 16577798329)) (node (node (lf 1171471) (lf 6641584558137745408030) (lf 1171471) (lf 1171471)) (node (lf 1369129474381430824) (lf 936833944040112140) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 9224371956932425629850) (lf 91268592222216) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3227913)) (node (node (lf 7822230220957885309060) (lf 7896017203845363302440) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1400987) (lf 1130537656821645332) (lf 1400987) (lf 1400987)) (node (lf 15906676933) (lf 101166210285606) (lf 15906676933) (lf 15906676933)) (lf 3490125)) (node (node (lf 10551960982613777399830) (lf 7822284274044454305838) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15436669062) (lf 1044925283906158628) (lf 15436669062) (lf 15436669062)) (lf 16040943791) (lf 3506559))) (node (node (node (lf 13355901063) (lf 86871887822876) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 10402988040) (lf 11611234443) (lf 11611234443)) (node (lf 65426915254343) (lf 1107993270875504708) (lf 65426915254343) (lf 65426915254343)) (lf 1153056760108089528)) (node (node (lf 9530605704) (lf 9371720695450234617886) (lf 9530605704) (lf 9530605704)) (node (lf 101716973740197) (lf 9529679886) (lf 101716973740197) (lf 101716973740197)) (node (lf 8523603999) (lf 9395634188) (lf 8523603999) (lf 8523603999)) (lf 3522845)) (node (node (lf 963857191877664902) (lf 9371864816135868874792) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12953559213) (lf 1130517865746268182) (lf 12953559213) (lf 12953559213)) (node (lf 6912794663) (lf 108863999754296) (lf 6912794663) (lf 6912794663)) (lf 3539291)) (node (node (lf 95119098552453) (lf 139650057355316) (lf 95119098552453) (lf 95119098552453)) (node (lf 130306155323589) (lf 1130511269750145062) (lf 130306155323589) (lf 130306155323589)) (lf 17248886993) (lf 6641539518842936737816)))) (node (node (node (node (lf 1204359) (lf 9371720692151699734552) (lf 1204359) (lf 1204359)) (node (lf 127004935774343) (lf 139650862661696) (lf 127004935774343) (lf 127004935774343)) (node (lf 6510223437) (lf 107762541953072) (lf 6510223437) (lf 6510223437)) (lf 13724904574675183108148)) (node (node (lf 9597722763) (lf 95667980976156) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674276) (lf 1130533257969762312) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48934106603545) (lf 1130522267685158992) (lf 48934106603545) (lf 48934106603545)) (lf 9408965512754617893054)) (node (node (lf 29139004497941) (lf 139648580960286) (lf 29139004497941) (lf 29139004497941)) (node (lf 1405154423310975000) (lf 1130531059349127182) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 843877) (lf 118757322850326) (lf 843877) (lf 843877)) (lf 3211569)) (node (node (lf 101715094446217) (lf 112161729380396) (lf 101715094446217) (lf 101715094446217)) (node (lf 11806208975238779568176) (lf 13288824902) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908965) (lf 134155988795496) (lf 1908965) (lf 1908965)) (lf 3195245))) (node (node (node (lf 11074084997) (lf 105563317338136) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 7822338327135587500096) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327403610195) (lf 140747891277872) (lf 64327403610195) (lf 64327403610195)) (lf 17114783975)) (node (node (lf 112710479093899) (lf 7896071240443822080028) (lf 112710479093899) (lf 112710479093899)) (node (lf 855780147877691534) (lf 16845471756) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1810635) (lf 1071984265065775208) (lf 1810635) (lf 1810635)) (lf 3285391)) (node (node (lf 99516071190661) (lf 6641602578033813061672) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564861) (lf 1130511268542185492) (lf 1564861) (lf 1564861)) (node (lf 7047258149) (lf 972859988790083606) (lf 7047258149) (lf 7047258149)) (lf 3547567)) (node (node (lf 1286173) (lf 98967723868206) (lf 1286173) (lf 1286173)) (node (lf 11953940565911115702276) (lf 17181925504) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15906726061) (lf 1153049056546455600) (lf 15906726061) (lf 15906726061)) (lf 3219847))) (node (node (node (lf 4764852231) (lf 7822338305145354944536) (lf 4764852231) (lf 4764852231)) (node (lf 128104447402121) (lf 9371909876321398472788) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311307415701) (lf 891820488761327684) (lf 119311307415701) (lf 119311307415701)) (lf 17248985273)) (node (node (lf 10671480971) (lf 7527028273677414498334) (lf 10671480971) (lf 10671480971)) (node (lf 16308936883) (lf 1044920335097200652) (lf 16308936883) (lf 16308936883)) (node (lf 14832804045) (lf 118756383326216) (lf 14832804045) (lf 14832804045)) (lf 3244301)) (node (node (lf 10256777027746147745798) (lf 112161460944936) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548349) (lf 738675561106538518) (lf 1548349) (lf 1548349)) (node (lf 15369543845) (lf 140748629475366) (lf 15369543845) (lf 15369543845)) (lf 3244369)) (node (node (lf 999903581552459926) (lf 116559910174766) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15772262603) (lf 1071946881670430756) (lf 15772262603) (lf 15772262603)) (lf 140203773485231) (lf 6346382606463792283672))) (node (node (node (lf 9740061028098481635332) (lf 9371657643955939688476) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1053937981860438154) (lf 747682759421771784) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 65426781003799) (lf 936857584546742342) (lf 65426781003799) (lf 65426781003799)) (lf 2056427)) (node (node (lf 13959807112) (lf 95668115193886) (lf 13959807112) (lf 13959807112)) (node (lf 101716973625493) (lf 1130493675953225742) (lf 101716973625493) (lf 101716973625493)) (node (lf 17114587351) (lf 9529851918) (lf 17114587351) (lf 17114587351)) (lf 3473695)) (node (node (lf 31337759301653) (lf 95669054717996) (lf 31337759301653) (lf 31337759301653)) (node (lf 12684992669) (lf 1130533258909286422) (lf 12684992669) (lf 12684992669)) (node (lf 15638257831) (lf 135252279214136) (lf 15638257831) (lf 15638257831)) (lf 3440993)) (node (node (lf 99517413499013) (lf 7896071253637961613364) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707854109071898132676) (lf 1130517866820010022) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140753462165712) (lf 7526983234382605828120)))) (node (node (node (node (lf 872488965) (lf 95667712540696) (lf 872488965) (lf 872488965)) (node (lf 1035923583082487942) (lf 1835104) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1843409) (lf 114359611818032) (lf 1843409) (lf 1843409)) (lf 16443547861)) (node (node (lf 7453250302387237781643) (lf 7084360458003596869660) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763625100) (lf 1130537656016338952) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14564384981) (lf 1071971070926241872) (lf 14564384981) (lf 14564384981)) (lf 70927023611969)) (node (node (lf 46731190509573) (lf 7896071241543333707806) (lf 46731190509573) (lf 46731190509573)) (node (lf 12416622761) (lf 1130538755930636302) (lf 12416622761) (lf 12416622761)) (node (lf 942187) (lf 134150485868566) (lf 942187) (lf 942187)) (lf 3195187)) (node (node (lf 972861642219094152) (lf 7822284272944942678060) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11806492703664705568816) (lf 14496784472) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16040960235) (lf 140753863966836) (lf 16040960235) (lf 16040960235)) (lf 3285391))) (node (node (node (lf 13221601413) (lf 117657945423896) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 8265096213702441074752) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327135158293) (lf 891813891691561016) (lf 64327135158293) (lf 64327135158293)) (lf 17249001717)) (node (node (lf 11611119757) (lf 117658213859356) (lf 11611119757) (lf 11611119757)) (node (lf 1071961176664227982) (lf 1130494775330652172) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827019) (lf 1153059508886437992) (lf 1827019) (lf 1827019)) (lf 3350935)) (node (node (lf 117108525670533) (lf 7527046293573482151976) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056381) (lf 1130517865612050452) (lf 2056381) (lf 2056381)) (node (lf 7852564549) (lf 101166076067876) (lf 7852564549) (lf 7852564549)) (lf 3260741)) (node (node (lf 846763051944411276) (lf 105564793733166) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 116561924366468) (lf 828752501791981604) (lf 116561924366468) (lf 116561924366468)) (lf 15906480301) (lf 3441021))) (node (node (node (lf 9597689991) (lf 9371900836136794882072) (lf 9597689991) (lf 9597689991)) (node (lf 828755251310133384) (lf 138005084799003) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 9003002018649834406084) (lf 972885282054144068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17248887001)) (node (node (lf 11745353871) (lf 6420241643651337650206) (lf 11745353871) (lf 11745353871)) (node (lf 64324987412501) (lf 1071941932861472780) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510338135) (lf 8560036922513145774088) (lf 6510338135) (lf 6510338135)) (lf 3211543)) (node (node (lf 118208171548823) (lf 7822284270745919422504) (lf 118208171548823) (lf 118208171548823)) (node (lf 532541) (lf 85222217875478) (lf 532541) (lf 532541)) (node (lf 7986815079) (lf 13959299120) (lf 7986815079) (lf 7986815079)) (lf 3424597)) (node (node (lf 29140078370853) (lf 9371864819434403758126) (lf 29140078370853) (lf 29140078370853)) (node (lf 59928820162629) (lf 1107975678689460260) (lf 59928820162629) (lf 59928820162629)) (lf 17248936173) (lf 7084252369413516525592))) (node (node (node (lf 1188972293469052934) (lf 92369446043676) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 59926403964965) (lf 828747552714588168) (lf 59926403964965) (lf 59926403964965)) (node (lf 135804250415303) (lf 1044943975603830854) (lf 135804250415303) (lf 135804250415303)) (lf 208915800096828)) (node (node (lf 3422724115) (lf 98966650126366) (lf 3422724115) (lf 3422724115)) (node (lf 134702322458773) (lf 137998239137806) (lf 134702322458773) (lf 134702322458773)) (node (lf 70925010280529) (lf 127552879132686) (lf 70925010280529) (lf 70925010280529)) (lf 3227941)) (node (node (lf 48932092846103) (lf 7822203208151649861676) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362592287) (lf 1130537656955863062) (lf 4362592287) (lf 4362592287)) (node (lf 16577781959) (lf 118760544075846) (lf 16577781959) (lf 16577781959)) (lf 3162467)) (node (node (lf 810742502202318980) (lf 117659824472116) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8707854107422429315212) (lf 1130531060959739942) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852679251) (lf 6346436649659320827928))))) (node (node (node (node (node (lf 90119) (lf 6641602569237720039448) (lf 90119) (lf 90119)) (node (lf 1324083581899038726) (lf 7896161325630509187124) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 7449747471) (lf 1130537658029604902) (lf 7449747471) (lf 7449747471)) (lf 16577880275)) (node (node (lf 10268778629) (lf 7084324429206577840156) (lf 10268778629) (lf 10268778629)) (node (lf 59926403915789) (lf 1130512367248523272) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191327264458147414166) (lf 1098987171132375110) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14093889002892771967038)) (node (node (lf 12013723795) (lf 7896017198347805163550) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 891797947900542990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1585337444088873040) (lf 118757188632596) (lf 1585337444088873040) (lf 1585337444088873040)) (lf 3309863)) (node (node (lf 10330573028832560988180) (lf 98967589650476) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953575599) (lf 16845684774) (lf 12953575599) (lf 12953575599)) (node (lf 1621353597059760168) (lf 127557308317776) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3178857))) (node (node (node (lf 2483134469) (lf 98966247473176) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 117661971955796) (lf 22542605918217) (lf 22542605918217)) (node (lf 16309199059) (lf 138004547862576) (lf 16309199059) (lf 16309199059)) (lf 2023543)) (node (node (lf 42334217805837) (lf 1277980) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060967) (lf 698136016963354636) (lf 61026184060967) (lf 61026184060967)) (node (lf 14564368537) (lf 1130533263338471512) (lf 14564368537) (lf 14564368537)) (lf 17249067201)) (node (node (lf 117108257235091) (lf 139648580960286) (lf 117108257235091) (lf 117108257235091)) (node (lf 864792845361676440) (lf 738675560972320788) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1925351) (lf 6789140491931134230550) (lf 1925351) (lf 1925351)) (lf 3391803)) (node (node (lf 1269787) (lf 139649520484396) (lf 1269787) (lf 1269787)) (node (lf 140750441922748) (lf 16846258284) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315742797) (lf 9445777891021384646692) (lf 7315742797) (lf 7315742797)) (lf 3162487))) (node (node (node (lf 1105927) (lf 7896071238244798824472) (lf 1105927) (lf 1105927)) (node (lf 57727649128457) (lf 117661435084876) (lf 57727649128457) (lf 57727649128457)) (node (lf 12544182333624451366932) (lf 1130533261190987832) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 17249001689)) (node (node (lf 112711552835717) (lf 9371909845535072895004) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605737) (lf 1130511268005314572) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728667) (lf 1130538762373087342) (lf 1728667) (lf 1728667)) (lf 3547567)) (node (node (lf 7822230220957885309074) (lf 98967321215016) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466539) (lf 1130533258775068692) (lf 1466539) (lf 1466539)) (node (lf 15638241477) (lf 129753378816036) (lf 15638241477) (lf 15638241477)) (lf 3293511)) (node (node (lf 1302559) (lf 139649654702126) (lf 1302559) (lf 1302559)) (node (lf 1468229559387742214) (lf 1130512369127571492) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 8523735143) (lf 3383707))) (node (node (node (lf 11208351879) (lf 6641539521041959993372) (lf 11208351879) (lf 11208351879)) (node (lf 3154485291) (lf 698139315229851656) (lf 3154485291) (lf 3154485291)) (node (lf 9003002018649834291348) (lf 1071964473856475204) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1153056760913526968)) (node (node (lf 14026924173) (lf 7527046288075924013086) (lf 14026924173) (lf 14026924173)) (node (lf 93089501971846011145191444) (lf 1130538755796418572) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6376054815) (lf 9445705818034183798792) (lf 6376054815) (lf 6376054815)) (lf 3440925)) (node (node (lf 7895918115861830975622) (lf 139649252048936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499757) (lf 891797948437413910) (lf 499757) (lf 499757)) (node (lf 7449927719) (lf 16509747248) (lf 7449927719) (lf 7449927719)) (lf 3359067)) (node (node (lf 10773348927599102173188) (lf 112162266251316) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12248998395249496195084) (lf 828753601303609382) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 17248919785) (lf 6198817661073102192664)))) (node (node (node (node (lf 1138821) (lf 7527046284777389129752) (lf 1138821) (lf 1138821)) (node (lf 1324114368627269638) (lf 112163071557696) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12322920488879407054862) (lf 1153059504457252902) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 7852679253)) (node (node (lf 1138699) (lf 9371720694350722990108) (lf 1138699) (lf 1138699)) (node (lf 130304812884133) (lf 1130522262853320712) (lf 130304812884133) (lf 130304812884133)) (node (lf 9076798001593970114710) (lf 1153030366660919366) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445881521099734106302)) (node (node (lf 15944596496403) (lf 112160789856286) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953542169) (lf 972862741193359374) (lf 35737953542169) (lf 35737953542169)) (node (lf 1153045214564942032) (lf 101165136543766) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3457327)) (node (node (lf 101715094462601) (lf 9371756731943835041836) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325167) (lf 16845832248) (lf 17114325167) (lf 17114325167)) (node (lf 197919140249640) (lf 130856380121176) (lf 197919140249640) (lf 197919140249640)) (lf 3309929))) (node (node (node (lf 4630814725) (lf 7822230218754297856024) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 116561118134336) (lf 57727649128487) (lf 57727649128487)) (node (lf 1089988771796639890) (lf 138005084799024) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 1684411689229664342)) (node (node (lf 11610988683) (lf 139648446742556) (lf 11610988683) (lf 11610988683)) (node (lf 131403384971431) (lf 698140415009931276) (lf 131403384971431) (lf 131403384971431)) (node (lf 1558297153620230170) (lf 1130538760896692312) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3162371)) (node (node (lf 86321931657349) (lf 9371900839435329765406) (lf 86321931657349) (lf 86321931657349)) (node (lf 516123) (lf 137998641790996) (lf 516123) (lf 516123)) (node (lf 7315726437) (lf 6789149499130388987926) (lf 7315726437) (lf 7315726437)) (lf 3408193)) (node (node (lf 1302683) (lf 7896161321232462676012) (lf 1302683) (lf 1302683)) (node (lf 1459221260487196741) (lf 16510050422) (lf 1459221260487196741) (lf 1459221260487196741)) (node (lf 7315497005) (lf 1044936275599491120) (lf 7315497005) (lf 7315497005)) (lf 3342711))) (node (node (node (lf 4764803079) (lf 116558433779736) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402149) (lf 123159664394326) (lf 128104447402149) (lf 128104447402149)) (node (lf 117112149942421) (lf 1107986673805738040) (lf 117112149942421) (lf 117112149942421)) (lf 16577667257)) (node (node (lf 2080497675) (lf 92369580261406) (lf 2080497675) (lf 2080497675)) (node (lf 1466419) (lf 1130517865075179532) (lf 1466419) (lf 1466419)) (node (lf 15101305045) (lf 9127198728) (lf 15101305045) (lf 15101305045)) (lf 3293449)) (node (node (lf 1237015) (lf 9371756729744811786280) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 1130538756333289492) (lf 2056363) (lf 2056363)) (node (lf 15906676901) (lf 114360350015526) (lf 15906676901) (lf 15906676901)) (lf 3359055)) (node (node (lf 10551960982613777399822) (lf 7896071250339426730030) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 126458200121478) (lf 1130531060825522212) (lf 126458200121478) (lf 126458200121478)) (lf 17114718439) (lf 3539327))) (node (node (node (lf 13356032135) (lf 7526983236581629083676) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 16845438984) (lf 15772000427) (lf 15772000427)) (node (lf 48934106488855) (lf 1130538759554515012) (lf 48934106488855) (lf 48934106488855)) (lf 1153055660596461752)) (node (node (lf 114358739894408) (lf 6641611579735509680158) (lf 114358739894408) (lf 114358739894408)) (node (lf 101716973740181) (lf 10403037198) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101321431) (lf 129751768203276) (lf 15101321431) (lf 15101321431)) (lf 3359007)) (node (node (lf 963857191810515078) (lf 9371900844932887904296) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559197) (lf 1130522263792844822) (lf 12953559197) (lf 12953559197)) (node (lf 16040927463) (lf 118759604551736) (lf 16040927463) (lf 16040927463)) (lf 3318163)) (node (node (lf 125905692598437) (lf 105565196386356) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912724033677) (lf 891803996086911014) (lf 114912724033677) (lf 114912724033677)) (lf 140753462198504) (lf 86871619387416)))) (node (node (node (node (lf 1204363) (lf 6641611576436974796824) (lf 1204363) (lf 1204363)) (node (lf 127005338427527) (lf 1671244) (lf 127005338427527) (lf 127005338427527)) (node (lf 184724396580940) (lf 138001863180336) (lf 184724396580940) (lf 184724396580940)) (lf 16443662549)) (node (node (lf 13624254603) (lf 7895990175650529263644) (lf 13624254603) (lf 13624254603)) (node (lf 1062944631225090188) (lf 1071941932593037320) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348761) (lf 1044949473161969744) (lf 53332287348761) (lf 53332287348761)) (lf 2105473)) (node (node (lf 46731190542357) (lf 105563719991326) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115288703129) (lf 1130533258372415502) (lf 106115288703129) (lf 106115288703129)) (node (lf 942181) (lf 127553416003606) (lf 942181) (lf 942181)) (lf 3244337)) (node (node (lf 119307280490633) (lf 116559775957036) (lf 119307280490633) (lf 119307280490633)) (node (lf 96718788228421268288241712) (lf 16845946950) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1908905) (lf 135255500439656) (lf 1908905) (lf 1908905)) (lf 3244397))) (node (node (node (lf 13221568645) (lf 1245208) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061861) (lf 7896125303430559924288) (lf 31339370061861) (lf 31339370061861)) (node (lf 48933972369429) (lf 140754333728816) (lf 48933972369429) (lf 48933972369429)) (lf 17114783959)) (node (node (lf 10537246853) (lf 9371810766343270563868) (lf 10537246853) (lf 10537246853)) (node (lf 1071961176664260774) (lf 738675560435449868) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2056413) (lf 1130534363923857512) (lf 2056413) (lf 2056413)) (lf 3293443)) (node (node (lf 117108257235077) (lf 94569274638376) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548467) (lf 891797948303196180) (lf 1548467) (lf 1548467)) (node (lf 7852630117) (lf 9445561710542689075222) (lf 7852630117) (lf 7852630117)) (lf 3178821)) (node (node (lf 10478020865789331144716) (lf 7084360467899201519662) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125908377247941) (lf 747687708499165220) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307900154029) (lf 8560262128882793775160) (lf 130307900154029) (lf 130307900154029)) (lf 3375485))) (node (node (node (lf 2617434119) (lf 7896125281440327368728) (lf 2617434119) (lf 2617434119)) (node (lf 101716168319113) (lf 9371954913417183887446) (lf 101716168319113) (lf 101716168319113)) (node (lf 134704738771093) (lf 1130512371275055172) (lf 134704738771093) (lf 134704738771093)) (lf 16443580633)) (node (node (lf 11745222795) (lf 7822176178857304195102) (lf 11745222795) (lf 11745222795)) (node (lf 133052988022930) (lf 1130531059214909452) (lf 133052988022930) (lf 133052988022930)) (node (lf 14832803997) (lf 127552476479496) (lf 14832803997) (lf 14832803997)) (lf 3293453)) (node (node (lf 87421443301523) (lf 117659019165736) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362575925) (lf 1130493676490096662) (lf 4362575925) (lf 4362575925)) (node (lf 9003074085041038983332) (lf 12348489776) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162451)) (node (node (lf 999903581552459918) (lf 117659421818926) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 13758980235) (lf 1130534359360454692) (lf 13758980235) (lf 13758980235)) (lf 140203773452463) (lf 6420169582758764707864))) (node (node (node (lf 1188963496369373188) (lf 6346436651858344083484) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1417261) (lf 1130494775062216712) (lf 1417261) (lf 1417261)) (node (lf 65426780905495) (lf 1130517868967493702) (lf 65426780905495) (lf 65426780905495)) (lf 8658002029)) (node (node (lf 13959790728) (lf 7527055295275178770462) (lf 13959790728) (lf 13959790728)) (node (lf 134702591025317) (lf 747682759824424974) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038111) (lf 101164599672846) (lf 14967038111) (lf 14967038111)) (lf 3490079)) (node (node (lf 48929945346069) (lf 7084333445201925619756) (lf 48929945346069) (lf 48929945346069)) (node (lf 864795044384964764) (lf 1071941933532561430) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16577847527) (lf 127556503011396) (lf 16577847527) (lf 16577847527)) (lf 3490145)) (node (node (lf 125906229502117) (lf 9371810779537410097204) (lf 125906229502117) (lf 125906229502117)) (node (lf 8117504253868195217548) (lf 972868789379727398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140753327947984) (lf 7822131139562495524888)))) (node (node (node (node (lf 1409359877) (lf 7527055291976643887128) (lf 1409359877) (lf 1409359877)) (node (lf 126455112851590) (lf 2080894) (lf 126455112851590) (lf 126455112851590)) (node (lf 1728595) (lf 138002668585008) (lf 1728595) (lf 1728595)) (lf 16443547829)) (node (node (lf 1155085) (lf 7822230220953321111580) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1107970729612066824) (lf 1433647) (lf 1433647)) (node (lf 119311441764505) (lf 1130534362313244752) (lf 119311441764505) (lf 119311441764505)) (lf 8657838145)) (node (node (lf 46732801187861) (lf 9371810767442782191646) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622745) (lf 698140415546802196) (lf 12416622745) (lf 12416622745)) (node (lf 1594336947366314084) (lf 135249997512726) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3277107)) (node (node (lf 972878684850667668) (lf 7896071249239915102252) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11806492703664571351088) (lf 16846094424) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16040943819) (lf 828752495148138532) (lf 16040943819) (lf 16040943819)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 139648178307096) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 9371900858127027437632) (lf 57728185999397) (lf 57728185999397)) (node (lf 64327403610181) (lf 1130512370469748792) (lf 64327403610181) (lf 64327403610181)) (lf 16577896681)) (node (node (lf 13758603405) (lf 139648446742556) (lf 13758603405) (lf 13758603405)) (node (lf 8781505959233624260750) (lf 85221546786828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2056415) (lf 1130534364192292972) (lf 2056415) (lf 2056415)) (lf 3416479)) (node (node (lf 117110136348821) (lf 7895981175048344272936) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564851) (lf 972862741596012564) (lf 1564851) (lf 1564851)) (node (lf 7852564517) (lf 108862657576996) (lf 7852564517) (lf 7852564517)) (lf 3293509)) (node (node (lf 990878240020267148) (lf 1425454) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125358017388676) (lf 1130504672546062372) (lf 125358017388676) (lf 125358017388676)) (lf 1067481769849749676) (lf 3473789))) (node (node (node (lf 10134560903) (lf 9371909843336049639448) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468516) (lf 140754333728795) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8117540287063797563540) (lf 1130522266879852612) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17248886969)) (node (node (lf 96217938911371) (lf 6641602572536254922782) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339638464533) (lf 1130534357749841932) (lf 31339638464533) (lf 31339638464533)) (node (lf 794719) (lf 972852292208689160) (lf 794719) (lf 794719)) (lf 3277079)) (node (node (lf 118207768879239) (lf 112161460944936) (lf 118207768879239) (lf 118207768879239)) (node (lf 4094074925) (lf 137998776008726) (lf 4094074925) (lf 4094074925)) (node (lf 7047274567) (lf 14496235568) (lf 7047274567) (lf 7047274567)) (lf 3359063)) (node (node (lf 29140078338053) (lf 7896161322331974303790) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535388872717) (lf 1130538757407031332) (lf 44535388872717) (lf 44535388872717)) (lf 16040960209) (lf 7526974227183351070744))) (node (node (node (lf 1188972293469052932) (lf 7527028272577902870556) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 59926403964941) (lf 1130504670667014152) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311441649815) (lf 1130531063107223622) (lf 119311441649815) (lf 119311441649815)) (lf 208914994790460)) (node (node (lf 5570207763) (lf 7084360459103108497438) (lf 5570207763) (lf 5570207763)) (node (lf 6936804533563976614036) (lf 828747553117241358) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12987084341976450662480) (lf 135249460641806) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3309861)) (node (node (lf 31337759285257) (lf 7895990184446622285868) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523358271) (lf 1153059503383511062) (lf 8523358271) (lf 8523358271)) (node (lf 16577781927) (lf 127556637229126) (lf 16577781927) (lf 16577781927)) (lf 3195235)) (node (node (lf 1026919682631073957) (lf 123157382692916) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8707854109071898083468) (lf 1130533259983028262) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852679219) (lf 92369177608216))))) (node (node (node (node (node (lf 155655) (lf 94568200896536) (lf 155655) (lf 155655)) (node (lf 1324114368627277863) (lf 9371900851529957670964) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 7449698319) (lf 1107976778201088038) (lf 7449698319) (lf 7449698319)) (lf 16577880243)) (node (node (lf 11342520453) (lf 94568469331996) (lf 11342520453) (lf 11342520453)) (node (lf 90671650296583557193433100) (lf 936833943771676680) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 9076798002144061571222) (lf 1130537660177088582) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14093884494345342271550)) (node (node (lf 14161207443) (lf 9371756724247253647390) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 1130512367651176462) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 141302345441489) (lf 127553281785876) (lf 141302345441489) (lf 141302345441489)) (lf 3326247)) (node (node (lf 10330573028832560971784) (lf 7527082324569524437036) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953575583) (lf 1269808) (lf 12953575583) (lf 12953575583)) (node (lf 1621353597059760168) (lf 135253889826896) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3211625))) (node (node (node (lf 4630618117) (lf 7084360455804573614104) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 139652204838996) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295916691) (lf 130852286480432) (lf 14295916691) (lf 14295916691)) (lf 69826975260759)) (node (node (lf 9887652997285959254020) (lf 112160655638556) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61026184060943) (lf 1130481581190922252) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101272217) (lf 1071975468972752984) (lf 15101272217) (lf 15101272217)) (lf 2105569)) (node (node (lf 99516339626131) (lf 7896125284738862252062) (lf 99516339626131) (lf 99516339626131)) (node (lf 516157) (lf 1130493676355878932) (lf 516157) (lf 516157)) (node (lf 1990891) (lf 7969732112650693017622) (lf 1990891) (lf 1990891)) (lf 3522875)) (node (node (lf 237595) (lf 7822338316140471222316) (lf 237595) (lf 237595)) (node (lf 140750441922744) (lf 15973179502) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315742765) (lf 1153012772662280230) (lf 7315742765) (lf 7315742765)) (lf 3211639))) (node (node (node (lf 1006706695) (lf 8265006119719660945432) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999369) (lf 139651667968076) (lf 57728185999369) (lf 57728185999369)) (node (lf 12544308436063486623764) (lf 1071957876786708536) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 17249001657)) (node (node (lf 112711552966797) (lf 6346436652957855711262) (lf 112711552966797) (lf 112711552966797)) (node (lf 1369121227842879528) (lf 891797947766325260) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 2056395) (lf 1153059509289091182) (lf 2056395) (lf 2056395)) (lf 3178761)) (node (node (lf 7822230218758660702340) (lf 98967321215016) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466523) (lf 1130534358286712852) (lf 1466523) (lf 1466523)) (node (lf 15638241445) (lf 140748495257636) (lf 15638241445) (lf 15638241445)) (lf 3391821)) (node (node (lf 34636696838159) (lf 105564793733166) (lf 34636696838159) (lf 34636696838159)) (node (lf 15436792007) (lf 972867689868099620) (lf 15436792007) (lf 15436792007)) (lf 8523735087) (lf 3408255))) (node (node (node (lf 13355835527) (lf 86871887822876) (lf 13355835527) (lf 13355835527)) (node (lf 10994736874783114616842) (lf 1130484879457419272) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1761367) (lf 1130534361507938372) (lf 1761367) (lf 1761367)) (lf 1153056760913395896)) (node (node (lf 14026924169) (lf 7822194193255813709854) (lf 14026924169) (lf 14026924169)) (node (lf 93091568025198314593337364) (lf 698140415144149006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1040479) (lf 9445777875628221857800) (lf 1040479) (lf 1040479)) (lf 3473693)) (node (node (lf 963857191877664914) (lf 7822338313941447966760) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 499741) (lf 1130512368188047382) (lf 499741) (lf 499741)) (node (lf 7986798663) (lf 17180917808) (lf 7986798663) (lf 7986798663)) (lf 3391835)) (node (node (lf 10773348927599370608644) (lf 116560312827956) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12249124497688531386380) (lf 1130504672680280102) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 15906709713) (lf 6346391613663047041048)))) (node (node (node (node (lf 1204357) (lf 7822194189957278826520) (lf 1204357) (lf 1204357)) (node (lf 96218610196615) (lf 116561118134336) (lf 96218610196615) (lf 96218610196615)) (node (lf 12322920488879004368910) (lf 101165472088112) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 7852564565)) (node (node (lf 1006739467) (lf 95667980976156) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 1044920334828765192) (lf 130303739076749) (lf 130303739076749)) (node (lf 1777753) (lf 1153059506604736582) (lf 1777753) (lf 1777753)) (lf 9445881521099733975230)) (node (node (lf 29139004465171) (lf 116558836432926) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638497305) (lf 1130522263255973902) (lf 31339638497305) (lf 31339638497305)) (node (lf 1153045214564909264) (lf 108861718052886) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3506479)) (node (node (lf 119307280507017) (lf 105564659515436) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325151) (lf 13154607172) (lf 17114325151) (lf 17114325151)) (node (lf 1908967) (lf 134154915053656) (lf 1908967) (lf 1908967)) (lf 3342697))) (node (node (node (lf 9463472261) (lf 7896017195049270280216) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 117660629778496) (lf 31338833174537) (lf 31338833174537)) (node (lf 1744981) (lf 135250333057072) (lf 1744981) (lf 1744981)) (lf 17114783987)) (node (node (lf 13758472331) (lf 105563585773596) (lf 13758472331) (lf 13758472331)) (node (lf 131403384971407) (lf 1130485979237498892) (lf 131403384971407) (lf 131403384971407)) (node (lf 1827037) (lf 1153059507812696152) (lf 1827037) (lf 1827037)) (lf 3187075)) (node (node (lf 99516339658901) (lf 9371909846634584522782) (lf 99516339658901) (lf 99516339658901)) (node (lf 417835) (lf 1130504671472320532) (lf 417835) (lf 417835)) (node (lf 7852597349) (lf 7969741119849947774998) (lf 7852597349) (lf 7852597349)) (lf 3506497)) (node (node (lf 1269907) (lf 9371900847131911159852) (lf 1269907) (lf 1269907)) (node (lf 1459221259950268420) (lf 16846340214) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 13429720636300764741676) (lf 1044953867785797680) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3449251))) (node (node (node (lf 1543626759) (lf 117657945423896) (lf 1543626759) (lf 1543626759)) (node (lf 101716168335497) (lf 139652339056726) (lf 101716168335497) (lf 101716168335497)) (node (lf 121510599237781) (lf 1130538758749208632) (lf 121510599237781) (lf 121510599237781)) (lf 17248985321)) (node (node (lf 2080497671) (lf 7084306415907579953182) (lf 2080497671) (lf 2080497671)) (node (lf 1378164161628233746) (lf 972862741059141644) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 15101305037) (lf 101164197019656) (lf 15101305037) (lf 15101305037)) (lf 3326217)) (node (node (lf 17044108140563) (lf 105564391079976) (lf 17044108140563) (lf 17044108140563)) (node (lf 2056347) (lf 10403102742) (lf 2056347) (lf 2056347)) (node (lf 16443547845) (lf 118758396592166) (lf 16443547845) (lf 16443547845)) (lf 3408207)) (node (node (lf 855771350710796430) (lf 9371810776238875213870) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 630859) (lf 1062939682415673380) (lf 630859) (lf 630859)) (lf 16040911023) (lf 5829873772398985314328))) (node (node (node (lf 7305658333200028598407) (lf 7822131141761518780444) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 738675560167014408) (lf 11745452171) (lf 11745452171)) (node (lf 65426915254295) (lf 1153029267149291588) (lf 65426915254295) (lf 65426915254295)) (lf 2089211)) (node (node (lf 114358739894408) (lf 95668115193886) (lf 114358739894408) (lf 114358739894408)) (node (lf 99517816152213) (lf 16845488142) (lf 99517816152213) (lf 99517816152213)) (node (lf 17114603743) (lf 82472901722126) (lf 17114603743) (lf 17114603743)) (lf 3408159)) (node (node (lf 1253401) (lf 9371909852132142661672) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 1044920335768289302) (lf 12685058221) (lf 12685058221)) (node (lf 16577798375) (lf 127555697705016) (lf 16577798375) (lf 16577798375)) (lf 3375457)) (node (node (lf 99517145063557) (lf 7527136372163099492404) (lf 99517145063557) (lf 99517145063557)) (node (lf 130306155323533) (lf 1130512369261789222) (lf 130306155323533) (lf 130306155323533)) (lf 130857723298000) (lf 7084261376612771282968)))) (node (node (node (node (lf 80273610948740) (lf 95667712540696) (lf 80273610948740) (lf 80273610948740)) (node (lf 95668787273862) (lf 1736788) (lf 95668787273862) (lf 95668787273862)) (node (lf 15101206733) (lf 108862053597232) (lf 15101206733) (lf 15101206733)) (lf 16443662517)) (node (node (lf 11476787339) (lf 9371729701549977747484) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763674252) (lf 1130534357481406472) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53332287332377) (lf 1130531063778312272) (lf 53332287332377) (lf 53332287332377)) (lf 8658083937)) (node (node (lf 46732801155093) (lf 7527136360068471586846) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526453) (lf 1071941932995690510) (lf 12953526453) (lf 12953526453)) (node (lf 876647) (lf 129752439291926) (lf 876647) (lf 876647)) (lf 3309873)) (node (node (lf 119309428007049) (lf 117659287601196) (lf 119309428007049) (lf 119309428007049)) (node (lf 11806492703664705601592) (lf 13959913552) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925227) (lf 140753058660456) (lf 1925227) (lf 1925227)) (lf 3309933))) (node (node (node (lf 10000375941) (lf 112160387203096) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 9371864829330008408128) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327135158341) (lf 882806692436803640) (lf 64327135158341) (lf 64327135158341)) (lf 16577781975)) (node (node (lf 11610988677) (lf 112160655638556) (lf 11610988677) (lf 11610988677)) (node (lf 1071952929991475342) (lf 1130493675819008012) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1810587) (lf 1130537662458789992) (lf 1810587) (lf 1810587)) (lf 3318163)) (node (node (lf 117110136316053) (lf 7084324435803647606824) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548459) (lf 1130512368053829652) (lf 1548459) (lf 1548459)) (node (lf 7315693637) (lf 91270471270436) (lf 7315693637) (lf 7315693637)) (lf 3195205)) (node (node (lf 1279055281468424212) (lf 98967723868206) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 117111747289221) (lf 1130494776941264932) (lf 117111747289221) (lf 117111747289221)) (lf 15906676941) (lf 3391869))) (node (node (node (lf 4764917767) (lf 9371864807339775852568) (lf 4764917767) (lf 4764917767)) (node (lf 128105521160357) (lf 137998641618964) (lf 128105521160357) (lf 128105521160357)) (node (lf 121510330671253) (lf 936856485035114564) (lf 121510330671253) (lf 121510330671253)) (lf 16443580601)) (node (node (lf 10671480967) (lf 7895963155152276619294) (lf 10671480967) (lf 10671480967)) (node (lf 1482805) (lf 1062934733606715404) (lf 1482805) (lf 1482805)) (node (lf 14832738461) (lf 140746616209416) (lf 14832738461) (lf 14832738461)) (lf 3195157)) (node (node (lf 118207768879251) (lf 139649252048936) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575917) (lf 747682760361295894) (lf 4362575917) (lf 4362575917)) (node (lf 1892455) (lf 13153894448) (lf 1892455) (lf 1892455)) (lf 3293523)) (node (node (lf 8191210140077751713934) (lf 123156980039726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128656552321162) (lf 1098968479434702884) (lf 128656552321162) (lf 128656552321162)) (lf 1144045712696983726) (lf 6641530511643681980440))) (node (node (node (lf 1188972292462395396) (lf 6420223628153316507676) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 26941055131685) (lf 85221278351368) (lf 26941055131685) (lf 26941055131685)) (node (lf 103366625961301253300994070) (lf 972886381565771846) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 208915800162412)) (node (node (lf 1204243) (lf 7895990176750040891422) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 1130494775464869902) (lf 134702591025301) (lf 134702591025301)) (node (lf 17114587295) (lf 114358739402766) (lf 17114587295) (lf 17114587295)) (lf 3178789)) (node (node (lf 31337759301641) (lf 95669054717996) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 1130534358420930582) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 140750642741316) (lf 16040911047) (lf 16040911047)) (lf 3514795)) (node (node (lf 125905692565637) (lf 112162266251316) (lf 125905692565637) (lf 125905692565637)) (node (lf 8707800064226900869260) (lf 1130522264866586662) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1990771) (lf 7895918115857467949080)))) (node (node (node (node (lf 2483101701) (lf 7822203197156533583896) (lf 2483101701) (lf 2483101701)) (node (lf 126455515504774) (lf 116561923440716) (lf 126455515504774) (lf 126455515504774)) (node (lf 5839167571) (lf 138003205521456) (lf 5839167571) (lf 5839167571)) (lf 16443416757)) (node (node (lf 24740957888523) (lf 7896017197248293535772) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941189349415) (lf 1130538755527983112) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101272279) (lf 1130537660848177232) (lf 15101272279) (lf 15101272279)) (lf 2105599)) (node (node (lf 83418980840614172431630340) (lf 112160789856286) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953526441) (lf 1130485979774369812) (lf 12953526441) (lf 12953526441)) (node (lf 1892581) (lf 140747555733526) (lf 1892581) (lf 1892581)) (lf 3424565)) (node (node (lf 7969822186296669536392) (lf 9371810775139363586092) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115624304824) (lf 15570526312) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040943787) (lf 972867685371478052) (lf 16040943787) (lf 16040943787)) (lf 3178869))) (node (node (node (lf 13221666949) (lf 105563317338136) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 8265105220901695832128) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933972254741) (lf 1130517868027969592) (lf 48933972254741) (lf 48933972254741)) (lf 16577896665)) (node (node (lf 13758734477) (lf 7896125283639350624284) (lf 13758734477) (lf 13758734477)) (node (lf 26941189365801) (lf 137998104920076) (lf 26941189365801) (lf 26941189365801)) (node (lf 1826971) (lf 1130537662727225452) (lf 1826971) (lf 1826971)) (lf 3449251)) (node (node (lf 117110136283269) (lf 95668786282536) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564843) (lf 1130522263658627092) (lf 1564843) (lf 1564843)) (node (lf 6778560549) (lf 114360215797796) (lf 6778560549) (lf 6778560549)) (lf 3342661)) (node (node (lf 990895282651873428) (lf 112161863598126) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125358554259588) (lf 882795697320525860) (lf 125358554259588) (lf 125358554259588)) (lf 1957999) (lf 3506557))) (node (node (node (lf 11208302727) (lf 6198817663272125448220) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 698134917183275016) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 9003002018649834406036) (lf 1044942876092203076) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17248755897)) (node (node (lf 96217938911367) (lf 94568603549726) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864357) (lf 1098963530625744908) (lf 64325255864357) (lf 64325255864357)) (node (lf 8523620447) (lf 1152996279987863560) (lf 8523620447) (lf 8523620447)) (lf 3424537)) (node (node (lf 118208171532435) (lf 116559507521576) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074909) (lf 1130504671606538262) (lf 4094074909) (lf 4094074909)) (node (lf 7047274535) (lf 15570108464) (lf 7047274535) (lf 7047274535)) (lf 3424599)) (node (node (lf 55528894341157) (lf 9371900848231422787630) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928820162573) (lf 1153011674963247140) (lf 59928820162573) (lf 59928820162573)) (lf 17248936169) (lf 7822122132363240767512))) (node (node (node (lf 10268778631) (lf 9371702679952213475356) (lf 10268778631) (lf 10268778631)) (node (lf 26941055082509) (lf 882790748243132424) (lf 26941055082509) (lf 26941055082509)) (node (lf 135804250415255) (lf 1130533262130511942) (lf 135804250415255) (lf 135804250415255)) (lf 70927023792239)) (node (node (lf 3422740499) (lf 98966650126366) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424759972) (lf 1130504671069667342) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1585320401457315920) (lf 90169885884436) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326245)) (node (node (lf 48929945329673) (lf 9371729710346070769708) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228243487) (lf 11007123492) (lf 4228243487) (lf 4228243487)) (node (lf 15503777959) (lf 135253218738246) (lf 15503777959) (lf 15503777959)) (lf 3260771)) (node (node (lf 1026915284316102788) (lf 139650057355316) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5436432455) (lf 1071947981182058534) (lf 5436432455) (lf 5436432455)) (lf 7986896979) (lf 7527028270378879615000))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7084324427007554584600) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10847144907794660253702) (lf 9371909858729212428340) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7449665551) (lf 1130538757541249062) (lf 7449665551) (lf 7449665551)) (lf 9224480056519836713138)) (node (node (lf 11342651529) (lf 7527046286976412385308) (lf 11342651529) (lf 11342651529)) (node (lf 90673421238057828838834188) (lf 1130517864806744072) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9076770979996205891734) (lf 1107994370387132486) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141304358887615)) (node (node (lf 7748434236364146507923) (lf 105563719991326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 936833944174329870) (lf 1515577) (lf 1515577)) (node (lf 9445746397716005191888) (lf 140747421515796) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3326251)) (node (node (lf 84122774184073) (lf 7822230229749414133804) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114341567) (lf 2056240) (lf 17114341567) (lf 17114341567)) (node (lf 1621353597059760168) (lf 140751448047696) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3228009))) (node (node (node (lf 2483200005) (lf 98966247473176) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061863) (lf 139652339056726) (lf 31339370061863) (lf 31339370061863)) (node (lf 16309215443) (lf 138004682096688) (lf 16309215443) (lf 16309215443)) (lf 69826975162455)) (node (node (lf 9887797121270128132100) (lf 116558702215196) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026049777679) (lf 698139315498287116) (lf 61026049777679) (lf 61026049777679)) (node (lf 1008925627905638552) (lf 1130534362850115672) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 2105537)) (node (node (lf 117108525670547) (lf 9371864810638310735902) (lf 117108525670547) (lf 117108525670547)) (node (lf 499739) (lf 747682760227078164) (lf 499739) (lf 499739)) (node (lf 133056612319460) (lf 8560027923010472411158) (lf 133056612319460) (lf 133056612319460)) (lf 3350935)) (node (node (lf 253979) (lf 7896125292435443646508) (lf 253979) (lf 253979)) (node (lf 140750441906360) (lf 16846274670) (lf 140750441906360) (lf 140750441906360)) (node (lf 7315693645) (lf 9445777892120896274470) (lf 7315693645) (lf 7315693645)) (lf 3252619))) (node (node (node (lf 1543577607) (lf 9371810764144247308312) (lf 1543577607) (lf 1543577607)) (node (lf 101716168335525) (lf 117661971955796) (lf 101716168335525) (lf 101716168335525)) (node (lf 119311307530437) (lf 1130534360702631992) (lf 119311307530437) (lf 119311307530437)) (lf 16577798361)) (node (node (lf 7527046286980775231620) (lf 6420223629252828135454) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369129474381430828) (lf 1130512367516958732) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1663131) (lf 7969669054559328321544) (lf 1663131) (lf 1663131)) (lf 3211529)) (node (node (lf 7822230220957683957892) (lf 7527082322370501181480) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056371) (lf 1098963531162615828) (lf 2056371) (lf 2056371)) (node (lf 16443613413) (lf 11140464678) (lf 16443613413) (lf 16443613413)) (lf 3457357)) (node (node (lf 10551960965571011592206) (lf 7527136368864564609070) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14362927238) (lf 1130522264732368932) (lf 14362927238) (lf 14362927238)) (lf 17114718443) (lf 3473791))) (node (node (node (lf 11208417415) (lf 7084261378811794538524) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 698140414741495816) (lf 11745468587) (lf 11745468587)) (node (lf 48934106587207) (lf 1130537660042870852) (lf 48934106587207) (lf 48934106587207)) (lf 1108019664322756792)) (node (node (lf 14026907785) (lf 7895981169550786134046) (lf 14026907785) (lf 14026907785)) (node (lf 93091568025196665124454420) (lf 1130485979371716622) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 778271) (lf 90169349013516) (lf 778271) (lf 778271)) (lf 3490077)) (node (node (lf 963853893275631750) (lf 7896125290236420390952) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953559221) (lf 936833944711200790) (lf 12953559221) (lf 12953559221)) (node (lf 7986798631) (lf 107764488110136) (lf 7986798631) (lf 7986798631)) (lf 3440987)) (node (node (lf 99517413531813) (lf 117659824472116) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724082829) (lf 882796796832153638) (lf 114912724082829) (lf 114912724082829)) (lf 17248919761) (lf 6420178589958019465240)))) (node (node (node (node (lf 1138823) (lf 7895981166252251250712) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 117660629778496) (lf 127005338443943) (lf 127005338443943)) (node (lf 1712209) (lf 138001057775664) (lf 1712209) (lf 1712209)) (lf 7852433461)) (node (node (lf 5033271307) (lf 7084333436405832597532) (lf 5033271307) (lf 5033271307)) (node (lf 846771849111306380) (lf 1130531058946473992) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53332287348821) (lf 972891879123910736) (lf 53332287348821) (lf 53332287348821)) (lf 9445881521099197104318)) (node (node (lf 46731190509587) (lf 117658348077086) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953443865) (lf 1044920335231418382) (lf 35737953443865) (lf 35737953443865)) (node (lf 1153045214430691536) (lf 114359276273686) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3178801)) (node (node (lf 119309428007063) (lf 1409068) (lf 119309428007063) (lf 119309428007063)) (node (lf 70922862534705) (lf 16845930564) (lf 70922862534705) (lf 70922862534705)) (node (lf 15638257833) (lf 140751984918616) (lf 15638257833) (lf 15638257833)) (lf 3178861))) (node (node (node (lf 10000343173) (lf 9371756720948718764056) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 139650862661696) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933972369477) (lf 138005219033136) (lf 48933972369477) (lf 48933972369477)) (lf 16577880279)) (node (node (lf 95118293049483) (lf 7527136358968959959068) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384938639) (lf 10403020812) (lf 131403384938639) (lf 131403384938639)) (node (lf 1810643) (lf 1130533264412213352) (lf 1810643) (lf 1810643)) (lf 3260675)) (node (node (lf 117108525703317) (lf 6420241649148895789096) (lf 117108525703317) (lf 117108525703317)) (node (lf 11584834534455200006170) (lf 882790749048438804) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 7047258181) (lf 828744798566744086) (lf 7047258181) (lf 7047258181)) (lf 3522881)) (node (node (lf 1269899) (lf 9371909854331165917228) (lf 1269899) (lf 1269899)) (node (lf 1459221260487139332) (lf 17181139072) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 15906726093) (lf 1153040260453302320) (lf 15906726093) (lf 15906726093)) (lf 3187075))) (node (node (node (lf 2617368583) (lf 139648178307096) (lf 2617368583) (lf 2617368583)) (node (lf 128105521160359) (lf 9371900864724097204300) (lf 128105521160359) (lf 128105521160359)) (node (lf 134704738771141) (lf 1153059505665212472) (lf 134704738771141) (lf 134704738771141)) (lf 17248985305)) (node (node (lf 3154370575) (lf 92369580261406) (lf 3154370575) (lf 3154370575)) (node (lf 12148170899) (lf 1130522263121756172) (lf 12148170899) (lf 12148170899)) (node (lf 15101304989) (lf 114358336749576) (lf 15101304989) (lf 15101304989)) (lf 3195149)) (node (node (lf 47830836387863) (lf 1376296) (lf 47830836387863) (lf 47830836387863)) (node (lf 9224227824150015983770) (lf 16845553686) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547813) (lf 127554489745446) (lf 16443547813) (lf 16443547813)) (lf 3457359)) (node (node (lf 999886538786652302) (lf 112161863598126) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 876619) (lf 1130533259848810532) (lf 876619) (lf 876619)) (lf 17114718383) (lf 6198808653873847435288))) (node (node (node (lf 1122313) (lf 7895918118056491204636) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 1130493675550572552) (lf 15772016811) (lf 15772016811)) (node (lf 65426781003847) (lf 1153059506470518852) (lf 65426781003847) (lf 65426781003847)) (lf 2056435)) (node (node (lf 13959807116) (lf 7084333437505344225310) (lf 13959807116) (lf 13959807116)) (node (lf 103916265447573) (lf 738675560569667598) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101321375) (lf 90169483231246) (lf 15101321375) (lf 15101321375)) (lf 3440927)) (node (node (lf 13745439023113) (lf 9371954888128416448552) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685058205) (lf 1130531059885998102) (lf 12685058205) (lf 12685058205)) (node (lf 15638257863) (lf 129754720993336) (lf 15638257863) (lf 15638257863)) (lf 3408225)) (node (node (lf 125906229469349) (lf 7822284277342989189172) (lf 125906229469349) (lf 125906229469349)) (node (lf 130305886822541) (lf 936839992360697894) (lf 130305886822541) (lf 130305886822541)) (lf 140753462198480) (lf 86871619387416)))) (node (node (node (node (lf 1089541) (lf 7084333434206809341976) (lf 1089541) (lf 1089541)) (node (lf 126455515512999) (lf 1753174) (lf 126455515512999) (lf 126455515512999)) (node (lf 1712333) (lf 138001997414448) (lf 1712333) (lf 1712333)) (lf 134706483601589)) (node (node (lf 13624270987) (lf 98966515908636) (lf 13624270987) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 1098963530357309448) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1549287205854937112) (lf 1130533262801600592) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 8658083905)) (node (node (lf 29139004465157) (lf 7822284265248361283614) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973658265) (lf 1130534357884059662) (lf 101716973658265) (lf 101716973658265)) (node (lf 942183) (lf 130851950936086) (lf 942183) (lf 942183)) (lf 3326257)) (node (node (lf 828746454143238280) (lf 139649520484396) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11806492703664705601584) (lf 16846028880) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7449976939) (lf 135255768875116) (lf 7449976939) (lf 7449976939)) (lf 3342701))) (node (node (node (lf 11074117765) (lf 116558433779736) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128485) (lf 7896161332227578953792) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734814781461) (lf 1130511270958104632) (lf 46734814781461) (lf 46734814781461)) (lf 1144050111280365782)) (node (node (lf 13758472325) (lf 116558702215196) (lf 13758472325) (lf 13758472325)) (node (lf 1071961176664260750) (lf 747682759690207244) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827027) (lf 1130538761970434152) (lf 1827027) (lf 1827027)) (lf 3326211)) (node (node (lf 99516339626117) (lf 94569274638376) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548443) (lf 936833944576983060) (lf 1548443) (lf 1548443)) (node (lf 7315693605) (lf 11006246948) (lf 7315693605) (lf 7315693605)) (lf 3227973)) (node (node (lf 1279055281468424204) (lf 7527082325669036064814) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 125358554316997) (lf 90170355744804) (lf 125358554316997) (lf 125358554316997)) (lf 15906676909) (lf 3416479))) (node (node (node (lf 4765048839) (lf 7896161310237346398232) (lf 4765048839) (lf 4765048839)) (node (lf 128104447385737) (lf 138004682096667) (lf 128104447385737) (lf 128104447385737)) (node (lf 134704470204565) (lf 1130517868833275972) (lf 134704470204565) (lf 134704470204565)) (lf 16443449529)) (node (node (lf 11745222791) (lf 9371702681051725103134) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579237) (lf 1130533258238197772) (lf 31339638579237) (lf 31339638579237)) (node (lf 1008927826794610844) (lf 9445471630853560107016) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3277077)) (node (node (lf 87421443301511) (lf 105564391079976) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362575901) (lf 1130494776001740822) (lf 4362575901) (lf 4362575901)) (node (lf 7449944167) (lf 13288128560) (lf 7449944167) (lf 7449944167)) (lf 3342675)) (node (node (lf 1351717) (lf 7822338317239982850094) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 1130537657895387172) (lf 1679437) (lf 1679437)) (lf 16040960233) (lf 85772107743256))) (node (node (node (lf 9740061028098481635332) (lf 92369446043676) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416811) (lf 137997836484616) (lf 59926672416811) (lf 59926672416811)) (node (lf 103367511432038939215151126) (lf 1130522267014070342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 208915800162364)) (node (node (lf 1543675923) (lf 9371729702649489375262) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 85221681004558) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843297) (lf 118756785979406) (lf 1843297) (lf 1843297)) (lf 3195173)) (node (node (lf 48929945346057) (lf 7527055302971760164908) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362592303) (lf 1098963531296833558) (lf 4362592303) (lf 4362592303)) (node (lf 16040911015) (lf 114362497499206) (lf 16040911015) (lf 16040911015)) (lf 3539297)) (node (node (lf 125906229436549) (lf 116560312827956) (lf 125906229436549) (lf 125906229436549)) (node (lf 8707854109071898132620) (lf 1044926383417786406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986913395) (lf 9371657641756916432920)))) (node (node (node (node (lf 4630585349) (lf 7895990173451506008088) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 117661435084876) (lf 1384489) (lf 1384489)) (node (lf 12470512451469814947858) (lf 127553751547952) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 134705544077493)) (node (node (lf 42333143932939) (lf 9371756723147742019612) (lf 42333143932939) (lf 42333143932939)) (node (lf 34637904994343) (lf 1153006725885853704) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564384921) (lf 1130538760359821392) (lf 14564384921) (lf 14564384921)) (lf 17249067233)) (node (node (lf 86321931657363) (lf 116558836432926) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953526425) (lf 10403086356) (lf 12953526425) (lf 12953526425)) (node (lf 1925349) (lf 6125057705276382412822) (lf 1925349) (lf 1925349)) (lf 3211577)) (node (node (lf 972878684850667656) (lf 112161729380396) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1153027620231151800) (lf 16846225512) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9224444023324234301610) (lf 1153011673150652452) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277173))) (node (node (node (lf 13221798021) (lf 7527136356769936703512) (lf 13221798021) (lf 13221798021)) (node (lf 31339370061833) (lf 9371909865326282195008) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327403610133) (lf 1130522266074546232) (lf 64327403610133) (lf 64327403610133)) (lf 16577896633)) (node (node (lf 95118293049477) (lf 9371864809538799108124) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416622125) (lf 828747552983023628) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728715) (lf 1130537662861443182) (lf 1728715) (lf 1728715)) (lf 3482023)) (node (node (lf 6641530511650192507012) (lf 7084333443002902364200) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564827) (lf 1044920335634071572) (lf 1564827) (lf 1564827)) (node (lf 15906709733) (lf 118758262374436) (lf 15906709733) (lf 15906709733)) (lf 3162439)) (node (node (lf 990895282651873420) (lf 116559910174766) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026937276964839556) (lf 1130511269615927332) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 8523735147) (lf 3539325))) (node (node (node (lf 13355786375) (lf 6346391615862070296604) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962468488) (lf 1130480481410842632) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 9002984002601856041108) (lf 1130531062973005892) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 15638143161)) (node (node (lf 783713206178758790) (lf 7084324430306089467934) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64325255864341) (lf 1130537656284774412) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510338079) (lf 7969822176946659196936) (lf 6510338079) (lf 6510338079)) (lf 3375389)) (node (node (lf 118208171532423) (lf 117659019165736) (lf 118208171532423) (lf 118208171532423)) (node (lf 499765) (lf 882790749182656534) (lf 499765) (lf 499765)) (node (lf 7986864231) (lf 15838576688) (lf 7986864231) (lf 7986864231)) (lf 3211609)) (node (node (lf 10773348927599370633253) (lf 105565196386356) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 59928551661581) (lf 91269867372582) (lf 59928551661581) (lf 59928551661581)) (lf 16040927441) (lf 7895909108658213191704))) (node (node (node (lf 11342520455) (lf 6420241642551826022428) (lf 11342520455) (lf 11342520455)) (node (lf 59926672416805) (lf 1130511267736879112) (lf 59926672416805) (lf 59926672416805)) (node (lf 135804116066455) (lf 1071965573368102982) (lf 135804116066455) (lf 135804116066455)) (lf 14093889002893308969054)) (node (node (lf 10134659219) (lf 7527082316872943042590) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 882790748645785614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1585337444088922200) (lf 9932505108) (lf 1585337444088922200) (lf 1585337444088922200)) (lf 3162407)) (node (node (lf 48932092846101) (lf 98967589650476) (lf 48932092846101) (lf 48932092846101)) (node (lf 8523341871) (lf 16845668388) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 140750776959046) (lf 1908841) (lf 1908841)) (lf 3309923)) (node (node (lf 1026919682362613892) (lf 7896125296833490157620) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7449747527) (lf 1130534359494672422) (lf 7449747527) (lf 7449747527)) (lf 7986896947) (lf 9371702677753190219800))))))
set_option maxRecDepth 524288 in
private def p26230 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1639387049e0b09042c24e6d845638fc1518e6c9d770a8c737473b9d761cea722c4f11c8939360148e631bfa11523aec4dd1c9911de255875d08ed3b0e1178ec30acd3c0e2bd82169ba713546e944558a5e3aba080c1010991112e22a844a9e03019c7424eff88d60f0a3aec75d0f5a1d9a766c55d1d993bf604984c89df714bc77cc5570b093bde2968e948f1b1e343664e8d9d1a1b32772c1911dc9112622484c89deb134422e4ef38abe3bc62cb8eef8c561dec3d247918f621e42776c5390882184276ec2810a6a0f7c76e4eeb8dfe0b12774c01301bd3b9e0c98ee5805e0222390c7c30e420cba771c3870d460e8a766c2291d99118e0c3808888bf117c25784629dc3134c0dd4edf897e12e42404e6b86860ac237fce6b0dfd0bbe17782eb069d3b762cb85ac9d830bd40a147439d5a3b4476087429db714fc76cc03907de0eea76bc62d0a4d1e8e0258ec88ef71ec43bd851a8d6b1ad439d407b8f5e1e8a03cc079000201ea76ac01f075d39ce37086ec8e6b39cc39a4ed3803e12222b3c56704113b462b48208849f15c41274ecf82ea39e403c4ecd8542081a765c29b01bd3b262b2846907853b1e1c68ec589ea0742761c78d0e093b063b587029d7f1d0c75dcebb0b013af625c83f08a4b15cc31b85250ba93aee3b5878a9d731cfc3c14eb78546081a244c53908760eba243c487096e122275ac06b1c453ace21084849d6318042a685269d5f10f41d7478d8e4e1e342c14ead8aca11cc1e14eab9d2a012c3c580770d971dac365418d831a016c0444ea98baa1a743464ea7801a00240b04ea58aba3a8e02982088db71e6436d4ea180ca0f22182c1ed027a0c061828333060138360358e0c9d3f056427984848c53146c314877b0f621e924b7c35906c626020b4c69b0d2e25ba0b2c1690022059274ecd991a8a0b846834e9b806e07e274cc37909be395274bc0ff027d374e00980b11ba51c263cd87089d2b156c2c34e938aa20802225c44b09913a461c4821c9d1f03fc0b1474d8e8a1edc3a6470b8e160aa2746c7270f193a2e011828303c13a2607f81449d0f0c7435383a49bc706ac6f184c89d0b15ec10e4e8387063862287c31d0749143628784ad0a191c9619787310e4906fe0d481be9d03108c3034e7f84d2005273ec05707851e7e3cc879e9cf715dc2934e79841239de39786c49ceb01d437bc6f71ce71ec43634e718f0e1c4e3d387129cdf1614736c2070e5e1e0a735c7af0e1d39a613382b09893312416d8b488f6b1ee43acc7ad0eb1180e293866f0c0613221c9c37707251aee3da86bb0ede13fa733c35707291cfe3d7873e9a6b399c69a8d4f0442350269ac237045634d2733cd371aba08946a34e658a5e0eb2013c2db0a62009c0f14e638a5e161a730c0ff02810f8e1e683e29cbf13d41c6868e9cab395427f4e5d834e0df406781ca9cb70e1c336862d0d421a323b0c3770ec139661b185ab0cf1395e2808e55872e394e3b987750e5907460d581d0836b0e1c3474149834a13fc21f81b48287050c0068148874f00c42a782f304a607fa1d2c3a706620e92728c59b07a9391e0348e469c9f19b4316868d096e181a726c5011c971a0c724c7c10ed91b763d686dc9c8f11fc2bc83ca9c8b0e2c3484e438a860eda127c24f0435390629881e09c7f155c2c44e3d89a20fda71dc61d0ccd1d861ac83968d631ac43b084969c7303fc0b346918cda1a4271bc03f00291e8621084c88dab38d42c34005800a000436a46b58d6a1e8258acb17162a132271ace2f0f0938ce2a8803f077538c63b5873a8dab047436a84969c5f1ec437b4e2d88f60f1a715c56f079138a621e884a8dfb03fc01d82f902891ae635c86fc813306bc04c47898f12389e3cc87609c3715f415946eb9c361baa712c5bd056d1bc635f86f09ba31db4280474f9ba21d3a711c57d079138862bd821a9c3f03fc0b04e1d86e206f270dc7c30ed904e609c8127002904ce09181330029386613382b6837b134c0de4e1789a2116a70ac57d0795381e0d48e069c2715f410e4e1186d60e8a3c9c7370da31e9c368474b8f861d2a36bc7990dad1d7e3d387928dab1d7c36a4e0f8f621cd2706c57d04351d6e3e1875a9c171b843b746bf8d7e1d3a704cdcb0edd1af635e875c9c0f13541b581be9c0b1cec3b586fa9c070da46f64e01892e1cd43afc7b10ebd031626a80c48d1719b43454dff8b0e37f639a87b10f0937ee38e87ad0f7137e613382b29bef1b043de4df5813616846f64df3827a0ed42314df18f821eca6f7c369073937061898dc09bdb099c14a4deb9bae0e526f4c72b0dc31edc3704de79bae0e4a6f2c1e706da0a3a6f1c10503a1378620e84769bbf0424304845c9bbb15d403483c89bb7099c1b6834e9bb306940da4dd79b961caa6eac36f025a0e6a6e9c1bf03760dbc0a247798a9a0ef2397c7af0dfd1b0e361872e8d5b1ab43bc851a8e171c2c3414dd18f361f1a385c7c70f361c2a6e7c0ff0029074e0d581d29b9b108422e4dcb8f6e1ed26e4c7291b8f1f0c3754dc58f921bce3ba86f28f831f0c3e04dc381360a526e0c367073936fe1b682909b7b0e5c373c7c10f861ca2062c1a9018a0dc40df46c18d821b9a6ddc4db0a0106f60d4812f03790e6e0d481bc87330e6c19283989b7306941ab81b49b6f069c26f8379039136d62cf83490991) (q (ReplayFast.packedGroup 6 0x40ae0558014a05312e41fb502787a60fdc1f98549077940966eb8678a047117425f83f68a1b1a942865021817a03ca80fc3cd07c1407609a845c85cb0d7c1728676a037173c1c582b32033018c15b5017884a041a80ac0b903720a54147812b2027152c0ff501186ca168433c500f83ce0bf2806c3691fd9402e2108482a013182417f5007817206e2800c6a72001143620c850ca00b0f342055003826a0bfa800c31f07493ffe02c80de9ffb1ef43a484fa9fcb03bc079828f00b2094c7f24ffb8b7202f414a46f18de2102a7fccdc503951d3e27283cd0e9d3fde2e286829bf704446ec42e59bf60b923a7c6830e9e102a7fac3031fe70d0c1484ff182760e6a7f7c31507493fb61c183a29fd70d6c051811b03653fa606c82b69fcf1d1c3724fe580620222393c7270f793f8e05c81be9fc300ec0fc4fdf8a8a07ea7eec1fb03f2147400482189fb701a41e34fd98a7a3e02700c17f087a00a470083ae9faf15147eac03103f93dfe02280708def05ec7bf86f700f138160158f8b1c0a12226e7c0611b9d3f4e2b482069fa339d47c04fcf80c63d4a774c0611dd205aa7e6c01d1cea3eba7e5c4f303a13f262ae8f589f8f01d4365878b1d293f160328f109e4f11047934fc3803e3aaa7e0c55107d51e9e03187a69f7f15742c34fbd806a1eb40a34fbb8aba011473c4fb98e5e0822757c01b1d5d3ede01b81fc9f3b15447ce4f9780763e5a784c53d1e113ed627981d29f67019c10d4fb18076153c17c81fe9f5f14c47c043bf8aa200fc1df4fad9e5a01e27d5c55b003a3ea62988f9a8b3b16741384fa7803e01da796c6cb1e593e9629885570daa3e023c6c78d1f47006402280749f4303fc17881449f3f091c7064f9d807e0ef27cdc78d00e93e66365878b1c7d115e01e845687d700e41f54eb78ac63ada7cbc2550a8a3e5617881fe9f2701ac7154f8b85ba3e2a7c8c3d71f1f14f41d64f8d8ade3a827c5c53b03c5167e1e8859e9f1301d47c3ce77040d3e1602e80889f070f6c4ad4dff9bfe0eb27c0c02304fa07827bfc02905b6078a761c47b1d851d4e3ac87529efb153c0ff4e359c6a16227b4c02b1ed2078a7bdc2c51ce216227bcc4ad09093dde28e83c89eeb0db46f64f73817a0fd20aac155020d3dc678885ec9edf08ac15089409edb016c0c580889ed715140fe4f699c5e1e1474a4f67805614f475782db0e7a1ae40f14f658daa39027b1c55103fd3d861b4839d067a0a523a0c55103f91ac635887409ebf00c40fc4f5d825a0dbc7adc4d507353d6629885869e1300ac1d781e3085a3c221fdc55d0462081a1fac3f509620fea7abc01302cd3d562dc85ec9ea70abc7a8c57704393a3e07f8f171d1d1e9e15787a6889b36d43db4449889a112279ec52f1e793bfe02a8efe9e9f13fc38d876e9e9b09bc2934f4b870a0e8a3c9c535011a009414080a70f260eb27a4c4590289162e115858a9e8f0f647324f458a563afa7a1c6e11b713d0619a81be9e7f14ac2c04f3d8e761eda79dc7850b013ce61c183a08b17162c3e14f3782f211b441c4f359c1e3cce3c285889e630e34797c4f503a53cb63c585888b171cbc2c54f2b8252041a794c52d0b0d1ede01287b69e4f14e41d74f25942e053c48447fb8ff6257c0a788ce9e4707341c482149e430e140e64f1f859e041a782c44114813b3e22d8cef897e0fca3d8c7b119dd3b361dd83b90a9a11722c5c7830b13162c28885888f633b0c3d88d3c88af115c3bc4ec380be0f1a3ccc05f0f313aee27a81d49cdb0f4c04c4df397822f0c2644db59bfa398a69dce630a5e00a43c28e0f075d1f0e02782a10aba081a3dbc3db1cc91ec62008d3a8f5f14b42c547ad815200523d4c6a907491e9e2bb82188f3714bc74a46d78dae001a3ccc56f07951e0602c83c88eff08b4767477d8aba3aea3bac52b1e091dce2ae8e6c8ed7157476147698ce236d23b3c0671c711d960228ecc8e87015c3a143e388220f8a398c4d11be5072e0d381ca836f06940db41b3834a06ca0e4c1a70391071e0d381c68dd31cc437447498eea1dca393c7750e91099639382648d6f1c9c35b47178e4e1c5a366c7270d991c1e3b587068d671dac35946d38ed61b4a3a3c79b0e8d1c763d6871c8e371edc38d432f8f6e0cba3a2c7b70e891c8e3e187228d5f1e6435747638f321ea23a8c7a70ea10b363d882cc8d9f1ec436747198f5e1c62355c7af0d55146e3c0851a8eaf1dfc28d47558efa146a255c76909551d4e3b384aa8e471d8c255471b8eca12aa20fc757083d1c663a9841e8e0f1d5420f432f8e460cba166c71905991abe38d82cc84cb1c1c13240078d5e001a355c6ab000d1ace35980068d6f1adc0034ee183523b82768c0571da13a063378e809d1714dc7454e5d89ce3972013c23b004d37be1c18dee836b19b40da4e2d80d238b2083c1ad020d181e33786068d1319b4344468d8cda1a32347c66d0d1d06e60d481b8837706a40dd41c1835207022cfc6710b3d073e0d581ce83ab06ac0ea41cd8356073278ec3650ced3c6e0338e20849f019c1274e5f8cda397a709c06b1c250fae1f583ba9e33054c00a4f1781a2005214cc52f0e761152149c293066a0a6278ac1090335115601484549d7708ac75d4f1380be3c462ba83c89db3152476c4f0f849a3c3602e8f0b8aee086a784c2d502893c1e02e824d1c41) (ReplayFast.packedGroup 6 0x87c1638235048608fc1d883f9056e005c19b8295086e2e7404783df1f1a3142047c08f177a30d47cf8c50811f0a040d588e30352221c0d185351dba1e540478796886f10dc8508c5c886f158414085970ae210dc5dc8c350a8a14d476e85270f1e17d435644378ae20d14261824f1c4210dc2a285438a4e42043034437897a0f04261848b177a2d445ec83df08e6269a1d8c345098600fc5e483b117710b1e35c821f06920cfc0f282b3096a12f426384c30ed2422c1a28b23058e0ea438a823704662a3453c83b18ae2150c71085270caa181a163cb2314ba0a0419b8349052a422c19f81e5056e2e9400b84c7034606a425a81ab07f229f429a8edd07be1e543cb888711c6023e3698e310e2e0ec4064829b014e0b1c047837906ae139c0e586ed0dc21c6c21b8dd896470d2419f81e5056e2e9407285ed1c562e541ff8b908d93110417089868d730d240f2829b21160cdc14a86c9002e1ae47cd8a5d006600c45608ad5156614d45914f9b85020b1438887911c5e3b7474587158e2a00fc0198a6c8e2b29f40188bbc8d73131c25a8ad915260a0401983f90d72318a364c349067e079415982b70536422c00b86c915aa1c5429b8b2383c21be438982c48d930d2419f81e505660adc8458337052a131c0d684b5035e38dc1fc803b035e06b471b829b002e2c8c3648f9a9d5f3a9c5af46c9835e06b471b80750d8e1b247078713058a0a045608aa70a6a3abc7938acd15ba42143298ad09f370a6c56c8c6305020f7c49c824b1ef632c2591c1af035a38dc02590a51f362c8c63f50a596462b127cdc281058a1c443c88edd18a22c8e2be8ea08e2b005c26384bd096a130c56a8ab317a23e6c16287110e2a1e443658edd177a00f459190a900e2012c85250a9835a06ac0b6816f179b05845a841e5979a07945be50a789be4192852cea11be53e6e2aa857d0ae22f045e4804b0a563e6a4bbce8d00e907960f28bcd12ee087c8498235046e08642b88a8c92ef25dc5e68ba515aa3a2c37c8713214606bc0d580df15d525de0f2908b179a2e9456a80171566297429b823503c21bd43978977156e012475b4977956614dc00b823503c238bc3c28ef915a215c410e41e5955e12d4263908b00660fe419b8349052a2f345d2859715aa07944bb85371d161be43af87131dba16b484a90a301ca2bfa851c2a5058925de0198bbd0d730f7c042893883cb00cc10f81e5177a0f7c4bb82a3214a2eca0f2c21f006608dc11081e507be317469d8be683cb088429b821f005e165c00b81a9110e16b43cb86b9010642940f2880b02222c9a7bfc3df12712f365e68ba49a7715c410c4bcd896a131c0d781ad1c6e0fe4845803b0062005c19b8349052a3dfc8518ac114ba2a9c29a8bcd156e08642aa857115a2090c69d4bcd84522f32851c1af03560a0485183df12ee429406f909ea14b25dc25e833f043215ec34885c51351428e1408a7d21462f9c10c857118ba090c49b50a3854608a44974f7f807600c40d781ad1c6e005c10f8f7f0502428453e8b2f21462f9c37fc2a30ac6012416286ff040d428e10f81af035a38dc123824b186a31740bd85570eea3a3403c50a187be14d4844cedd0f2a38c41d64f7f843e00ec01881af035a38dc00b8ac114ba2a9c29a8bcd156e092c56885571a752f360d781ab0546158c02482070e021c0c70786cb1d5e2b3406f8aa3080e3dfc562816f1c5a2aaa56acbcd21122b525e6c27d05022f3284fd09f054a0a845fe509f898e12f425a84c315e60a8c58a509d835e06ac06f509b97ce0a8457f4f89835e06ac06f829b1f11426673b8074a12f0de41ca5095a12a0f741ec8ac0a12b2b241ef8c54a127424c110823514e1424e5d9822914d94246848823704562eca848cbc904422fda847c04b0ab642362978f9a9ecb08dc7b2508b835a06bc00a508984fe2aca842c1ad035e42141218a5d210f00c400a5085835e06b42ab8d3b0029420e3c5801f00961b2c03a4d3b835e06b471b8ac1006200ec52e8aa71a761614220878b15ba1b2c2a7807902f62afc1239080838f053c0e346b188d21ac4764508185e607ea83fc0a3036d41f609a8317033941ee2d785b50a4d3f9e20880a3036e3f9c1f250798a92151c22c50778d3637ac33c409189a6025c04884c9067206fa83ac15d02be0052839c4dd034a1c6a838c26d056d41be26c84dd147d41b62798159039d41ae279815903a11c2e1bf85c50e1541a67058500a0cf12fc25c8484a0cb072c831c6eb09fd418626e84df1235417604d80c901dd1ed6307867b0f6a417282fc49d0a19417620e84910889416e04380f2a0b30e2c15cc63309e21a3215ac2b9067a0ad282bc12f1dc1412e1b7904aa0ab3ff472c468f8b9e0e2c3475053817606ea828c36706260e82827c063042940f681e87b8a09b0e042748682a09704b40dc50498a9607f2804c1092011411e1c18dc09c4b019c70f470d81923892154c70d0551411618a83a0a087152c0fd470d8de61c32703c0bb1c0d41062a78666a07f021c190859304c10f961e683e48d3f133c276c69f09da1064285503d8eb2111281dc5b70b6316c42935039810603ca81bc37b0d0140d618483929fdf1a9c7f7503386be183c33b503186e202e40dc811f025601f40438e7f202940be1e084809e2b052c78a502b816a40aa816c4a50a19))) (q (ReplayFast.packedGroup 6 0x1b3400a81ed00f200ec4fa811116651be6534808f170a0bd40f4878d0486131c0d681a9096a130c0d786f9191e1c445e28e37002a31641f9803b0f6e0f6c22d8b3b0e7a22d452081130d9a01e2388c2431f9a3e940248045194a2fcc1d88b0a8df3023c5c282f514d21e3437c8b7d03d2023c5c28a6905ea1e343ca86f9048606b40d78e37002a00ec3888c63165e38fc00c87850f16383c365807900e205b40b187968e23006412187110f0a1e2c70786cb126a1edc03c807102da058c5b347119df6398c2aa85590e2233023cac2431e5a1e5249ac1ad035e38dc00a803b166e1edc5974797835a06bc5a88b671c6e1edc5af4795803201e47d1807502da0124023816316aa0ec457246f9848609f47d78fcd0df21bec02280470e261b2c1628079053605b40b1909d15c91e361218acd0f1a1e54559801d0f2e1b2c3c582430b111e5e03c807502da011c3cb479584861e340d681af0a9638dc00a8ac1002e00ec553879500f201c40b6879782c62aaa3cac6c70d96383c3c58f271df6398c56e8ad90ab215742cc8ae1156e180473d478d835a06bc56287950ab6012c71b8ac1003e42320f4ca6903d2023c2ed8b850486131c25e84b509861e343ca87971be63e9463f47978032090c025879300ea3e645e8479595662b143c9c04b1f551e3604785db170a090c0d681af1c6e1e345608ad9158a007c77d804b12ed1e360d781ad1c6e090c3c98c6318fe156c3c64793835e06b471b82430aae2e343c6c0191cc61e2c365876980ea012c5c841e9970a29a4121857f011e176c5c285a103560d240d4833f035e106420b83c9211615f415980df213e22444a089d5139e09740f681e9136a25d41ae8fe68e2f2a0454983ff15091c5602b877c8e2311e41e546d3846e3eba17acb85035a06bc17a86d314ba29f471b8a6d046e3ebc7178785035e06b471b8a6d0e0308dc2c446d3970a090c3698ac10b12006412187850f1638bc3658faf00f201d45de81810096012461a8c511f3e2f9a369cb85048606b40d481af1c6e1b4c5598531003a16243c2878b1c5e1b2c0f1807905aa05b40bb817d15562a9c37ac03d1d2d1b4e36981af035a38dc1218f2d035a06ac03c816d02ee2f32369c2431c6a3eba17ac2f517091b4602583c285eb1b4c1218f2d0da6090c3688f350486007c29783a908aa0ebc244842d171201e403a816d05ea01240d48c011d822c9a17ac07902ee05b40d681af0dea091c17a804100290bd60d481ab05e91bd60d481ab00f201d40b6817700961bd417ace2502860bd45bb46f59c1a2cca369c6d10a5e297453c80250da6087c11b822b14da29c437a84550912298c7d88a968deb388454d85590e751b4e36985550ab2157454d8a711c420874123829b14da09f47bd46d3804a14bc0d681a90b0e39343c28a631c1e38bc1d784891fb210b454b8a6d05ea00ec0a346d184823ccc12081ad035e383c71784550b121e2c36586d114ba298c7ec8a6d00760052368c18100f11b262cc8e7a8beb08945db4163835a06ac23d81628a8715642c3444f83e20a3a1f4c54907d20eea03bc04b0472060403b44378cfa29120d1c5230b75029e2f2808f970a023c5d04071808e05bc038408f866e0d2414a908b011e029c53481a300662e34019828107be12d426383f9133d068e00b84c7096a29740198031005e0fe45608ad51566068c56884370bbe42543298aa7158212d42618acd08b610f44d24437954e2acc5608337096a0d142618add0606118436441a38a6a08dc7208e2f0f0a3c4474a8ac4814f2abc047908b002e029c21b804b0346113c587909d055e2fdc11485691f11113e025852b04863f1a0d1c04b0502005c046844f0346317401f803d17922cfc11a8e8b0dea1be437d86ab0da21b2c052810b00e1113e29582430ab61e3221bc0171e220a0463c8243086e1c0438882c50536427458187c31ea22faa21bc52b098e06b425e84b5098606bc7078e2f1d1637cc71b8c5104b30f7c1d641e598ba2f9c12180490aba3e22053c08f2116005c0f28537046a0964053804b1fa1029e053806f01da3f1464185dd0ce6322a12cc5df011d029e11a85371f021be43688281002e096405380031fa109662fa803d07ba0f5c11a85371f021bec3658e43089e177c59b8c8f02fa01e20f2c08f0502422c00b833706920a5426381ad096a06bc0f28437043e096471b803b03da09541fc8543133e0f7c61a8be7165e05ec02480710d8a1cbc2b3863b18d1150e25a84c707f206a426184610bea261444389a50c1e046c5a3425980de096432a854317a91ae639a8074886f0794140806f011e0cdc1a48295098e12d421b90930bbe0fdc69e83dd1271150e33985dd17b910de140808f21160cdc1a48295098e06b425a84c3035e38dc01d85451fbe0fe421b85432102118435c822917ce2c9c60083df0882269235cc9390beb177c84a454385022f8c61a82291efd10de1408337067e0d14183823f05fe24e432683df073e31b41c7893483cb023c0f283b1835e06ac163c2af01bd0796047806f0bbe03b20d1c3df0f25023e19b8349052a131c25e833f096a0d14261876903ca0acc35c821f058e08d4121823f0762023c5e88cb1034631121d8c34509862acc5688abf034715142b88e210a85023e25a84c7211612f4261876906920cfc0f282b30d72) (q (ReplayFast.packedGroup 6 0x8fc1148c4b180a07942b8853a868b0d1419f84bd0ad61a440b08a690ae209442b58aa70cb62acc33e8a1a868b088c10f8239011e00247b5853f03fe0d14261850705e611ca29dc349067e018c15b82168a0f087c29f82230472023c00481ff02c229a41a4833f068a130c1288063042e0adc2cc85270c2a181a128c50704a22f7a283c229045a3032239c6070b6108e601b85f484470584111823914ea29b41198a79049e05841198a790cb62a7c53384bd067e12d4261865f0c9212145448a9b0d1a11b42f285d7150a141c54984f90cfa294a11cc161044612f42618239176e1c441278b510cb6197c3248485178a2f642368bc517ba12f425a85e51a7a141c27c8a4a8473087c11c8235181a18a429d865b08e514ee1a4833f1e06406471044738c5230c4612824f16b215c429f8345098630b47c986550abe19f460a8c290c0e11cc2fb853b0b2918a62b889d48b2b18a42ca85268447424c5ef8bb7044629d23c6ca7115091ad635a8eec8beb152c14681fc857724d453184071931058615d8b8100ba05845c28b370f6d0aee0b08b89044e2e120b0c21f097a130c0b0816d032206540c588b50576388454684851c2a2d345c88b99163e2e345d580550f190aee0b0818b032a12f426182bb0bea29743cc45f5916a2cdc2fa42bb916a0aec3c0c0e1011d0aee0b08781031612f42618195057522d60b0818b032a016402e805f0f0212f426182bb89060d2419f81e50c920aec5b688b516162c0c6438c7f18ea0a9c23689c096170cfc25e8691174a101c585846b138217145134b6d95ca2dcc5b141619812058402c805d00be016c5aa8b5915ca2d8c1158b6c82c330240d681ab02c22d325b6cb6d03ca2dce2038b729813302462cc009005a023a628c05918b130266288c09043e02240a584bd0986016402e805f0bea0794324848b0f6231641108bef14c62bca62ccc1914c62bda2fad091183e17d45ef4c519812087c2a581fd051a0d2419b8fe49813039c047805d0bca1e025f1ce7704052f560d681af00d600525e6c53d00562ee673a81e0975f09140ba807896ef088c2ae8fa896cf13a40e54b4780ca427259fc52b0462161259dc06301bd2c8e8468c5495ab306464c8eb717dd2b061b28678956730c41148c08954f30941148bfc952f37241ca4a819282033c4674a71926a298e201840118fd24d626384bd096a130c5838b1507fe2c0a3c0cb85173a08ac5c046d78dae2f7c1218bf68daf08a41188c1e84a308fc5f141e58ad6275208ec2a31dd63ada053c6d70239023e3c0808f066e0d240f2908b00620a3c2ed80a7043e2e1419f8aaf174a298c15982511269298e0188b7d04fa039457582a5150124d65ce8aaf16fa3e945d2479797a2101c57740a7814e0cdc1a481e5211600c41478b850f2e2abc13e89368f2f00c45be40a783ca422c01880a7170a08dc5be40a7973a029c3c0c1e5035a06bc3c0808500291e063cb87810f4e03ba3c0c1e50f2e2a340d681a90f0229c410f824d049224d45598ad115b22b0455f802b0a623bec3c28e0f1c5e0ebc0f18027085a0b54553802f028d24d65c281e50f2e2a343c08a71043e092454b8e2314c62b5449a4a63898e2e140f28797096a2a341f9878114e20cdc1a48249051e087c54b8e2314c52a5e5648c551932324c69e8fd90aae14bc36a4a71972a07940d681af210e2e140f28797152e2a341a48337051e388c26384b507e6298e5388a6307b6267a531ca6318a12a5e59b8b23152d2cde018908a96472c8c706893496470f045388ad584fa0ffc5e84a97959209f469e478186920cfc3cb857103ca094410c82b70f0229f65ca8b9107fe2e923dac1150f6924e65d7838f17111ede5be823317111e5e3db87970f6e24e47e28b90926b131c25e84b509862b1413e8df28f6f29f45ca81e5170a023c54b8935213e175c5518ad50da61bec7188a8d0f6e426a56acb0f05422fda551cbb305422bba49ac1e5151a24d2540c085125d24d65c28a97067e0d241588939066e29f414781e5098e06b425a81af07e600545409091098e12f425a84c31c5624d41108df2952f0cfc1a482b114fa07945c28ab715462acc11082a121162a060428940927324e45ca840115d524e653e8b9503ca2e1404784c7096a2a043cb8939151a0fcc848908b010a3e0c5c64a8d835a06bc01980148f2f0d2419f879695030f0455b8ab315022b442eb8a70950308842b48057035e06ac7e487830e5e3b2c1034a7d835e06b484381e494e32b141ff8ad8936b0ffc4da4a6387fe318a0f2c1e501e52976324848493ab14fc1a284c30b32149c32a86490c0d26d62eb8ad8930b01d473b8eb69273175c047493597de2f9c5d983db04fa267a0f2c1e5014e2e7245acbfd17d6101c5794797856642723cac019003e2b023c6c43d0d611c4611a823f17711be639f84650da10bd61a4833f035e06ac06f8e1b1d4107a62038afe83cb2e14534824305ea023c0d781ab03d21e3400c86f903ca1c442ad804b0f2634f41ff840117a22bbc7c480df055e2eca388c243098e12f425a84c31be63f347d28049008a31fc5f58f5316050b1e62887931779079600c82430afe131c0d684b5035e06ac71b83f30e22314462a83ff0802318c57f82c703c91c4600c8711211e31c2388c1ad035206bc3db83db089a1cf44ad88b50ab6) (ReplayFast.packedGroup 6 0x1c42f281e91722058c0d781ad002a088c0388ba11db6058c5ea8b8502c206a40d7804300d201942eb909f023a08e41468255018e0f5c128801f00ea1b1c3628e0f0e5e0eb456a8511040e2bcc2018bfc84a32d7c5f38c63186a158c3bf411d84a2047462a8ad5003e4262128c1a9035e2f44631801d179a01d413986c7018e383c7c8411d835206bc08e8273018e0f5c1288eb70e061b2c03a8403003e2bfa128cbb317ce007435c8f8e823b04745d98bcd17cd088e0b08163170a07a40478223008631c45ea80650689088e047806f044601940764223811e010c0f48b8500e205845d08ac5003201d4362872f0bae010c63f8eb717d6018c53841e982c601c45d081e90032088c12889b5159109460f4801d16fa2e840b181e9003e06a40d7828d0e86031a111c01d003e06a40d783e90f2a2ef41f6822283d3012c0b18161174206a40d782f504a20aec1f483ed01c6031c139828d0f2e2f340f442bb84a20f045c2816302c20b1c15d81ad035e18a2163c04b00ea1b1439782c685eb012c0b080750d8a1cbc0478b8500e201bc5d085d707620bd407643b19742179403842f580c60b1e5d28eb7170107a60f48c6282c72e84038816304a2179453e425180e2175c5d041e582fa38a20b1c0091c5601c65ce81e500de2e840d481af058e058c0388017003e007400d8bd50dae1bdc06383eb0e2101c60b182c703ca2e8417a83b100e209445d08bd50072176c62a407183ca0b1c17a816108e62f5401c8035006e01c2239c1e5058e058c17a83b102c22e840d681af08e638dc1f58d3d193230645f785310b1511ce5f384c7009211cc03a43eb8a920faa239cc11213e11ca1d8cba102c20024021806b00ca12d41f4807517ce3eec57f42f582c60b1c0f28161174206a40d783a907620bd4004804300ca12d41f685db018e09cc1468075179a2edc5518472896b306425a8bee85eb0ec40b18ba105ea09462ed8bef009209440b0855d0a763e2425acb0721321d92128c25117410bd61d8852f0752058c16381e500de05841a4833f056612d45ef8c25211600dc12e82f50a0e250225ac4c7213e12d4022807508e71b14365872f0f160fec23944b595e612d42c5c0490ef9131e06484b501c6155c5f7804916450ec60b082c717aa079401a80370a5e1804035816300de131c1d8853b01e1131e1a4833f098e0adc70944c781923bec25ac4c7097a12d42618b1501c632620b1c1e502c2162c2d88009007200d401b81630df60ec4038852f0b12180600481ab0f0a1e2c7078e2f0d960ebc03a8079008e05b43008ea71635180630090a880e306ac5de8b2f0a62318c2ab85850f161b2c03c807102da3aba37dc40f00de03c2300c11503c5058e0f285b1006a00242c582c702c2180403a80790092011c0b68b2716aa058c0be8bf28c0307942d88037006a00e42c582c702c21b2c3c586fb0c0201245bb46018d961e2c3638e0f02c22e845f38473164e16642ba8f271cc630042ac8547180a180429346fb977a2ecc2fac52f1f7d16c62c582c703ca05845d081ad035e2f542fa83d707de1bec3b480750d8e1b14707872f0e2a39945f38765002a01942d84769835a06bc02180148df707942c585f5058e2f540b0876917420fbc1eb81610d8e1b2c707878b1cca3f245f345f5858e2f542c581e502c206a40d780c704e617d472086fb0d961da603a8049170117d65d081af0352031c1468bd502c22edc5d980490aba01d436286cb0e5e1e2c3b283fb1cc61da22c5c2c703ca01bc0b08ba1035206bc00b801f003a006c2fa8bd50dee0fbc0638273051a2ecc2c58f7b0ed316c414d8b468def2ef4597854b04720a3410082f104bd0b1e0f28ba1058e005c00f801d0dee1d0e1f78b8c8def06a40d780c7051a3b645de42c7858e058437b86c70ed11bde0b08ba1098e06a425e84b5098606bc7078e2f0dee2e3473283d7018e09cc1468e410e8637ca37bced917410b1e01b8035007205840d582c70d8e01d403c804b008e05b47538b62858f05841638e0f02c214bc3a18b3317821bdc79384551872320c32b8c748e870584847471587ae0fbc7328c108beb06a40d785f48e230a3469e46d787da0fbc62a462980c600522d8c1a9035e2bfc2d88aee8beb005c00f801d18222edc2d8c3ef04470a3406341e582c22e8404780090086088c0f280630b6217d455b8beb17fa00641ff807517de1b2c3c583e908e517d60b0808f03ca018c2d882230c520184021855d0dae006455d8ac5155617d456c87150efe14b455f863f15b91b5e047804302c2157473c80748c53023c0218c1f15a22fdc6588019130917d65558ab70e862b822d8cba10bb601bc079459587ae399229dc5db1741141e1538af688e72fdc5fe8efb17cd0d165838bef068a0a845f143459f462aba111c08f00ca079603780e882c32e8410f81e502c21b5c1118239011e01ac10f81e502c2088c11c808f0dae018c1a28243161e31e420384011962176c649434583ca058436b821f044608e40478063182a2bdc2038401184a09462ed8c188447088c60f823d176d088e1218235179105860b08a6883cb175c0b08a6903ca088c612823f1889088e0b0821f044608e453481e5011e0944035847300c6101c1a24473982a08fc61c434595f608fc57b41e58c92088c10f8239011e05845348345185a)))) (q (q (ReplayFast.packedGroup 6 0x323e6e387c1039211b43404c8b8dc2372c6ec82df1e392a8e2b88aa2990f0d7408d8dd899070d943708dcb19051c361c0870c99071e5c6fa867898ff1b846ec4c79807e3d8a171c6e30e3a0b8a63ac6190a4d2ef61b28bbd0f2d00de01b8f7c98e300ec730414180120502636ce61181131a617f803b05f9318e274838103912d9e1c08b6698bb0ed409e8e1698b313441fc84bf08c13156604803105f5314625b81d498972a643398a90816309b40588e6c988b1d041fa4c398b7a032415a4c3583ee0c0259bcb370d0530c6826838109d23fe2604c2fb181207f2616c20f056930a620785ec984b1e8403382b0983f13445fb4a9f8cde2a7a60cc035006e0c023d0c2b71e160ac22cec4d10f41025604a859c8dcf1b9c60ac355072d304636e818282771874269813a981b30247db82fa98130bec2a782fe980b0d643b0872b1b9619da09dc13b17ed300612d826100ba08725a8c13116a12ff61bd8697072d2fde24c8dcc97e713cc0ea4bef870e1a8c8284beb9bae0e5a5f3c4d107e12f8e36087c897bf164c2f94bdd870a37025dec6e91779167e2e3859e97b31304259845a97432e846668d49046235b25eacde907292f461ab8bcd822637625e4c05900ba0ac2213c4270c5e18545624b27870213a4593904c978b339411b8cd69783127c2434b1586ca2c525dec7bf0cf52ede0e8806103a52ece1b68137017e06e25d5cba514f609045474ba594ee303c1228c20885710ac2644ba1974208bc1168cd29743353c1228cc885db0bb41a74b81893e2e025cec10903392e6602d8166972b07cc1f6439d870a0e725c8c2b71e1a0ac25c6c05d04352e26130825b00ba3a12529c5b714a5070626981c0970b0f7433c4b819e06384c10a8067090d2df6268902296ef0d6433b4b738c461c0a2cfc5af0b3d2db63a0830096c7187409a830096bf079c1494b598c3607bc1804b558b720a4a17ace5f0b8e0bd25a8c1ed06012d362de862315092d1e2728ff6967f00e422d4b3794fa1f2a599ce0d090d2cbe2c985f0964f37140e44b238b2617aa58fc2670716173c1d88aa70af637e2386d04d0e1a2d9a58dcdf70f2d2c566e586e10f2e19e404d85a11ee92c3e2569028961716f42f64b0782ae3c62581c38d01923cba57fc61b06012bee30487c295ef054c80b4af39b9619e2577c1ad059e376a06ec36515de376206dc0dd01b5075e0eb82fa95df37dc78e4aeb8bee1ad210cc06704312b96092813700292b866f4839695bb41d40e84ad98ec21ca456acdc71cb92b4604d8796959f0d0c19a82fc81b7036c00a4acd82420052564c1d11bc6059a562c2d10c0d1ad635a8028957f006c0bd82451d552aee17e82ff007607f255bc2d10c2a393a559c6331c892abe16780149557186c33142a99cba0df41544aa785660adc551c06304352a7e168834e852f0a5c1814a9b83e60a4a549c05d04292a360f8829295131e743084a8589ea0e3434841c182760702540c26b0b3d29f6361839494f3182422f45d18ba2167a53ac5cf0bd51da61b7876894e304d422f4a6d861e0e6214bc343052d29a6305877a94cf147431b4a638ae618da52ec36f0735294e1b681f304ce0a42525c5c90b9a149a4eac6b9206126d62ae8b3e812306a4048498586b241da49cc3611fcd14f629e8f68926b002c6e944bd89b212f23dac52d0a85138e1af87b487cb10441f241c789c6071a45ac35d1bf51f0e1b6900e8f6f08dc7d24793847a1e4a3ccc36120fd1c0e27487028f2f0d940db479580563e3a3c6c0571fa51e062a79080805300a4793477f86e23f8a3b4c4d31fe11d9611587c28e87015475642518a9609423a0c03f0e811c5e12b8fd68e2b00fc74944858702371c3e084848e230e14835448589d21c0c0e48623029612122e9c38b0ba6083c6fc470387021a0237dc3650dc2372c6ec90091e391bde08986d786ca37620d9c3f107ea12fc04d8461021206ca362c69909ba13fa35cc0b920951a3635181b48c5302ec82b460189b213fa2d8c5cf0a771a7472f4511959e2b34264450786de06f2053c08d0042029a273c4e3029e0722263c4ff0987392434044bd891e378225ac4f5071a1a32255c3cd095511ce30e901c87f70d0c19981e705210fb61b68ff305f90fae1b6831903ce3fcc80743e989aa06fa1d8c38b0b9e1a2a1a2c4e70d1a1a241ba85bd0de2072a19fc6311dad0bd61c684f51cbe1a342e58ed6858f079c13042bb871a3aea146c5c513a5094601b828d0401088e00f852f1d56156c2978e95003e1e143c18e0f0e7e0ebc24886d083d33a440e841af80920fea0b0c52f0e763b4a08ece0f1c5e3c22047c05b01fe061c0b3407180e229a404780590f01023e62c808f02c206b40d78015069212f419f84c30356017c02e805b00fe01f4158848312821fec5ac8b5505422b92047c1e9011e017c62c908a811f01c4534808f023a2e445ca84010f022baa08ec05915d6058419f805d0692016415881ab00fe2a02047c11d06920cfc073808f00ba0164158825104462e12128c05915d5088e02e8b8100fe3dba08ec11d173907a60388a6882c700ac29e81e0823b2e842eb85e500e204740478717005a422a08ecba10bae17942f1807102c2047402e80630f19047608e8c5114e904761a4833f05661c5c02c909f066e0cfc03f83a30cbe24e449f40719742) (q (ReplayFast.packedGroup 6 0x19b414e85130ace14642bc847f0c6d146639f821f0e5e3adc103829b0cde19b428c86370ae62e9a28cc6710cda11941e185188acf087c831872f0ace2eb2289c249170511ee12480310ce219bc25984c1207a149c5f4854f03de300c0148b29011e061c07f847b1e910a7614e8e470a2514668288c808a270924289429d84920a74289cb9300ae2e0a272cbf100ae31ca206c2531d86095c338866f0aea4104293429d868209248318b870e5e19c41a5866d053a0ac44dd840d0eca0a8c14f8b16881b19c43368af5054a0a7c5ff429d8492087c831872f053a08145c1429d84922e1c338866d05360a7460382a319860a7e2ba85d4853b09245c1821f04ae094c8318b87053a0a7c1518ec301920f042c487850f2201ec3368fc51436295c33486670d2618247ed84e5066e11943e287c70c56372c35f85190a2617fc206832f079a0d8c2d68674a0cb061c744506384ae087c3c18589173d41462b985d4a07b19c433785510a4d38fe299843b07b20eaa3d7c29b0ba917d63d78be50bea30da3d7c6710cde1ebc29385550aea398c71f8c649e5332ec77d8c608f5f152c2a78f290aba1ebc6014f298eea3ca465e50318ab615745f6502997ea30743b28b0ca04714bc2968c66a03b08ac02b8e6ea033013c11582a11cdd405e75f8efea02b1a6481b50138d4e0c5479c500f86d606e2804c56b0aee0972677c4d119de1182737c55d1cdd400e20b85b90bdd3fe6395872d1fef1b846e587491feb052478e4ff3803e14d41d7403785e600da231c05b005e118a7f8c0bb07e905de0bb846b092d39f6024822900e915a62b48e7c9fcf0f7c01290889fcb2b846dc4fe3942e18cc50d4fd9891e180276bced7206d3f5e25f84b108b13f5627c8d3c898713742614fd389a211620a0c01102813f461c28adc852f0db40f382969f9b13ec7048f1c9f931b5c73981c89f8f22d473984e69f7713741ac837b0a021db43b787770f82372c36190370cee0e543118609060e199a69dc38b0d152d46819860f20792d1e0318d3a95ef0dfc26349358f4a18aa03bc01d00ed17460d48934862f0c5c5a8412382462bda1a4c26f0ba10cde1bf8b4680e30d2403885a1066e0a52747c371202901860308e8e97ab28ac24a883c972b0d5c5ea45418a822e52725c4dd1c9613fa7dbc493092a291a7d7c37b06ee270a7d5c45705f53ea61b186769f4b0d840db4fa397c636e2441ce5911052bce1ac8af296c70c6c5b1400f801e00240634f9f8f3226325eacbd5036d05560908154925b137426f84d912593e6e2288be69bef37dc72c4f9986f2139a37dc6e10f2e026c1b6829506861bea7c9c2c10ec1370e37d87970686370a733c3791ccd36b63b785009b5315f42934cdf85a2373266dccdf1b5a336c1228da89f232574247895e9f1f186c7c743b980720ee27c7c1f30aa53e3626e8e569e6b3cd42304f898a3a0f2a7c1c4bf096211727c0c3611bb13b5e76b87c88987130c2804f7f825a06827bec23117c12eae1bd875c974b2eac5d24f2b801a0b3c0948c0883830dbc0e04d47884a3caa665cccb1aba08c46a3461785a2185a5d5cbab047e090c6204f6f81363dae1ab81b697fb0d645fe4f698a9616ea7b1cf9d07e936ce0a5848682ab10a40aa4ce18afa41ea66fccdf047e09046704cdf99be090c6d94f578a82151417e4a37892a277201fc03f1082124c51b403f892a123c4214039807e00e2263c4dd098d3d4e1b78aaf15ca0bfa7a8c359212d3d2e0a58eec83d315ec78081e89e6b38cc1804f33922a3cbe46f879910cd3cb605b80149e570b3c795493f86fa24fa793c54b1fa905561678154834714740d14f1986860cd462a46178c2e3a02566c74108b60be422c469186621a4201ac03515993c4637087989e1b0db47fa4f0b8a920eda784c02f159a0222781c02f06051bae37581c89ddb137c83181c880730db401c803d052d3bae1a1833506053b761b781a91db72abc1a74ed78e921402765c06100b206725f5c35917d62dda1f4c0bb07d13b0626f83791d77140437581ca9d5f2a5c0e54ead86fa429a753c4af020d3a6e74d88c7057e231274dc2c105862362749c4df06f24192748c00f1ead31d6269877e8c27184c63a4e798f3237a460a4e77810e03c273ac2950076404a722c74120863a6c1fa4e43894604cc0d04ddb86ca1b846e587970cf2026c6ed4df19be219e271bc54b040138d6169834e96b30c645ac4e31817e38a609581b88c0b0e3415c816685a7040c30282d28183135409580c09c4b18748014add89e62b720a2c0110289388e0ec8d369c3700ec14740c1818206ea70ac3590cf1180e2bc86028a3f147428f435b84c60d6c1974dfb86d63d2a33dc35f0cf537e628e854b1801378e1908de18b26097a652c6331949376e2d0829285c70d7408882e31169374e349900c966f0dec59b4dcd8c86193c303461988b6117430c83ba9b8333043414d4988be135a386cdc70f821c32172c60f022a0b92608cdd91e3a04246084ce5990e37dc8194cc186ca330266bc30b17aa22d2660c7c50f9632c61568a7c8a3f147c2ea4ca589323aca64cc7b30dbe0d746ec82d91e39322e1c283690745060e0a781828adf15bc293428586b60a12608c60917ed0cb660886e2855b0d946454095855a0252142c6df0dca1c84384832d05ae0a12649c6131d01) (ReplayFast.packedGroup 6 0x2ec45c5801b0df2080c0c68ba1071e29da37cc4bb068207445a78b8704821fea0bac55b0cda01bc5d2858712c6255c3c287830f161a5c707873f0d9631bc52d8175189d11de0c7840d08ee328465a863d196d11de0a2818f0df21d4c5d441758ab6007c76a81750da20eb420e84e1079a11da3a9c18f0ea51dd639786710cde19b44b185270af615cc5f48c650b8a1e323a9c63d17591be600d8339068230fc6558ca90c7232b460e839f04820e3a2bcc241170d05160c78bad0c96063c2068ca11956156c31f8ca918b632842bc8145167a2a2c00d84b309823ec4178845919521d4c2ffc95d0c1e25120a2cc5b003612cc2608031074e11646548579167a3b941788191028915e6297879a88f3003400481668757090c609418f8af217fc5c78657081a1dd40c783ab085a11e45d4844116410eae3c8852f081a1dd40c7801b031a195c2b284b309820eac01d84610df2295654c8a650f371cec01446f99daa1e6c37c8732875714bc00d851d0a963ecc0c08a99197a300c76a8dfd1369060629785f70b021e14707847f075606045484791881a1dd40c7801b031a195c2b284b3098232d454785390bee1e44399873f0da211943cd84610076152c65786ad0b2e32cc2f089778ce632e23cdc419094d1e4629c80291daa2d0421684788eeb2e7c2b2852f0b021e0c39f8743169d1dae75f87428bff103465085790bfe2a2c00d894f0ea7090c60e45798af22e6a37ecfe715a515e62bc8659881a2e7a2bcc6fd0a5e15e42b2840d0b021e0c39f87430f222e922bcc52f0aca006c3368e630f0a1e0c39f87430af22d740c68a7b0da2258c3128753189e179c2f08c43188e165c3bd4579803619b44b185651cc61e0c39f87430a5e19643c586cb0af219f45d885651cc61e2c36587830e7e1d0c29786590af21e442f3876b0ee91e4600d818d169d1dd673187850a5e2a44334864f15311dae2b290831cc515e63a985790bc22e9a2bcc01b198a2dec605818d0f4e2a842bc801f00e91d4e00d833906821a4c34b83a112ad1bf6206801b06720d0462f8c370dfa31bc382839f18260e3e1c789568e0b090460946fd881a317c62d85650bce17846308c1318ca14ac3ba87850cd2193c63346698b2e17dc3bd465980ae1daa2ffc03118b614bc2b284b309820e9c22c8ca90b021e143c18e0f0e7e00a43a18b3d16d60bc483245798036012c02a8051161a2984573818d8062063201dc03b1f2915be65f8fb1168910362ef8ba70ade0d0400d840d0bfe15c41a585df05662e1c5c182a30af117fe2a286710cde149a2bccb47128208a45c1456f8bbe2e9c2038aec881b17942b3840d1521159e38b856386960ce42b1440d94fe14d42b3856f153a1904206456f953229fc1e084bb09661304311840d0cb211645458481087611a4523456794fe006c7d8865314ca2a2c32a863b14f62a742348e0087e7006c26284b307e608e41f8456381ce0a5228dc58d0a4d144e00d834b067207e40ff854b052911f600d834b06721d047fd8e3288a7092c5f042a79c1a2fa2105cfb90f0508162a7854b0a3a14bc7508f77008601ac02f8a7315162a4454c8a610aba0a7454a8597054e082c1028a9c841717dc28d8705041510366258aa081eb006c1a584c50672039c0448099052a00540aa81f8809f0b54044816d069613141a384c101ca039c5888ad30132013c00a8f0901ea041c5a080a7031a10f465042098a8a1032102c66f0cda15e41024175808e05d47d3401b84123ad400d4445909216ac404401b80362e4a17cc01f1e8d092e338866f1b51014e6218d97197a16243c2878b1c1e1b2c7698baf1946080c5b8401b80a6006c5354211947e17144e5420388fa14620c0c5a30ef505ee1ff8a950aee19c433684010baa0abc530401b803608241258b9e8037087c2c4820902f640f42bd82110ce219bc2a88e7b043e156c3c1873f0da211943c586cb00360ffc5d3401b809601d400c801b0406052c03c816d02ce060407f8fc11671080e1018ae30e862ab2101c2030e863f0464f42039f822da20c0caa91c722ab20bdc04b0412091c10f817b186e1e6c00f897682f7144c2ad821f0302007c11182f914b2080c0bd844485f314bc00f821f08a60be47558223003e156c0bd8a55088b1e6c3c287831c1e1cfc23f8e650da2107422283cd09c21d4a229c54f0cde1884216879b1bfa11fa0c0c51318ce158c0b6818102f605d462d8b3116c2114c37e4563843e3eb228cc66f0cda15ec31b4513971e087c025801f12ee3bda23cc03b1f4108265c1805314d60824397878308f111fe2978ed4853f19c4336829e88f714bc33782f30a9e188421683af1bfa3efa12ac5851d1a39f2104c255043e1574024820888f3087c2c48254853b19c41a583410cda15d47e282b10ba9095614e8255173d1036338866f0add0a760298de0840b11e431b42038a5e3f0a029c257053a080c0298c7a84070a7412b821f20c61cbc1248bf918421cfc33680570f1a15a475b829b0ace11942928cb280a7095c124829d1842087c831872f17f2014c5b782031966158c15182048407391c20640538ce219b40298ea31d6e155410187af19650a76831872f043e2e1c14e85130eca15747528ae71da208145b282a31f8a2dd214ec21f049216243c28e0f053a15542ae847b20610a768318b870cde))) (q (q (ReplayFast.packedGroup 6 0xc541803103fe0b54012824118760e9c1788c8500e62cd2012c01b0bca31ec60b85db1902000c5418f2704e63bec3c387132146039458240038bca31ec60b824300063bec2ed8c80802f1cd473e40038a5e006c11c8ac7004a1e143c58e0f0d9e1b2c00b83af00f201d4139842d02da000c02380a516ca06c40898c711669013e00d86710cde08240b78c5f195e08e42a58ad30496149c610802517f215542ba8cb30546081c547803100be013c0ff4207845201247c38e7c82df05bc101ceb5053906066da848882df05bc75a8b8702fb08ac5c1416f82de05f200bc01b2092051400b859482fb006c1a5834118c23194609854b04962fa40b4c2b302d105be00d8671098a0d3425d84b302de05f47948efb0472152c56d824b0c0600945ff85f5198611ec3da8cbe82fb14bc77c8c2682df006c33884c5069a12ec259866d02de309c611854b0c0630bc2f38c330cfa258a0b7c7830e5e1e14707801b02de32ec11c854b15b6092c0128bff1d4a2dd47168ca708aa12242b7416f82de05de00d8e0c82df0d2c1a082b300362e0c0b4c2a31281058632b8180828b19c47b440738a5e00a435a8e0f0a2e3cea002c14502ee080c0398005192a058464e8169003608e42a58c1b048609041158a87187a2fc40188f070076144c64f8207167105a60a280050bda01cc0a281770406001464a852f0ab6006c60d8243048208ac5438c3d17e23c1c2bb8c9f1f661dac5b441619836090c1208a87074e30f2002c0730406051400d854502c23ec459c80050ca62f620b0c14500e605842eb8c9b0036101c5848aa300e6051464e81610bae326c60d820302ee0d2c1a084b309822fc415982a3044e30f47cb8b3908c211044e841618a8a01cc1018177028a0f04338866f192e0a6464d85610b2e149c2b68571193e2fc427281611596306c1148a8701c2101c58441618a6a05a4399873f0d5a3b242fb8c910ca63272039c6710cde01cc0b0854504590586101801b02fa0f641ed8161195e08e4569416180e6080c0be83db003608fc0b7823902c105be039820302fa0f6c0b7417d80e6006c0be824f04722b4c200823f1549093e0be807302ee006c1278c2115a6100458887a717f208a40708a8e849f01cc0be816f82ee08fc200855b00362c4c0b78af90aee090c1208a6115fa3c1c7d98b1915ce3d143a1423f82ee006c3d3823f049e2f8412180e114e5093e0bb82310456038453b423f957a08ac55c417d840605f411f8c2082fb05f4101814507e6026c1a58339052a08fc6578281133d05f61018401004a01cc00d854b0bb208fc6108cb902fa2c443d38bf882fb080c0bb814507e6006c259866d098208a41138a8f18820e9c01d817d196a11845a083ad08821cdc52787510d2a104a0b7cb1115f208ac57a4073840605141f9801b0ce20ffc0398cbb0472152c2dd8adb02de32cc11fc55b1e7905be337858d207501ce1ff820302ee14d41ec82f3152a012c00f83ad0e7a383c36687850742309c11f822900e6311c5ff8f97049e2d140b78b74874332cc2ad8f3e85e716841ff81450bda0d2c19c871708022c5c0708294840f0b545754203828a315c103820318be0a662a282598ce219bc116c56b0a4d080e0a28c5702ee006c1ff840118ca2c043d38202840f0ffc63240058cde1884329863b0caa0b546488c9f187a10f400241e58ce219bc28d418f92b610444b0417d8a5e14e465a41778036253a0b4c02504b105862008aa4828b006c336814502c219642ad81691f622e3c7318e4d0f061cbc39f8eff163a05dc5a58f1b1652015c1038569053611942928b450b8a258a0bbc48d078212ec260862308d212044af41698cb2156c0b08145091a006c33784b30cda130422c902302ee319c2c387830e7e3bfc5b08169087e2cc41d08a7f0f461b44635846514ce1dd20b4c48d098212cc22c816882ef19640b081450446123426084b308b2156c0bb843b087a2a645a483a11cc62de43c1873f1dfd05de0a2848d098212cc22c816102d3006c4ae4161828a1234206801b0cde05a40b08c5f151e012c0bb854f1f622f645a0862103ca05f421e82f3033a1ac46208cb7045a3c6c5fc4177881a058462f8169151e051400d8cb508763b4c39987390e7e389c3d18177196e2dbc78d8bf9045230820b0c16902c20eac53f4161881a05142468169003619bc5d281610a9e3ec40c0c2f317b218820b0c40d028a05a42ad8ba50a5e006c0c0854b007629541218161185506060a2840d02d2156c5d281811532090c6154181831e10ec3398161154219140c08a9c831f2a441218c2282d3103400d818f1f620e9c5cf816905322cb41208b2a82d310340c783a702d22e7a14cc40d028a2e7c2ad8298800b05fc23480050d61063e206818f173d0e8601883390966061c73080e7037d063e811855b028a405c0c783a108ef11dc5f2824117c111de117822b181d0e861d08b5704562d6a1d0c03100363db2101cbe90456304a0c7c01b031b0d2c1a0805d01ca1e8454941698e0a30da0a2cb9b0cb205140c7840f003619b40b48505031a190c2bc8c4c831b1a4c4b1896109ba13ec3b687c1202a05d6353895682d305d432c814500360ce41a0866d07422e2c2bc8bb102d2255a0bac14508ee18242068663094a12741a08339028a0e8423b86590a5a063c206801b02ea) (ReplayFast.packedGroup 6 0x77624f8e9e83b718e424041c58712074a0d7cdf70f3106462fc818f8e322a220bbc367202505be3718759088505163b7814482d30e34351816186ce0e8a0a2c4db09fd04be1bd839481eb0d943708dcb170a1e5a052c60902120372045c6e9095501e62d0809b00eb2c6c5604073897e2f9a02ac05d1dc9014e025801d1771013e69f8d5b046a3342022c36b1fd900ee070818b032a01140738eb5007501266888d0f09f2347201dc05d1dca3c1c01684870076013c3d8804912be291c02982371a0a10fc21e8d910ef235ca029ccff087e10f46b087791aa901260248d0d08da35f2027c2391e1e17b2024c46b08d2346a022c0e101ce128c75a803b01ce05b421684a3008a3c1c0c58eb500ba03840278487005a014c6bd8d0d1aae35f4236895f046e086c3d8851d0091014e21680530d6201540288cec80a7100467d404f9a1e35dc6c08d8500aa1ac2022c4a3008a10b40b680e101ce066c78d8eb5009e36046c28cf500a635da027c4a3008a066c78d8eb5085a05b402e80e1005a039c0278073015a00542128e1704363b642bb85ec80e7063c2658509096e1862027c04f00e635ec67c80531b2501ce0398d6919e6014c6b84073848233c46ab8d6300a70144358404f9b12356c1208d6a809307f40ff8d4720550116216816d00ba038401680e7032606440998135015607e402287b108ca34fc69b8d391a82090424b87890b11011602e8133015602b404580e1030e3c8c09a8191025e026c022894510f224dc467895b0f32014c0248d09009e342a029ccf319e2013e16e827f1779012636f81a506ba10b404d81c5009a01246a9828505ba09e45de404983ba076c13f82750e4203f416b86b71ade1cf476c80371acd01160228d5d0476354a022c237046635b201dcd7919ee10046c0403780560eba012c57b0ccd007e77f8b5c80370d946f58ac0800711f4001401797c60cda002cc7b07fe32ca001c0251d6a006c0128209000a000c00b852b003e304c5f4804900761df414d829f18c9007e001801b000a0094104801705f2383c3c289b51705005e62f8c2117f2007c29a83d9002e0eb200dc025041200140278c61195e007c297801b17f6308c014c2310aba095200dc04f0cde19c40128029197615d4293854f197a0014630801f041232bc00d87a7006e2c4c02280750d8e1b2c707878b1da61ed46518d970c96014a014c04f004a0824014404f809e009410480050006103c1f9801b0cde08e42a581452076092c2ba807307b62b4c56d8abd157214bc2c54073804a152c1258209000a317c03c8c1317d201243b9404f8006103c1f9801b12b600de01b8025041200146108c230462152c2294037804a08240028003081e0fcc3378243045232bc5fc81450afa40ea002c003000a0d2c19c80370a8a0824541871700e60a5412c8c8101c2013a039c0050412314c2a28003081e0fcc00d86710cde19b411c85d7158e178c64083db191a149c2b68437191100de01b8024809f100c5824037806e013c03980791746000c00d86710cde08e42a5824b0a4e15542ba8adb184e2ffc115844c80f319c43378c6118ca152c2ba852680e7000c20783f300e631842a581450496304c1398be904560a8c7bd40738006103c1f9807307b6284a039c01b174608e4558404f806e000c20783f3003619c41a5866f068232bc62f82390a962b4c125852718420f6c5fc857519660acc15189ce806f00dc5cf8b8f0036383400183d90a5600c42d0840f07e6006c338866f096613042f685750a4e153c0278be1180601cc5fa84591c7e10ec023873712ca14543af85f30d4e16b41618a3080e7300c02f84b309823b9c59484611e09013e02f855d009e08ac1178c2b181e011c60e806b832a0222023c0471c7d013e2ae85750a5619c433685850f0a383c7a380010f5e39ba01bc0370006006c5478a9514fe14ac0278f3f0f0a383c7a380011c1a29cc53b822b1cde0a6c14f404f951e15742ac8a73153a01ac71040479c1e1e1479f40378b4200a62de8c29000700145cb80030b4200a401b804f18f6317c5478535170e039c37e8046809f08242b38a82806f00a4002803718f615140f240378052013c1048c21006e32cc00d834b068205dc0b48bf8809f0824610822902ee2fe201bc02904122e5c00186710cde15d4293854f0bc225dc65a4029805200dc0028b93008e080c54a40479e262e9a01bc029172e000c00280471902013c01b8c850ce61784646404f800a320400d8339068230ec12285e1182e0e7c1c78c8c808f00a45cb80030a56006c0238e0d17fe15741188049041626d201dc2310075011e338866d0aea175414d8177008e090c7be4047970600ee0248e6e805300a45c34037803619bc2a78fb102c100a65cb80030b42006c01280290062017c072856301ea3e240fe4029972e00942ab80030a56006c0148a7f048616143c1872f054e0a8c0d74029972e00942ab80030a56006c7f38047009e297c01b8a990e76006c0148a650076081424480010efa3834539404f8a563f9c2d0801b04863bec3c28e0f1fe610b40278037175200a4590801b05e217fa027c01b06960ce414a878115be00a455482f11fc1011e2bf8ba5003619b44b1801b004a0d2c1a085bd0b8a3ad41598940804b00145c94003800a006c0278c5318fa152c60b85e518f6)) (q (ReplayFast.packedGroup 6 0xa6029817d000615642c18785005238bc02c8bb48053156402982030f0a1e0c717872f0bce00a4035807b0da6078456d80011d6d01ee0018bd30cd22f5a035c003179e1b4c0738ad680af014c0be8a73153a2a5454c855d0bee160c3c2877b0bce165c5484047970e0154002867d176205f432886450cba014c02387830e5e015c54e8c070eca039458c4057898212ec240817d00ae000c02387850f0638bc0358bc30da6039c563406b8e7e1cbc03580e5205101ae00184690ad22ed407380598da62ae202bc00304ba015c5418a8b08d2257a02acb87000a2ec4001864500aa015c75a805914de2a7454185310ab2194432e8e9515322a2c3c185f708d201ec31540599d6a2e1c5d8800500aa015c322865d00062dfc5d68b93173614c43d18eb90a85015e0018237048629ba02ac24d0319014e00185310a5a2f5a023cfbf0b0e1564603403b849a01aa002c005170d0076369855d0da9001633e8047000a3b645d885d900330f5c5d38b9f0f6e2ac2002c047000a00cc33e84c509660164029801d049a0154044819500760fdc00c405389760d040e9818101c200a44c7401d8cfa011c1eb818106960d04336801d05360acc15885bd01923f14029827f195e31f45fd85312039014e4d18c3111c1007633e8047000a0f5c02c818100ae014c00e8f7102f60a84200897504fe31f20bdc40117d9014e7b8805280af131425980e107ee00a44cf8ba3172e0f74558405380a619b45888af516262c14298827f00ae39bc4d1858911c1016633e800507ae0d2c25d83410cda017402d805903aa0ac4029807f0c31014e11b822117f1007664a8bf10a62406200cc4b309823b32002c047030219f45d880030032012c002801d1a7a2f2c5378bc3048624dc2f6825d08020f64578401d8006014c11b893704ba1c043c28e2f1c820074543817b1505014e6578a8f18f614dc11a8052800b012c0c086710a923b642dd85d9040e001464a4207840e000c337866d046e268c49b907b04ba15541078f5912ea1e142e28e2f0da62b6a103c003051d012e001804b1db21764103828f9a7a2f0c1ff8bd2840f09f45698a5f0f262b1a025c003040e0a3c0258bcf195e1e4c63e404b851e000c13f8bcb1786090c2958e950ab6012c3c183ff0ca6100457883d91f722ed21ecc6710cda15dc15785d4851f000c537827f152100665d8867d0032011a103c489192d006600c85ed1f8a03c2014c003005219645e7402984fe09f456b40198302000c338866f0a923b642dd85d919c20974147802904560062014c003176a2ffc3db8ab88033000c2ae8937005229bc5e98ab50546006410340298a6209f40148a5e851f000c5e58a8f15a632cc5fc846b04fa1bfa0c0c00306960ce41478ed90825011e33e8b9f008e2ec45c785d9174e06041ebc00316fd06062ab852f0ce208dc21b8f5907ae1e14717816304e616ec2a3863b175100a600e8028808f19f45d88003008e060432885528303317c0018bbf046e318413f853718ae12cc26283f106960ce414886710cde267c49b83dd0bda149c8048ac31cf603845f490191601011e25984c507e219f45d88003030214d436385530d620f640238d3d091200ac7b2404787b2000c35a8bd7008e19745e343d980060d2c19c82911796325413f83d9133d1ac6338866f0d611b1e3288bb08d6b14d4015827f1ec906060018bcf195e08dc3288caf000619c43378553197a0604358c5550a4d06060018bcf0056060432e8ca28cfb196c5d8465985022ad2329c00317a609fc65d463b8056383c71780370c1e078a30cc96312821624467460386160f7a2ffc343066a0bea2fac0ad1e59179605987ac8bc702a409f45db807e28e451e84911089175e4d6849510211656665859519a608a46a74595848608ac664458b85860e622c4c3371b8a39722c2c471080a3d3a1f9c37b09ba0fca2bec37b0a9d15c63b6856f8f820cda2b6c6c51ca604ba2b3cf430edd158e06c83891c3115861a98560848b371c3e08db7048a40522b0c30b0729153e2e28e4a8a8b0e247f442a59d263a641528e4a8a7313cc0e2412f86ae04ba292c0b9051d145e34a8e588a2b0e0427345138e1a3742282c3870d15139635d8678894b1a9c2f744978d4e37ea244c0031a7a09fc60d44138696104a23ec6a50a1511ee20e811516a111ae11a8221046e3362229cad101dd113632f85f288871a9c0224441810e378a21fc699175510f626e867e88771dbc6dd44378a5e00ac11b8dfe838b03640e24435813603ba209c003052110361b08281036d0fee001834b06720a421f9c3591ca90f7e7cc8dc9212d0be61b882f887b71a6c5bb43c1886a1c8a16bc38b05ad0ebe7298394875b104428043ab89fa382c45a43a786d63b8a1d0c37d1f8d0e7e32485f2873b0d9c351838720890e3e72e83cd019e1044378434d8c3a128c53842f9817237b2179c2630553033c15441c18176070216bc5cf056d0a9e1b3831507390a7e1c6906a853b13548294299863e0682142c35f1bce40ca13cc3fb0f8509d61ef8d74828b1b840a2425989b609562089054849f0e14822424b9c16140a122c14b0c46121a11fc7b3206508e62d5893884671dbc118cdcb206508be26e9014845b0f3483942279c9213ea105c3851f69082619e828e840b0e0c73441ff871241aa0f2c3691dc5) (ReplayFast.packedGroup 6 0x29f21ffcaf30e550f661b8852484ff09fc84b43d7844208dc6d343c986ae3f921e3c37b0d323e321e1c6e10ede05d2181c69d09690bee181865705f50b96325863d060109fe3948dc70f820d2a12ec5a11c29093612e8ceb049a339c13f8ce885170a2c19482e487230afc1c8434b96ce30e48264347881e03b219cc4dd0d050bf632584b485c316844c242db892a13fa159c6951f510a860ec82bd1b3d0a3e3e28336851b105c079428ba066375c2b0428986ba335a13ec4f1194909761268d4304fa357a126c283050234da11dc2b70d920ac2111c0db056d086654b81c8840f0d347198b62840709245c641e386ee0afc73c41e195aa1b7a0efc14f09263bb20cac38901b207320c9c69b031b16ac0b14187857e0e4a015c02b1cb10606015903282fb03446e7417b802600447a94175892618020b1c359204a0e5a08ec4dd0d2a1aec81940e78d32158202ac69900a9029e3708dcb182101ee22e86f508b101de2e2875c80d715bc39440659b8e36da031c4f10d1101661bd83530d2e335a02bc6e11b961b5c6ef867680ab0dec263405385120a2c1a7404b83a6011e19881be808701941e3403781fa0b3436c8150804f1b5c0538796804b1a945974023883a136423a401f89be1bac27e401d8792148c1ea401989e218cc3444001800201aa002c4dd09c90006023857f000a000c00c82610002007410c85770cda2e944b189410b8a2e9a00ec0470afe0014001801904c22e9400084bb068219b410a806303aa186200cc0471d6a15fc011801901ce2e4c5d383ff172d006600c8b86800300045d8864f000a011c75a857f0ce219bc00e8025174a007c73d8027170d00a620e8b50803f011c5d880010c86007c2bf8005174a0ce4327805300060d1c17e85830f0a383c014894517522e3c307847f0c7629ba014cbb1008e15fc0028ba506820ce400183470002193c17e834b128a00a4228803d077a14745534025803a00045d8864f067201740008ee7000a00a400183470049009e2bf800306960ce42ec85e10522154c0258936803b2ec400280470002083c011834b06820adc013857f000609841a383390c9e0bf42598043032603840df81430942007401b4043800a0ce4001834700022ec432782fd00521a9401bc047000219bc246857f0cda17b483d903b13fa27ec4fa898309ba0952013c57f0006039413040239d6a3f3c5d885e117262e5c2008aec803f15642ab8cc2800300040238005000615e45dd8237181d00060358eb50001007602b8b7e8003008c00f806b008e15fc00280030ce2131433784bb096613040008df30ab6007401380370af6149c758852900523a5401e87830e7e3bfc36883c316a629bc02180511e0203fc0c38af101b6387a01bc4c1098a000c25d84b31be60074338866f0cda12044af8a4d0cce153473d852717a6083c146402780d6008c00084c1098a000c25d84b31be600740028047003e15fc19c8347004e188c24089f91f56199a013c06b0002000c002801f0ce20ce41a38bdb0af63ac4012c2fd13c10076001846508d214645ed4001800a007c0018339068e009422b82fb13c2011c298800500d619bc338801f004a153429385550b0e1e0c39f87851c5e115c26084bb0af6120430480230cda00740138ec908d200044af8a4d1c82083c7d489d3005715bc3d9402798760b6c59a401d803a3132012c047000a01ac00f857f0ce219bc0138549004a149a013c005008e14c4035857f004e310c63e8cbd0ab63a5416e87850f0638bc39f866703c600041e184650a31009e00183470672001417e80470a6201ac011801f004e0154014855b1d2a00f43c287830f1638bc39f86cb1d163bfc5c582dd00ee2b7c5bc8a9900ce03fc0c385e30029009e00183470672001417e80470afe199c31180270826260a013c66d13fa2ec413f86a50d4e27ec4f584dd06f61b9c81b4023803e011c0028003098a12ec25984c1178e30fc298823b02f631dc74a87851c5e009c59e8457195201647c581df0046144476c802a803f01ac0238005003e316c75a8003178e30fc11d85310cde31dc29e8e9505aa01643c28e0f1c5e00dc0b1842d0c42151c015cca304fe307200fc047000a2ec40bd83d7171e14c40158c3b0ab6007c10f823d14f616042ad87850f06383c39f84551dfe2cb42318b5c803f156c29882231d2a393453d87850f062cb408e873f003d00ae298823b1c0a05d40c08223190a05f401585310cde383c717803702c6078c21682d50c42151c03d8c7c830314c43378a83153214f474a82d50f0a383c71780370f2a058c21686210a8e16ac548417582ea2e4a0bec7850a8618e4644417584763d9c70285310cde156c29e8e9505aa1e143c18e0f0e7e00dc77f842d02fa2d2431c86210a8e05d20becb4f023b03fc0c3802f023905ee75a806a82eb2d0c5958b4b0ab21ad203dc27f182d01ae0028003008e15fc12d8477129d016661f82dd1951015e5c582dd1751015664282dd1875011e5cf86710cde164428d4029800600a45dd8bd705be2c92014cc4905ba0b84596401d80062f6c16d8b4a800b001433e8b9e800b2ec402a8b87000619f400e806f04ba05f400285e106960d04159894102ea0ce415f89370bce104a00ec055170e00145d88047040605f400186510c8a014c02b80e700522b8c603801d17b5))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce66e58738847b08f46cf42299ab635341148cd08e73404439c4243848608d46d1429189b64012123c26706d23a0c10285d9048e0a424fdc4ad1d7925861a181071cfd15760f3855d04b6384c240445b806600bc22d405f80b6017c805411d92c204724dacd891a9a08ac6ad42259b4a36c41128d9e93071bb46e386e11b961db47fa497783ce2b3c6f249759c263a1424345298be214a42ea49619362156c4df495d8d2a213a40ec69512c5204e34a87fe823b2074409811d104102be00a80af01310f861e683e31bea0f824abc6951469252634a89f2928b1a545084345879a033c1a248f586ca23d24a0c0cf0b3524fe51d88b30dee211a2a8cc830aa124de3bd820691eb1f147fb87c891c30b6c70586f68e03033c853454d8c36164433543b986321c021dbc3b70a9a0ee23c2c61f0f0921e6210848100d23aca422c37b12211fee30483ea8f6f033c76042ad86f60ab231ac45f04fb38cc149406389321084278863304fa1a740318ddd09010ab615685808c5f126431a862e8f6b137476b448382b213cc24147af8ede1ddc36187508f5b0d641ca47a78dda371c39487508f4733944f5479f923e12543f7479b85822b623cac0cf1d25166e26f8eba812f166c04b83d48f27079c6df4791895e3de2327c4111d81039e1bd80e68c73193c32e82fe85db18e432282fe8007000c176478d86f60dfc4dc478b8f0e20ea0fac1f505251e2624a8a488f0f0c2c4f4455b822a156a317c4210c2618bc3c2c3b31fa502fe2588098815f02bc05f47838f821c0c1ed8e150bee14cc7794781892a0eba3bec2330a011dee21084d108d51de634a891a8eeb173c55947738d2a1fda375c37d019e1baa3b5c4db082211f23b2c37f0dd51d7e19f85cb077d1d6642d849514a1040e08182b08aab0d5c2aa4753867e34ea36dc4951ca902fe05f801482a30544003c6db000d174e2e985cf0716164c34e8a750d1618b481d4081841a02046f1475186b20ab484b41bd837a17aa266c76f0eee0ab4266474f86ba06da3a1c3711c611cfe20783f68d671acc3ab473d8b2217aa39dc5011c12396239cc6e11b851cde2dc8bde804b16f401247358a6618443cf87548e6717dc777472f86f20ddc47a472786ee270238cc97b066e26ba33dcdc70d55088e307867a81870e240d585b906da099c5298f75153e0fec0618a4b15de088a12bc2570be51c4e1bd8a268cff0c3c18589488acb170c33f856508111c162de853a8e03164c71d46ff8d4e403237ec8a9116a279a37cd04f042a019c79046f58f822dca378c72707c91bae2e284110e9d1b9e83d85f28db3137420883cd1cba033c2e286f08207040c36846d586f60d5419b82bf1b791b4e3518dfa8a8300142a08e4a8da3019c0b346cf94960ada366c4110d97171421f46c99cb238241d646c78f321aee70583ac8d6b0afc56c435b99320d6a358c6090ccd1aae36f87b3081a2b022bcc7c10af11a1e2f28e288cfb13442fa83b51d9d07de0fb8afe8ce31b7c3b687b30f2e2e14280466f83ce40fa334c6a71915196e04380ec8aa31dbc1d6447f89460c6c1a68b630c3a1544332866b067e081c2c985c708fe1d02317c6350c5e149a32cc4f320ea07521ffc3ff0ac105f61c6817c8ca70c6c18041bd8b8e0cfa091c1bd20ae0ccc19880b30152048a2c3c29d01761354060811f0b0d056e0968155209617940ad807d03310e6e1cd906d0256047c2f146438b8a2cda1a0c4f30842134c0d481cf03a6012c83a83411df915e62bc86828a7b0dc4803439b82b241ac836853d06760cc406a839b1d4e179231dc41701d918863538e108c331a7415c43038c660c0a303c42902ba049478f46038b960062091c1230bc62c1c0e640478bc6011a2f3c41109f9161e0df83310bc6073402581570b0e2c1a2f1c0d51e2d16ce34d84fe8b3304e47704587897215622b4c0d50ad1138e2d084e28b031a641ca457ba09a15e62018b668adf0f44293417382e61b5a2b4c0d102720a72285c133002a0ed422d44ef860e3c52266c6c3025d120e74f84830c6a3a820b7c11302de2f4220ac4cd0829133e27784cf0a15142626785088abb079c5c4455b892a40cc5a887bd09521d2416d45598bca3d0404c44698a5a2afa1f6c58f03ce36fc23483ed04d61854293455595c206da125c6f7092a092a2a3c5b91c050f1e1aa83c68a0b11e47b643bf8d4214120fec6071d0212bc25f83f7077d014e02981fc8a8720c440282bf102915062d08b0a8a7b06e40dd8331095a074229bc5ed0d0e17ca29ac36f07d111f67fe9032882b13bc20a847c8a63184c295452f8b2a196c6b28cd504523542295c4d302722fda294c5f10b3217ca292c25f0062096a1f3c0f7009a1aaa10ec0090439024e04983e71ca1011e0e781cd095a011a28dc0f702e20542038c1ad205601c21e1c3c3116914661bd84dd1b81144663c83f489cb0d5c72a44c586ae1ca43958dc70dc236dc0b98dd88983105c7f844b38d723a3a011c48f0045014e001805289130d4c301424f86ce093a0bdc00d02f511fe2d98a8088ef0d946084475976e2b220d9c4d103650ee678583b888e714fc6fc446b894611ca234c53f0a81118e18d8e2485eb1a7417a4457870e1a8415c417d9d8a05f4798445596c61d041a643af875e13fa228c379127d10de56a876c882702f45aa4401860e) (q (ReplayFast.packedGroup 6 0xa2e185828a85231044148400385ee000a248c5230ebd11fe34e847e88f7124423d403b80ba00ea2b6c6990ad91e0e1bc88448c071a7430140a786ca029a3abc53314d11cce34d8fba84330de410c424589ba0912359c3651ff1001634a800487e71a6c1f9455d86ee26f200ec37706f60de447b4007800e1a6c00e800709b621244e7855d123a39742c48dc7148a1db403182db148115764e7837709b613cc1818a45066e1b543e487cb133e1d2436182db0ac2076c52089f512b6108424c83190b2615722fcc357075d15061ac8540868b0d4c1d74007800e09f62088a0a803b1044003c0070d3626e4003869b000e007413e83450ef1170e34a8a3a868b255c36c8a1084fb0074003827d0d2613c4319890709be39741a28dc70eda13f424a8063146113263cc899c84fb1fb441f827d0db2211a13ec4f10fda1a4c3198344800f0074232827d0992170c00385f90d66137c1bc85010ede1ddc6e586c30ac2270c21f87b50abe1d5c39989b68eaf1ed421f855f09be14043b78dcb08ca04ec3ab89d71c2a2ddc2cb860d0bee29a449a47578f6a10fc2af84df0a021dbc6e584650e6738545bb86cb8b46169c39946b391e623dc1bd84dd06b2140439d876f0eee23646e586c3017238542b085810b4223ac1878b5f118d17e641087e709ba10fc280851b8eda1dbc6e58782800f001c28d84df06f214043b6876f0eee371c37086c303921c1c446451b91e623dc430837b09ba1cec144850111b223ac3b787770d861d5a003c821000e1f9a04fc30b06a62cda003c37909be206c3e985011d821db43b787771b8e1b8436181c91b723dac09780f7009a146c010809f000d028678e85f70f2e2b04050809f0b46169c35944c989921b2c2fc475786da092c09745f9899217e413e801d0f6e249c0c888e909b60ddc1ac85011cae0b04303470786ae36e40b890968dd7162451a45f984fa00742fc87b70fe21b343fb45f984fa0074375427d8b8617e426f83790e0e14043b787771b961b0c40a83591c2a19dc7a885a10c120c3c4de873b04fa25c41f5893c8e0f17e43db85c28bf30074485801d11da170c00e83770bf236ec3bb86c303b6181c342c09111b9181e1ac876f0eee372c3618e150cee15842d0860911f20fac46545f986ee0d640c887e50d3a0ae426d83ad0676018c72b876f0fe60b046e590330fc619dc3f4831915f506461bb81908b8713244dc459989be1404295ca0b0a2f1dbc6e585039cb22632264c01d09b614043b68dc703250a5e43388b511f5064e72e8906830f0df44a040fb9f3e228200ec01d0d36007407d8303137a061c26d81930a021db43bb87c10d860cdc04889a88327136c1bb85010eda1dbc3bb87c10d860cdc0ed856112d2280409b81e71bb622fa0c3c6cb10a903ee00e80fb0606061c26d873b12e1064615f819281f7007407d8c75026e0c0c7d78191102a09f439687490a02140c26e8a3684fb15844d84191826e136c36683ad0f161ddc36187ac81f7119418180fb032209f426d83ad0ede372c14b88950a2e21fa14bc4db075a1dbc6e586e10eda1d2c3e083cd0f3236e45e8897d021610fc3da90730aca38542df85fd0e0e29220c8c37706b2136c3668e57057e265a07dc30308ca0a5c07d888d09b60eb43b78dcb0dc21db41e68465034a36e45e888b5032103ee3e98821034a136c1e6843f0f6a0eb42df85c30eda1dbc39186e11b9617f46dc8e1516ee03ec2d384390a550a5e14b837709b60f3436683ad0eda1dbc3bb8dcb0d86076c2b084c910fa227c70a8b770b421fea264c5611b961b8423281a51b722f440c8c10b1c2a2ddc39185a703210b7e1b68738852f0ddc26d86cd075a1f843b7877706b21b846e586c31cae36e47b58e1516ee0e5416081090136168430482df0ffe0a5c417427d900206bc3e9424b860e1ce20edc2c114d9061e26d86cd075a1ddc361899701230ddc15f8c14803b0c0c4a281870606076c125801d0122361a125c6071421061e0ed824b04fa061c505407786fe01da0c3c4650606061c216818f0d2a22cc11c899c830f136c0c384950991092e26d8465138e223c1e681a50606273434a83ad04961db43b787c10e961c8c3708dcb0aca1b5c78e8ac1021617e429985a30a571c1c3ab427d83b6282c232827d092a0c0c4a2818f879a136c1d6876d0ede1f043708dcb066e22cc0d28ac11e3a1b5c45a87230b4e17e4085818e830f061c51d427d879a136c279846509fa1db43e0874b060614ac21084990d0a22cc21684db09fa1dbc3a286e1079a0eac2cc89490c3a1e5c36b809b0212117c1d4901f0b4209f2342c37f0b8a1a142048623205d166626d83ab034a13f43b78dcb0dc21b5c7e68ac11e9e042c2fc8533031d14ae18184db099313f43b786e10eda1f0449f83418d2a0cda0edc8170606211c0c3c37f0b8a1a543ae40e386aa061a048c4f30842012c04880d501c6166200ec69309e606a421084d309320004264804b01a2035400e81db0a55012e26984f3068202cc025460789ba04dc30384dd066e1f243a48bd509f5181e4e489b3092a11f209bc4f30c0e04dc05980a90bc641d40e7413789e6181c09b804720ea178c05f4a498b4e1d5a113c227066d1bae41f88170fda1bac423413786de04dc0dc40bf83a60cf405f804a948f109c30d8526947b0d641d74a398ede) (ReplayFast.packedGroup 6 0x61c0c781a3116622c444784930985068e3538c8b074a1b6c26c84931b1e197c0d1840f0e76220236dc8c31282222234cc8b311620c54433418f831e1a64355c865062b0e040ef418f90de230c36c8892830f001c0c3818f062a05d43b786e114221a9c1278c8b12b50c5651f86690d55063e0038187031e05d43b6876f0f821b8445a8799062a1b2e19b89b8862b1a9c1278c8b12fd063e26e8007030e063c3538c8b075a1db43b787c10dc21e6438c418f939623840c741878d96289c0ba876f13861b846e58675116a0c5448d818712091b2e50b81750eda1dbc6e386e10a2a22d43cc88f911ba061c48346ab835e26ba34cc89510e219d61be81de8ce31ca43558c148c57136c36d460d8bee1d5c49a45bf8616278a2b3c379121505e61ab84df06f205e427f83af0ace3bb2294c7c30f59001e0038a128a47278c45a88a48a3721ac45a88fe84c31a54294404583da0982003c04509e60714003436993262f44440432789b60c9a117c9b70ec90116003822f06d201143f6851b0d321dd43fb451b800e1dd41178369008a1fdc3f68465098b10441ac84dd0a4610fc280855f0ede372c33b86cb0cf101161b4822f008a115c3b94045800e08bc1b486ff0fca16ac72c87bb0e8e1a9c02287cd01460f921b4c0070eea0da411784c50a3614a634d88468a37001c34983831c221f846e9881101461e643728747102216ac1f244c58d2a0da61b4822f000e1314423841109be140439d876f0eee20446e586c31c2a3d442d0830705f21f843a886fb105d1316117841108ca137c28083810eba146c4184369845e001c1c186a71c22137c26287e1035e0da440844c5800e137c26286c9100913161c184df04ce19c21f0c5cd18590f663e08dc718c60d2c0a58b32864f1cec4cb422f800e08bc3499059045e14a4132c69b128908be117875e8427084c15a425d84ce0f62117c32704ca08bc003841109b6097439d88dc84bb1dbc6e58371017209746f643c184b22372193c3270a52273400343278a52099411780070eea41843b78dcb1cb2237c1b880b91bda168433c8675064e0d7c47d813b122e10443b787450eda0f341e083e0865f034c06b801484cb08bc29480070c1a137c1d687750ede372c1328e591c2a13144cb42658eda371c6db814d06f21ddc361856109be072c3b787c1034e0a6c232904d0e06157c1e680cb0b7e1c8c2fe862b0f4a1eac1668dcb06b23964132832e8c1b137c1d6877508ca1db43b787c11b962844281904d0e060be42af85a10cf219d41af85f713be18ac09d8763141a18342df87548f6b39644ce44c58b420be2117c22f0a5213123bcc69b0ef1131634d84c5000d1c1e34a88b2898b1a4c82c8944845f001c29488eb098a1c1c3af87750eda1dbc3bb87c10dc2372c36187b5045e188c4628e5910bd23165e88799118e04bc472830f09320ee4462470791be06bc43344c589be0eb43b6876f0eee371c3708dcb0d8603ec6db870711e103ee3b786e101f505e61ab89c7098a425c36f817900c923ae00385290eea23ac3d6875e939b1dd44e847ad8ede1ddc4e686c30f061eb4187860693a341841d649cd8dc2219c58a829691d7137c1d687c384ce1db43b787771b8e1b846e586c3139a1e0c6db85610e0e225c475833b06b219dc7a88609060e0c3c3e18876939b099c50888a10e1a0cc464149c79b720d5c262817f212d26de37088b3116a320c1b689f292fb0d5442f4621a0aa237a264c4c9116514a600383830c4214a23f8c76f1e221fc23f1c76f0dc21f8a463c8b50f32236a338c70d0eda0eb22a8c3650ce10da61b485508a53231c34a852892b722d43cc898a927f22d44f448c7800e115c46386ff127e21c442f894189ba1b2249fc4df125f0eb4479c76f1b9623c672c888091d71c3445548c782ee115c0d78791118e23a446d84dd0d7622d2463c1af02ee137c1d687f18ede1b8445a897e8f230da464187658ede1d7a016c0ef01e200b406346f181921d922a7ce590b56028c378452f84b2222a1b5ce11067a3fbc1b54077857a388a003c00700ee14a622b8a1a86d7143c1b5438f89be0e3a0d1c1a30be50dae1b580b907b239d480740778d2a01da261c37f0a9d01de03b89bd0a52001c03b84c308ae1a9c6b2850f057a25a2261c529000e01dc26e837f0d4e130c4638dfb1aca143c34182bd0f821aac43d452980ee26f400380770a52115c5104529800e01dc29486a719162642294c0770987162448e4077882201da0d1c1a30a5110ee74481b8862b3964474425189b61aea08ec74b0521039612885ec80ef001c03b843b023a1a9c6e58e5911e2082c645850f1b0e0e94072904f0a5e24ba0c3c367062a1ce208ec4571386137c280876f1b961db46e383810986318c311814b023a12343f887911cb2029c446877f12e1047635384571b1e12647f7811c80ef001c22b86a7030e01dc491820b0a1e361c1d280e5209e14bc4b148c78d4e082c6b2850f209e0a8c6a848459d6a36ca40dc5b71535187e30f813d18692066446879912e120066ad8d4d0546362a3f8c819092a27423c4c789109d1f8e4558799132d1ede72e88708f6b23a43cc88708ebf136c1d6468796060a422b3c1710acd16062c98540815f39fc05745238d321ed2282c37b0b010fb600686868317062c28242f786320fb2029c54b00a5))) (q (q (ReplayFast.packedGroup 6 0x124c1d5417b83d605ec1d38a0882f7001c01d869303d605ec1ce8165141e09442498d1103260a6c2e783b11a2e192c31e86471a12342c68c8d130482155c29682c91ce2160a0c9c1eb02f60e740038a0f09261364208819309f905ee00381eb051605ea128c14f120d05ee50784d9092605ec1d6827d04a213f20bdc49309b205ea145c007142e124c26c81e50bce09463f888a282f7179c3b6876f1b8e1b8414b84e706fa223c45a89b2817f0dbc634817b1ea617942f181bf095a02fa117c695144d07ae01d86951435061e1b880b9030d024e3b685e68077001c01d809303d608bc128853b0b7a16c413c81750eda1d2c34342798e4e0d641cb8995057e2702128c251092605d43b68dc71f320f02128c4db04f107ae003803b03d604bc049803b000e08bc1d6828b04a2136424984ff0eda371c7cc88ec85170ddc0ed828b09b2124c33a860709fd0a2e1d6825084eb0644473412f86e202e4097422f89b608ba0f5c1eb000e09d414584d9092623cc27f428b8436222213ac1eb012600ec0038275051605d43b786e11b721ddc36188b50f320aec2d88818857704240ed82f512fe2d64499428b84ea05d43b786e10f3205e446e42758ebe1dbc3708799132907ce1c6866d04ce2bbc06c82bb0da20ac20f5c0070076024c0f583b680730bd430d85b70b2200e20f5c4d90126124c27f876f1b9600ec1ed860904ea0bd42c8876f1b9638542d083ad03d600e60f98f8f1e1a00e40be41eb8eee1b0c0f5888d112e0ddc2b041eb8eee1b0c3b786e11bb622d40f589b103b6250a13ac4d90126124c27f876f1b960f6c30487770d8600ec1d6869d0eda371c7cc828b1b9638542d083eb04ea21840ed885c84eb372c70a86e11bb63dac71982748517136424984ff0ede1b8414543b7875a094417a85b70ebe1dbc3bb86e11b961b0c4e081db07b6182437e83eb12a50eb634e85d3163d024e1d68093000e283c26c84930a2e13fa1d6c3ad012600ec00384370886112c22784d9092613fc3b6874b1e6203241db444f8436266a225c44b012610dc22184d9092610442cc86208897024c21b8443000e24644cd84df0d91110e1d3803a886f024c0038436887708d46d04437886e136424984ff0fe224ba21bc75f0fe222a2203c76d0e960ede3828290825f3b1c798847900c206e2049c12f075a00ec20384f5035619b434e82f50a76164430d85b703e6206c7c785f31e1a024c22583b6880f00ec003840700e319b41c58aef04ce0db416b901b01a601c4815844f1db5101e2038a0e875b0e7401d425193820974487412f8076001c128812f141e0eb42038371017237b42d0826709b2124c27f876f1b961db46e382d7019219e40e3835f11f5101e26c849309fe064e3b68dc7032626e21d6c0b906e23b1c63a8479087504be09784d9092613fc1b4c76f0dc2277c193c8b511410a2e43288b511f109460f2803a825f0944097425d89be10dc1d6418f819e3ab2097c8b1116a27c201dc18f025e00ec003825d08220c9a12ec28b04ba0dc405c8a2703be24440c3cbb30efe06e425681250bc6061a145c25d0f0e0a2a12ec3751f5e1e0c13380d901720284158825d049203a2145c28b09b2124c51e428b940e31d41458a50858b0c3c2c5424791d2024447b421b89b61b220c7c12f0076001c0c78a270fc605d20c7c18f144e136424988ab06ae13fc3b7836d0436320c7d7421b89fe1ddc361876f072a0c3c123418f831e136424984ff0ede1b8449f88aa831f1c4c5038289118504be01d82c509261b143b78dcb031e086c0978e5909261b143b6875b06f6392c18a84dd11ba1da44c9841d0d9a25c406c819502960f340118f4f080e2ba2097c4930d8a1dbc6e583151cb21b143bb86c30ede1b841bd8e4b0b7a0da444088dd0c3a04bc6dc830702121b3440c854506570d0c19a82fe864b1abc3aa42c5831e001c26e82798d922652123cdcb06b20f6c33c83af0c12168418382790df621da117c72d0e920eb210dc03b098a124c36287770d86039c0c786c50ede372c72c897e831f00ec0c784c4840b13dc25387330bd219920c7c27309260dec02a86270c4a13741ac83f3000a0ebc2d185a7061e1ab438786cd0589060e2498182830f073c04780e881430364612819480a30cdc446403b800e00ec028844320de028424984ff0ede372c0c381c5095a1dfc28141878886061c3da8443062a241a0c3c44305f2168433c832503be241a050c443141d014601d800700a20284837849309fe042e3b687c10d962842050d06f01421b244cd40a1947e272c1bf8c75007e08447254051800e1a9c6fd81651a3a1a9c6fd8f248077001c0c38051007641bc45988b10d32124c27f876d0ede372c441874b0f8203641c48e190b7a0f342088683087a1024195846f0e4500ee00383830d4e028406c818f1e423fb41d286db1d2211e419a8493018e0ac46c7803b01d1028637f80a109261aac29740a18dfe1b6a028c20520de014405080fb02e90286363899a80a3086c06c838920de386411785bd0aa20f3420883ad0f821d2c2b2840908161dbc21e80510dc2372c050810b0dad086e10d824702ea1db43b78dc70dc23cbc28a84c8848f06bc4cd421b941e14a40ba42058f2205dc3f8875e83472a7c525418f832a03641c48c8b1bde081470c824700ce173410d4187800e) (ReplayFast.packedGroup 6 0x13741b68ffb10360d0c13581fd0b7a175419c8e4b166e15cc2b587c5091a0c1c6e586b107b5110e268847683fb02f420b85b907ea104c8018f550b1a190432681fd0a4d081626e835702920db419b85c50409063620b8e7682931a6c0c68149006b375482580b3015200d20a4c18d06b2110c0a484db089e222c4d481a50ebe0f342a8876f0e461b846e58db907b610e410389ac889f113c3668886889f0cdc36688f5040e26920a4c0910daa1cb43a481490ebe22fa0a4c0910e5a1d2439586e1057e0ddc0f18beb09b605241038a4e8887113c4d1818d089e136c1ac8885066e17143e28b370dc2372c1838db91ed638541ed81090136168430484430601113e0c68377057e024439586e10daa22ec1e48f6b0212026c5f581630c1216843298443882e416c622418d88860dbc1f481e9089e07a436a818d10a9110e221844b910a1b5445d444386b2110c0f4844b089f202c36688108897078c36a88548887105c2218809082e110c4cb83770b8a05fa221c377057e02441e4872b02121b847b5809b088601ac26d8beb02c61acc72a86090b4221642468b7c88871b54048872d0e9205d41bb82bf0792044c0848a4d07f228920bfc4dd1c962cdc19c817f1f4510de2068e14885b137435943f98c3a307a1fbc4d1014d0fae20b873687b3105c05e85b90a22104a04ac1ab0cda0e3472f84b51e62025476343d581e203a420b80c6878b105c05d80ee87831a742e785f0876f105c05d905a875733347d68d6c872313442854371870a1a9c1d1833501410da620b8e4483f707ec28f90431fbe17aa196c32d1b3615fc7af8fdd1741012e2b4804a86ab0fd471e83b30add0d3e006800902d509c61388373069d025604a8e34852b02d4546429388f23a5a0e7c293052a07c419e8269160e07440e684b701aa04844b04107a0da05542f14035960e12bc25681d1039e0cec06a85e3006a041a099c00f018e04cc59f434581a641c20a8c5f502a10cb66d58fdf1b350c46296901c86131c5482183f882a30fd41fb83b507a60052087c10f02a10bde241906c85930d0c168823a807f00fc72e41b984ce06e425940af84ce0b22023c0b90bc6011c0ab80ae83730dc43a180b903720a2c08f832e837704ac0dd42ed8dea0f6215dc31b010e0aea142c30905090b260ca838901b2054c0ab80a120560a2a15dc2f7058d0a5e03e80148517021c0744121824204c400a424d82962e72125c263057e1c2a0dfc71f0621022e2e783b10c622a9a03cc1a51fd61074045401b803601e43c9405786ca015a00dcb5f014a1684183801a814b079c6f28977014a17fa021c043078904961b78a5d024a17940df4241857e0b043fc4187826e061a11cccc1066d081659b824b0f89010e02185751d6a0ad2013c0f7004d063615f8377031907ae160839683d307a4049803b03d507e62c8852683d71a6c50541e981f60e9c07fc0930d3600ec07f8a0a82f7164418c81ef171103fe049869302f6093c0bd80fb1d8e0e1c27a80930d26322c5db803b000e143c302847901fe07e450f84930a1e13d40e28387176e12d40f482f5074a16443258d351a0621ec088894683270c34030417b81f60e1c049869302c2001c01d80fb0126287c24984d90d2607ac4f188a5121601841d583a1061a103c4de89510b9e2cba030c0611169024e08e80fb0076001c0c9809302f604be1b7866d071a13d40978ec7176e3cc47488479155e3b7457280951cbe0bb4542417b943e282c2b381df1215024e01d8193012605d43b68dc70eee1b0c102876f1b961b8424984d9023a03ec50588a51c2a0f6c6dc8609021205ec183830f060225440f782f482f7047407d803b000e17e40bd8398840b282c0f58db7121507ce26d85b2832704741ce80fa82f7157420681f31321047607d811d09ea05ec0e280fb0076001c3698a1f09b2124c50585bf0aba28f208ec00702ca03ec01d8a1f13c607ac08e8a0b0ace16fc0c941eb829e242a0c9c49309b20d1208ec6a11a3903ee01d8a210d2a00ec51080fb0076001c08e8a1f092605d402a876f0c4a189c6e580550c460dec72582d509ba00ec003835907b638541d786090a66165c183830f12a21ab42c9879d0a821844207842d0409047601d809302ea1ddc36180e713c503ee07d803b144103ee07d803b000e287c18a8a0b092e242a07dc0fb0d3603ec01d8007114a287c510835902ea1dbc37088b517a2372c249837b00aa392c3128627000a19dc2cb873481f7047407d803b02f60a9c505418b86fe2bdc39286250c4e0c920bdc09302ea1dbc370803b0a4505a6136801481f703ec08ec03b0d2a288207dc093007605d407d876d0ede371c37088b5023a242c0ba876d1b8e145433a8a3502ee276208ec51b0a2a280207dc8bf062a21aa049c0070076287a01fcdc906aa0ddc1c8403b80761a6c01f406182220cb201fc03b0d2607ac0bd8061000e397c2e385bd09ea0e343368ec71d220f5407d8f3108ea0324269803f141e136408e809281f707ac0bd800700c205a40c584d9092603ec2f3418b916208e44cd4169807209f451684d909260da427e40618da6001c01d8693096a397c2e384f5071a19b427b8c8b02d23cc476383a501a23f3c04b847900c211d431f80c709ae143c19f864b0c9207e422f8549031617cc2078595049a136c439893b1262)) (q (ReplayFast.packedGroup 6 0x2aac1838a3c849b26ec02f824d0b1228ba126c205091a063a0f3c5891475017e00d805f0d36241a035c33d06623fea02fc01b1242006c4dd81e70c3a1264398803900be018c268813b12260934035892280bf0db42dc8ffb017a39fc20b8b0f00be03ca126c09103f6217c05387c4848f248c216886883cf006c4dd89070a6a105c0f3848d040a090405a820884831ca43e08241066e24aa120c7290f820cdc3948dc709b61acc3db420989b602440fd885f11ea23920f3c9070a6a105c1bb81e709b613fc3b687770f821b0c05a81fa83cf105c213869d0c0641ec5ef80b51d36136c0f34205884e1a7431986030032171c52385270b2219820fec417016907ee19b824683ef0db47fd80bd082e09a40778fff01e507c6261891a83cf3954272897c806f00dc39041d1819e193a0e7c7b30f7a371c36081c9049a1b5a0dac04d0041067e1b68a390b6505ee5b184a3069a1d040adc3b90882021c780907c821f16845ef40a5893e056a04ec1cb004f01340138dd880430d847d2809d1bb2008408740338b4a183200dc03300360a9c4d8401b8066006c4dc40759d8e054c27a838d176e3cc433681ab0da61a8472d831f036a390c04b84d7085500ce0bd803300ea3cc406484f5014a0e9c34681e50b7a063407f87d5100620a42d580a305221d341f2418d8d4613d425a83a5082e1a342e586a31cb619243734075803602940c6807500650636412803b13d900be20b802e806700cc0bdd00102f5061e378906c806702940c380330d26322c28781fb074a04bc0a486f9057a063420b80fb02c5063669a8d590cbe13e46ad4033830e19a4019418b882e0f642098253204100ce0c380a50d4e3a1c01989e713d20cdc3e4874902ea208a019c007082e0e141d1835109e6082c0e88bb701a2057483a85f501e600cc1fa85a10316262c4a582bd1ac9062e6f88336830f029400d882513e603ec0c3894906fe1714725849313e2031444c84dd066e23843e283f713dd061e052801b1292029400d882501f6061c4f941278ad2049c0e68b9901d5061e4128337030e1f244f8874902e9061e1bf83370b8a1f143708dcb1302105c412896f056619e430485a1030e22645e68fa51c961b5c4f7809b091a04245be418787d20a74260804b0ba20cc40bec03d15b905ee052801b13bd05be12d85251c6d058e34a882e82931a544a541378d2a227a097c695131503e63238c93094d029607c80a501f2006c1ce8831060604bc03a80fe81f3006c07c8bdd141104767e785ec81f3006c07c82a7023a211c34a811d0fb21da429a883f09ee04dc2ed818704b2201a08ec0fb0a6a228207cc01b01f21a54349824f1421041e1e6907308ce102207cc01b01f20a9c41840f981260a9c517837f0b8a0cdc72587c5092a124c50684d1014e28b2072c493091e2162070c37f04c60d840d286011c9600143b6876f0eee17042d487210dc2062c07c8dd88037038400d89b0805f02ec14e817d005e03ca070c01b01c2039434d8f31019204144f184070ebd04167638f3101a22c1c0418153071a13d45db85f50519011e29e877f0e86047c258804681cb006c07289fd0d9a27d2072c69b01c2161c00d88970036038407a8417020a0afc1608931010e40fc0c68de320b6164c7e780e4820b0d5c1bb83970e521f0419b89fc81eb105c05e905b07b1038600d80e10d36047441340e180ea006c07a869b01c2006c1bb8105020e227c4178a07018a1364249835913160afc72a410789ba1b5419b87c90e92052408380c512fd041e44e84930b6504161bb8105113e20bc025835909b628143c58780820b137408286d5066e1f243a4810705b605263ea80c51005041e44d80c5130d0416025889681eb03ec41786cd1051038634d801b13fa0d5c1bb85c502fe209a05ac0bd0b723d8c20940ab8dc2372c21b40a5871a13d405540399a8e04a40828ef4803726ec00d869b007213d41c680a501573cc47638bb701a2048458382f5063607da052c0750126001c26d837705ea1a7409784b502f609043eb8359072e1cac1e481090126395472b848d081e029407a86b310a1029617a869d096a186c27a866d03563e0c2c880a508920b942a585f2814b153418383950e5a1d242808411109101d620b82f50d3a16442da85f280371a6c00d403586da16e420b8ffb200617cc135858d0ba9006e0a4801b01c2058c1ac803506ee01d445f84db0822395c160866f10f901d605a836d06361ce4395876f0ec20b0403a80a50ebe25a203ac31b013602ac03a848d0b42180415d896c816b0db4083906b016a07c41044163806a0db418d81630afa123405581cf0b423854028c7b30f8201420b1c31b06da1ce414740ab815602d4583819b033e01f409040e1817a0db42dc81ce80370524102801b01c207a40c387e081c30314455401b840a05241bb81b102de001c0f4885510b613640b182c10ffe0c640f3859300360294163833d159e17fc05a80e1039a1874730416386ae15540b183dd1cad05be1028149017a0db42dc84171ff60fd4587829510360d0c19e826b04d20ea40fe85d50ae615d42b585f308be11bc212883b02de2892237c5e301da2e640ea416f892a2384254816e884b187421281290c723bd222fc65920ea122c227c4290bc508160a48205030e113c0f486cd0fb5113e1bb80bd06b2) (ReplayFast.packedGroup 6 0x36c0f8859c808b0ed409e8c1918b100c616a801f034616c406c8031000e0e2427b80450a8a0ac42de85cd0112028418c820d024a188c53180b705a202fc06181d0824b164c253866681430b5400f8045014102de26d80b700d1030e0498fd910a21f740d7880c816f024c3b687c1087a104442a4069812614043b687c1087a083c408400f8f422e44077800f068d011616a801f01b200c4003838906860cd403483190b260f8404482ff008a073405f808f041a097a022c2d5003e01a418c80d907c202241a1833505fe164c02280b680d30b5400f81770b620364018800707120a6c27b80c3039a071425681250426016c0338069011203c415a840f0bbe16f425381db050d030e018809305aa007c0d184db02ee0744061830704a613fc3b787770dc21b0c40288310b16081213ac645073d03be04985010ede1b8440280ef0409030e01882d5003e09bc0d181d101860cd41a1826918da0652135c093000e136c16a801f071209ac333848d09fe1dbc3708805040a093c20880ee81870b5400f81a30c36185404480c30b76292c2c68c2883a3024c00381d10fbd080e10180ec81430e24050420f81261cec42a4141841e163c12f40ef90620b0c1e3883a8187136416a801f02ee024c30485010ede372c1ed883080630b5400f838909ee16c406c84170062164c18c83e1008a057c25380890cd6199c0248637077a0b4406185450bb209d2061c0450a6a0cd417f80b79cc20652044c61b0c2a3d345258544806314d420b82d5003e03640618389051a02241478b9106860cd40188f6d0329022605b808902823c645e440b7882e02dc077428f8c3618543288655149617c2146c2d5003e036420b80f0850f356c6c48d791a9a0c446c6427593f6074a129c48f092620da121c2531b5d08f611e8243178908f66d8823d19b900c60188f0283b72f5421f878882bf03641c48bf302be057432c80858bea076a022c085008909ae0248abb06860b4453182b684b70d0c19a825a84d30d0c19a8c6884b73d5c55d41a3871206ac1338a5306da068c2b142538876338a127c6d70fb505a60b487a084271734109423786863032113cd59046e360a102c7cf0ffa1e643fc41038686040a0f8c3d30cb1076e1368e6c82eb108462e40498a42299a01ac6951221007e7f7801f1065008e00d87ea803f00ec4dd801b02ea1a6c0f481750d26124c483837d029e139c37686e10046007c20780490b7218740ed83650f2e06cc04d83b3006a38f41e884bf161e187419f8689158a172c1aa404989260df40a781e9003e103c27386ed0dc21364232861d03b63f243cb8109013633bc4a283b30c3a1a4c0b280491a32111c3398d150b5e0cfc562907b0b961634345866306760cc418c874105f5076e3b488ac8047241c249837d029e007c50684e70dde1af4376814f034e136420e802307fa1c6a0bac67503e20ddc24981e909b2089c3b481750ede1ddc6e586c303b608142dc80b516ee1fec42e422783e20ddc24981e909b205d43b787770dc21b0c10280c5044e02d4436422797a22192102c68503e319d424981f103ef119434e81d782ca094468e41d183a207a40d7880e833f39641b185ab033d064607880ef00fa17d20b9c2bd05e500ee7f7803a80bf17bc2f8858d20f500ee4dd801b00be05cc51681d700761a6c12e403b80760c6c0fb886f0d360644473836d0cde1ce410288d483ef1ae413a403b80761fd20ebc01b1376017c0b98a2d124a07440b6831b03ae22f434d81f7134e0db4337873912ce08163958f9283ef1a6c1ab84df06ee0244338872b0d66371c370809d1b6d075e0e886b9134e1a6c35a41d183d2214a0cfc7b30f761c8438482cb03ae0a1a0b9c05f1376006c0b9869b02e6067c0e88007093e081405281f70cde081c104c377048208241ab839705821b3446b42098d9a21c20fbc007093e08140528207048208220b9c19f000e127c102906103ee1de40d380a5040e1c1c2e181730cde2e041c783cd1cba16f437686e10e36200421986d683ef067c12e8007093e0814830891b014a081c43381c1922e069420883cd066e089c3e28dcb0e3610c478e419f83821a6c0e08253000e127c102820703ee1e5412d866f033e09a426f824e84d3162445f4253800e127c102892703820c6c0fb886b0daa0cdc47182df0f8907de05280068383001c24f8205122a255c375419f8f3625920b9c6d91cba39cc264413b86da0d643b7877708021ce205ac5f9060e067a02fc9bb0036017c09d8a0f0d3602d42c48a4c816b283c05a81c10f2a1a7423f81f71cba2b640b286ed057e3474370888902e6203a05ac0b50f2a094c34e84df0b123974461824d14a1094e20b8e5d15b21bb41608dcb1c2a16845ef8f90816b105c7ae80b509be397456c8dc7057e1db44d582db101d093e72e824d86ca260a09dc13b0d361a4c4a284270c060ae400c907b0b8e149c2c884170a6d04ee09d824d00be26ec12782530ef607f412dc48d040a0d6426f85891cba2b643768dc7057e1b846e5876d11163fd44d64253849e1234102813b049a26ec02f837d003607dc12d83f90212112c1e482bf0b12268a127c24d00be1e544dd413b84a604ec126805f1376093c052825b8f2a162456c82bf0bad094e09d81fc849f109c1be84df0d3a18cc3018205003212342e385270b22)))) (q (q (ReplayFast.packedGroup 6 0x3ea433c8e59208e01541bc8e99147a36dc16182770e4217ec07e82cd037d01562d084df09fe1db43e08dc7115e105c03488b30702131c63180550696188c0a588b11d6a2f02034c5cf0d3a17ba026c03709be13fc3b78dcb0dc21db46e381a705aa003c1b08fa51f0204247d486790c121684206827b1d32411c18d832b009228441c084c71c96318c07b806880930e2c2e7869d1646022a01bc003006e21a401b8003121a06bc16a800f091e411c02489131242091c491891d02aa2ff402282c3009a233a024c775124100de4518049006d0136040903f03da005201bc48d006e01341bc86711b8e1f046db8a250e060d2c2368a231d6a0912026c177141900de16a800f0636137c0d3848d02da123c47a824d0d6602b41bc86711b6e30540e5804d058600dc0e7808712be0bb44b140ad82ee28b451780a18e06318c1a586231089012616a800f071612340d7804906361a7455b83b10a9a18c419f8f4d0b3e2872024c2d5001e01240b6848f00421dd4516402189be1acc12681a706f219c46db8c150396013401b87bd0d820082024c3670626012201bc3611e3a2b043058277006d0226247899280ff1e0c1cb40679e3a3ea442f4053869e302419d82cf069e05ac6048ecb00ce39aa024c6a31e71000e16a800f03560e240ca815700e20c6c0298049034204841368003207d012616a800f071206540ab906b063601c40a083cb043e05b40c48b590b2602241d5804919aa341c6bf8d9508d23662029c2d5001e01c418d819502ae054c1c480d900a60684098816880a70b540078071063606541c480d90312309419a805280e306540ab815301b20e24041808702d1014e612823701d1012618b831b0712054c0c480db0656074c36784b719bd00ce47888a4801f007c0198099001e05dc0388260801f0264019836d05aa007c133800f005a3fec0388007125a014c3b482f90b421fac0248831130a0d6433c87b30f7a371c3e087491b6e13fc79b870300fd014e04c803305aa007c038826706da3fec003800f0fd600b4418804900a624b441c87d71076154464780b4813300cc16a801f03d20db41338ffa806700cc0f4883280ff03943ac4033806620ca02ac1a709fe1db46e383811c96131c5b3858518c5010e0218d5a80670b5400f80330d26015434d82d5003e05dc4a2803280ab0e2c2e783b1156e18c483d83490e7a1d4a019c033092a01543b48a1480ab015403f8179114501fe007890880ab00b4504403385aa007c03f84df006605e41bc85b303be1dbc6e58e1507b6015429a808f91561dd445440558a660154725855f0bee3bc2019c02d001e0b5400f80331422173c55981f7141d00ce03f84df09fe1dbc6e5876d1b8e069c0168381062a392c2638c630abe05340478769131a28341b182b300660012047c2d51b961b844c688a100d21e5c13d8ac080ff00b400782d5003e01fc04780990716173c34e84db07622adc27f86310eee41ec3618b2311960b1446e409980fe003c488408f92361dd434e81d7123101fe016800f11ba003c03f83f305860dec4658085882e160203fc00f120d01b634e8ab7082e017a034c55f1b963c742fb8dcb06ca2b0478e87210a66165c1924053812620d2024c3791061011613680d307a602b404c40439a9a26d411482210e2e34fa018c2af05562e44078400f801e0b5400f85b102ee0992016c2d502ee007a007c2d5003e068c02283190062010c16a801f02ee16c41c480d90ed2074426c800f01de103c136876901b200b2022c2d5003e036402180310ed2074400382d5003e16c430e8389008a0c1402981d5096e12b403483b908b201241dd406989b2024c30e848d09fe3cd43b781090dc2201412a824e80a70b5400f804507c2164c018861d060a010c3b481d109b2001c2d883891d22040c09e80c705620adc03385bd0b92059c094830116b2092429380ed1926103c3118068808b010c018876903a2136416a801f02ee16c430e8389001e0d0c19a825b05fe0424135404385aa007c01884d10c3a0e240d580430632036405b8417017e014c0368d4703aa05a425b84bb042601fc22e80450f0a0bac1778f4d1926191432482750be20fbc15580ed0f62253c1eb822480ff1974325865f0be6185c83d406d83560e2430e831901b202dc05f841700a61da46128e911dd6023c1ea404589a23f4c7eb812507e1010e16a801f0062187402283050142036402181751a8e021403f820d00d905d606c85930c3a0e247488103027a0ac4033816702521da4182830104920f5209ec61d066a0bfc047876704bd011616a801f006213440bb85b10c3a0e240d580d90ed202dc09e81d5096e01143c28acd159e0adc5c885bd14962a7c1a881750bba253c41982430926285a0bac833129e336c2498a4d145a22e407cc37b02fd011616a801f09ee00c406c83890c3a011409e8d4702d2084c0ea84b7082e02dc0ba85b5209241ec1648acf1b9a03e45c8823d129d05d625c89fb1f362db209ec2d5003e00c41c4861d01b2011405b8c25066a096c79581691732019c5d0894e824b108c83d40c398fe1dba039c65d05f9014e26882e905e2014c3a0807308c102fe26883b5027a11e46288460810b021400a404589a20ed409e861f04d201142308423047502de24c817502bd028630e8389035613cc24c80390002) (q (ReplayFast.packedGroup 6 0x2c0158029024622ac028803280e3126c03c40678a72281a022c4d9020d002e0158029071207140ca80d900ce01c425b84ad02ae054c25180f101d204cc005834502d217342e485e10bbe0c84309866a808306943e287c106b500ae50d802b2002263c36a8a08805700a400189bb09a207140ca80d900e2011401584b902ae054c58381890bea0ed4020828b061101e621082f6805707140ca8045096e055c0a9839080532854014802b053e161c03c801b0da602044e0838d09ea2edc76381531e62178c1f683510256020c81987bf0d8602140d0848d0ed6290a042c3070642283c1c980e3058224ea040c02900563b1c0a98f310bc6020c1c684f5176e179403c801b091e136423e840f01e501e62d8802b805201e44c980670b0e26fc512802b143901e6014806700360e6c03c8081135e06044bd408180ce006c2c3848f12e206043b589a880f300a4033801b073601e40408181144d0206033839b138101e6033801b0b0e123c03c82590302288203cc0670b0e123c12c89bc80cf07140ca80d9095a12e40ab81530bca15640dd801480a716c400d404d8006225a014c053009a00a479880d11d8e2c1c041829f00ce041404540678b6204144df899303c62872029c8a7009b00a479880d11d8e2c1c04185b100360a7c27b804d190e1b84395876f1fb209e4082875f01110136014829f09b6013404288890d9222f2026c105005300a40269001141a28944c986d5137d0136014800300e2036426d88a713ca03c4074840f01361404705874e805300a40268ce5003501368008029009a014c450906b06ea41b406a81590052006c24f89750882020443f806700f10206014801b111a0afc03cc60f17d5014e458889311861b54444404d8052006c1198fd8805301c406c84db114601340298029010203c4643840f20d10136451819502a6055c0ff84db01b201c402680790122023404a86bb190d025600186c71311024650f808d9fb21dbc3708f6f01d1022e27b80751419022603a8a32810b136c763814b1e620324452848f08220f3427d876d0e961d6c2058b4d097902063888003003627fc4c48071032a03640ab815301d23ef404082588053021408d8028810b107424784db0006006c03880d901e2103c27d876f010a41cc1e689e2810b000c4c59055140101e603c8a1109ba022400180851416022c4cd818712e5022e3c684dd034a3fac36f86e90f821a0419c862309ba0844255841b03b902260018085034a07fc519899b01463fac20883cd0dbe1b9437087230e8e1dbc1f1842f09f5021600d81ff13e101e600189df09b2282c03c898c8103123414c407f86e61a7404a4029891e00a2033c2bf058221ca032c87f03b221d2029c071032a03640ab8153009b17d431d4037808a064406b85f520720052001c03705aa000c01d801b009a123c48f82d500ce11fc007404d80a60b5400189bb009a00dc01d84d90036019427f406d8ede1ddc37086c301223cca033c053009a00dc16a800f000600ec00d89bb00da1234033848f123d01b626c82d5001e13fc3b787771b961b0c048891b1cb2038448a8f5d10cd01963bb86c30122241a026c03705aa000c00d800f00ca013401b82d50006006c0078065073a237c1ac89bb06ee0c6c01d84d91fb2123c3b78e551b963a6c1ed8679207e164c0f7869d0c1216840de866280cb00dc16a80030076006c4dd800f00a6237c032817b11c901967ec876d0eee1f0436181fa809b11fc472403785aa003c01b812d06de000c4dd837d034e0c6c01d806504c60134247850720960a7404d819f148100de16a8003001e00ec032806d00fe0134247803708fe22da01bc2d5000600ec24789bb001e0d9423f816d006d01fe16a800f17de01b6029806505aa000c01d89bb001e05b4036848d00ce01b42478a0d114e0d6401bca0d012237a401b406d89b213fc3bb86c30122284407088a080cb0b5400189bb001e00ec032847f0112063a032c2d5000600ec4dd800f00a626341ac817b00c9019e0ad845480cb0df404482a5132d014e16a9001001d0136001818f137500e63d987bd1b8e1b0401c403786f2137c338803700c900e60e480379b8e0272001c2d5001e00dc22a84a30c3a0c6c09a8003126e02040cd8207007205aa01bc00305aa003c01b836f025a013418d8dd5053a029425688dd00aa24b403384ff091a3dfc0cd808700a5019e3b78dcb1cb2242a026c2d5001e00dc096836f208e412c14e80a901660c6c052804d06f2019c043807d155e3152033c1a1032e12347a5404d809a28b202ac69d0d1d01362958fd914190126800898c806f00dc4c7402786f20d9426f81a709fe3a4c776876f0dc2372c6ec81b7004e19dc33c8119011a14cc21c83e70e361e3c1e783cd0b5900de00182d5001e00dc026804906c6411c433805510e200141f9837b0b560b0c435808510b901561c585cf09b61b24036886a809300dc024805503e60d84001876f0eee1b846e586c31f4a19e4140807e80ab012416a800f208e06bc1b0804d006e000c48a891b20c2105c18d800509fe16843b786e11b963e947c080670136042430483f51f3a0c02024c361009a00dc00182d5001e0c6c26d84ff0ede1b846e58f8100ce19e408486090b420cac024404d806e0b54007816d034e137c27f876d0ede371c6e5804d06c6) (ReplayFast.packedGroup 6 0x23c0b6819b091a0de4056802680e307f400540458a021db46e3807e8067002c01980710ef603d2019c00b00e200ec00081c300e2002c05e8033081e0114251837909be0054041808701da03240e586ed0dc236e40848ee90339020e2078071001601de26880bd0b720f6471e84bf08d501c6000803300bf1044509404586f200541ab84df060e3abc82e8b948067128c26f80150a021db43b787771b8e1b843618db71b7213bc733400180160004057803b0066244a01dc5b9017a105c04e84410b26047432d40338002005400580af075a136c02f85010ede1b846e58db90066320c78e836d0076241447f8901087208b201dcce5015a0dec4954033802a1b846dc81091b96002c2518ddb1e3a38cc53c40018016000434e80330b72104c20b83eb1ee6025423f8f9c8067002c00080a3002a00cc4dd891306ee04ec01d40338002002c05189130016028c00a803b006623e201dc05f1b7500ce476801d86ee02b2000c00b00020db400e8ffb0686118c0fe401d8076136400582d500ee19bc4dd8015040e007448a81c1123500760d88357003a082412081eb11a1000600580f50152244c00a80010106011424f80b6800300040058015036200cc022c27d09b6042c27d8a29145e1b2c3e386bf0f8a271451685c5008900ce24f82f720d641b42798071015612bc25f842906620cf406a80332056386a054c015016a136c05989bb0152241205acfaf002a002c03b80ad001601dc05a8014816f0bdc227906c816b3ebc05a875f148902d63af8239139d02ce02f801d0a0202b61ae876f19621dda055c159033102a636688fe812713742894047880a033406587230d6e11c42fe841e802b002c45189d5017206e407980e9081e032405480150b360df404989b8802b002c45189d5017203cc2078e1d0d72011c48f801511f902a600588a3008e02e44ea80f3081e03a40648ec11211029642e886306a60b0481a40a385ea3cc476380d501a216dc0a98b07205607d204ec5b90826025405e8f7480f313440a84009801201e204cc6970a3102561ec836881271a9c1b540918a3a1242047c273001502360b68098803f0b5400f400f85aa003a01dc2d50075022e0b680fa811305b4049408182da03fa03ec37b0a8101e6006867c80ef02bc00d406d866a1c3201bc35d006d01a650281d912d500de08d802a80174004005402b89be030c27f400b931e086c005402189ba0082005c00b142500861bd83ae802b136c3be400b8042002c0018629053a047c00a84db0056237c4c0899920661ecc3de8dc70e9239742808973081e00da015c0210c52005400584db07d20cd41a88331053a047c08480c10176000c20b83b700560da4064832f00d201dc03c89c912b201b40f340798c1e40cc3d987b91b8e1c740e5832908a207641734077919a01dc477406991f627bc4dd837d0b12429c4f9848f0c3227c200ac02107d20cd414e811f018202ec31484d5001601a41bc801501920cbc2cd840f01e601f481380de802b39b400a807d01d101a600588dd0016008431483e9066a0a7408f80c10176000c20b83b700560da4064832f1d3601a447c80790c1e01b4469407997d60ddc4dd406d83b21a746a24069803a136c034824b137501a6482892b050a235a015ce6d052e03aa010c021141100a651d8ce513e5008645180210052137c064837903961bb46e3872900d21d44015406986f20d5c26f80c90396371c394839701561bb202fc4111215015634e84170b9e0ec4316805e80931b7c37080751b590086504804900420154045899f0d6a26f202ac0210092002c02a8069001601b40f188dc80db153c46c40698092002c485405590be21ac430806d0ebd014603c889e8043008402882d704de173c25180550d3a12dc25687530b2241e42f540518092014445180690102267c3d7875e8103137c363837909be023c52240698056137c00186c713c50146005800300a2022403488e311d213343af4069835e2472024c049005226ec35a898e8093105c034804880f3076443e40498052228c26f841700921b843b785010dbe371c3e0857b143500a600589088043008450680210052000c3d14029914200860408079004200ac014899306f2137c0468c86805300a467289790f4e3972014c4df19ca26b416b826f0f5e14042078028811709744dd402180f20084672808b0121023636f86e11b8e1dbc046409189be1b2450e408b81160de426f808f8ce21ebc6e3808d8af21402045cce501161ad44df408b882e2894034c2d704de00a62e783c10d3a01a429f8752804301e400189e50052123c0b6802080530d5c1bc84df0052139203cc8a7009a01e411886ec80f301341bc84df0396397403c85011fb2100c11f87c1209a023c448407980f20132044c8db035e23fa042c37711d90206040800b00a2339448640818016000c47e402989fe1dbc6e586e1005101fe72e89ba80f31dbc6e59033114d01d66e387c10af501460058864809310d47b54033828e06b4080402b800625fa014c40d0cf1002e0058ec71e6203445838083005201c4091800309ee00ac03a807e80570414005c0330056002c028854f009101468008a0a801700ac005803300a2006c7d78cc100f206bc19b897080f306941af89bd1322098c15f86710e420f2416c8bea80a3265c0d78a208067))) (q (q (ReplayFast.packedGroup 6 0x44c24c8695140901466ac809d1a7900c6030881d0062023c800800f005a001c04a84171c0e014418688b5022201be37186dd001e026c0a18499012e01bc27c8d59013b089c11a82210b1a333c5c68d4a80df0614037804e812f003c04b409b99fa340467f823509f2061204bcd3d09f2020669f8cfd0932050a028c08f200201844ae4031805a023c8008007082e003c04a8e070d2600ec03080511a7a13e41d28d371a7e010c057865f070600c42f8402d80c200b41174061811e01841c38457005a1a4c0488417031a01540b08073814a00ec31680a9077e16f44e08953132a098c15e82a9121d0186030808f074e02040478457005a20e2030d001011d00d6483898d1372397417986ed057a372c506894d021e088a016c08f200200b4047900101361a4c03980350076025a01ac073011e400404d8035082e025a01ac08f1d0e02ac059808f013a021c0398061015a22d418686df006a25546e3851480c302b42498061029e00d2055c09b00e602aa059c08f200201cc4ae40af8d2a222c15e8894813b0274039808f2002026c34980a912ba00d405780b302920e8449e40b38d2a21f2057c14f092602ac0c980ad8d2a27a2055c695115502a618e859317be17c40b7857701590276039808f2002026c349802700360e942878215012e025404e84930086207204ec813100a010c0ec8fd4812f02044ae407380e607940474073813a023c800809b00e6015404088491012111449c4073811e3a1c0479001013601cc20b809680e7027427b869308ca023c04883872002026c0398097012a20cc05480ab127a0e844a140ab829e124c04880a50c5a0efc2de8193137605cc4bf40a99196124c46e88f911da076415e830d05c60cb46ce82cb015d029683d80a8812f020441940438086197c69a407381220e1c336900109ea12d472f82f5031a3cc47638e5b074a025c149863f015201cc23a85491a910276349808f2002026c05580a500760272055d00100aa0272052c08f1d0e1a4c04790010136029427c809d082e02aa052c0912002119410b809d031a02540b287d710ca053c44b80a510ee0c346958d2f0442348a052c14f10ee029432f80b303b22202059cd211a3e08ac69340af8cae197c72786e6815702ac1d240ad980205bc239821d040102ae80080ab09261f5a055d001070e02446c08ee30cae197c1998e4f0be641ec04e40a98bde17cc2e381f880a31a54028409d81021f5a04dc09b013a381c132409d8136022c04e895c814b34c46928221046a34b45498cc6813b4004132809b874e023e34d8a0880a30144445407d86160ddc51e404d80b60194026807d011a00a402a89bb0cea23e203ec05b00ca013404684930052105c26c84ff0eda371c0478e0700fa23ec28a89f280fb124c26c84ff0eda371c04683591f32241403e809d0041023e02d8065009a124c26c84ff0ede372c370876d1b8e0234014841708ca029405489f3113e241435388e106ca1e5c78e8ac1038e00ec502809b0c121684064898b036603b4141808e8153016c032804d011a0c5447c40a58926136427f876d1b8e02347cc890510c601f42b6809d8b260c3c464404d8052019400d805b0926136427f876f0dc2036420b845300ca00a400d807100fe0132047c7150f61019602d84930052105c26c8465002a0b541af809d00ca0e9c01784ff0ede1ddc6e586c30cf219dc2d084c10d3a015401d8bdf0e2a0c8c0b2808f04a234a416e8d32811f0c2c2448e9b0731019604e835f05aa016c2498029082e13641e184ff0ede372c33c85a100ca1a8c2f785cf17be00ec04a808e80cb02a41af805b0926136427f876f1b9619dc30486790b421ddc36187710dba0f0c04e82d50052105c34e805517be00ec04a8e9d1a8a042416e80650306029445640a9813a00a40c6835f00b6124c26c84ff0ede372c33b86090cf2168404e82d50052105c232801509ee1a7417a8bdf0b22025419185530cd60ecc253409d80b611ec249802909b2119427f87770d8602a4703809d015628bc24489108157119402d849308f6136427f87770d8602a404e80291c0e0c540738906813b00a420b801500e2024c04e80e70ac20ddc4ee40a986be016c24984d909fe1dbc6e586790b4200a420b80a90d4e363c22683a48153016c1e188ab00b6124c26c84ff0eee1b0c1e180a381ce228204ec0291c0e105c00a8a2b01270fa4198829d0176049a047c88d11020a8443b40879d0e0dc2041c8150a862b6203fc0d90712105c2b18267017a104c2e68203056101de74882d304e101c606c83c480bf171404c405b802a20ca022c0bd0b72062c7b0403b882e02f42dc841307b2095c0794033819e3aba00ec76d0f8200cc19b8847003a1f82019c7770d861dbc1af88170fa60ab44104029802a0224419402781aa3c8402d80f0802b4004000c00b008a00ec022800b075a00cc13380270002137c00a827d0a021dbc641833106da024c01440338016011401d8032808b017c038804480bf002c00081c3008a02f42dc841700ee38f4220865b07a62cea022c0270002137c13e80448067000426f8015004e09f4280876f1b961b8400584a306ca3c7433c86d70f2e18242d08109013618d2013c001004e002c01981fc804f017c00a84df0a021ddc3618e67060e1dbc3708db902121db46e38db70296) (ReplayFast.packedGroup 6 0x54004800100160d7401b802b09fe04443b7885900321344053885a802f1f046e38b6718c6413402387028027051445a400d8012001c1af84ff0eee1b0c45080090a0a0c2c3eb400b800222aa004c009011a278400080090116000c0388013001a002c1a980090616000404580070176013420b84db002e0dec0738b370e5216f43e090370c4628f44c2848d0b4238f458785ed12423b7c43c8e2a802f003401a401380060004004808b00e20034005835300120c2c0b6800700261e7c01040138002001c2ad892a801b002c1a98009061600040458003000e137c1bc90971d5e1ca406480b1001a02ec20b80ed002609fc02e81391eb60cc403640138002002404580bb000e002c24484d500263f8c034401380020024003800b09122932006c0010012022c00384df00160c2c1a990970e5a1d2416d87290f82122426a80bb001a40dc3118069144500360008009000e137c005830b06a6425c396874905b62892005c02d14110026003805a800726ec000800d0116000c26e800b0036001c00b801d009a105c013801f09a2004c19b87c50dc222d427f848d11720024210820b02ba178c2fa845b01e5004e0098002803f1374003801305b60cdc3e286e1116a22da00ec00d002e0004703808a802f003400184dd0016006c0038017007e001c19b87c50dc20c9a00bc001001a022c0b6800b006600340b680030016006c009801706821f2c36180e717a9005e00184dd000e13fa009c0070ae10036009800d00060dfc005801b05aa001c00b8029008a3a1c35380950df235946a28d510442201415187cf00820ce200bd00100270034001800b0036001c011801f002e004c00e805f0daa1f4200ec0070016006c000804d09ba0074280840f05aa06ac05e85b900d60f645878e3d07f60f442c985ed0b7a175404c857300621f7a009c0070006002c00d8023003e005c0fe80128047007c41e400d805a000c005801b000e0054014804d018a105c00680130096024a009c3370daa1f14118880c801b210c19b804b0f8a08c442040038016006c1af8007004600040458043005e000c0268417004e22ac45a86e90f7e19e42d08079002600347e88a4c8007001c005801b02da0b5400081430076000a017c0430016006c0038023000200bc1bb82891175010e00080230116381c0008023011605b40058033000e002c00d80230ab60004045816d14760ddc1ff83e9053a17442d0804d066213040be8a508077045408888c08067012c20b8092803f001c00a4017800e00a2005c9bb0016001c00a801f11fa00ec0198043000e005a021c043001621a2021c00b000e005400f88fd000e00b401d803309ba002c1af89130616190a00bc017116900fe2e2809e8077001c00a800b0fdd00d600089228067000400589228033001c026400b9376001c2c48007002a007c000800b004600644fe400b8002008c45d8007002a007c000803313fa0df426f800706be002a019c02d005f00045174023800e0054000884e8033078445a400b861600ca001c6a71a0d0006003800b00060004007400b8016014c003802900aa001c0268029002a002c4dd801906ee00bc011890306b21a7401d806311b6240415f862a805f0064003802900161a7401d86b512fd0066003804d002a002c00188fb104a27c400c849500c627ba00cc37d000e1c02005c007005e022402a8007005e022434e816d00160b54001866d003206ac1c6853b060612d476385c7007601da00cc019005e001c01a8179010a0a2201ac007005e156c34e800b00320c2c04482d5009e00ec01a8063114d00d64378893007e222200cc007005e022402a8007005e022434e82d5000600ec20b8043060600640318034809f001c26c8489092601f443040318b3a12641e88edf0aea3aa2017c02f000e00c41818065107100c60018007000100be00380150fd601cc00582d50006001c34e80150052015402187d90fda205c01d80190062201a005c0070052013c16a802f00ca1a7402a803b00160c2c030805113a6268401f892080c3001c005855b009e00a402a8065005e135405d80610c6601a4486400b800e00a434e82d500760154032802f002a013c005805100de1fd2005c04f000e0054014802f0d3a015416a803b01021fcc00587e70c1e0afc6024081809e01ce003801500521a7402a82d50076000c041406f903e1ad4407406986160d4c00384df06f2425c10c83ff147a1cb40a585a1091a1d24833873f0a0101861858353000e136c3978561075e1ca424a8dc7125239744ed404f800e00a402180510606013a028c63309e206a433684210b3a126424083d107a621e429881390aea1a447ad404f8086001c01482d50006105c3ba869d003200ec01ac5bd0069010e003800300ca283a005c00700161f92016c007005900c62de8e5d0cf60bca016ce070051000e0038003031a00a2001c4570122000c35180070052013420b805500e5000e00381e5000500261c28fca800f023c743808f005a40040038061001e00c4349803b025e023c0169001000e105c007809500c200c40a4805109f21a4c1d283071c0e04dc0b1800900de3e02004c061005a023c80080071c0e003c04a803101021a4c01d8149074a010c0b18137082e04240898069093200247c2804e80d31a540344081801e058c09b80811a7e)) (q (ReplayFast.packedGroup 5 0x1a7c00588a28013001450480070006002450d400da0be0002003c00108320014504902d0a1a417c25086a5082a20cc50b8a15099e284c20e88a3000e069437484e109550016000905f142e00043548419205a14343d48fef1066128432f89e1000a2852004c90910660004006830f129e1a5c0048f25004a2c9a004c0010d2e0c3c4a78009004a4132004c00109d612743e287c90dc21bcc63181710dae0022006c90909d220cc000837b06b21a5c1ef8395166e285c394872b093a371c5b3800109d613a40d384850836101438d400b89961bdc50a40098a12228a003c8a317a22852002c4e30be5000e81680019432001c0008015001d0006001800d010e001447e800700120044014800b09a2000c0008499014e1f1437680a08017001c004800109ba002c470800513ed0046003804d000a27e2005c00109ba00241b28007009a00a400a80050fd220b41c08049001620ac01c84428017001c00a80050fd2000426e8009000600a40268049001a002c401824d16ce06d46314001800a00044fe400d8006004429c80070012004c26e800d11c20d940018029002201fc06c8417009a00144f8898914060dec07c86710b7a1f042a29037068609bc3118c93002e16341f085ed0cfe0b8200bd07b0a4e16442f6400d80060044003804d002a0014006401380060044003804d000a00040334011800e00240028011002605e447e4013800a27aa008c007000a0054413400d8a7220b2005c0bd0a8d00260048897000b00240018007000a123400a8029001a105c00584d10026137400b88b50222016436f86e10dd203746e387c10ede1efc30485011582168400c84210142117422c807b007a057c09f891300221a9c2f985ef1c56172431784868033001c0268003145a01d40438920802f001c014848d09a2000c00a80170842015c3e286ed014214e43f74017800e013400a884c8027000450d400b800600340038ce5002a001400b8019116a002c26e80490025002e003800d19ca002a00cc007001a339400a884a802f001c02680151f6e215a009c5390f3d003600488a28017000451240058006001c002800b09ba003427f876f0dc222d400380150fd6013429c8838801b001400680090006021c432400d800e005400584dd0019002e0038013000a00240018001000e21c429c800a8027004c0028007002a000c00087f7009a14e442d400b809a230a002c00b002e006c00c8381000e00a472585bd06be00142d084170949006626f8009000e006427f401b802e001c00a80090fad005e26f81a7000e0d7401b802b09fe045c08680170ed900663bb86c30145002e26f80070052) (ReplayFast.packedGroup 0 0x8419000a28240038909000620cc0068a171f321bb4370800909da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26230 : (runProg 6 (evenMask 217) (s26230,get4 s26230 0) p26230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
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
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  intro h16 h27 h36 h39 h46 h62 h72 h80 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u17 := (R (R (R (R Z4473 u27 27) u36 36) u91 91) u100 100)
  have u81 := (R (R (R (R Z4474 u27 27) u36 36) u91 91) u100 100)
  have u33 := (R (R (R (R Z4475 u27 27) u36 36) u91 91) u100 100)
  have u97 := (R (R (R (R Z4476 u27 27) u36 36) u91 91) u100 100)
  have good : Claims4 f s26230 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4952,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z934 u81 81),Z5624,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u39 Z1984 39),Z6438,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u113 Z2921 113)⟩,⟨⟨Z175,(R (R Z5090 u27 27) u91 91),Z175,Z175⟩,⟨Z1111,Z5994,Z1111,Z1111⟩,⟨Z2236,Z6588,Z2236,Z2236⟩,(R Z3234 u61 61)⟩,⟨⟨(R u65 Z441 65),Z5240,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,Z6132,Z1357,Z1357⟩,⟨(R (R Z2459 u16 16) u46 46),(R (R Z7194 u16 16) u80 80),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,Z3500⟩,⟨⟨Z585,Z5432,Z585,Z585⟩,⟨(R u29 Z1569 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R Z7461 u16 16) u80 80),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4978,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z990,(R (R Z5679 u27 27) u91 91),Z990,Z990⟩,⟨(R u109 Z2110 109),(R Z6472 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2997 u126 126)⟩,⟨⟨Z265,(R (R Z5127 u27 27) u91 91),Z265,Z265⟩,⟨Z1154,Z6028,Z1154,Z1154⟩,⟨(R u124 Z2280 124),Z6632,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u124 Z3297 124)⟩,⟨⟨Z488,(R (R Z5271 u36 36) u100 100),Z488,Z488⟩,⟨(R u124 Z1459 124),(R (R Z6176 u16 16) u80 80),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u113 Z2508 113),(R Z7308 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3589⟩,⟨⟨(R Z617 u80 80),(R (R Z5467 u36 36) u100 100),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z6330 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2734,Z7551,Z2734,Z2734⟩,Z3848⟩⟩,⟨⟨⟨Z87,Z5005,Z87,Z87⟩,⟨Z1007,(R (R Z5754 u36 36) u100 100),Z1007,Z1007⟩,⟨Z2156,Z6512,Z2156,Z2156⟩,(R u124 Z3083 124)⟩,⟨⟨Z291,Z5177,Z291,Z291⟩,⟨Z1206,Z6062,Z1206,Z1206⟩,⟨(R u109 Z2323 109),Z6694,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3337⟩,⟨⟨Z507,(R (R Z5330 u36 36) u100 100),Z507,Z507⟩,⟨(R u93 Z1492 93),Z6212,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2550 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3647⟩,⟨⟨Z722,(R (R Z5526 u27 27) u91 91),Z722,Z722⟩,⟨Z1765,Z6366,Z1765,Z1765⟩,Z2802,Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5059,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1041 u88 88),Z5960,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2187,Z6552,Z2187,Z2187⟩,(R u124 Z3099 124)⟩,⟨⟨(R u72 Z380 72),(R (R Z5212 u36 36) u100 100),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1327,Z6094,Z1327,Z1327⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6863,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3452⟩,⟨⟨(R Z559 u91 91),(R (R Z5377 u36 36) u100 100),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1508 29),Z6256,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2587 49),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3729⟩,⟨⟨(R Z906 u17 17),(R (R (R (R Z5588 u27 27) u36 36) u91 91) u100 100),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1945 u46 46),(R Z6404 u88 88),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u120 Z2874 120),Z4920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4956 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z960 u17 17) u27 27),(R (R (R (R Z5653 u27 27) u36 36) u91 91) u100 100),(R (R Z960 u17 17) u27 27),(R (R Z960 u17 17) u27 27)⟩,⟨(R u39 Z1998 39),Z6446,(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2946⟩,⟨⟨(R Z191 u100 100),Z5096,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1128,Z6002,Z1128,Z1128⟩,⟨Z2240,Z6596,Z2240,Z2240⟩,Z3258⟩,⟨⟨Z459,(R (R (R (R Z5248 u27 27) u36 36) u91 91) u100 100),Z459,Z459⟩,⟨Z1424,Z6140,Z1424,Z1424⟩,⟨(R Z2483 u80 80),(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3531⟩,⟨⟨Z595,Z5437,Z595,Z595⟩,⟨(R u93 Z1593 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R Z7468 u16 16) u80 80),(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z2653 u36 36) u56 56) u60 60)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4982,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z995,(R (R Z5708 u36 36) u100 100),Z995,Z995⟩,⟨(R u109 Z2122 109),(R Z6482 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3020 u60 60)⟩,⟨⟨(R u72 Z275 72),(R (R Z5132 u27 27) u91 91),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1172,Z6036,Z1172,Z1172⟩,⟨(R u45 Z2302 45),Z6644,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R u124 Z3309 124)⟩,⟨⟨Z495,Z5292,Z495,Z495⟩,⟨(R u29 Z1473 29),Z6184,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2522,Z7319,Z2522,Z2522⟩,Z3614⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5480,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1712,(R (R Z6340 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u62 Z2752 62),(R Z7636 u88 88),(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5012 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1018,(R (R Z5773 u36 36) u100 100),Z1018,Z1018⟩,⟨Z2166,Z6524,Z2166,Z2166⟩,(R u124 Z3087 124)⟩,⟨⟨Z300,Z5195,Z300,Z300⟩,⟨(R (R Z1226 u8 8) u56 56),Z6070,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u109 Z2328 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3353⟩,⟨⟨Z511,Z5346,Z511,Z511⟩,⟨(R u93 Z1496 93),Z6224,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2554 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3677⟩,⟨⟨(R Z747 u16 16),Z5535,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z6378,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,(R u120 Z2817 120),Z3885⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5063 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2197,Z6562,Z2197,Z2197⟩,(R u124 Z3103 124)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z5221,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1335,(R (R Z6109 u16 16) u80 80),Z1335,Z1335⟩,⟨(R u45 Z2398 45),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3458⟩,⟨⟨(R Z563 u91 91),Z5389,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1528 93),Z6264,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2591 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3741⟩,⟨⟨Z921,(R (R Z5597 u27 27) u91 91),Z921,Z921⟩,⟨Z1962,Z6412,Z1962,Z1962⟩,(R u120 Z2883 120),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4965,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,(R (R Z5662 u27 27) u91 91),Z972,Z972⟩,⟨(R u39 Z2032 39),(R Z6454 u88 88),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u65 Z221 65),(R (R Z5105 u36 36) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1143 u88 88),Z6012,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2246,Z6604,Z2246,Z2246⟩,Z3263⟩,⟨⟨Z471,(R (R Z5257 u27 27) u91 91),Z471,Z471⟩,⟨(R (R Z1437 u27 27) u60 60),Z6148,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u49 Z2490 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3546⟩,⟨⟨Z605,(R (R Z5445 u27 27) u91 91),Z605,Z605⟩,⟨(R Z1627 u16 16),(R (R Z6314 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R (R Z7476 u16 16) u80 80),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4991 u27 27) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,Z5718,Z999,Z999⟩,⟨Z2139,(R Z6490 u88 88),Z2139,Z2139⟩,(R u124 Z3030 124)⟩,⟨⟨Z282,Z5142,Z282,Z282⟩,⟨(R Z1195 u88 88),(R (R Z6044 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2315 109),Z6658,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3324⟩,⟨⟨Z499,Z5314,Z499,Z499⟩,⟨(R u93 Z1484 93),Z6196,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2526 49),(R Z7336 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3620⟩,⟨⟨Z671,(R (R Z5509 u27 27) u91 91),Z671,Z671⟩,⟨(R Z1737 u33 33),(R (R Z6348 u16 16) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u120 Z2764 120),(R Z7677 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5022,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1025,Z5842,Z1025,Z1025⟩,⟨Z2177,Z6534,Z2177,Z2177⟩,(R u124 Z3091 124)⟩,⟨⟨(R u72 Z328 72),Z5199,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1287 93),Z6078,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2360 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3375⟩,⟨⟨(R Z536 u27 27),(R (R Z5354 u27 27) u91 91),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1500,Z6238,Z1500,Z1500⟩,⟨(R u113 Z2558 113),(R (R Z7422 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3691⟩,⟨⟨(R Z773 u80 80),(R (R Z5544 u36 36) u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u109 Z1905 109),Z6386,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2828,Z4906⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5072,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1091 u81 81),Z5978,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z2205,Z6570,Z2205,Z2205⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R (R Z5225 u36 36) u100 100),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1347,Z6116,Z1347,Z1347⟩,⟨(R u109 Z2420 109),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3464⟩,⟨⟨Z568,(R (R Z5419 u27 27) u91 91),Z568,Z568⟩,⟨(R u93 Z1534 93),Z6276,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2605 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3760⟩,⟨⟨Z926,Z5602,Z926,Z926⟩,⟨Z1971,Z6420,Z1971,Z1971⟩,(R u120 (R Z2891 u88 88) 120),Z4928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4969 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z985 u81 81),(R (R (R (R Z5667 u27 27) u36 36) u91 91) u100 100),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u120 (R u72 Z2076 72) 120),(R Z6462 u88 88),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,(R u124 Z2986 124)⟩,⟨⟨Z244,Z5116,Z244,Z244⟩,⟨(R Z1147 u88 88),Z6020,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u124 Z2271 124),Z6614,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3274⟩,⟨⟨Z477,Z5262,Z477,Z477⟩,⟨(R u124 Z1454 124),Z6164,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u49 Z2499 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3555⟩,⟨⟨(R Z613 u80 80),Z5457,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1631 u16 16),(R (R Z6322 u16 16) u80 80),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2708 113),(R (R Z7487 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4996 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,Z5733,Z1003,Z1003⟩,⟨Z2146,Z6498,Z2146,Z2146⟩,(R u124 Z3079 124)⟩,⟨⟨(R u72 Z287 72),(R (R Z5151 u36 36) u100 100),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1199 u88 88),Z6052,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2319 109),Z6672,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3328⟩,⟨⟨Z503,Z5318,Z503,Z503⟩,⟨(R u93 Z1488 93),Z6204,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2530 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3637⟩,⟨⟨(R Z718 u80 80),(R (R Z5521 u27 27) u91 91),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1760 u97 97) u100 100),Z6358,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,(R u120 Z2776 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5041,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1036 u88 88),Z5942,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2183,Z6542,Z2183,Z2183⟩,(R u124 Z3095 124)⟩,⟨⟨(R u72 Z334 72),Z5208,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1317,Z6086,Z1317,Z1317⟩,⟨(R u45 Z2383 45),Z6812,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3424⟩,⟨⟨Z545,Z5366,Z545,Z545⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6246 u88 88),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2577 49),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3710⟩,⟨⟨Z894,Z5558,Z894,Z894⟩,⟨Z1936,Z6394,Z1936,Z1936⟩,(R u120 Z2868 120),Z4910⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z5078 u36 36) u100 100),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1102,Z5986,Z1102,Z1102⟩,⟨Z2223,Z6578,Z2223,Z2223⟩,(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩,⟨⟨(R u1 Z414 1),(R (R Z5235 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1353,(R Z6124 u88 88),Z1353,Z1353⟩,⟨Z2452,(R (R Z7076 u16 16) u80 80),Z2452,Z2452⟩,Z3491⟩,⟨⟨Z575,Z5424,Z575,Z575⟩,⟨(R u29 Z1556 29),Z6284,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2615 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3765⟩,⟨⟨(R Z930 u81 81),(R (R Z5611 u36 36) u100 100),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1975,Z6428,Z1975,Z1975⟩,(R u49 Z2901 49),Z4937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4953,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z957 u17 17) u27 27),Z5632,(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,⟨(R u39 Z1987 39),Z6440,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u72 Z178 72),Z5091,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1114,Z5996,Z1114,Z1114⟩,⟨Z2237,Z6590,Z2237,Z2237⟩,(R Z3235 u61 61)⟩,⟨⟨(R u65 Z446 65),Z5241,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,Z6134,Z1358,Z1358⟩,⟨(R (R Z2461 u16 16) u46 46),(R (R Z7195 u16 16) u80 80),(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩,Z3505⟩,⟨⟨(R Z588 u16 16),(R (R Z5433 u36 36) u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7462 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4979 u27 27) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,(R (R Z5687 u27 27) u91 91),Z992,Z992⟩,⟨(R u109 Z2115 109),(R Z6476 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2999⟩,⟨⟨Z267,(R (R (R (R Z5128 u27 27) u36 36) u91 91) u100 100),Z267,Z267⟩,⟨Z1155,Z6030,Z1155,Z1155⟩,⟨(R u124 Z2284 124),Z6636,(R u124 Z2284 124),(R u124 Z2284 124)⟩,(R u120 Z3299 120)⟩,⟨⟨Z489,(R (R Z5276 u36 36) u100 100),Z489,Z489⟩,⟨(R Z1460 u91 91),Z6178,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u113 Z2511 113),Z7309,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3591⟩,⟨⟨Z618,(R (R Z5472 u36 36) u100 100),Z618,Z618⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6332 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u62 Z2742 62),Z7556,(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3850⟩⟩,⟨⟨⟨Z88,Z5006,Z88,Z88⟩,⟨Z1008,(R (R Z5755 u36 36) u100 100),Z1008,Z1008⟩,⟨(R Z2158 u46 46),Z6516,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u124 Z3084 124)⟩,⟨⟨Z292,Z5182,Z292,Z292⟩,⟨Z1212,Z6064,Z1212,Z1212⟩,⟨(R u109 Z2324 109),Z6696,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3339⟩,⟨⟨Z508,(R (R Z5340 u27 27) u91 91),Z508,Z508⟩,⟨(R u93 Z1493 93),Z6216,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2551 113),(R (R Z7406 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3649⟩,⟨⟨Z724,(R (R Z5531 u27 27) u91 91),Z724,Z724⟩,⟨(R (R Z1789 u33 33) u36 36),Z6368,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R u39 Z2804 39),Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5060,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),Z5962,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2188,Z6554,Z2188,Z2188⟩,(R u124 Z3100 124)⟩,⟨⟨(R u72 Z383 72),Z5213,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1328,Z6096,Z1328,Z1328⟩,⟨(R u45 Z2395 45),Z6868,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3454⟩,⟨⟨Z560,(R (R Z5381 u36 36) u100 100),Z560,Z560⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6258,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2588 49),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3733⟩,⟨⟨(R Z907 u17 17),(R (R Z5589 u27 27) u91 91),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R Z1946 u46 46),Z6406,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u120 Z2877 120),Z4921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4957,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z962 u17 17) u27 27),(R (R Z5654 u27 27) u91 91),(R (R Z962 u17 17) u27 27),(R (R Z962 u17 17) u27 27)⟩,⟨(R u39 Z2001 39),Z6448,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u62 Z2952 62)⟩,⟨⟨Z194,Z5101,Z194,Z194⟩,⟨Z1139,Z6004,Z1139,Z1139⟩,⟨Z2241,Z6598,Z2241,Z2241⟩,Z3259⟩,⟨⟨Z460,(R (R Z5249 u27 27) u91 91),Z460,Z460⟩,⟨Z1425,Z6142,Z1425,Z1425⟩,⟨(R Z2485 u80 80),(R (R Z7296 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3540⟩,⟨⟨Z599,Z5442,Z599,Z599⟩,⟨(R u93 Z1594 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R Z7470 u16 16) u80 80),(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z2654 u36 36) u56 56) u60 60)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4984,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z996,(R (R Z5710 u36 36) u100 100),Z996,Z996⟩,⟨(R Z2133 u97 97),(R Z6484 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R (R Z3023 u27 27) u60 60)⟩,⟨⟨(R u72 Z276 72),(R (R Z5137 u27 27) u91 91),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1187,Z6038,Z1187,Z1187⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6648,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3317⟩,⟨⟨Z496,Z5297,Z496,Z496⟩,⟨(R u29 Z1475 29),(R Z6188 u88 88),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2523 49),Z7321,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3615⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5488,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1733 u33 33) u36 36),(R (R Z6342 u16 16) u80 80),(R (R Z1733 u33 33) u36 36),(R (R Z1733 u33 33) u36 36)⟩,⟨(R u62 Z2754 62),(R Z7637 u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5014 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1019,(R (R Z5774 u36 36) u100 100),Z1019,Z1019⟩,⟨Z2171,Z6526,Z2171,Z2171⟩,(R u124 Z3088 124)⟩,⟨⟨(R u39 Z315 39),(R (R Z5196 u27 27) u91 91),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1254,Z6072,Z1254,Z1254⟩,⟨(R u109 Z2356 109),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3357⟩,⟨⟨Z512,Z5351,Z512,Z512⟩,⟨(R u93 Z1497 93),Z6228,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2555 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3680⟩,⟨⟨(R Z748 u16 16),Z5536,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6380,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u120 Z2818 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5064,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2198,Z6564,Z2198,Z2198⟩,(R u124 Z3104 124)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z5222,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1336,(R (R Z6110 u16 16) u80 80),Z1336,Z1336⟩,⟨(R u109 Z2409 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3460⟩,⟨⟨(R Z564 u91 91),Z5402,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u93 Z1529 93),Z6268,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2602 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3756⟩,⟨⟨Z922,(R (R Z5598 u36 36) u100 100),Z922,Z922⟩,⟨Z1963,Z6414,Z1963,Z1963⟩,(R u120 (R Z2888 u88 88) 120),(R (R Z4925 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4966,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z981,(R (R (R (R Z5663 u27 27) u36 36) u91 91) u100 100),Z981,Z981⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),(R Z6456 u88 88),(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,(R u124 Z2975 124)⟩,⟨⟨(R u65 Z227 65),Z5109,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),Z6014,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2249,Z6606,Z2249,Z2249⟩,Z3264⟩,⟨⟨Z472,(R (R Z5258 u36 36) u100 100),Z472,Z472⟩,⟨Z1451,Z6152,Z1451,Z1451⟩,⟨(R u49 Z2492 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3547⟩,⟨⟨Z606,(R (R Z5447 u27 27) u91 91),Z606,Z606⟩,⟨Z1628,(R (R Z6316 u16 16) u80 80),Z1628,Z1628⟩,⟨(R u124 (R u120 Z2672 120) 124),(R (R Z7477 u16 16) u80 80),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4992 u27 27) u36 36) u91 91) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1000,Z5719,Z1000,Z1000⟩,⟨Z2140,(R Z6492 u88 88),Z2140,Z2140⟩,(R u124 Z3031 124)⟩,⟨⟨(R u72 Z284 72),Z5147,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1196 u88 88),Z6046,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2316 109),Z6660,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3325⟩,⟨⟨Z500,(R (R Z5315 u27 27) u91 91),Z500,Z500⟩,⟨(R u93 Z1485 93),Z6198,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2527 49),Z7352,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3632⟩,⟨⟨(R Z692 u16 16),Z5510,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1755,Z6350,Z1755,Z1755⟩,⟨Z2770,Z7712,Z2770,Z2770⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5023,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1029,Z5856,Z1029,Z1029⟩,⟨Z2178,Z6536,Z2178,Z2178⟩,(R u124 Z3092 124)⟩,⟨⟨(R u72 Z329 72),Z5201,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R (R Z1304 u81 81) u91 91),Z6080,(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨(R u109 Z2362 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3378⟩,⟨⟨Z539,(R (R Z5357 u27 27) u91 91),Z539,Z539⟩,⟨(R u29 Z1501 29),Z6240,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2574,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2574,Z2574⟩,Z3697⟩,⟨⟨(R Z774 u80 80),(R (R Z5545 u36 36) u100 100),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u109 Z1906 109),Z6388,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2831,Z4907⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5073,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1095,Z5980,Z1095,Z1095⟩,⟨Z2209,Z6572,Z2209,Z2209⟩,(R u62 Z3169 62)⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z5226,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1348,Z6118,Z1348,Z1348⟩,⟨(R u109 Z2421 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3465⟩,⟨⟨Z569,Z5420,Z569,Z569⟩,⟨(R Z1552 u126 126),Z6278,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2612 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3762⟩,⟨⟨Z927,Z5607,Z927,Z927⟩,⟨Z1972,Z6422,Z1972,Z1972⟩,(R u120 (R Z2892 u88 88) 120),Z4930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4970,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z986 u81 81) u91 91),(R (R (R (R Z5671 u27 27) u36 36) u91 91) u100 100),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨Z2083,(R Z6464 u88 88),Z2083,Z2083⟩,(R u124 Z2987 124)⟩,⟨⟨Z247,Z5120,Z247,Z247⟩,⟨Z1148,Z6022,Z1148,Z1148⟩,⟨Z2272,Z6616,Z2272,Z2272⟩,(R u62 Z3280 62)⟩,⟨⟨Z478,Z5267,Z478,Z478⟩,⟨(R u124 Z1455 124),Z6170,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7305 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3559⟩,⟨⟨(R Z614 u80 80),Z5458,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1632 u16 16),(R (R Z6324 u16 16) u80 80),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2719 113),(R Z7501 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5001 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1004,Z5737,Z1004,Z1004⟩,⟨Z2150,Z6500,Z2150,Z2150⟩,(R u124 Z3080 124)⟩,⟨⟨(R u72 Z288 72),(R (R Z5156 u36 36) u100 100),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1200,(R Z6054 u88 88),Z1200,Z1200⟩,⟨(R u109 Z2320 109),Z6676,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3331⟩,⟨⟨Z504,Z5321,Z504,Z504⟩,⟨(R u93 Z1489 93),Z6206,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2531 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3639⟩,⟨⟨(R Z719 u80 80),(R (R (R (R Z5522 u27 27) u36 36) u91 91) u100 100),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1761 u97 97) u100 100),Z6360,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,(R Z2785 u126 126),Z3877⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5046,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1037 u88 88),Z5950,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2184,Z6544,Z2184,Z2184⟩,(R u124 Z3096 124)⟩,⟨⟨Z340,Z5209,Z340,Z340⟩,⟨Z1321,Z6088,Z1321,Z1321⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6822 u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3427⟩,⟨⟨Z547,(R (R Z5373 u36 36) u100 100),Z547,Z547⟩,⟨(R u29 Z1505 29),(R Z6248 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2578 49),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3716⟩,⟨⟨Z900,Z5566,Z900,Z900⟩,⟨Z1937,Z6396,Z1937,Z1937⟩,(R u120 Z2869 120),Z4912⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5079,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1105,Z5988,Z1105,Z1105⟩,⟨Z2224,Z6580,Z2224,Z2224⟩,(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩,⟨⟨(R u1 Z415 1),Z5236,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1354,Z6126,Z1354,Z1354⟩,⟨(R Z2456 u46 46),(R (R Z7080 u16 16) u80 80),(R Z2456 u46 46),(R Z2456 u46 46)⟩,Z3495⟩,⟨⟨Z579,Z5425,Z579,Z579⟩,⟨(R u29 Z1557 29),Z6292,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2616 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3767⟩,⟨⟨(R Z931 u81 81),(R (R Z5612 u36 36) u100 100),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1976,Z6432,Z1976,Z1976⟩,(R u49 Z2902 49),(R (R Z4942 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4954 u27 27) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z958 u17 17) u27 27),Z5637,(R (R Z958 u17 17) u27 27),(R (R Z958 u17 17) u27 27)⟩,⟨(R u39 Z1993 39),Z6442,(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u72 Z179 72),(R (R Z5092 u36 36) u100 100),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1116,Z5998,Z1116,Z1116⟩,⟨Z2238,Z6592,Z2238,Z2238⟩,(R Z3237 u61 61)⟩,⟨⟨(R u65 Z447 65),Z5246,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1359,Z6136,Z1359,Z1359⟩,⟨Z2478,(R (R Z7196 u16 16) u80 80),Z2478,Z2478⟩,Z3506⟩,⟨⟨(R Z591 u16 16),Z5434,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1582 93),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2651 u36 36) u56 56),(R (R Z7466 u16 16) u80 80),(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4980,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z993,(R (R Z5692 u27 27) u91 91),Z993,Z993⟩,⟨(R u109 Z2116 109),(R Z6478 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3011⟩,⟨⟨(R Z268 u8 8),(R (R Z5129 u27 27) u91 91),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1158,Z6032,Z1158,Z1158⟩,⟨(R u124 Z2287 124),Z6638,(R u124 Z2287 124),(R u124 Z2287 124)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z491,Z5279,Z491,Z491⟩,⟨(R u29 Z1468 29),Z6180,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2515 113),Z7313,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3596⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5474,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6334 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u62 Z2743 62),(R Z7577 u88 88),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5007,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1009,(R (R Z5760 u36 36) u100 100),Z1009,Z1009⟩,⟨(R Z2159 u46 46),Z6518,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u124 Z3085 124)⟩,⟨⟨Z293,Z5193,Z293,Z293⟩,⟨(R (R Z1224 u8 8) u56 56),Z6066,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u109 Z2325 109),Z6700,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3351⟩,⟨⟨Z509,(R (R Z5342 u36 36) u100 100),Z509,Z509⟩,⟨(R u93 Z1494 93),Z6220,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2552 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3672⟩,⟨⟨Z741,(R (R Z5532 u36 36) u100 100),Z741,Z741⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z6374,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,(R u39 Z2807 39),Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5061 u27 27) u91 91),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1065 u17 17),Z5964,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z2189,Z6556,Z2189,Z2189⟩,(R u124 Z3101 124)⟩,⟨⟨(R u72 Z386 72),Z5215,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1330,Z6106,Z1330,Z1330⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6873,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3455⟩,⟨⟨(R Z561 u91 91),Z5383,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6260,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2589 49),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3735⟩,⟨⟨(R Z908 u17 17),(R (R Z5591 u27 27) u91 91),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1948 u46 46),Z6408,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u120 Z2878 120),Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4959,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z968,(R (R Z5656 u27 27) u91 91),Z968,Z968⟩,⟨(R u39 Z2003 39),(R Z6450 u88 88),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u62 Z2963 62)⟩,⟨⟨(R u1 Z195 1),(R (R Z5103 u27 27) u91 91),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1140,Z6006,Z1140,Z1140⟩,⟨Z2242,Z6600,Z2242,Z2242⟩,Z3260⟩,⟨⟨Z465,(R (R Z5251 u27 27) u91 91),Z465,Z465⟩,⟨Z1427,Z6144,Z1427,Z1427⟩,⟨(R Z2486 u80 80),(R (R Z7298 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3542⟩,⟨⟨Z600,(R (R Z5443 u27 27) u91 91),Z600,Z600⟩,⟨(R u93 Z1595 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u124 (R u120 Z2659 120) 124),(R (R Z7471 u16 16) u80 80),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4985,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,(R (R Z5711 u36 36) u100 100),Z997,Z997⟩,⟨Z2136,(R Z6486 u88 88),Z2136,Z2136⟩,(R u124 Z3026 124)⟩,⟨⟨(R u72 Z277 72),(R (R Z5138 u36 36) u100 100),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1190,Z6040,Z1190,Z1190⟩,⟨(R u109 Z2313 109),Z6652,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3318⟩,⟨⟨Z497,Z5302,Z497,Z497⟩,⟨(R u29 Z1477 29),Z6192,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2524 49),Z7325,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3618⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5493,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1735 u33 33) u36 36),(R (R Z6344 u16 16) u80 80),(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨(R Z2757 u56 56),(R Z7667 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5015 u36 36) u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1023,(R (R Z5778 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2175,Z6528,Z2175,Z2175⟩,(R u124 Z3089 124)⟩,⟨⟨(R u39 Z318 39),Z5197,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R (R Z1278 u17 17) u27 27),Z6074,(R (R Z1278 u17 17) u27 27),(R (R Z1278 u17 17) u27 27)⟩,⟨(R u109 Z2357 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3359⟩,⟨⟨Z513,(R (R Z5352 u27 27) u91 91),Z513,Z513⟩,⟨(R u93 Z1498 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2556 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3682⟩,⟨⟨(R Z771 u80 80),Z5541,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6382,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u120 Z2820 120),Z4904⟩⟩,⟨⟨⟨Z139,Z5066,Z139,Z139⟩,⟨(R u93 Z1082 93),Z5974,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2199,Z6566,Z2199,Z2199⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z5223 u27 27) u91 91),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1341,(R (R Z6112 u16 16) u80 80),Z1341,Z1341⟩,⟨(R u109 Z2411 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3462⟩,⟨⟨Z565,Z5407,Z565,Z565⟩,⟨(R u93 Z1531 93),Z6270,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2603 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3758⟩,⟨⟨Z923,Z5599,Z923,Z923⟩,⟨Z1966,Z6416,Z1966,Z1966⟩,(R u120 (R Z2889 u88 88) 120),Z4926⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4967 u27 27) u91 91),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z983 u81 81) u91 91),(R (R (R (R Z5665 u27 27) u36 36) u91 91) u100 100),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨(R u120 Z2070 120),(R Z6458 u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u65 Z232 65),Z5114,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),Z6016,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2255,Z6608,Z2255,Z2255⟩,(R u62 Z3267 62)⟩,⟨⟨Z475,Z5259,Z475,Z475⟩,⟨(R u124 Z1452 124),Z6154,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2495 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3550⟩,⟨⟨Z611,(R (R Z5448 u27 27) u91 91),Z611,Z611⟩,⟨(R Z1629 u16 16),(R (R Z6318 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2681,(R (R Z7478 u16 16) u80 80),Z2681,Z2681⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4993 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1001,Z5724,Z1001,Z1001⟩,⟨Z2144,Z6494,Z2144,Z2144⟩,(R u124 Z3033 124)⟩,⟨⟨(R u72 Z285 72),(R (R Z5148 u36 36) u100 100),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1197 u88 88),Z6048,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2317 109),Z6664,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3326⟩,⟨⟨Z501,Z5316,Z501,Z501⟩,⟨(R u93 Z1486 93),Z6200,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2528 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3633⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z5511 u36 36) u100 100),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1756,Z6352,Z1756,Z1756⟩,(R u120 Z2772 120),Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5028,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1030,Z5886,Z1030,Z1030⟩,⟨Z2180,Z6538,Z2180,Z2180⟩,(R u124 Z3093 124)⟩,⟨⟨(R u72 Z331 72),Z5202,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1307,Z6082,Z1307,Z1307⟩,⟨(R u109 Z2364 109),(R (R Z6792 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3413⟩,⟨⟨Z542,(R (R Z5362 u27 27) u91 91),Z542,Z542⟩,⟨(R u29 Z1502 29),Z6242,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2575,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2575,Z2575⟩,Z3704⟩,⟨⟨Z776,(R (R Z5546 u36 36) u100 100),Z776,Z776⟩,⟨(R (R Z1920 u97 97) u103 103),Z6390,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R Z2839 u103 103),Z4908⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5074,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1096,(R Z5982 u88 88),Z1096,Z1096⟩,⟨Z2211,Z6574,Z2211,Z2211⟩,(R u62 (R (R Z3179 u46 46) u61 61) 62)⟩,⟨⟨Z406,Z5229,Z406,Z406⟩,⟨Z1349,Z6120,Z1349,Z1349⟩,⟨(R u109 Z2424 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3488⟩,⟨⟨Z573,(R (R Z5421 u36 36) u100 100),Z573,Z573⟩,⟨Z1553,Z6280,Z1553,Z1553⟩,⟨(R u113 Z2613 113),(R (R Z7452 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3763⟩,⟨⟨Z928,(R (R Z5608 u36 36) u100 100),Z928,Z928⟩,⟨Z1973,Z6424,Z1973,Z1973⟩,Z2893,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4972,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z988 u81 81) u91 91),(R (R Z5673 u27 27) u91 91),(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨(R u45 Z2084 45),(R Z6468 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z2988 124)⟩,⟨⟨Z255,Z5121,Z255,Z255⟩,⟨Z1149,Z6024,Z1149,Z1149⟩,⟨(R u124 Z2274 124),Z6620,(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z483,(R (R Z5268 u36 36) u100 100),Z483,Z483⟩,⟨(R u124 Z1457 124),Z6172,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u113 Z2506 113),(R (R Z7306 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3566⟩,⟨⟨Z615,Z5463,Z615,Z615⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6326 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2720 113),(R Z7505 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5002 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,Z5738,Z1005,Z1005⟩,⟨Z2151,Z6504,Z2151,Z2151⟩,(R u124 Z3081 124)⟩,⟨⟨(R u72 Z289 72),Z5159,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1202,(R Z6056 u88 88),Z1202,Z1202⟩,⟨(R u109 Z2321 109),Z6680,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3333⟩,⟨⟨Z505,(R (R Z5328 u27 27) u91 91),Z505,Z505⟩,⟨(R u93 Z1490 93),Z6208,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2532 49),(R (R Z7403 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3641⟩,⟨⟨(R Z720 u80 80),(R (R Z5523 u27 27) u91 91),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1762 u97 97) u100 100),Z6362,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,Z2787,Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5057,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1038 u88 88),Z5954,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2185,Z6546,Z2185,Z2185⟩,(R u124 Z3097 124)⟩,⟨⟨Z343,(R (R Z5210 u27 27) u91 91),Z343,Z343⟩,⟨Z1322,Z6090,Z1322,Z1322⟩,⟨(R u45 Z2385 45),(R Z6828 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3434⟩,⟨⟨Z551,(R (R Z5375 u36 36) u100 100),Z551,Z551⟩,⟨(R u29 Z1506 29),Z6252,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2579 49),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3719⟩,⟨⟨Z901,Z5571,Z901,Z901⟩,⟨Z1940,Z6398,Z1940,Z1940⟩,(R u120 Z2871 120),Z4914⟩⟩,⟨⟨⟨(R u72 Z172 72),Z5087,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1107,Z5990,Z1107,Z1107⟩,⟨Z2225,Z6584,Z2225,Z2225⟩,Z3216⟩,⟨⟨(R u1 Z420 1),(R (R Z5237 u36 36) u100 100),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1355,Z6128,Z1355,Z1355⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z7188 u16 16) u80 80),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,Z3496⟩,⟨⟨Z580,Z5430,Z580,Z580⟩,⟨(R u29 Z1567 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2617 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3771⟩,⟨⟨(R Z932 u81 81),(R (R Z5616 u36 36) u100 100),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u39 Z1978 39),Z6434,(R u39 Z1978 39),(R u39 Z1978 39)⟩,(R u49 Z2907 49),Z4943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4955,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z959 u17 17),Z5642,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u39 Z1996 39),Z6444,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2942⟩,⟨⟨(R u72 Z184 72),Z5093,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1120,Z6000,Z1120,Z1120⟩,⟨Z2239,Z6594,Z2239,Z2239⟩,Z3246⟩,⟨⟨Z455,(R (R Z5247 u27 27) u91 91),Z455,Z455⟩,⟨Z1413,Z6138,Z1413,Z1413⟩,⟨Z2482,(R (R Z7201 u16 16) u80 80),Z2482,Z2482⟩,Z3525⟩,⟨⟨Z593,Z5436,Z593,Z593⟩,⟨(R u93 Z1583 93),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2652 u36 36) u60 60),(R (R Z7467 u16 16) u80 80),(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4981 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z994,(R (R Z5697 u27 27) u91 91),Z994,Z994⟩,⟨(R u109 Z2121 109),(R Z6480 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3016⟩,⟨⟨(R Z270 u8 8),(R (R Z5131 u27 27) u91 91),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1167,Z6034,Z1167,Z1167⟩,⟨(R Z2290 u100 100),Z6640,(R Z2290 u100 100),(R Z2290 u100 100)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z492,Z5284,Z492,Z492⟩,⟨(R u29 Z1471 29),Z6182,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7314,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3613⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5475,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6336 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u62 Z2751 62),Z7622,(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5011,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1017,(R (R Z5768 u36 36) u100 100),Z1017,Z1017⟩,⟨Z2164,Z6520,Z2164,Z2164⟩,(R u124 Z3086 124)⟩,⟨⟨Z298,Z5194,Z298,Z298⟩,⟨(R (R Z1225 u8 8) u56 56),Z6068,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u109 Z2326 109),Z6772,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3352⟩,⟨⟨Z510,Z5343,Z510,Z510⟩,⟨(R u93 Z1495 93),Z6222,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2553 113),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3675⟩,⟨⟨(R Z746 u16 16),Z5533,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z6376,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,(R u120 Z2815 120),Z3884⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5062,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),Z5966,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2191,Z6560,Z2191,Z2191⟩,(R u124 Z3102 124)⟩,⟨⟨(R u72 Z392 72),Z5216,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1332,Z6108,Z1332,Z1332⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6932 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3456⟩,⟨⟨(R Z562 u91 91),Z5384,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1527 93),Z6262,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2590 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3737⟩,⟨⟨Z920,(R (R Z5592 u27 27) u91 91),Z920,Z920⟩,⟨Z1954,Z6410,Z1954,Z1954⟩,(R u120 Z2880 120),Z4923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4960,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,(R (R Z5657 u27 27) u91 91),Z969,Z969⟩,⟨Z2030,(R Z6452 u88 88),Z2030,Z2030⟩,(R u62 Z2965 62)⟩,⟨⟨(R u1 Z201 1),Z5104,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1142 u88 88),Z6008,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2243,Z6602,Z2243,Z2243⟩,Z3261⟩,⟨⟨Z466,(R (R Z5252 u27 27) u91 91),Z466,Z466⟩,⟨Z1430,Z6146,Z1430,Z1430⟩,⟨(R Z2487 u80 80),(R (R Z7299 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3545⟩,⟨⟨Z601,(R (R (R (R Z5444 u27 27) u36 36) u91 91) u100 100),Z601,Z601⟩,⟨Z1624,(R (R Z6312 u16 16) u80 80),Z1624,Z1624⟩,⟨(R u124 Z2663 124),(R (R Z7473 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4990,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,(R (R Z5716 u36 36) u100 100),Z998,Z998⟩,⟨Z2138,(R Z6488 u88 88),Z2138,Z2138⟩,(R u124 Z3028 124)⟩,⟨⟨Z281,Z5139,Z281,Z281⟩,⟨Z1193,(R (R Z6042 u16 16) u80 80),Z1193,Z1193⟩,⟨(R u109 Z2314 109),Z6656,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3323⟩,⟨⟨Z498,Z5313,Z498,Z498⟩,⟨(R (R u29 Z1483 29) u61 61),Z6194,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2525 49),(R Z7332 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3619⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5498,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1736 u33 33) u36 36),(R (R Z6346 u16 16) u80 80),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u120 Z2763 120),(R Z7672 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5020 u36 36) u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1024,Z5801,Z1024,Z1024⟩,⟨Z2176,Z6532,Z2176,Z2176⟩,(R u124 Z3090 124)⟩,⟨⟨(R u39 Z320 39),(R (R Z5198 u36 36) u100 100),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1286 93),Z6076,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2359 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3373⟩,⟨⟨Z519,(R (R (R (R Z5353 u27 27) u36 36) u91 91) u100 100),Z519,Z519⟩,⟨(R u93 Z1499 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2557 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3684⟩,⟨⟨(R Z772 u80 80),(R (R Z5542 u36 36) u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6384,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u120 Z2822 120),Z4905⟩⟩,⟨⟨⟨Z141,Z5067,Z141,Z141⟩,⟨(R u93 Z1083 93),Z5976,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2203,Z6568,Z2203,Z2203⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z5224,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1345,Z6114,Z1345,Z1345⟩,⟨(R u109 Z2412 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3463⟩,⟨⟨Z567,Z5411,Z567,Z567⟩,⟨(R u93 Z1532 93),Z6272,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2604 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3759⟩,⟨⟨Z924,Z5601,Z924,Z924⟩,⟨Z1969,Z6418,Z1969,Z1969⟩,(R u120 (R Z2890 u88 88) 120),(R (R Z4927 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4968,Z35,Z35⟩,⟨(R (R Z984 u81 81) u91 91),(R (R (R (R Z5666 u27 27) u36 36) u91 91) u100 100),(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,⟨(R u120 (R u72 Z2072 72) 120),(R Z6460 u88 88),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,Z2982⟩,⟨⟨(R u65 Z233 65),(R (R Z5115 u27 27) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1146,Z6018,Z1146,Z1146⟩,⟨(R (R Z2266 u36 36) u60 60),Z6612,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,(R u62 Z3268 62)⟩,⟨⟨Z476,Z5261,Z476,Z476⟩,⟨Z1453,Z6156,Z1453,Z1453⟩,⟨(R u49 Z2496 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3551⟩,⟨⟨(R Z612 u80 80),(R (R Z5453 u27 27) u91 91),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1630 u16 16),(R (R Z6320 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2682 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4995 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1002,Z5732,Z1002,Z1002⟩,⟨Z2145,Z6496,Z2145,Z2145⟩,(R Z3051 u91 91)⟩,⟨⟨(R u72 Z286 72),(R (R Z5150 u36 36) u100 100),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1198 u88 88),Z6050,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2318 109),Z6668,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3327⟩,⟨⟨Z502,(R (R Z5317 u36 36) u100 100),Z502,Z502⟩,⟨(R u93 Z1487 93),Z6202,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3635⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5512,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R (R Z1759 u97 97) u100 100),(R Z6354 u88 88),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,(R u120 Z2773 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5036,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1031,Z5938,Z1031,Z1031⟩,⟨Z2182,Z6540,Z2182,Z2182⟩,(R u124 Z3094 124)⟩,⟨⟨(R u72 Z332 72),Z5207,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1309,Z6084,Z1309,Z1309⟩,⟨(R Z2381 u126 126),Z6805,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3417⟩,⟨⟨Z543,(R (R Z5363 u36 36) u100 100),Z543,Z543⟩,⟨(R u29 Z1503 29),Z6244,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2576 49),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3706⟩,⟨⟨Z883,Z5552,Z883,Z883⟩,⟨Z1924,Z6392,Z1924,Z1924⟩,(R u120 Z2867 120),(R (R Z4909 u27 27) u91 91)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5076 u27 27) u91 91),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1099,(R Z5984 u88 88),Z1099,Z1099⟩,⟨Z2212,Z6576,Z2212,Z2212⟩,(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩,⟨⟨(R u1 Z408 1),Z5234,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1350,(R Z6122 u88 88),Z1350,Z1350⟩,⟨Z2435,(R (R Z7075 u16 16) u80 80),Z2435,Z2435⟩,Z3489⟩,⟨⟨Z574,Z5422,Z574,Z574⟩,⟨(R u29 Z1555 29),Z6282,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2614 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3764⟩,⟨⟨Z929,(R (R Z5610 u36 36) u100 100),Z929,Z929⟩,⟨Z1974,Z6426,Z1974,Z1974⟩,(R u49 Z2895 49),Z4936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4973,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,(R (R Z5674 u27 27) u91 91),Z989,Z989⟩,⟨(R Z2107 u33 33),(R Z6470 u88 88),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z2992⟩,⟨⟨Z256,Z5126,Z256,Z256⟩,⟨Z1153,Z6026,Z1153,Z1153⟩,⟨(R u124 Z2278 124),Z6624,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 Z3296 124)⟩,⟨⟨Z486,(R (R Z5270 u36 36) u100 100),Z486,Z486⟩,⟨(R u124 Z1458 124),(R (R Z6174 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2507 113),Z7307,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3582⟩,⟨⟨(R Z616 u80 80),(R (R Z5464 u36 36) u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1654 u88 88),(R (R Z6328 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2731,(R Z7511 u88 88),Z2731,Z2731⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5003,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1006,Z5742,Z1006,Z1006⟩,⟨Z2152,Z6508,Z2152,Z2152⟩,(R u124 Z3082 124)⟩,⟨⟨Z290,Z5164,Z290,Z290⟩,⟨Z1203,Z6058,Z1203,Z1203⟩,⟨(R u109 Z2322 109),Z6692,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3335⟩,⟨⟨Z506,Z5329,Z506,Z506⟩,⟨(R u93 Z1491 93),Z6210,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2549 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3642⟩,⟨⟨(R Z721 u80 80),(R (R Z5525 u27 27) u91 91),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1763 u97 97),Z6364,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u39 Z2801 39),Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5058,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1040 u88 88),Z5956,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2186,Z6548,Z2186,Z2186⟩,(R u124 Z3098 124)⟩,⟨⟨(R Z352 u103 103),Z5211,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1323,Z6092,Z1323,Z1323⟩,⟨(R u45 Z2386 45),Z6832,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3451⟩,⟨⟨Z556,(R (R Z5376 u36 36) u100 100),Z556,Z556⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6254,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2586 49),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3726⟩,⟨⟨(R Z905 u17 17),(R (R Z5587 u27 27) u91 91),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1943,(R Z6402 u88 88),Z1943,Z1943⟩,(R u120 Z2872 120),Z4915⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5088,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1108,Z5992,Z1108,Z1108⟩,⟨Z2235,Z6586,Z2235,Z2235⟩,(R Z3232 u61 61)⟩,⟨⟨(R u65 Z434 65),Z5238,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,Z6130,Z1356,Z1356⟩,⟨(R (R Z2458 u16 16) u46 46),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩,Z3498⟩,⟨⟨Z581,(R (R Z5431 u27 27) u91 91),Z581,Z581⟩,⟨(R u29 Z1568 29),(R (R Z6296 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2628,(R (R Z7460 u16 16) u80 80),Z2628,Z2628⟩,Z3773⟩,⟨⟨(R Z933 u81 81),Z5619,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u39 Z1983 39),Z6436,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u49 Z2908 49),Z4951⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26230 ok26230)
